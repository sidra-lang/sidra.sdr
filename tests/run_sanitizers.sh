#!/bin/sh
# End-to-end Sanitizer Stress Suite (ASan + UBSan & TSan) for Pure Perceus RC Runtime + Generated LLVM IR
#
# Verifies both `runtime/` C PAL sources AND compiler-emitted Pure Perceus RC LLVM IR (`sidra -e`) under:
# 1. AddressSanitizer + UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`)
#    with Slab/Large RC allocator, ForeignPtr cleanups, local Ptr / stackBytes zero-copy FFI borrows,
#    SIMD masked tails, TRMC, L1/L2/L3 Algebraic Effects, and Biased ST->MT handoff.
# 2. ThreadSanitizer (`-fsanitize=thread`)
#    with concurrent `Task` work-helping, `MVar` (`read`/`readCancel`/`take`/`put`), bounded/unbounded `Chan`,
#    `!Send` `Actor`, `parTabulate`, elastic pool retirement, `sys.poll` Echo Reactor, M:N Stackful Fibers,
#    `CancelToken`/`fiberScope`, Layer 3 Effects, and Wave R3 Biased ST->MT handoff stress.
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
HOST_CC_LIBS=""
if [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_sanitizers.XXXXXX")"
ACTIVE_PIDS=""
cleanup() {
    rc=$?
    if [ -n "$ACTIVE_PIDS" ]; then
        for pid in $ACTIVE_PIDS; do
            kill "$pid" 2>/dev/null || true
        done
        for pid in $ACTIVE_PIDS; do
            wait "$pid" 2>/dev/null || true
        done
    fi
    rm -rf "$TMP_DIR"
    exit "$rc"
}
trap cleanup EXIT

wait_all() {
    fail=0
    for pid in $ACTIVE_PIDS; do
        wait "$pid" || fail=$?
    done
    ACTIVE_PIDS=""
    if [ "$fail" -ne 0 ]; then
        exit "$fail"
    fi
}

COMMON_CFLAGS="$HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -Wall -Wextra"
RT_CFLAGS="$COMMON_CFLAGS -Iruntime/include"
ASAN_FLAGS="-fsanitize=address,undefined -fsanitize-address-use-after-return=never -fno-sanitize-recover=all"
TSAN_FLAGS="-fsanitize=thread -fno-sanitize-recover=all"

echo "[1/5] Building pure Perceus RC runtime with ASan + UBSan..."
ACTIVE_PIDS=""
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o "$TMP_DIR/rt_runtime.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o "$TMP_DIR/rt_conc.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/sys_fs.sdr -o "$TMP_DIR/rt_sys_fs.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
wait_all

ACTIVE_PIDS=""
for mod in runtime conc sys_fs; do
    sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/rt_${mod}.ll" \
        > "$TMP_DIR/rt_${mod}_asan.ll"
    "$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/rt_${mod}_asan.ll" -o "$TMP_DIR/asan_${mod}.o" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
done
for src in runtime/sdr_pal.c runtime/sdr_os_fs.c runtime/sdr_os_net.c runtime/sdr_os_poll.c runtime/sdr_os_proc.c; do
    obj="$TMP_DIR/asan_$(basename "$src" .c).o"
    "$CC" $RT_CFLAGS $ASAN_FLAGS -c "$src" -o "$obj" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
done
# Verify ASan fiber context-switch functions never touch/cache TLS across raw stack switch
"$CC" $RT_CFLAGS $ASAN_FLAGS -S runtime/sdr_pal.c -o "$TMP_DIR/asan_sdr_pal.s" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
for mod in runtime conc; do
    "$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -S "$TMP_DIR/rt_${mod}_asan.ll" -o "$TMP_DIR/asan_${mod}.s" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -S "$TMP_DIR/rt_${mod}.ll" -o "$TMP_DIR/opt_${mod}.s" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
done
wait_all
python3 - "$TMP_DIR/asan_sdr_pal.s" << 'PYEOF'
import re, sys
asm = open(sys.argv[1], encoding="utf-8").read()
for name in ["sdr_fiber_switch", "sdr_fiber_entry_c", "sdr_asan_finish_switch"]:
    m = re.search(rf"^_?{name}:(.*?)(?:^\s*\.cfi_endproc|^\.Lfunc_end)", asm, re.M | re.S)
    assert m, f"missing {name} in ASan sdr_pal.s"
    body = m.group(1)
    bad = re.findall(r"(?:tlv_get_addr|__tls_get_addr|TPIDR_EL0|%fs:|_sdr_tls_asan_from_ctx)", body)
    assert not bad, f"unexpected TLS access in ASan {name}: {bad}"
PYEOF
echo "PASS [asan_pal_zero_tls_switch]: ASan sdr_fiber_switch / sdr_fiber_entry_c use context handoff with zero TLS"
# Verify neither runtime IR (-O1 ASan nor -O2 release) emits sibling tail-calls (`jmp`/`b`)
# to Layer 3 effect fiber stack-switch boundaries.
python3 - "$TMP_DIR/asan_runtime.s" "$TMP_DIR/asan_conc.s" "$TMP_DIR/opt_runtime.s" "$TMP_DIR/opt_conc.s" << 'PYEOF'
import re, sys
pat = re.compile(
    r"^\s*(?:jmpq?|b)\s+_?(?:sdr_eff_run|sdr_eff_suspend|sdr_eff_resume|sdr_eff_try_discontinue)(?:\b|@)"
)
for path in sys.argv[1:]:
    cur = ""
    bad = []
    for line in open(path, encoding="utf-8"):
        if line and not line.startswith(("\t", " ", ".", ";")):
            cur = line.split(":", 1)[0]
        if cur and not re.match(r"^_?OUTLINED_FUNCTION_\d+$", cur) and pat.match(line):
            bad.append(f"{cur}: {line.strip()}")
    assert not bad, f"forbidden sibling tail-call to Layer 3 boundary in {path}: {bad}"
PYEOF
echo "PASS [asan_no_tailcall_eff_boundaries]: zero sibling tail-calls to sdr_eff_* boundaries in runtime/conc (-O1 ASan & -O2)"
ar rcs "$TMP_DIR/libsidra_rt_asan.a" "$TMP_DIR"/asan_*.o

echo "[2/5] Building pure Perceus RC runtime with TSan..."
ACTIVE_PIDS=""
for mod in runtime conc sys_fs; do
    sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/' "$TMP_DIR/rt_${mod}.ll" \
        > "$TMP_DIR/rt_${mod}_tsan.ll"
    "$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/rt_${mod}_tsan.ll" -o "$TMP_DIR/tsan_${mod}.o" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
done
for src in runtime/sdr_pal.c runtime/sdr_os_fs.c runtime/sdr_os_net.c runtime/sdr_os_poll.c runtime/sdr_os_proc.c; do
    obj="$TMP_DIR/tsan_$(basename "$src" .c).o"
    "$CC" $RT_CFLAGS $TSAN_FLAGS -c "$src" -o "$obj" &
    ACTIVE_PIDS="$ACTIVE_PIDS $!"
done
wait_all
ar rcs "$TMP_DIR/libsidra_rt_tsan.a" "$TMP_DIR"/tsan_*.o

cat > "$TMP_DIR/ffi_helper.c" << 'EOF'
#include <stdint.h>
int32_t san_sum_i32(const int32_t *buf, int32_t n) {
    int32_t acc = 0;
    for (int32_t i = 0; i < n; i++) {
        acc += buf[i];
    }
    return acc;
}
int64_t san_call_cb_i64(int64_t (*cb)(int64_t), int64_t x) {
    return cb(x) + cb(x + 1);
}
EOF
"$CC" $RT_CFLAGS $ASAN_FLAGS -c "$TMP_DIR/ffi_helper.c" -o "$TMP_DIR/asan_ffi_helper.o"
"$CC" $RT_CFLAGS $TSAN_FLAGS -c "$TMP_DIR/ffi_helper.c" -o "$TMP_DIR/tsan_ffi_helper.o"

# Workload A: Pure ST-Only Heap + Large Object + ForeignPtr + Arena + SIMD + TRMC + Closure Stress
cat > "$TMP_DIR/san_heap_stress.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.control.{len, map, filter}
use std.list.listAppend
use std.str.intToStr
use std.simd.{U8x16, U8x32, splat, iota, extract, concatHalves, simdLoadStrTail, (==~), firstTrue}
use sys.ffi.{foreignAlloc, withForeign, withStack, writeI32Le}

extern "rc_trim" def rcTrim(): Void
extern noalloc "san_sum_i32" def c_sum_i32(p: local Ptr, n: Int): Int

data Tree {
    Leaf(String),
    Branch(Int, Tree, Tree),
}

def buildTree(depth: Int, tag: Int): Tree =
    if (depth <= 0) Leaf("L:" + intToStr(tag))
    else Branch(tag, buildTree(depth - 1, tag * 2), buildTree(depth - 1, tag * 2 + 1))

def treeLen(t: Tree): Int = match t {
    Leaf(s) -> strLen(s),
    Branch(_, l, r) -> treeLen(l) + treeLen(r),
}

def gBootTree: Cell Tree = cell buildTree(3, 77)

extern init def initSanHeapBoot(): Void = {
    gBootTree <- buildTree(4, 99)
}

def mutateOldAndShadow(box: Cell Tree, round: Int): Int = {
    box <- buildTree(4, round);
    let box = cell (round * 2);
    box <- @box + 1;
    @box
}

def ffiAndArenaRound(seed: Int): Int = {
    let fp = foreignAlloc(64);
    withForeign(fp, (p) -> {
        for (i = 0) {
            if (i < 16) {
                let k = i;
                writeI32Le(p, k * 4, (seed + k) & 127);
                continue(k + 1)
            }
        }
    });
    let s1 = c_sum_i32(fp, 16);
    let s2 = withStack(128, (buf) -> {
        for (j = 0) {
            if (j < 16) {
                let k = j;
                writeI32Le(buf, k * 4, 2);
                continue(k + 1)
            }
        };
        c_sum_i32(buf, 16)
    });
    s1 + s2
}

def main(): Void = {
    let oldCell = cell buildTree(3, 1);
    let stackTreeCell = cell Leaf("stack-root");
    let largeArr = arrayNew(1500, Some("init"));
    let simdAdtArr: MutArray (Option (Int, U8x32, String)) = arrayNew(256, None);
    let simdCellInitial: (U8x16, String) = (iota(), "init-simd");
    rcTrim();

    let (simdCell, acc) = for (simdCell: (U8x16, String) = simdCellInitial, acc = 0, r = 0) {
        if (r < 120) {
            let k = r;
            let v1 = mutateOldAndShadow(oldCell, k) + mutateOldAndShadow(stackTreeCell, k + 3);
            arraySet(largeArr, (k * 13) % 1500, Some("item-" + intToStr(k)));
            let base16: U8x16 = splat(k & 63);
            let v32: U8x32 = concatHalves(base16, base16 + splat(1));
            arraySet(simdAdtArr, k % 256, Some((k, v32, "simd-" + intToStr(k))));
            let simdCell = (base16 + splat(2), "cell-" + intToStr(k));
            let shortS = "t" + intToStr(k);
            let tailV: U8x16 = simdLoadStrTail(shortS, 0, strLen(shortS));
            let v2 = ffiAndArenaRound(k) + firstTrue(tailV ==~ 't');
            let acc = acc + v1 + v2;
            if (k % 40 == 39) rcTrim();
            continue(simdCell, acc, k + 1)
        } else (simdCell, acc)
    };

    let tailStr = match arrayGet(largeArr, (119 * 13) % 1500) {
        Some(s) -> s,
        None -> "none",
    };
    let simdOk = match arrayGet(simdAdtArr, 119) {
        Some((tag, v32, lbl)) -> tag == 119 && extract(v32, 0) == (119 & 63) && extract(v32, 31) == ((119 & 63) + 1) && lbl == "simd-119",
        None -> false,
    };
    let trmcSeed = for (trmcSeed = Nil, ti = 1000) {
        if (ti > 0) {
            let v = ti;
            let trmcSeed = Cons(v, trmcSeed);
            continue(trmcSeed, v - 1)
        } else trmcSeed
    };
    let trmcMapped = map(trmcSeed, (x: Int) -> {
        if (x % 50 == 0) rcTrim();
        "trmc-" + intToStr(x)
    });
    let trmcFiltered = filter(trmcSeed, (x: Int) -> x % 2 == 0);
    let trmcAppended = listAppend(trmcFiltered, [1001, 1002]);
    let trmcOk = len(trmcMapped) == 1000 && len(trmcAppended) == 502;

    let clsAcc = for (clsAcc = 0, ci = 0) {
        if (ci < 40) {
            let k = ci;
            let s0 = "sc0-" + intToStr(k);
            let s1 = "sc1-" + intToStr(k + 1);
            let s2 = "sc2-" + intToStr(k + 2);
            let s3 = "sc3-" + intToStr(k + 3);
            let s4 = "sc4-" + intToStr(k + 4);
            let s5 = "sc5-" + intToStr(k + 5);
            let s6 = "sc6-" + intToStr(k + 6);
            let tr = buildTree(3, k);
            let n0 = k + 7;
            let parts = map([1, 2, 3], (m: Int) -> {
                if (m == 2 && k % 4 == 0) rcTrim();
                let _ = n0 + treeLen(tr);
                s0 + s1 + s2 + s3 + s4 + s5 + s6
            });
            let clsAcc = clsAcc + len(parts);
            continue(clsAcc, k + 1)
        } else clsAcc
    };

    let (cVec, cLbl) = simdCell;
    let ok = treeLen(@oldCell) > 40 && treeLen(@gBootTree) > 60
             && tailStr == "item-119" && simdOk && extract(cVec, 7) == ((119 & 63) + 2) && cLbl == "cell-119"
             && acc > 10000 && trmcOk && clsAcc == 120;
    printLn(if (ok) "ASAN_HEAP_OK" else "ASAN_HEAP_BAD")
}
EOF

# Workload B: Multicore Concurrency + Pure RC Slab/MT Upgrade Stress
cat > "$TMP_DIR/san_conc_stress.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.conc.{
    Task, spawn, await, par,
    MVar, mvarEmpty, mvarPut, mvarTake,
    Chan, chanNew, chanSend, chanRecv, chanClose,
    Actor, actorSpawn, actorSend, actorCall, actorStop
}
use std.str.intToStr

extern "rc_trim" def rcTrim(): Void

data Packet(Int, String)

def gBootChan: Chan Packet = chanNew(8)

extern init def initSanConcBoot(): Void = {
    let _ = chanSend(gBootChan, Packet(42, "boot-ctor-packet"));
    ()
}

def workerLoop(id: Int, rounds: Int, ch: Chan Packet, act: Actor (Cell (List String))): Int = {
    let sum = for (localHold = ("seed-" + intToStr(id)), sum = 0, i = 0) {
        if (i < rounds) {
            let k = i;
            let tag = intToStr(id) + ":" + intToStr(k);
            let localHold = tag;
            let _ = chanSend(ch, Packet(k + 1, tag));
            if (k % 8 == 0) {
                actorSend(act, (st) -> st <- Cons(tag, @st))
            };
            let sum = sum + strLen(localHold);
            continue(localHold, sum, k + 1)
        } else sum
    };
    sum
}

def main(): Void = {
    let oldArr = arrayNew(1024, "old");
    rcTrim();

    let ch: Chan Packet = chanNew(16);
    let mv: MVar Int = mvarEmpty();
    let act: Actor (Cell (List String)) = actorSpawn(() -> cell Nil);

    let t0 = spawn(() -> workerLoop(0, 80, ch, act));
    let t1 = spawn(() -> workerLoop(1, 80, ch, act));
    let t2 = spawn(() -> workerLoop(2, 80, ch, act));
    let t3 = spawn(() -> workerLoop(3, 80, ch, act));

    let consumer = spawn(() -> {
        let total = cell 0;
        let seen = cell 0;
        for () {
            if (@seen < 320) {
                match chanRecv(ch) {
                    Some(Packet(v, s)) -> {
                        total <- @total + v + strLen(s);
                        seen <- @seen + 1
                    },
                    None -> { seen <- 320 },
                };
                continue()
            }
        };
        mvarPut(mv, @total);
        @total
    });

    let tabSum = for (round = 0, tabSum = 0) {
        if (round < 6) {
            let r = round;
            arraySet(oldArr, r * 100, "mut-" + intToStr(r));
            let arr = parTabulate(128, (idx) -> "elem-" + intToStr(r) + "-" + intToStr(idx));
            let tabSum = tabSum + immArrayLen(arr) + strLen(immArrayGet(arr, 127));
            continue(r + 1, tabSum)
        } else tabSum
    };

    let (pL, pR) = par(
        () -> await(t0) + await(t1),
        () -> await(t2) + await(t3)
    );
    let consVal = await(consumer);
    let mvVal = mvarTake(mv);
    chanClose(ch);
    let closedNone = match chanRecv(ch) { Some(_) -> false, None -> true };
    let actCount = await(actorCall(act, (st) -> {
        let n = cell 0;
        let cur = cell (@st);
        for () {
            if (match @cur { Nil -> false, _ -> true }) {
                match @cur {
                    Cons(_, rest) -> {
                        n <- @n + 1;
                        cur <- rest
                    },
                    Nil -> (),
                };
                continue()
            }
        };
        @n
    }));
    actorStop(act);

    let bootOk = match chanRecv(gBootChan) {
        Some(Packet(v, s)) -> v == 42 && s == "boot-ctor-packet",
        None -> false,
    };

    let ok = bootOk && closedNone && pL > 0 && pR > 0 && consVal == mvVal && consVal > 10000
             && actCount == 40 && tabSum > 768
             && arrayGet(oldArr, 500) == "mut-5";
    printLn(if (ok) "CONC_SAN_OK" else "CONC_SAN_BAD")
}
EOF

"$SIDRA_BIN" -e -o "$TMP_DIR/san_heap_stress.ll" "$TMP_DIR/san_heap_stress.sdr"
"$SIDRA_BIN" -e -o "$TMP_DIR/san_conc_stress.ll" "$TMP_DIR/san_conc_stress.sdr"

# Wave R3 IR specialization gate: non-concurrent program MUST emit 0 MT slow-path calls!
python3 - "$TMP_DIR/san_heap_stress.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
mt_calls = re.findall(r"call void @(?:rc_dup_mt_slow|rc_drop_mt_slow)\(", ir)
assert not mt_calls, f"non-concurrent san_heap_stress.ll emitted MT slow-path calls: {mt_calls[:5]}"
PYEOF
echo "PASS [ir_st_only_non_conc]: non-concurrent program statically specialized to pure ST-only RC (0 MT slow-path calls)"

echo "[3/5] Compiling & running ASan + UBSan stress suite (heap + FFI + concurrency + scopes)..."
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/san_heap_stress.ll" \
    > "$TMP_DIR/san_heap_stress_asan.ll"
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/san_conc_stress.ll" \
    > "$TMP_DIR/san_conc_stress_asan.ll"
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/' "$TMP_DIR/san_conc_stress.ll" \
    > "$TMP_DIR/san_conc_stress_tsan.ll"

"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_heap_stress_asan.ll" \
    -x none "$TMP_DIR/asan_ffi_helper.o" "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_heap_asan"

"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_conc_stress_asan.ll" \
    -x none "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_conc_asan"

ASAN_ENV="detect_stack_use_after_return=0:detect_leaks=0:halt_on_error=1"
UBSAN_ENV="print_stacktrace=1:halt_on_error=1"
TSAN_ENV="halt_on_error=1:second_deadlock_stack=1"
SAN_CMD_TIMEOUT="${SAN_CMD_TIMEOUT:-90}"
SAN_RUN=""
if command -v timeout >/dev/null 2>&1; then
    SAN_RUN="timeout -k 5 $SAN_CMD_TIMEOUT"
fi

OUT_A1="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_heap_asan")"
if [ "$OUT_A1" != "ASAN_HEAP_OK" ]; then
    echo "FAIL [asan_heap_stress]: expected ASAN_HEAP_OK, got '$OUT_A1'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_heap_stress]: $OUT_A1"

OUT_A2="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_conc_asan")"
if [ "$OUT_A2" != "CONC_SAN_OK" ]; then
    echo "FAIL [asan_conc_stress]: expected CONC_SAN_OK, got '$OUT_A2'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_conc_stress]: $OUT_A2"

echo "[4/5] Compiling & running TSan concurrency + scope/region + SIMD stress suite..."
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_conc_stress_tsan.ll" \
    -x none "$TMP_DIR/libsidra_rt_tsan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_conc_tsan"

OUT_T1="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_conc_tsan")"
if [ "$OUT_T1" != "CONC_SAN_OK" ]; then
    echo "FAIL [tsan_conc_stress]: expected CONC_SAN_OK, got '$OUT_T1'" >&2
    exit 1
fi
echo "PASS [tsan_conc_rc_stress]: $OUT_T1"

for program in scope_alloc pointer_array_scope warm33 owned_container container_cert_edges guarded_container scope_region scanned_region; do
    case "$program" in
        scope_alloc) expected=SCOPE_ALLOC_OK ;;
        pointer_array_scope) expected=POINTER_ARRAY_SCOPE_OK ;;
        warm33) expected=WARM33_OK ;;
        owned_container) expected=OWNED_CONTAINER_OK ;;
        container_cert_edges) expected=CONTAINER_CERT_EDGES_OK ;;
        guarded_container) expected=GUARD_OK ;;
        scope_region) expected=SCOPE_REGION_OK ;;
        scanned_region) expected=SCANNED_REGION_OK ;;
    esac
    "$SIDRA_BIN" -e -o "$TMP_DIR/$program.ll" "tests/$program.sdr"
    for sanitizer in asan tsan; do
        if [ "$sanitizer" = asan ]; then
            attribute=sanitize_address
            flags="$ASAN_FLAGS"
        else
            attribute=sanitize_thread
            flags="$TSAN_FLAGS"
        fi
        sed "s/^\(define .*\) nounwind {/\1 nounwind $attribute {/" "$TMP_DIR/$program.ll" \
            > "$TMP_DIR/${program}_$sanitizer.ll"
        "$CC" $COMMON_CFLAGS $flags -Wno-override-module -pthread \
            -x ir "$TMP_DIR/${program}_$sanitizer.ll" \
            -x none "$TMP_DIR/libsidra_rt_$sanitizer.a" $HOST_CC_LIBS \
            -o "$TMP_DIR/${program}_$sanitizer"
        OUT_SCOPE="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" TSAN_OPTIONS="$TSAN_ENV" \
            SIDRA_THREADS=4 "$TMP_DIR/${program}_$sanitizer")"
        if [ "$OUT_SCOPE" != "$expected" ]; then
            echo "FAIL [${sanitizer}_$program]: expected $expected, got '$OUT_SCOPE'" >&2
            exit 1
        fi
        echo "PASS [${sanitizer}_$program]: $OUT_SCOPE"
    done
done

for sanitizer in asan tsan; do
    if [ "$sanitizer" = asan ]; then flags="$ASAN_FLAGS"; else flags="$TSAN_FLAGS"; fi
    "$CC" $RT_CFLAGS $flags -pthread "tests/conc_monitor_eval.c" \
        "$TMP_DIR/libsidra_rt_$sanitizer.a" $HOST_CC_LIBS -o "$TMP_DIR/conc_monitor_eval_$sanitizer"
    OUT_MON="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" TSAN_OPTIONS="$TSAN_ENV" \
        SIDRA_THREADS=4 "$TMP_DIR/conc_monitor_eval_$sanitizer")"
    test "$OUT_MON" = "CONC_MONITOR_EVAL_OK"
    echo "PASS [${sanitizer}_conc_monitor_eval]: $OUT_MON"
done

# B3: StrSpan & O(1) bounds-checked SIMD string scanning under ASan + UBSan
cat > "$TMP_DIR/san_b3_span.sdr" << 'EOF'
use std.simd.{
    U8x16, U8x32,
    strSpan, strSpanLen, strSpanStr, strSpanByteAt,
    simdLoadSpan, simdLoadSpanTail, simdLoadStrBounded,
    spanFindByte, spanFindByteSet16,
    byteSetFromStr, extract
}

def main(): Void = {
    let sp0 = strSpan("");
    assert(strSpanLen(sp0) == 0 && spanFindByte(sp0, 0, charToInt('a')) == -1);
    let t0: U8x16 = simdLoadSpanTail(sp0, 0);
    assert(extract(t0, 0) == 0 && extract(t0, 15) == 0);

    let sp5 = strSpan("hello");
    assert(strSpanLen(sp5) == 5 && strSpanByteAt(sp5, 4) == charToInt('o'));
    let t5: U8x16 = simdLoadSpanTail(sp5, 0);
    assert(extract(t5, 0) == charToInt('h') && extract(t5, 4) == charToInt('o') && extract(t5, 5) == 0);
    assert(spanFindByte(sp5, 0, charToInt('l')) == 2);

    let longS = "0123456789abcdefGHIJKLMNOPQRSTUVwxyz!@#";
    let spL = strSpan(longS);
    let v16: U8x16 = simdLoadSpan(spL, 0);
    let v32: U8x32 = simdLoadSpan(spL, 7);
    let b16: U8x16 = simdLoadStrBounded(longS, 39, 23);
    let t32: U8x32 = simdLoadSpanTail(spL, 32);
    assert(extract(v16, 15) == charToInt('f') && extract(v32, 0) == charToInt('7') && extract(b16, 15) == charToInt('#'));
    assert(extract(t32, 0) == charToInt('w') && extract(t32, 6) == charToInt('#') && extract(t32, 7) == 0);
    assert(spanFindByte(spL, 0, charToInt('!')) == 36);
    assert(spanFindByteSet16(spL, 0, byteSetFromStr("w!#")) == 32);

    printLn("ASAN_B3_SPAN_OK")
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/san_b3_span.ll" "$TMP_DIR/san_b3_span.sdr"
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/san_b3_span.ll" > "$TMP_DIR/san_b3_span_asan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_b3_span_asan.ll" \
    -x none "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_b3_span_asan"
OUT_B3="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_b3_span_asan")"
if [ "$OUT_B3" != "ASAN_B3_SPAN_OK" ]; then
    echo "FAIL [asan_b3_span]: expected ASAN_B3_SPAN_OK, got '$OUT_B3'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_b3_span]: $OUT_B3"

cat > "$TMP_DIR/san_b3_oob.sdr" << 'EOF'
use std.simd.{U8x16, strSpan, simdLoadSpan, extract}
def main(): Void = {
    let sp = strSpan("0123456789abcdef");
    let v: U8x16 = simdLoadSpan(sp, 1);
    printLn(if (extract(v, 0) == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/san_b3_oob.ll" "$TMP_DIR/san_b3_oob.sdr"
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/san_b3_oob.ll" > "$TMP_DIR/san_b3_oob_asan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_b3_oob_asan.ll" \
    -x none "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_b3_oob_asan"
if ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_b3_oob_asan" > "$TMP_DIR/san_b3_oob.out" 2>&1; then
    echo "FAIL [asan_b3_oob]: expected OOB trap for simdLoadSpan(sp, 1) on 16B string" >&2
    exit 1
fi
if grep -q "AddressSanitizer\|UndefinedBehaviorSanitizer" "$TMP_DIR/san_b3_oob.out"; then
    cat "$TMP_DIR/san_b3_oob.out" >&2
    echo "FAIL [asan_b3_oob]: sanitizer diagnostic triggered instead of clean trap" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/san_b3_oob.out"; then
    cat "$TMP_DIR/san_b3_oob.out" >&2
    echo "FAIL [asan_b3_oob]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [asan_ubsan_b3_oob]: simdLoadSpan OOB trapped cleanly without ASan/UBSan errors"

cat > "$TMP_DIR/san_simd_arr_masked.sdr" << 'EOF'
use std.simd.{
    F64x4, F32x4, I32x4, U8x16, U8x32,
    Mask64x4, Mask8x16, Mask8x32,
    zero, splat, iota, simdFma, reduceAdd, extract, simdMaskFirst,
    simdLoadArr, simdLoadImmArr, simdStoreArr,
    simdLoadArrMasked, simdLoadImmArrMasked, simdStoreArrMasked,
    simdLoadBytes, simdStoreBytes, simdLoadBytesMasked, simdStoreBytesMasked,
    simdLoadStrTail, simdLoadStrMasked, fromArray, toArray
}
use std.bytes.{bytesZeroed, bytesGet, bytesSet}

def main(): Void = {
    let a = arrayNew(5, 2.0);
    arraySet(a, 4, 9.0);
    let m1 = simdMaskFirst(1);
    let tail: F64x4 = simdLoadArrMasked(a, 4, m1, splat(3.0));
    assert(floatToInt(reduceAdd(tail)) == 18);
    simdStoreArrMasked(a, 4, m1, splat(42.0));
    assert(floatToInt(arrayGet(a, 4)) == 42);
    let u1: F64x4 = simdLoadArr(a, 1);
    assert(floatToInt(reduceAdd(u1)) == 48);
    simdStoreArr(a, 1, simdFma(u1, splat(2.0), splat(1.0)));
    assert(floatToInt(arrayGet(a, 4)) == 85);

    let f32m = arrayNew(3, floatToF32(1.0));
    arraySet(f32m, 1, floatToF32(5.0));
    arraySet(f32m, 2, floatToF32(7.0));
    let f32imm = arrayFreeze(f32m);
    let f32t: F32x4 = simdLoadImmArrMasked(f32imm, 1, simdMaskFirst(2), zero());
    assert(f32ToInt(reduceAdd(f32t)) == 12);

    let st3: U8x16 = simdLoadStrTail("xyz", 0, 3);
    assert(extract(st3, 0) == charToInt('x') && extract(st3, 2) == charToInt('z') && extract(st3, 3) == 0);
    let sm3: U8x16 = simdLoadStrMasked("xyz", 1, simdMaskFirst(2), splat(1));
    assert(extract(sm3, 0) == charToInt('y') && extract(sm3, 1) == charToInt('z') && extract(sm3, 2) == 1);
    let st32: U8x32 = simdLoadStrTail("hello", 0, 5);
    assert(extract(st32, 4) == charToInt('o') && extract(st32, 5) == 0);

    let bb = bytesZeroed(17);
    bytesSet(bb, 16, 77);
    let bm: U8x16 = simdLoadBytesMasked(bb, 16, simdMaskFirst(1), splat(2));
    assert(extract(bm, 0) == 77 && extract(bm, 1) == 2);
    let v88: U8x16 = splat(88);
    simdStoreBytesMasked(bb, 16, simdMaskFirst(1), v88);
    assert(bytesGet(bb, 16) == 88);

    let ia = arrayNew(5, 10);
    arraySet(ia, 4, 25);
    let im: I32x4 = simdLoadArrMasked(ia, 4, simdMaskFirst(1), splat(1));
    assert(reduceAdd(im) == 28);
    let i99: I32x4 = splat(99);
    simdStoreArrMasked(ia, 4, simdMaskFirst(1), i99);
    assert(arrayGet(ia, 4) == 99);

    let iv4: F64x4 = iota();
    let back = toArray(iv4);
    assert(floatToInt(arrayGet(back, 3)) == 3);
    let reloaded: F64x4 = fromArray(back, 0);
    assert(floatToInt(reduceAdd(reloaded)) == 6);

    printLn("ASAN_SIMD_ARR_MASKED_OK")
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/san_simd_arr_masked.ll" "$TMP_DIR/san_simd_arr_masked.sdr"
sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/san_simd_arr_masked.ll" > "$TMP_DIR/san_simd_arr_masked_asan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_simd_arr_masked_asan.ll" \
    -x none "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_simd_arr_masked_asan"
OUT_SIMD_ARR="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_simd_arr_masked_asan")"
if [ "$OUT_SIMD_ARR" != "ASAN_SIMD_ARR_MASKED_OK" ]; then
    echo "FAIL [asan_simd_arr_masked]: expected ASAN_SIMD_ARR_MASKED_OK, got '$OUT_SIMD_ARR'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_simd_arr_masked]: $OUT_SIMD_ARR"

echo "[5/5] Running elastic pool, Netpoller, Fibers, Layer 3 Effects, and Wave R3 ST->MT Handoff under ASan+UBSan & TSan..."

# Workload D: Elastic pool scale-up + idle retirement + Policy I non-hijack + C->Sidra->C callback
cat > "$TMP_DIR/san_conc_elastic.sdr" << 'EOF'
use std.conc.{
    spawn, await, par, waitAny,
    atomicNew, atomicAdd, atomicLoad,
    mvarEmpty, mvarPut, mvarTake,
    actorSpawn, actorCall, actorStop
}
use std.control.len
use std.str.intToStr
use sys.ffi.{fnPtrRaw, fnPtrTyped}
use sys.time.sleepMs

extern "rc_trim" def rcTrim(): Void
extern "sdr_conc_pool_worker_count" def poolWorkerCount(): Int32
extern "sdr_conc_pool_retire_completed" def poolRetireCompleted(): Int
extern "san_call_cb_i64" def c_call_cb(cb: Ptr, x: Int): Int

pub extern "san_sidra_cb" def sidraCb(x: Int): Int = {
    let s = "cb-" + intToStr(x);
    sleepMs(1);
    strLen(s) + x
}

def main(): Void = {
    let gate = mvarEmpty();
    let entered = atomicNew(0);
    let b1 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b2 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b3 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    for () { if (atomicLoad(entered) < 2) { sleepMs(1); continue() } };
    let u = spawn(() -> {
        let peak = i32ToInt(poolWorkerCount());
        mvarPut(gate, 1);
        mvarPut(gate, 2);
        mvarPut(gate, 3);
        if (peak <= 2) -1000 else 4
    });
    let s1 = await(u) + await(b1) + await(b2) + await(b3);
    if (s1 != 10) panic("bad elastic sum or missing scale-up: " + intToStr(s1));

    let trimTask = spawn(() -> {
        for (i = 0) {
            if (i < 6) {
                rcTrim();
                sleepMs(2);
                continue(i + 1)
            }
        };
        1
    });
    let cbPtr = fnPtrRaw(fnPtrTyped(sidraCb));
    let cbAcc = for (cbAcc = 0, k = 0) {
        if (k < 10) {
            let cbAcc = cbAcc + c_call_cb(cbPtr, k);
            continue(cbAcc, k + 1)
        } else cbAcc
    };
    let _ = await(trimTask);
    if (cbAcc <= 0) panic("bad cbAcc");

    let router = actorSpawn(() -> 0);
    let fast = spawn(() -> { sleepMs(2); 42 });
    let r = await(actorCall(router, (_) -> {
        let done = cell false;
        for () {
            if (!@done) {
                let (rd, _) = waitAny([fast], 1, 1);
                if (len(rd) >= 1) done <- true else ();
                continue()
            }
        };
        await(fast)
    }));
    actorStop(router);
    if (r != 42) panic("bad router r");

    for (waits = 0) {
        if (waits < 80 && (i32ToInt(poolWorkerCount()) > 2 || poolRetireCompleted() < 1)) {
            sleepMs(20);
            continue(waits + 1)
        }
    };
    if (i32ToInt(poolWorkerCount()) != 2 || poolRetireCompleted() < 1) {
        panic("excess elastic workers failed to retire/detach under sanitizer: count=" + intToStr(i32ToInt(poolWorkerCount())) + " retired=" + intToStr(poolRetireCompleted()))
    };
    printLn("SAN_CONC_ELASTIC_OK")
}
EOF
"$SIDRA_BIN" -e -O1 -o "$TMP_DIR/san_conc_elastic.ll" "$TMP_DIR/san_conc_elastic.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_conc_elastic.ll" \
    > "$TMP_DIR/san_conc_elastic_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_conc_elastic.ll" \
    > "$TMP_DIR/san_conc_elastic_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_conc_elastic_asan.ll" -x none \
    "$TMP_DIR/asan_ffi_helper.o" "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_conc_elastic_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_conc_elastic_tsan.ll" -x none \
    "$TMP_DIR/tsan_ffi_helper.o" "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_conc_elastic_tsan"

OUT_EL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 SIDRA_POOL_IDLE_MS=40 \
    $SAN_RUN "$TMP_DIR/san_conc_elastic_asan")"
if [ "$OUT_EL_ASAN" != "SAN_CONC_ELASTIC_OK" ]; then
    echo "FAIL [asan_conc_elastic]: expected SAN_CONC_ELASTIC_OK, got '$OUT_EL_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_conc_elastic]: $OUT_EL_ASAN"

OUT_EL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 SIDRA_POOL_IDLE_MS=40 \
    $SAN_RUN "$TMP_DIR/san_conc_elastic_tsan")"
if [ "$OUT_EL_TSAN" != "SAN_CONC_ELASTIC_OK" ]; then
    echo "FAIL [tsan_conc_elastic]: expected SAN_CONC_ELASTIC_OK, got '$OUT_EL_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_conc_elastic]: $OUT_EL_TSAN"

# Workload E: `sys.poll` + non-blocking `sys.net` + `Waker` + 64-conn Edge Echo Reactor
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_sys_poll.ll" "tests/sys_poll_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_sys_poll.ll" \
    > "$TMP_DIR/san_sys_poll_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_sys_poll.ll" \
    > "$TMP_DIR/san_sys_poll_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_sys_poll_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_sys_poll_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_sys_poll_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_sys_poll_tsan"

OUT_POLL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_sys_poll_asan")"
if [ "$OUT_POLL_ASAN" != "SYS_POLL_ALL_OK" ]; then
    echo "FAIL [asan_sys_poll]: expected SYS_POLL_ALL_OK, got '$OUT_POLL_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_sys_poll]: $OUT_POLL_ASAN"

OUT_POLL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_sys_poll_tsan")"
if [ "$OUT_POLL_TSAN" != "SYS_POLL_ALL_OK" ]; then
    echo "FAIL [tsan_sys_poll]: expected SYS_POLL_ALL_OK, got '$OUT_POLL_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_sys_poll]: $OUT_POLL_TSAN"

# Workload F: M:N Stackful Fiber Runtime + Work-Stealing + Timers + Sync + Uncolored Netpoller TCP Echo
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_fiber_runtime.ll" "tests/fiber_runtime_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_fiber_runtime.ll" \
    > "$TMP_DIR/san_fiber_runtime_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_fiber_runtime.ll" \
    > "$TMP_DIR/san_fiber_runtime_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_runtime_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_runtime_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_runtime_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_runtime_tsan"

OUT_FIBER_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_fiber_runtime_asan")"
if [ "$OUT_FIBER_ASAN" != "FIBER_RUNTIME_ALL_OK" ]; then
    echo "FAIL [asan_fiber_runtime]: expected FIBER_RUNTIME_ALL_OK, got '$OUT_FIBER_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_fiber_runtime]: $OUT_FIBER_ASAN"

OUT_FIBER_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_fiber_runtime_tsan")"
if [ "$OUT_FIBER_TSAN" != "FIBER_RUNTIME_ALL_OK" ]; then
    echo "FAIL [tsan_fiber_runtime]: expected FIBER_RUNTIME_ALL_OK, got '$OUT_FIBER_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_fiber_runtime]: $OUT_FIBER_TSAN"

# Workload G: Fiber Phase 2 (UDP Netpoller + Subprocess Pipe Netpoller + Async DNS Offload + CancelToken/fiberScope)
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_fiber_phase2.ll" "tests/fiber_phase2_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_fiber_phase2.ll" \
    > "$TMP_DIR/san_fiber_phase2_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_fiber_phase2.ll" \
    > "$TMP_DIR/san_fiber_phase2_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_phase2_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_phase2_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_phase2_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_phase2_tsan"

OUT_P2_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_fiber_phase2_asan")"
if [ "$OUT_P2_ASAN" != "FIBER_PHASE2_ALL_OK" ]; then
    echo "FAIL [asan_fiber_phase2]: expected FIBER_PHASE2_ALL_OK, got '$OUT_P2_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_fiber_phase2]: $OUT_P2_ASAN"

OUT_P2_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_fiber_phase2_tsan")"
if [ "$OUT_P2_TSAN" != "FIBER_PHASE2_ALL_OK" ]; then
    echo "FAIL [tsan_fiber_phase2]: expected FIBER_PHASE2_ALL_OK, got '$OUT_P2_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_fiber_phase2]: $OUT_P2_TSAN"

# Workload H: Algebraic Effects Layer 3 (Native Fiber Resume/discontinue + Abandoned Drop-Only Unwind + M:N Fibers)
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_effects_l3.ll" "tests/effects_layer3_sanitizer_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_effects_l3.ll" \
    > "$TMP_DIR/san_effects_l3_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_effects_l3.ll" \
    > "$TMP_DIR/san_effects_l3_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -S "$TMP_DIR/san_effects_l3_asan.ll" -o "$TMP_DIR/san_effects_l3_asan.s"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -S "$TMP_DIR/san_effects_l3.ll" -o "$TMP_DIR/san_effects_l3_opt.s"
python3 - "$TMP_DIR/san_effects_l3_asan.s" "$TMP_DIR/san_effects_l3_opt.s" << 'PYEOF'
import re, sys
pat = re.compile(
    r"^\s*(?:jmpq?|b)\s+_?(?:sdr_eff_run|sdr_eff_suspend|sdr_eff_resume|sdr_eff_try_discontinue)(?:\b|@)"
)
for path in sys.argv[1:]:
    cur = ""
    bad = []
    for line in open(path, encoding="utf-8"):
        if line and not line.startswith(("\t", " ", ".", ";")):
            cur = line.split(":", 1)[0]
        if cur and not re.match(r"^_?OUTLINED_FUNCTION_\d+$", cur) and pat.match(line):
            bad.append(f"{cur}: {line.strip()}")
    assert not bad, f"forbidden sibling tail-call to Layer 3 boundary in {path}: {bad}"
PYEOF
echo "PASS [asan_no_tailcall_effects_l3]: zero sibling tail-calls to sdr_eff_* boundaries in effects_layer3_sanitizer_test (-O1 ASan & -O2)"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_effects_l3_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_effects_l3_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_effects_l3_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_effects_l3_tsan"

OUT_EFF3_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_effects_l3_asan")"
if [ "$OUT_EFF3_ASAN" != "EFFECTS_LAYER3_SAN_ALL_OK" ]; then
    echo "FAIL [asan_effects_l3]: expected EFFECTS_LAYER3_SAN_ALL_OK, got '$OUT_EFF3_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_effects_l3]: $OUT_EFF3_ASAN"

OUT_EFF3_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_effects_l3_tsan")"
if [ "$OUT_EFF3_TSAN" != "EFFECTS_LAYER3_SAN_ALL_OK" ]; then
    echo "FAIL [tsan_effects_l3]: expected EFFECTS_LAYER3_SAN_ALL_OK, got '$OUT_EFF3_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_effects_l3]: $OUT_EFF3_TSAN"

# Workload I: Pure Perceus RC Deterministic Zero-Leak Effects Test
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_rc_zero_leak.ll" "tests/rc_perceus_effects_zero_leak.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_rc_zero_leak.ll" \
    > "$TMP_DIR/san_rc_zero_leak_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_rc_zero_leak.ll" \
    > "$TMP_DIR/san_rc_zero_leak_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_zero_leak_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_zero_leak_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_zero_leak_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_zero_leak_tsan"

OUT_ZL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_rc_zero_leak_asan")"
case "$OUT_ZL_ASAN" in
    "PASS [rc_perceus_effects_zero_leak]:"*"heapDelta=0 extDelta=0") ;;
    *)
        echo "FAIL [asan_rc_zero_leak]: unexpected output '$OUT_ZL_ASAN'" >&2
        exit 1
        ;;
esac
echo "PASS [asan_rc_zero_leak]: $OUT_ZL_ASAN"

OUT_ZL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" $SAN_RUN "$TMP_DIR/san_rc_zero_leak_tsan")"
case "$OUT_ZL_TSAN" in
    "PASS [rc_perceus_effects_zero_leak]:"*"heapDelta=0 extDelta=0") ;;
    *)
        echo "FAIL [tsan_rc_zero_leak]: unexpected output '$OUT_ZL_TSAN'" >&2
        exit 1
        ;;
esac
echo "PASS [tsan_rc_zero_leak]: $OUT_ZL_TSAN"

# Workload J (Wave R3): Biased ST->MT Monotonic Upgrade, Concurrent MVar Read/Take,
# Global Send Closure, Cancel Timeout Drop-Before-Fire, L3 Cancel Abandon, & !Send ST-Only IR Gate
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_rc_mt_handoff.ll" "tests/rc_mt_handoff_test.sdr"
# Verify `!Send` static ST-only specialization in a concurrent program (with `gcPin` omitted):
# Compile an isolated concurrent module WITHOUT `gcPin` to confirm `stOnlyNonSendWork` emits 0 MT slow-path calls.
cat > "$TMP_DIR/st_only_nonsend_ir_check.sdr" << 'EOF'
use std.conc.{spawn, await}
use sys.ffi.{foreignAlloc, withForeign, writeI32Le}
data NsBox(Cell Int, MutArray Int)
pub def stOnlyNonSendWork(n: Int): Int = {
    let c = cell n;
    let a = arrayNew(4, 1);
    let b = NsBox(c, a);
    let fp = foreignAlloc(32);
    withForeign(fp, (p) -> writeI32Le(p, 0, n));
    match b {
        NsBox(ci, arr) -> {
            ci <- @ci + 1;
            arraySet(arr, 0, 2);
            @ci + arrayGet(arr, 0)
        },
    }
}
def main(): Void = {
    let t = spawn(() -> stOnlyNonSendWork(41));
    printLn(if (await(t) == 44) "OK" else "BAD")
}
EOF
"$SIDRA_BIN" -e -O0 -o "$TMP_DIR/st_only_nonsend_ir_check.ll" "$TMP_DIR/st_only_nonsend_ir_check.sdr"
python3 - "$TMP_DIR/st_only_nonsend_ir_check.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"^define [^\n]*@__sdr_fn_stOnlyNonSendWork\(.*?^\}", ir, re.M | re.S)
assert m, "missing __sdr_fn_stOnlyNonSendWork in IR"
body = m.group(0)
# Follow any specialized aggregate RC helper called by `stOnlyNonSendWork`
combined = body
for agg in set(re.findall(r"@(__sdr_rc_(?:dup|drop)_agg_\d+)\b", body)):
    am = re.search(rf"^define [^\n]*@{re.escape(agg)}\(.*?^\}}", ir, re.M | re.S)
    assert am, f"missing aggregate helper @{agg}"
    combined += "\n" + am.group(0)
assert "@__sdr_rc_drop_st" in combined, f"expected ST-only drop helper in !Send function:\n{combined}"
assert "@__sdr_rc_dup_mt" not in combined and "@__sdr_rc_drop_mt" not in combined and "@rc_dup_mt_slow" not in combined and "@rc_drop_mt_slow" not in combined, f"unexpected MT call in !Send function:\n{combined}"
PYEOF
echo "PASS [ir_st_only_nonsend_in_conc]: !Send Cell/MutArray/ForeignPtr/ADT statically specialized to ST-only RC inside concurrent program"

sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_rc_mt_handoff.ll" \
    > "$TMP_DIR/san_rc_mt_handoff_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_rc_mt_handoff.ll" \
    > "$TMP_DIR/san_rc_mt_handoff_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_mt_handoff_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_mt_handoff_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_mt_handoff_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_mt_handoff_tsan"

OUT_MT_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_mt_handoff_asan")"
if [ "$OUT_MT_ASAN" != "RC_MT_HANDOFF_ALL_OK" ]; then
    echo "FAIL [asan_rc_mt_handoff]: expected RC_MT_HANDOFF_ALL_OK, got '$OUT_MT_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_mt_handoff]: $OUT_MT_ASAN (ASan+UBSan Biased ST->MT handoff + concurrent MVar read/take + global Send closure + cancel drop-before-fire + L3 cancel abandon)"

OUT_MT_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 SIDRA_FIBER_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_mt_handoff_tsan")"
if [ "$OUT_MT_TSAN" != "RC_MT_HANDOFF_ALL_OK" ]; then
    echo "FAIL [tsan_rc_mt_handoff]: expected RC_MT_HANDOFF_ALL_OK, got '$OUT_MT_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_mt_handoff]: $OUT_MT_TSAN (TSan Biased ST->MT handoff + concurrent MVar read/take + global Send closure + cancel drop-before-fire + L3 cancel abandon)"

# Workload K (Wave R4): Perceus Reuse (FBIP) + Drop Specialization + TRMC × Reuse 0-Alloc
# + Cross-Type Reuse + L2 $EffAbort Unconsumed Token Cleanup + Concurrent MT rc == -1 Acquire-Sync Reuse
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_rc_reuse.ll" "tests/rc_reuse_sanitizer_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_rc_reuse.ll" \
    > "$TMP_DIR/san_rc_reuse_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_rc_reuse.ll" \
    > "$TMP_DIR/san_rc_reuse_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_reuse_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_reuse_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_reuse_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_reuse_tsan"

OUT_REUSE_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_reuse_asan")"
if [ "$OUT_REUSE_ASAN" != "RC_REUSE_SAN_ALL_OK" ]; then
    echo "FAIL [asan_rc_reuse]: expected RC_REUSE_SAN_ALL_OK, got '$OUT_REUSE_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_reuse]: $OUT_REUSE_ASAN (ASan+UBSan FBIP + TRMC 0-alloc + cross-type + L2 EffAbort + MT Acquire reuse)"

OUT_REUSE_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_reuse_tsan")"
if [ "$OUT_REUSE_TSAN" != "RC_REUSE_SAN_ALL_OK" ]; then
    echo "FAIL [tsan_rc_reuse]: expected RC_REUSE_SAN_ALL_OK, got '$OUT_REUSE_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_reuse]: $OUT_REUSE_TSAN (TSan FBIP + TRMC 0-alloc + cross-type + L2 EffAbort + MT Acquire reuse)"

# Workload L (Wave R5): Bacon-Rajan ST Cycle Collector + MT Side-Table Cycle Collector
# + O(1)-Stack Bounded Deferred Drop + Worker Thread Exit Queue Drain (ASan+UBSan+LSan & TSan)
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_rc_cycle_drop.ll" "tests/rc_cycle_drop_sanitizer_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_rc_cycle_drop.ll" \
    > "$TMP_DIR/san_rc_cycle_drop_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_rc_cycle_drop.ll" \
    > "$TMP_DIR/san_rc_cycle_drop_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_cycle_drop_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_cycle_drop_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_cycle_drop_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_cycle_drop_tsan"

OUT_W5_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_cycle_drop_asan")"
if [ "$OUT_W5_ASAN" != "W5_SAN_OK:201:19900" ]; then
    echo "FAIL [asan_rc_cycle_drop]: expected W5_SAN_OK:201:19900, got '$OUT_W5_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_cycle_drop]: $OUT_W5_ASAN (ASan+UBSan ST/MT Bacon-Rajan cycles + 200k O(1)-stack deferred drop + thread detach)"

OUT_W5_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_cycle_drop_tsan")"
if [ "$OUT_W5_TSAN" != "W5_SAN_OK:201:19900" ]; then
    echo "FAIL [tsan_rc_cycle_drop]: expected W5_SAN_OK:201:19900, got '$OUT_W5_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_cycle_drop]: $OUT_W5_TSAN (TSan ST/MT Bacon-Rajan cycles + 200k O(1)-stack deferred drop + thread detach)"

# Workload M (Wave P2): Flattened Drop/Free Path + Zero-Page Skip & Reused-Memory Zeroing Invariant
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_rc_w2_flat_drop_zero.ll" "tests/rc_w2_flat_drop_zero_test.sdr"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/" "$TMP_DIR/san_rc_w2_flat_drop_zero.ll" \
    > "$TMP_DIR/san_rc_w2_flat_drop_zero_asan.ll"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/" "$TMP_DIR/san_rc_w2_flat_drop_zero.ll" \
    > "$TMP_DIR/san_rc_w2_flat_drop_zero_tsan.ll"
python3 - "$TMP_DIR/san_rc_w2_flat_drop_zero_asan.ll" "$TMP_DIR/san_rc_w2_flat_drop_zero_tsan.ll" <<'PY'
import re, sys
for path, attr in ((sys.argv[1], "sanitize_address"), (sys.argv[2], "sanitize_thread")):
    with open(path, "r", encoding="utf-8") as f:
        lines = [ln for ln in f if re.match(r"^define .*@__sdr_rc_drop_desc_\w+", ln)]
    # Expected >=4 custom drop_desc defs (Chain, Tree, spawn closure, CycNode; Bytes is flattened).
    if len(lines) < 4:
        raise SystemExit(f"FAIL [workload_m_san_coverage]: expected >=4 drop_desc defs in {path}, found {len(lines)}")
    missing = [ln.strip() for ln in lines if attr not in ln]
    if missing:
        raise SystemExit(f"FAIL [workload_m_san_coverage]: missing {attr} on {len(missing)}/{len(lines)} drop_desc defs in {path}: {missing[0]}")
PY
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_w2_flat_drop_zero_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_w2_flat_drop_zero_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_w2_flat_drop_zero_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_w2_flat_drop_zero_tsan"

OUT_W2_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_w2_flat_drop_zero_asan")"
if [ "$OUT_W2_ASAN" != "W2_FLAT_DROP_ZERO_OK" ]; then
    echo "FAIL [asan_rc_w2_flat_drop_zero]: expected W2_FLAT_DROP_ZERO_OK, got '$OUT_W2_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_w2_flat_drop_zero]: $OUT_W2_ASAN (ASan+UBSan reused-slab/cached-large/fresh-OS zero-init + flat drop + cycles + 4T stress)"

OUT_W2_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_w2_flat_drop_zero_tsan")"
if [ "$OUT_W2_TSAN" != "W2_FLAT_DROP_ZERO_OK" ]; then
    echo "FAIL [tsan_rc_w2_flat_drop_zero]: expected W2_FLAT_DROP_ZERO_OK, got '$OUT_W2_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_w2_flat_drop_zero]: $OUT_W2_TSAN (TSan reused-slab/cached-large/fresh-OS zero-init + flat drop + cycles + 4T stress)"

# Workload N: Zero-copy Mmap + Send ImmBytes + 64B SIMD + ARMv8/SHA-NI SHA-256 under ASan+UBSan & TSan
"$SIDRA_BIN" --contracts=check -e -O1 -o "$TMP_DIR/san_mmap_zc_mt.ll" "tests/mmap_zerocopy_mt.sdr"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/" "$TMP_DIR/san_mmap_zc_mt.ll" \
    > "$TMP_DIR/san_mmap_zc_mt_asan.ll"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/" "$TMP_DIR/san_mmap_zc_mt.ll" \
    > "$TMP_DIR/san_mmap_zc_mt_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_mmap_zc_mt_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_mmap_zc_mt_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_mmap_zc_mt_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_mmap_zc_mt_tsan"

OUT_ZC_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_MMAP_TEST_FILE="$TMP_DIR/san_mmap_asan.txt" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_mmap_zc_mt_asan")"
if [ "$OUT_ZC_ASAN" != "MMAP_ZEROCOPY_MT_OK" ]; then
    echo "FAIL [asan_mmap_zerocopy_mt]: expected MMAP_ZEROCOPY_MT_OK, got '$OUT_ZC_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_mmap_zerocopy_mt]: $OUT_ZC_ASAN (ASan+UBSan zero-copy Mmap + Send ImmBytes + 64B SIMD + SHA-256)"

OUT_ZC_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_MMAP_TEST_FILE="$TMP_DIR/san_mmap_tsan.txt" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_mmap_zc_mt_tsan")"
if [ "$OUT_ZC_TSAN" != "MMAP_ZEROCOPY_MT_OK" ]; then
    echo "FAIL [tsan_mmap_zerocopy_mt]: expected MMAP_ZEROCOPY_MT_OK, got '$OUT_ZC_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_mmap_zerocopy_mt]: $OUT_ZC_TSAN (TSan zero-copy Mmap + Send ImmBytes + 64B SIMD + SHA-256)"

# Workload O: Implicit-local L2 stack closures + fail-closed capture + HOF stack closures + local-cell isolation
"$SIDRA_BIN" -e -o "$TMP_DIR/san_rc_implicit_local.ll" tests/rc_implicit_local_sanitizer_test.sdr
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/" "$TMP_DIR/san_rc_implicit_local.ll" \
    > "$TMP_DIR/san_rc_implicit_local_asan.ll"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/" "$TMP_DIR/san_rc_implicit_local.ll" \
    > "$TMP_DIR/san_rc_implicit_local_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_implicit_local_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_implicit_local_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_implicit_local_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_implicit_local_tsan"

OUT_IL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_implicit_local_asan")"
if [ "$OUT_IL_ASAN" != "IMPLICIT_LOCAL_SAN_OK" ]; then
    echo "FAIL [asan_rc_implicit_local]: expected IMPLICIT_LOCAL_SAN_OK, got '$OUT_IL_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_implicit_local]: $OUT_IL_ASAN (ASan+UBSan L2 stack closures + fail-closed capture + HOF stack closures + local-cell isolation + 4T stress)"

OUT_IL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_implicit_local_tsan")"
if [ "$OUT_IL_TSAN" != "IMPLICIT_LOCAL_SAN_OK" ]; then
    echo "FAIL [tsan_rc_implicit_local]: expected IMPLICIT_LOCAL_SAN_OK, got '$OUT_IL_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_implicit_local]: $OUT_IL_TSAN (TSan L2 stack closures + fail-closed capture + HOF stack closures + local-cell isolation + 4T stress)"

# Workload P: `sys.rc.markImmortal` concurrent 4-thread read-only snapshot + mutable Send EidNoop check
"$SIDRA_BIN" -e -o "$TMP_DIR/san_rc_mark_immortal.ll" tests/rc_mark_immortal_sanitizer_test.sdr
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/" "$TMP_DIR/san_rc_mark_immortal.ll" \
    > "$TMP_DIR/san_rc_mark_immortal_asan.ll"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/" "$TMP_DIR/san_rc_mark_immortal.ll" \
    > "$TMP_DIR/san_rc_mark_immortal_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_mark_immortal_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_mark_immortal_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_mark_immortal_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_mark_immortal_tsan"

OUT_MI_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_asan")"
if [ "$OUT_MI_ASAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [asan_rc_mark_immortal]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_mark_immortal]: $OUT_MI_ASAN (ASan+UBSan sys.rc.markImmortal 4T snapshot + mutable Send EidNoop)"

OUT_MI_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_tsan")"
if [ "$OUT_MI_TSAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [tsan_rc_mark_immortal]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_mark_immortal]: $OUT_MI_TSAN (TSan sys.rc.markImmortal 4T snapshot + mutable Send EidNoop)"

# Workload Q: Static No-Evacuation `RcRegionV2` 16 KiB Bump Slab + O(1) Reset + Fixpoint Drain + 4T TLS Detach (C-ABI & Sidra)
"$CC" $RT_CFLAGS $ASAN_FLAGS "tests/rc_region_v2_cabi_test.c" "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS \
    -o "$TMP_DIR/san_rc_region_v2_cabi_asan"
"$CC" $RT_CFLAGS $TSAN_FLAGS "tests/rc_region_v2_cabi_test.c" "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS \
    -o "$TMP_DIR/san_rc_region_v2_cabi_tsan"

OUT_RV2C_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" $SAN_RUN "$TMP_DIR/san_rc_region_v2_cabi_asan")"
if [ "$OUT_RV2C_ASAN" != "RC_REGION_V2_CABI_OK" ]; then
    echo "FAIL [asan_rc_region_v2_cabi]: expected RC_REGION_V2_CABI_OK, got '$OUT_RV2C_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_region_v2_cabi]: $OUT_RV2C_ASAN (ASan+UBSan RcRegionV2 16 KiB bump slab, O(1) reset, fixpoint drain, re-entrant guard, 4T detach)"

OUT_RV2C_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" $SAN_RUN "$TMP_DIR/san_rc_region_v2_cabi_tsan")"
if [ "$OUT_RV2C_TSAN" != "RC_REGION_V2_CABI_OK" ]; then
    echo "FAIL [tsan_rc_region_v2_cabi]: expected RC_REGION_V2_CABI_OK, got '$OUT_RV2C_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_region_v2_cabi]: $OUT_RV2C_TSAN (TSan RcRegionV2 16 KiB bump slab, O(1) reset, fixpoint drain, re-entrant guard, 4T detach)"

"$SIDRA_BIN" -e -o "$TMP_DIR/san_rc_region_v2_sdr.ll" "tests/rc_region_v2_sanitizer_test.sdr"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/" "$TMP_DIR/san_rc_region_v2_sdr.ll" \
    > "$TMP_DIR/san_rc_region_v2_sdr_asan.ll"
sed "s/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/" "$TMP_DIR/san_rc_region_v2_sdr.ll" \
    > "$TMP_DIR/san_rc_region_v2_sdr_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_region_v2_sdr_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_region_v2_sdr_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_rc_region_v2_sdr_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_rc_region_v2_sdr_tsan"

OUT_RV2S_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_region_v2_sdr_asan")"
if [ "$OUT_RV2S_ASAN" != "RC_REGION_V2_SAN_OK" ]; then
    echo "FAIL [asan_rc_region_v2_sdr]: expected RC_REGION_V2_SAN_OK, got '$OUT_RV2S_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_region_v2_sdr]: $OUT_RV2S_ASAN (ASan+UBSan Sidra 4T Task + RcRegionV2 stress)"

OUT_RV2S_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=4 $SAN_RUN "$TMP_DIR/san_rc_region_v2_sdr_tsan")"
if [ "$OUT_RV2S_TSAN" != "RC_REGION_V2_SAN_OK" ]; then
    echo "FAIL [tsan_rc_region_v2_sdr]: expected RC_REGION_V2_SAN_OK, got '$OUT_RV2S_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_region_v2_sdr]: $OUT_RV2S_TSAN (TSan Sidra 4T Task + RcRegionV2 stress)"

OUT_MI_RETIRE_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=1 SIDRA_MAX_THREADS=2 SIDRA_POOL_IDLE_MS=200 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_asan")"
if [ "$OUT_MI_RETIRE_ASAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [asan_rc_mark_immortal_retire]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_RETIRE_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_mark_immortal_retire]: $OUT_MI_RETIRE_ASAN (ASan+UBSan elastic worker retirement + fire-and-forget quiescence)"

OUT_MI_RETIRE_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=1 SIDRA_MAX_THREADS=2 SIDRA_POOL_IDLE_MS=200 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_tsan")"
if [ "$OUT_MI_RETIRE_TSAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [tsan_rc_mark_immortal_retire]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_RETIRE_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_mark_immortal_retire]: $OUT_MI_RETIRE_TSAN (TSan elastic worker retirement + fire-and-forget quiescence)"

OUT_MI_REENT_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_THREADS=1 SIDRA_MAX_THREADS=1 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_asan")"
if [ "$OUT_MI_REENT_ASAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [asan_rc_mark_immortal_reenter]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_REENT_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_rc_mark_immortal_reenter]: $OUT_MI_REENT_ASAN (ASan+UBSan single-worker re-entrant finalizer spawn+await)"

OUT_MI_REENT_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_THREADS=1 SIDRA_MAX_THREADS=1 $SAN_RUN "$TMP_DIR/san_rc_mark_immortal_tsan")"
if [ "$OUT_MI_REENT_TSAN" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [tsan_rc_mark_immortal_reenter]: expected MARK_IMMORTAL_SAN_OK, got '$OUT_MI_REENT_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_rc_mark_immortal_reenter]: $OUT_MI_REENT_TSAN (TSan single-worker re-entrant finalizer spawn+await)"

echo "All ASan + UBSan + TSan pure Perceus RC runtime & LLVM IR stress checks passed with zero diagnostics!"
