#!/bin/sh
# End-to-end Sanitizer Stress Suite (ASan + UBSan & TSan) for Sidra Runtime + Generated LLVM IR
#
# Verifies both `runtime/` C sources AND compiler-emitted LLVM IR (`sidra -e`) under:
# 1. AddressSanitizer + UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`)
#    with aggressive generational GC (`SIDRA_GC_HEAP_WORDS=4096`), ForeignPtr cleanups,
#    local Ptr / stackBytes zero-copy FFI borrows, >4KB large objects, and shadowed Cell write barriers.
# 2. ThreadSanitizer (`-fsanitize=thread`)
#    with concurrent `Task` work-helping, `MVar`, bounded/unbounded `Chan`, `!Send` `Actor`,
#    `parTabulate` pointer-array writes, and high-frequency STW Minor/Major GC collections.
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

echo "[1/5] Building runtime with ASan + UBSan..."
ACTIVE_PIDS=""
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o "$TMP_DIR/rt_runtime.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o "$TMP_DIR/rt_conc.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/gc_verify.sdr -o "$TMP_DIR/rt_gc_verify.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/sys_fs.sdr -o "$TMP_DIR/rt_sys_fs.ll" &
ACTIVE_PIDS="$ACTIVE_PIDS $!"
wait_all

ACTIVE_PIDS=""
for mod in runtime conc gc_verify sys_fs; do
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
# to GC stack-frame-lifetime boundaries (`gc_leave_blocking`, `gc_leave_idle`, `gc_host_leave`,
# `gc_safepoint_slow`, `gc_enter_blocking`, `gc_enter_blocking_capture`).
python3 - "$TMP_DIR/asan_runtime.s" "$TMP_DIR/asan_conc.s" "$TMP_DIR/opt_runtime.s" "$TMP_DIR/opt_conc.s" << 'PYEOF'
import re, sys
pat = re.compile(
    r"^\s*(?:jmpq?|b)\s+_?(?:gc_leave_blocking|gc_leave_idle|gc_host_leave|gc_safepoint_slow|gc_enter_blocking|gc_enter_blocking_capture|gc_aux\.rt_gc_leave_blocking|sdr_eff_run|sdr_eff_suspend|sdr_eff_resume|sdr_eff_try_discontinue)(?:\b|@)",
    re.M,
)
for path in sys.argv[1:]:
    asm = open(path, encoding="utf-8").read()
    bad = pat.findall(asm)
    assert not bad, f"forbidden sibling tail-call to GC boundary in {path}: {bad}"
PYEOF
echo "PASS [asan_no_tailcall_gc_boundaries]: zero sibling tail-calls to GC frame boundaries in runtime/conc (-O1 ASan & -O2)"
ar rcs "$TMP_DIR/libsidra_rt_asan.a" "$TMP_DIR"/asan_*.o

echo "[2/5] Building runtime with TSan..."
ACTIVE_PIDS=""
for mod in runtime conc gc_verify sys_fs; do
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

# Workload A: Heap + Generational Write Barrier + Large Object + ForeignPtr + Arena + ADT/Closure GC Stress
cat > "$TMP_DIR/san_heap_stress.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.list.{listLen, listMap, listFilter, listAppend}
use std.str.intToStr
use std.simd.{U8x16, U8x32, splat, iota, extract, concatHalves, simdLoadStrTail, (==~), firstTrue}
use sys.ffi.{foreignAlloc, withForeign, withStack, writeI32Le}

extern "gc_collect_major" def gcCollectMajor(): Void
extern "gc_trim" def gcTrim(): Void
extern "gc_set_mem_limit" def gcSetMemLimit(bytes: Int): Void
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
        let i = cell 0;
        while (@i < 16) {
            let k = @i;
            writeI32Le(p, k * 4, (seed + k) & 127);
            i <- k + 1
        }
    });
    let s1 = c_sum_i32(fp, 16);
    let s2 = withStack(128, (buf) -> {
        let j = cell 0;
        while (@j < 16) {
            let k = @j;
            writeI32Le(buf, k * 4, 2);
            j <- k + 1
        };
        c_sum_i32(buf, 16)
    });
    s1 + s2
}

def main(): Void = {
    gcSetMemLimit(12 * 1024 * 1024);
    let oldCell = cell buildTree(3, 1);
    let stackTreeCell = cell Leaf("stack-root");
    let largeArr = arrayNew(1500, Some("init"));
    let simdAdtArr: MutArray (Option (Int, U8x32, String)) = arrayNew(256, None);
    let simdCell: Cell (U8x16, String) = cell (iota(), "init-simd");
    gcCollectMajor();

    let acc = cell 0;
    let r = cell 0;
    while (@r < 120) {
        let k = @r;
        let v1 = mutateOldAndShadow(oldCell, k) + mutateOldAndShadow(stackTreeCell, k + 3);
        arraySet(largeArr, (k * 13) % 1500, Some("item-" + intToStr(k)));
        let base16: U8x16 = splat(k & 63);
        let v32: U8x32 = concatHalves(base16, base16 + splat(1));
        arraySet(simdAdtArr, k % 256, Some((k, v32, "simd-" + intToStr(k))));
        simdCell <- (base16 + splat(2), "cell-" + intToStr(k));
        let shortS = "t" + intToStr(k);
        let tailV: U8x16 = simdLoadStrTail(shortS, 0, strLen(shortS));
        let v2 = ffiAndArenaRound(k) + firstTrue(tailV ==~ 't');
        acc <- @acc + v1 + v2;
        if (k % 40 == 39) gcTrim();
        r <- k + 1
    };

    let tailStr = match arrayGet(largeArr, (119 * 13) % 1500) {
        Some(s) -> s,
        None -> "none",
    };
    let simdOk = match arrayGet(simdAdtArr, 119) {
        Some((tag, v32, lbl)) -> tag == 119 && extract(v32, 0) == (119 & 63) && extract(v32, 31) == ((119 & 63) + 1) && lbl == "simd-119",
        None -> false,
    };
    // TRMC under aggressive evacuating GC (`SIDRA_GC_HEAP_WORDS=4096` + `gcTrim()` inside closure)
    let trmcSeed = cell Nil;
    let ti = cell 1000;
    while (@ti > 0) {
        let v = @ti;
        trmcSeed <- Cons(v, @trmcSeed);
        ti <- v - 1
    };
    let trmcMapped = listMap(@trmcSeed, (x: Int) -> {
        if (x % 50 == 0) gcTrim();
        "trmc-" + intToStr(x)
    });
    let trmcFiltered = listFilter(@trmcSeed, (x: Int) -> x % 2 == 0);
    let trmcAppended = listAppend(trmcFiltered, [1001, 1002]);
    let trmcOk = listLen(trmcMapped) == 1000 && listLen(trmcAppended) == 502;

    // Stack-promoted non-escaping closure capturing heap Strings/Trees under forced Major GC
    let clsGcAcc = cell 0;
    let ci = cell 0;
    while (@ci < 40) {
        let k = @ci;
        let s0 = "sc0-" + intToStr(k);
        let s1 = "sc1-" + intToStr(k + 1);
        let s2 = "sc2-" + intToStr(k + 2);
        let s3 = "sc3-" + intToStr(k + 3);
        let s4 = "sc4-" + intToStr(k + 4);
        let s5 = "sc5-" + intToStr(k + 5);
        let s6 = "sc6-" + intToStr(k + 6);
        let tr = buildTree(3, k);
        let n0 = k + 7;
        let parts = listMap([1, 2, 3], (m: Int) -> {
            if (m == 2 && k % 4 == 0) gcCollectMajor();
            let _ = n0 + treeLen(tr);
            s0 + s1 + s2 + s3 + s4 + s5 + s6
        });
        clsGcAcc <- @clsGcAcc + listLen(parts);
        ci <- k + 1
    };

    let (cVec, cLbl) = @simdCell;
    let ok = treeLen(@oldCell) > 40 && treeLen(@gBootTree) > 60
             && tailStr == "item-119" && simdOk && extract(cVec, 7) == ((119 & 63) + 2) && cLbl == "cell-119"
             && @acc > 10000 && trmcOk && @clsGcAcc == 120;
    printLn(if (ok) "ASAN_HEAP_OK" else "ASAN_HEAP_BAD")
}
EOF

# Workload B: Multicore Concurrency + Generational Write Barrier + STW Safepoint Stress
cat > "$TMP_DIR/san_conc_stress.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.conc.{
    Task, spawn, await, par,
    MVar, mvarEmpty, mvarPut, mvarTake,
    Chan, chanNew, chanSend, chanRecv, chanClose,
    Actor, actorSpawn, actorSend, actorCall, actorStop
}
use std.str.intToStr

extern "gc_collect_major" def gcCollectMajor(): Void

data Packet(Int, String)

def gBootChan: Chan Packet = chanNew(8)

extern init def initSanConcBoot(): Void = {
    let _ = chanSend(gBootChan, Packet(42, "boot-ctor-packet"));
    ()
}

def workerLoop(id: Int, rounds: Int, ch: Chan Packet, act: Actor (Cell (List String))): Int = {
    let localHold = cell ("seed-" + intToStr(id));
    let sum = cell 0;
    let i = cell 0;
    while (@i < rounds) {
        let k = @i;
        let tag = intToStr(id) + ":" + intToStr(k);
        localHold <- tag;
        let _ = chanSend(ch, Packet(k + 1, tag));
        if (k % 8 == 0) {
            actorSend(act, (st) -> st <- Cons(tag, @st))
        };
        sum <- @sum + strLen(@localHold);
        i <- k + 1
    };
    @sum
}

def main(): Void = {
    let oldArr = arrayNew(1024, "old");
    gcCollectMajor();

    let ch: Chan Packet = chanNew(16);
    let mv: MVar Int = mvarEmpty();
    let act: Actor (Cell (List String)) = actorSpawn(() -> cell Nil);

    // Spawn 4 producer tasks + 1 consumer task while main runs parTabulate & mutates oldArr
    let t0 = spawn(() -> workerLoop(0, 80, ch, act));
    let t1 = spawn(() -> workerLoop(1, 80, ch, act));
    let t2 = spawn(() -> workerLoop(2, 80, ch, act));
    let t3 = spawn(() -> workerLoop(3, 80, ch, act));

    let consumer = spawn(() -> {
        let total = cell 0;
        let seen = cell 0;
        while (@seen < 320) {
            match chanRecv(ch) {
                Some(Packet(v, s)) -> {
                    total <- @total + v + strLen(s);
                    seen <- @seen + 1
                },
                None -> { seen <- 320 },
            }
        };
        mvarPut(mv, @total);
        @total
    });

    // Concurrently run parTabulate allocating heap Strings across worker threads
    // AND mutate Old-generation `oldArr` triggering sticky write barriers!
    let round = cell 0;
    let tabSum = cell 0;
    while (@round < 6) {
        let r = @round;
        arraySet(oldArr, r * 100, "mut-" + intToStr(r));
        let arr = parTabulate(128, (idx) -> "elem-" + intToStr(r) + "-" + intToStr(idx));
        tabSum <- @tabSum + immArrayLen(arr) + strLen(immArrayGet(arr, 127));
        round <- r + 1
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
        while (match @cur { Nil -> false, _ -> true }) {
            match @cur {
                Cons(_, rest) -> {
                    n <- @n + 1;
                    cur <- rest
                },
                Nil -> (),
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
             && actCount == 40 && @tabSum > 768
             && arrayGet(oldArr, 500) == "mut-5";
    printLn(if (ok) "CONC_SAN_OK" else "CONC_SAN_BAD")
}
EOF

"$SIDRA_BIN" --gc-verify -e -o "$TMP_DIR/san_heap_stress.ll" "$TMP_DIR/san_heap_stress.sdr"
"$SIDRA_BIN" --gc-verify -e -o "$TMP_DIR/san_conc_stress.ll" "$TMP_DIR/san_conc_stress.sdr"

echo "[3/5] Compiling & running ASan + UBSan stress suite (heap + FFI + concurrency + WB verifier)..."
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

OUT_A1="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/san_heap_asan")"
if [ "$OUT_A1" != "ASAN_HEAP_OK" ]; then
    echo "FAIL [asan_heap_stress]: expected ASAN_HEAP_OK, got '$OUT_A1'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_heap_stress]: $OUT_A1"

OUT_A2="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/san_conc_asan")"
if [ "$OUT_A2" != "CONC_SAN_OK" ]; then
    echo "FAIL [asan_conc_stress]: expected CONC_SAN_OK, got '$OUT_A2'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_conc_stress]: $OUT_A2"

echo "[4/5] Compiling & running TSan concurrency + generational GC stress suite..."
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -pthread \
    -x ir "$TMP_DIR/san_conc_stress_tsan.ll" \
    -x none "$TMP_DIR/libsidra_rt_tsan.a" $HOST_CC_LIBS \
    -o "$TMP_DIR/san_conc_tsan"

TSAN_ENV="halt_on_error=1:second_deadlock_stack=1"
OUT_T1="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/san_conc_tsan")"
if [ "$OUT_T1" != "CONC_SAN_OK" ]; then
    echo "FAIL [tsan_conc_stress]: expected CONC_SAN_OK, got '$OUT_T1'" >&2
    exit 1
fi
echo "PASS [tsan_conc_gc_stress]: $OUT_T1"

# Mark generated functions explicitly so Clang instruments the incoming IR.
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
    "$SIDRA_BIN" --gc-verify -e -o "$TMP_DIR/$program.ll" "tests/$program.sdr"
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
            SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/${program}_$sanitizer")"
        if [ "$OUT_SCOPE" != "$expected" ]; then
            echo "FAIL [${sanitizer}_$program]: expected $expected, got '$OUT_SCOPE'" >&2
            exit 1
        fi
        echo "PASS [${sanitizer}_$program]: $OUT_SCOPE"
    done
done

for sanitizer in asan tsan; do
    if [ "$sanitizer" = asan ]; then flags="$ASAN_FLAGS"; else flags="$TSAN_FLAGS"; fi
    for program in scoped_pointer_registry scanned_region_registry conc_monitor_eval; do
        case "$program" in
            scoped_pointer_registry) expected=SCOPED_POINTER_REGISTRY_OK ;;
            scanned_region_registry) expected=SCANNED_REGION_REGISTRY_OK ;;
            conc_monitor_eval) expected=CONC_MONITOR_EVAL_OK ;;
        esac
        "$CC" $RT_CFLAGS $flags -pthread "tests/$program.c" \
            "$TMP_DIR/libsidra_rt_$sanitizer.a" $HOST_CC_LIBS -o "$TMP_DIR/${program}_$sanitizer"
        OUT_REGISTRY="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" TSAN_OPTIONS="$TSAN_ENV" \
            SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/${program}_$sanitizer")"
        test "$OUT_REGISTRY" = "$expected"
        echo "PASS [${sanitizer}_$program]: $OUT_REGISTRY"
    done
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
OUT_B3="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" "$TMP_DIR/san_b3_span_asan")"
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
if ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" "$TMP_DIR/san_b3_oob_asan" > "$TMP_DIR/san_b3_oob.out" 2>&1; then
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
    // Exact-size 5-element array: tail masked load/store at off=4 accesses lane 0 only; lanes 1..3 sit past allocation end!
    let a = arrayNew(5, 2.0);
    arraySet(a, 4, 9.0);
    let m1 = simdMaskFirst(1);
    let tail: F64x4 = simdLoadArrMasked(a, 4, m1, splat(3.0));
    assert(floatToInt(reduceAdd(tail)) == 18); // 9 + 3 + 3 + 3
    simdStoreArrMasked(a, 4, m1, splat(42.0));
    assert(floatToInt(arrayGet(a, 4)) == 42);
    // Unaligned off=1 full vector load/store
    let u1: F64x4 = simdLoadArr(a, 1);
    assert(floatToInt(reduceAdd(u1)) == 48); // 2+2+2+42
    simdStoreArr(a, 1, simdFma(u1, splat(2.0), splat(1.0)));
    assert(floatToInt(arrayGet(a, 4)) == 85);

    // Exact-size 3-element ImmArray Float32 with 4-lane masked load at off=1 (lanes 0..1 active, 2..3 past end)
    let f32m = arrayNew(3, floatToF32(1.0));
    arraySet(f32m, 1, floatToF32(5.0));
    arraySet(f32m, 2, floatToF32(7.0));
    let f32imm = arrayFreeze(f32m);
    let f32t: F32x4 = simdLoadImmArrMasked(f32imm, 1, simdMaskFirst(2), zero());
    assert(f32ToInt(reduceAdd(f32t)) == 12);

    // Exact-size 3-byte String & 17-byte Bytes masked tails (lanes past allocation end masked off)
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

    // Widened Int array -> I32x4 masked tail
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
OUT_SIMD_ARR="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" "$TMP_DIR/san_simd_arr_masked_asan")"
if [ "$OUT_SIMD_ARR" != "ASAN_SIMD_ARR_MASKED_OK" ]; then
    echo "FAIL [asan_simd_arr_masked]: expected ASAN_SIMD_ARR_MASKED_OK, got '$OUT_SIMD_ARR'" >&2
    exit 1
fi
echo "PASS [asan_ubsan_simd_arr_masked]: $OUT_SIMD_ARR (ASan+UBSan masked tail loads/stores past alloc end + unaligned offsets)"

echo "[5/5] Running adversarial SIDRA_GC_STRESS + write-barrier shadow verifier + 0xDE poison checks..."
"$CC" $RT_CFLAGS $ASAN_FLAGS -pthread "tests/gc_stress_verifier.c" \
    "$TMP_DIR/libsidra_rt_asan.a" $HOST_CC_LIBS -o "$TMP_DIR/gc_stress_verifier_asan"
OUT_V="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" "$TMP_DIR/gc_stress_verifier_asan")"
if [ "$OUT_V" != "GC_STRESS_VERIFIER_OK" ]; then
    echo "FAIL [asan_gc_stress_verifier]: expected GC_STRESS_VERIFIER_OK, got '$OUT_V'" >&2
    exit 1
fi
echo "PASS [asan_gc_stress_verifier]: $OUT_V"

OUT_S1="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_GC_STRESS=1 SIDRA_GC_STRESS_MAJOR=4 "$TMP_DIR/san_heap_asan")"
if [ "$OUT_S1" != "ASAN_HEAP_OK" ]; then
    echo "FAIL [asan_gc_stress_heap]: expected ASAN_HEAP_OK, got '$OUT_S1'" >&2
    exit 1
fi
echo "PASS [asan_gc_stress_heap]: $OUT_S1 (SIDRA_GC_STRESS=1)"

OUT_S2="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" SIDRA_GC_STRESS=8 SIDRA_GC_STRESS_MAJOR=4 SIDRA_THREADS=4 "$TMP_DIR/san_conc_asan")"
if [ "$OUT_S2" != "CONC_SAN_OK" ]; then
    echo "FAIL [asan_gc_stress_conc]: expected CONC_SAN_OK, got '$OUT_S2'" >&2
    exit 1
fi
echo "PASS [asan_gc_stress_conc]: $OUT_S2 (SIDRA_GC_STRESS=8)"

OUT_S3="$(TSAN_OPTIONS="$TSAN_ENV" SIDRA_GC_STRESS=16 SIDRA_GC_STRESS_MAJOR=4 SIDRA_THREADS=4 "$TMP_DIR/san_conc_tsan")"
if [ "$OUT_S3" != "CONC_SAN_OK" ]; then
    echo "FAIL [tsan_gc_stress_conc]: expected CONC_SAN_OK, got '$OUT_S3'" >&2
    exit 1
fi
echo "PASS [tsan_gc_stress_conc]: $OUT_S3 (SIDRA_GC_STRESS=16)"

OUT_INC1="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_STATS=2 SIDRA_GC_STRESS=8 SIDRA_GC_STRESS_MAJOR=2 SIDRA_GC_INC_MARK_MIN_BYTES=1 SIDRA_GC_INC_SLICE_OBJECTS=8 SIDRA_GC_INC_SLICE_US=0 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 \
    "$TMP_DIR/san_heap_asan" 2>"$TMP_DIR/inc1.err")"
if [ "$OUT_INC1" != "ASAN_HEAP_OK" ]; then
    echo "FAIL [asan_inc_mark_heap]: expected ASAN_HEAP_OK, got '$OUT_INC1'" >&2
    exit 1
fi
if ! grep -q "inc_slices=[1-9]" "$TMP_DIR/inc1.err"; then
    cat "$TMP_DIR/inc1.err" >&2
    echo "FAIL [asan_inc_mark_heap]: expected inc_slices > 0" >&2
    exit 1
fi
echo "PASS [asan_inc_mark_heap]: $OUT_INC1 (incremental multi-slice + poison)"

OUT_INC2="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_STATS=2 SIDRA_GC_STRESS=16 SIDRA_GC_STRESS_MAJOR=2 SIDRA_GC_INC_MARK_MIN_BYTES=1 SIDRA_GC_INC_SLICE_OBJECTS=8 SIDRA_GC_INC_SLICE_US=0 SIDRA_THREADS=4 \
    "$TMP_DIR/san_conc_tsan" 2>"$TMP_DIR/inc2.err")"
if [ "$OUT_INC2" != "CONC_SAN_OK" ]; then
    echo "FAIL [tsan_inc_mark_conc]: expected CONC_SAN_OK, got '$OUT_INC2'" >&2
    exit 1
fi
if ! grep -q "inc_slices=[1-9]" "$TMP_DIR/inc2.err"; then
    cat "$TMP_DIR/inc2.err" >&2
    echo "FAIL [tsan_inc_mark_conc]: expected inc_slices > 0" >&2
    exit 1
fi
echo "PASS [tsan_inc_mark_conc]: $OUT_INC2 (4-thread incremental multi-slice)"

"$CC" $RT_CFLAGS $TSAN_FLAGS -pthread "tests/gc_stress_verifier.c" \
    "$TMP_DIR/libsidra_rt_tsan.a" $HOST_CC_LIBS -o "$TMP_DIR/gc_stress_verifier_tsan"
OUT_INC3="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_POISON=0 SIDRA_GC_INC_MARK_MIN_BYTES=1 SIDRA_GC_INC_SLICE_OBJECTS=4096 SIDRA_GC_INC_SLICE_US=0 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_tsan" --tsan-inc)"
if [ "$OUT_INC3" != "GC_TSAN_INC_LAZY_OK" ]; then
    echo "FAIL [tsan_parallel_inc_lazy_sweep]: expected GC_TSAN_INC_LAZY_OK, got '$OUT_INC3'" >&2
    exit 1
fi
echo "PASS [tsan_parallel_inc_lazy_sweep]: $OUT_INC3 (parallel >8MB inc-mark + non-poison lazy nursery sweep)"

OUT_PMINOR_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_POISON=0 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_asan" --tsan-minor)"
if [ "$OUT_PMINOR_ASAN" != "GC_TSAN_PARALLEL_MINOR_IDLE_OK" ]; then
    echo "FAIL [asan_parallel_minor_idle]: expected GC_TSAN_PARALLEL_MINOR_IDLE_OK, got '$OUT_PMINOR_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_parallel_minor_idle]: $OUT_PMINOR_ASAN (ASan+UBSan parallel Minor Mark/Sweep + spare slabs + THR_IDLE)"

OUT_PMINOR="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_POISON=0 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_tsan" --tsan-minor)"
if [ "$OUT_PMINOR" != "GC_TSAN_PARALLEL_MINOR_IDLE_OK" ]; then
    echo "FAIL [tsan_parallel_minor_idle]: expected GC_TSAN_PARALLEL_MINOR_IDLE_OK, got '$OUT_PMINOR'" >&2
    exit 1
fi
echo "PASS [tsan_parallel_minor_idle]: $OUT_PMINOR (TSan parallel Minor Mark/Sweep + O(dirty) + lock-outside spare slabs + THR_IDLE)"

OUT_PEVAC_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_asan" --tsan-evac)"
if [ "$OUT_PEVAC_ASAN" != "GC_TSAN_PARALLEL_EVAC_OK" ]; then
    echo "FAIL [asan_parallel_evac]: expected GC_TSAN_PARALLEL_EVAC_OK, got '$OUT_PEVAC_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_parallel_evac]: $OUT_PEVAC_ASAN (ASan+UBSan parallel Immix evacuation + poison + WB verifier)"

OUT_PEVAC_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=0 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_tsan" --tsan-evac)"
if [ "$OUT_PEVAC_TSAN" != "GC_TSAN_PARALLEL_EVAC_OK" ]; then
    echo "FAIL [tsan_parallel_evac]: expected GC_TSAN_PARALLEL_EVAC_OK, got '$OUT_PEVAC_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_parallel_evac]: $OUT_PEVAC_TSAN (TSan parallel Immix evacuation + async nursery unmap)"

OUT_CMARK_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_INC_MARK_MIN_BYTES=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_asan" --tsan-conc-mark)"
if [ "$OUT_CMARK_ASAN" != "GC_TSAN_CONC_MARK_OK" ]; then
    echo "FAIL [asan_conc_tricolor_mark]: expected GC_TSAN_CONC_MARK_OK, got '$OUT_CMARK_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_conc_tricolor_mark]: $OUT_CMARK_ASAN (ASan+UBSan concurrent tri-color mark + closure verifier + poison)"

OUT_CMARK_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_INC_MARK_MIN_BYTES=1 SIDRA_GC_POISON=0 SIDRA_GC_MARK_THREADS=4 \
    "$TMP_DIR/gc_stress_verifier_tsan" --tsan-conc-mark)"
if [ "$OUT_CMARK_TSAN" != "GC_TSAN_CONC_MARK_OK" ]; then
    echo "FAIL [tsan_conc_tricolor_mark]: expected GC_TSAN_CONC_MARK_OK, got '$OUT_CMARK_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_conc_tricolor_mark]: $OUT_CMARK_TSAN (TSan concurrent tri-color mark + lock-free assist + deferred young/conservative)"

for program in scope_alloc owned_container container_cert_edges guarded_container scope_region scanned_region; do
    case "$program" in
        scope_alloc) expected=SCOPE_ALLOC_OK ;;
        owned_container) expected=OWNED_CONTAINER_OK ;;
        container_cert_edges) expected=CONTAINER_CERT_EDGES_OK ;;
        guarded_container) expected=GUARD_OK ;;
        scope_region) expected=SCOPE_REGION_OK ;;
        scanned_region) expected=SCANNED_REGION_OK ;;
    esac
    OUT_SP="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
        SIDRA_GC_STRESS=1 SIDRA_GC_STRESS_MAJOR=4 SIDRA_THREADS=4 "$TMP_DIR/${program}_asan")"
    if [ "$OUT_SP" != "$expected" ]; then
        echo "FAIL [asan_gc_stress_$program]: expected $expected, got '$OUT_SP'" >&2
        exit 1
    fi
    echo "PASS [asan_gc_stress_$program]: $OUT_SP (SIDRA_GC_STRESS=1)"
done

# Workload D: Elastic pool scale-up + idle retirement + Policy I non-hijack + C->Sidra->C callback STW stress
cat > "$TMP_DIR/san_conc_elastic.sdr" << 'EOF'
use std.conc.{
    spawn, await, par, waitAny,
    atomicNew, atomicAdd, atomicLoad,
    mvarEmpty, mvarPut, mvarTake,
    actorSpawn, actorCall, actorStop
}
use std.list.listLen
use std.str.intToStr
use sys.ffi.{fnPtrRaw, fnPtrTyped}
use sys.time.sleepMs

extern "gc_collect_major" def gcCollectMajor(): Void
extern "sdr_conc_pool_worker_count" def poolWorkerCount(): Int32
extern "sdr_conc_pool_retire_completed" def poolRetireCompleted(): Int
extern "san_call_cb_i64" def c_call_cb(cb: Ptr, x: Int): Int

pub extern "san_sidra_cb" def sidraCb(x: Int): Int = {
    let s = "cb-" + intToStr(x);
    sleepMs(1);
    strLen(s) + x
}

def main(): Void = {
    // 1. Scale up beyond P=2 via MVar blockers and unblock from queued task
    let gate = mvarEmpty();
    let entered = atomicNew(0);
    let b1 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b2 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b3 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    while (atomicLoad(entered) < 2) { sleepMs(1) };
    let u = spawn(() -> {
        // Observe scaled-up worker count WHILE gate is still closed (zero chance of premature retire!)
        let peak = i32ToInt(poolWorkerCount());
        mvarPut(gate, 1);
        mvarPut(gate, 2);
        mvarPut(gate, 3);
        if (peak <= 2) -1000 else 4
    });
    let s1 = await(u) + await(b1) + await(b2) + await(b3);
    if (s1 != 10) panic("bad elastic sum or missing scale-up: " + intToStr(s1));

    // 2. C->Sidra->C callback (token 2 gc_host_leave + saved_blocks root scan) under concurrent Major GC
    let gcTask = spawn(() -> {
        let i = cell 0;
        while (@i < 6) {
            gcCollectMajor();
            sleepMs(2);
            i <- @i + 1
        };
        1
    });
    let cbPtr = fnPtrRaw(fnPtrTyped(sidraCb));
    let cbAcc = cell 0;
    let k = cell 0;
    while (@k < 10) {
        cbAcc <- @cbAcc + c_call_cb(cbPtr, @k);
        k <- @k + 1
    };
    let _ = await(gcTask);
    if (@cbAcc <= 0) panic("bad cbAcc");

    // 3. Fragmented 1ms waitAny + Actor non-hijack + last-ref await under GC
    let router = actorSpawn(() -> 0);
    let fast = spawn(() -> { sleepMs(2); 42 });
    let r = await(actorCall(router, (_) -> {
        let done = cell false;
        while (!@done) {
            let (rd, _) = waitAny([fast], 1, 1);
            if (listLen(rd) >= 1) done <- true else ()
        };
        await(fast)
    }));
    actorStop(router);
    if (r != 42) panic("bad router r");

    // 4. Verify excess elastic workers actually retire AND finish gc_thread_detach() back to core P=2
    let waits = cell 0;
    while (@waits < 80 && (i32ToInt(poolWorkerCount()) > 2 || poolRetireCompleted() < 1)) {
        sleepMs(20);
        waits <- @waits + 1
    };
    if (i32ToInt(poolWorkerCount()) != 2 || poolRetireCompleted() < 1) {
        panic("excess elastic workers failed to retire/detach under sanitizer: count=" + intToStr(i32ToInt(poolWorkerCount())) + " retired=" + intToStr(poolRetireCompleted()))
    };
    printLn("SAN_CONC_ELASTIC_OK")
}
EOF
"$SIDRA_BIN" --gc-verify -e -O1 -o "$TMP_DIR/san_conc_elastic.ll" "$TMP_DIR/san_conc_elastic.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_conc_elastic.ll" \
    > "$TMP_DIR/san_conc_elastic_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_conc_elastic.ll" \
    > "$TMP_DIR/san_conc_elastic_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_conc_elastic_asan.ll" -x none \
    "$TMP_DIR/asan_ffi_helper.o" "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_conc_elastic_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_conc_elastic_tsan.ll" -x none \
    "$TMP_DIR/tsan_ffi_helper.o" "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_conc_elastic_tsan"

OUT_EL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 SIDRA_POOL_IDLE_MS=40 \
    "$TMP_DIR/san_conc_elastic_asan")"
if [ "$OUT_EL_ASAN" != "SAN_CONC_ELASTIC_OK" ]; then
    echo "FAIL [asan_conc_elastic]: expected SAN_CONC_ELASTIC_OK, got '$OUT_EL_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_conc_elastic]: $OUT_EL_ASAN (ASan+UBSan elastic pool + idle detach + callback STW)"

OUT_EL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_VERIFY_WB=1 SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 SIDRA_POOL_IDLE_MS=40 \
    "$TMP_DIR/san_conc_elastic_tsan")"
if [ "$OUT_EL_TSAN" != "SAN_CONC_ELASTIC_OK" ]; then
    echo "FAIL [tsan_conc_elastic]: expected SAN_CONC_ELASTIC_OK, got '$OUT_EL_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_conc_elastic]: $OUT_EL_TSAN (TSan elastic pool + idle detach + callback STW)"

# Workload E: `sys.poll` + non-blocking `sys.net` + `Waker` + STW GC + 64-conn Edge Echo Reactor under ASan+UBSan & TSan
"$SIDRA_BIN" --gc-verify --contracts=check -e -O1 -o "$TMP_DIR/san_sys_poll.ll" "tests/sys_poll_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_sys_poll.ll" \
    > "$TMP_DIR/san_sys_poll_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_sys_poll.ll" \
    > "$TMP_DIR/san_sys_poll_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_sys_poll_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_sys_poll_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_sys_poll_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_sys_poll_tsan"

OUT_POLL_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 \
    "$TMP_DIR/san_sys_poll_asan")"
if [ "$OUT_POLL_ASAN" != "SYS_POLL_ALL_OK" ]; then
    echo "FAIL [asan_sys_poll]: expected SYS_POLL_ALL_OK, got '$OUT_POLL_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_sys_poll]: $OUT_POLL_ASAN (ASan+UBSan sys.poll + non-blocking sys.net + STW GC + Echo Reactor)"

OUT_POLL_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_GC_VERIFY_WB=1 SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 \
    "$TMP_DIR/san_sys_poll_tsan")"
if [ "$OUT_POLL_TSAN" != "SYS_POLL_ALL_OK" ]; then
    echo "FAIL [tsan_sys_poll]: expected SYS_POLL_ALL_OK, got '$OUT_POLL_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_sys_poll]: $OUT_POLL_TSAN (TSan sys.poll + non-blocking sys.net + Waker + STW GC + Echo Reactor)"

# Workload F: M:N Stackful Fiber Runtime + Work-Stealing + Timers + Sync + Uncolored Netpoller TCP Echo + Evacuating STW GC under ASan+UBSan & TSan
"$SIDRA_BIN" --gc-verify --contracts=check -e -O1 -o "$TMP_DIR/san_fiber_runtime.ll" "tests/fiber_runtime_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_fiber_runtime.ll" \
    > "$TMP_DIR/san_fiber_runtime_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_fiber_runtime.ll" \
    > "$TMP_DIR/san_fiber_runtime_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -S "$TMP_DIR/san_fiber_runtime_asan.ll" -o "$TMP_DIR/san_fiber_runtime_asan.s"
python3 - "$TMP_DIR/san_fiber_runtime_asan.s" << 'PYEOF'
import re, sys
pat = re.compile(
    r"^\s*(?:jmpq?|b)\s+_?(?:gc_leave_blocking|gc_leave_idle|gc_host_leave|gc_safepoint_slow|gc_enter_blocking|gc_enter_blocking_capture)(?:\b|@)",
    re.M,
)
asm = open(sys.argv[1], encoding="utf-8").read()
bad = pat.findall(asm)
assert not bad, f"forbidden sibling tail-call to GC boundary in {sys.argv[1]}: {bad}"
PYEOF
echo "PASS [asan_no_tailcall_gc_boundaries_user]: zero sibling tail-calls to GC frame boundaries in fiber_runtime_test"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_runtime_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_runtime_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_runtime_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_runtime_tsan"

OUT_FIBER_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_fiber_runtime_asan")"
if [ "$OUT_FIBER_ASAN" != "FIBER_RUNTIME_ALL_OK" ]; then
    echo "FAIL [asan_fiber_runtime]: expected FIBER_RUNTIME_ALL_OK, got '$OUT_FIBER_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_fiber_runtime]: $OUT_FIBER_ASAN (ASan+UBSan M:N Fiber runtime + Netpoller + Evacuating STW GC)"

OUT_FIBER_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_fiber_runtime_tsan")"
if [ "$OUT_FIBER_TSAN" != "FIBER_RUNTIME_ALL_OK" ]; then
    echo "FAIL [tsan_fiber_runtime]: expected FIBER_RUNTIME_ALL_OK, got '$OUT_FIBER_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_fiber_runtime]: $OUT_FIBER_TSAN (TSan M:N Fiber runtime + Work-Stealing + Netpoller + Evacuating STW GC)"

# Workload G: Fiber Phase 2 (UDP Netpoller + Subprocess Pipe Netpoller + Async DNS Offload + CancelToken/fiberScope + Evacuating STW GC) under ASan+UBSan & TSan
"$SIDRA_BIN" --gc-verify --contracts=check -e -O1 -o "$TMP_DIR/san_fiber_phase2.ll" "tests/fiber_phase2_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_fiber_phase2.ll" \
    > "$TMP_DIR/san_fiber_phase2_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_fiber_phase2.ll" \
    > "$TMP_DIR/san_fiber_phase2_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_phase2_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_phase2_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_fiber_phase2_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_fiber_phase2_tsan"

OUT_P2_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_fiber_phase2_asan")"
if [ "$OUT_P2_ASAN" != "FIBER_PHASE2_ALL_OK" ]; then
    echo "FAIL [asan_fiber_phase2]: expected FIBER_PHASE2_ALL_OK, got '$OUT_P2_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_fiber_phase2]: $OUT_P2_ASAN (ASan+UBSan Fiber Phase 2: UDP + Pipe + Async DNS + CancelToken/fiberScope)"

OUT_P2_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_fiber_phase2_tsan")"
if [ "$OUT_P2_TSAN" != "FIBER_PHASE2_ALL_OK" ]; then
    echo "FAIL [tsan_fiber_phase2]: expected FIBER_PHASE2_ALL_OK, got '$OUT_P2_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_fiber_phase2]: $OUT_P2_TSAN (TSan Fiber Phase 2: UDP + Pipe + Async DNS + CancelToken/fiberScope)"

# Workload H: Algebraic Effects Layer 3 (Native Fiber Resume/discontinue + Option A $ev$heap$ + GC Phase 2 Stack Reclamation + M:N Fiber Interop) under ASan+UBSan & TSan
"$SIDRA_BIN" --gc-verify --contracts=check -e -O1 -o "$TMP_DIR/san_effects_l3.ll" "tests/effects_layer3_sanitizer_test.sdr"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/" "$TMP_DIR/san_effects_l3.ll" \
    > "$TMP_DIR/san_effects_l3_asan.ll"
sed "s/^\(define .*\) nounwind {/\1 nounwind sanitize_thread {/" "$TMP_DIR/san_effects_l3.ll" \
    > "$TMP_DIR/san_effects_l3_tsan.ll"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -S "$TMP_DIR/san_effects_l3_asan.ll" -o "$TMP_DIR/san_effects_l3_asan.s"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -S "$TMP_DIR/san_effects_l3.ll" -o "$TMP_DIR/san_effects_l3_opt.s"
python3 - "$TMP_DIR/san_effects_l3_asan.s" "$TMP_DIR/san_effects_l3_opt.s" << 'PYEOF'
import re, sys
pat = re.compile(
    r"^\s*(?:jmpq?|b)\s+_?(?:gc_leave_blocking|gc_leave_idle|gc_host_leave|gc_safepoint_slow|gc_enter_blocking|gc_enter_blocking_capture|sdr_eff_run|sdr_eff_suspend|sdr_eff_resume|sdr_eff_try_discontinue)(?:\b|@)",
    re.M,
)
for path in sys.argv[1:]:
    asm = open(path, encoding="utf-8").read()
    bad = pat.findall(asm)
    assert not bad, f"forbidden sibling tail-call to Layer 3 / GC boundary in {path}: {bad}"
PYEOF
echo "PASS [asan_no_tailcall_effects_l3]: zero sibling tail-calls to sdr_eff_* / GC boundaries in effects_layer3_sanitizer_test (-O1 ASan & -O2)"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_effects_l3_asan.ll" -x none \
    "$TMP_DIR/libsidra_rt_asan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_effects_l3_asan"
"$CC" $COMMON_CFLAGS $TSAN_FLAGS -Wno-override-module -x ir "$TMP_DIR/san_effects_l3_tsan.ll" -x none \
    "$TMP_DIR/libsidra_rt_tsan.a" -pthread $HOST_CC_LIBS -o "$TMP_DIR/san_effects_l3_tsan"

OUT_EFF3_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_effects_l3_asan")"
if [ "$OUT_EFF3_ASAN" != "EFFECTS_LAYER3_SAN_ALL_OK" ]; then
    echo "FAIL [asan_effects_l3]: expected EFFECTS_LAYER3_SAN_ALL_OK, got '$OUT_EFF3_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_effects_l3]: $OUT_EFF3_ASAN (ASan+UBSan Layer 3 Fiber Resume/discontinue + \$ev\$heap\$ + GC Reclamation + M:N Fibers)"

OUT_EFF3_TSAN="$(TSAN_OPTIONS="$TSAN_ENV" \
    SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_HEAP_WORDS=4096 \
    "$TMP_DIR/san_effects_l3_tsan")"
if [ "$OUT_EFF3_TSAN" != "EFFECTS_LAYER3_SAN_ALL_OK" ]; then
    echo "FAIL [tsan_effects_l3]: expected EFFECTS_LAYER3_SAN_ALL_OK, got '$OUT_EFF3_TSAN'" >&2
    exit 1
fi
echo "PASS [tsan_effects_l3]: $OUT_EFF3_TSAN (TSan Layer 3 Fiber Resume/discontinue + \$ev\$heap\$ + GC Reclamation + M:N Fibers)"

# Workload I: Concurrent Mark Nursery Snapshot OOM Fallback (flat bmap, radix L1 dir,
# 1st/2nd radix leaf partial alloc, double OOM, and clean rebuild) under ASan + UBSan.
cat > "$TMP_DIR/cmark_oom_driver.sdr" << 'EOF'
use runtime.*
use rt_externs.*
use rt_types.*
use rt_core.*
use gc_pmark.*

extern "cmark_oom_arm" def c_oom_arm(failMask: Int, maxBytes: Int): Void
extern "cmark_oom_live" def c_oom_live(): Int

def verifyNursHits(ms: Cell GcMarkState, b0: Int, b1: Int, b2: Int, b3: Int): Bool = {
    let hit0 = match findNurseryConc(ms, b0 + 9216) { Some(p) -> __rtPtrToInt(p) == b0, None -> false };
    let hit1 = match findNurseryConc(ms, b1 + 9216) { Some(p) -> __rtPtrToInt(p) == b1, None -> false };
    let hit2 = match findNurseryConc(ms, b2 + 9216) { Some(p) -> __rtPtrToInt(p) == b2, None -> false };
    let hit3 = match findNurseryConc(ms, b3 + 9216) { Some(p) -> __rtPtrToInt(p) == b3, None -> false };
    let miss0 = match findNurseryConc(ms, b0 + gcNurserySize() + 64) { Some(_) -> false, None -> true };
    let miss1 = match findNurseryConc(ms, b1 + gcNurserySize() + 64) { Some(_) -> false, None -> true };
    let miss2 = match findNurseryConc(ms, 4096) { Some(_) -> false, None -> true };
    hit0 && hit1 && hit2 && hit3 && miss0 && miss1 && miss2
}

def setupSyntheticNurseries(
    core: Cell GcCoreState, n0: Cell GcNursery, n1: Cell GcNursery, n2: Cell GcNursery, n3: Cell GcNursery,
    b0: Int, b1: Int, b2: Int, b3: Int
): Void = {
    n0.base <- b0;
    n1.base <- b1;
    n2.base <- b2;
    n3.base <- b3;
    n0.next <- Some(__rtCellToPtr(n1));
    n1.next <- Some(__rtCellToPtr(n2));
    n2.next <- Some(__rtCellToPtr(n3));
    n3.next <- None;
    core.nurseries_head <- Some(__rtCellToPtr(n0));
    core.chunks_head <- None;
    core.large_head <- None
}

pub extern "run_cmark_oom_tests" def run_cmark_oom_tests(): Int32 = {
    let core = gcCore();
    let ms = gcMark();
    let n0: Cell GcNursery = __rtAlloca();
    let n1: Cell GcNursery = __rtAlloca();
    let n2: Cell GcNursery = __rtAlloca();
    let n3: Cell GcNursery = __rtAlloca();
    let sz = __rtSizeOf(n0);
    let _ = c_memset(__rtCellToPtr(n0), 0i32, sz);
    let _ = c_memset(__rtCellToPtr(n1), 0i32, sz);
    let _ = c_memset(__rtCellToPtr(n2), 0i32, sz);
    let _ = c_memset(__rtCellToPtr(n3), 0i32, sz);

    let failCase = cell 0i32;

    // Case 1: 32 GiB span, cap=1024B -> flat bmap (16392B) fails -> sorted fallback (32B) succeeds
    let f0 = 4294967296;          // 0x1_0000_0000
    let f1 = 4295491584;          // 0x1_0008_0000 (leaves a 256 KiB gap after f0)
    let f2 = 21474836480;         // 0x5_0000_0000
    let f3 = 38654705664;         // 0x9_0000_0000
    setupSyntheticNurseries(core, n0, n1, n2, n3, f0, f1, f2, f3);
    c_oom_arm(0, 1024);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 11i32 };
    match @ms.cmark_nurs_bmap { Some(_) -> { failCase <- 12i32 }, None -> () };
    match @ms.cmark_nurs_radix { Some(_) -> { failCase <- 13i32 }, None -> () };
    match @ms.cmark_nurs_sorted { Some(_) -> (), None -> { failCase <- 14i32 } };
    if (!verifyNursHits(ms, f0, f1, f2, f3)) { failCase <- 15i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 16i32 };

    // 128 GiB span across 4 distinct 8 GiB radix L1 slots (0, 1, 8, 16)
    let r0 = 4294967296;          // 0x01_0000_0000 (L1=0)
    let r1 = 12884901888;         // 0x03_0000_0000 (L1=1)
    let r2 = 73014444032;         // 0x11_0000_0000 (L1=8)
    let r3 = 141733920768;        // 0x21_0000_0000 (L1=16)
    setupSyntheticNurseries(core, n0, n1, n2, n3, r0, r1, r2, r3);

    // Case 2: 128 GiB span happy path -> 2-level radix succeeds
    c_oom_arm(0, 0);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 21i32 };
    match @ms.cmark_nurs_bmap { Some(_) -> { failCase <- 22i32 }, None -> () };
    match @ms.cmark_nurs_radix { Some(_) -> (), None -> { failCase <- 23i32 } };
    match @ms.cmark_nurs_sorted { Some(_) -> { failCase <- 24i32 }, None -> () };
    if (!verifyNursHits(ms, r0, r1, r2, r3)) { failCase <- 25i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 26i32 };

    // Case 3: 128 GiB span, fail call #0 (radix L1 dir) -> sorted fallback succeeds
    c_oom_arm(1, 0);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 31i32 };
    match @ms.cmark_nurs_radix { Some(_) -> { failCase <- 32i32 }, None -> () };
    match @ms.cmark_nurs_sorted { Some(_) -> (), None -> { failCase <- 33i32 } };
    if (!verifyNursHits(ms, r0, r1, r2, r3)) { failCase <- 34i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 35i32 };

    // Case 4: 128 GiB span, fail call #1 (1st L2 leaf) -> frees L1 dir, sorted fallback succeeds
    c_oom_arm(2, 0);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 41i32 };
    match @ms.cmark_nurs_radix { Some(_) -> { failCase <- 42i32 }, None -> () };
    match @ms.cmark_nurs_sorted { Some(_) -> (), None -> { failCase <- 43i32 } };
    if (!verifyNursHits(ms, r0, r1, r2, r3)) { failCase <- 44i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 45i32 };

    // Case 5: 128 GiB span, fail call #2 (2nd L2 leaf) -> frees L1 dir + 1st leaf, sorted fallback succeeds
    c_oom_arm(4, 0);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 51i32 };
    match @ms.cmark_nurs_radix { Some(_) -> { failCase <- 52i32 }, None -> () };
    match @ms.cmark_nurs_sorted { Some(_) -> (), None -> { failCase <- 53i32 } };
    if (!verifyNursHits(ms, r0, r1, r2, r3)) { failCase <- 54i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 55i32 };

    // Case 6: 128 GiB span, fail call #2 (2nd L2 leaf) AND call #3 (sorted malloc) -> double OOM aborts cleanly
    c_oom_arm(12, 0);
    if (cmarkBuildSnapshotLocked()) { failCase <- 61i32 };
    if (@ms.cmark_nurs_count != 0 || @ms.cmark_heap_span != 0) { failCase <- 62i32 };
    match @ms.cmark_nurs_radix { Some(_) -> { failCase <- 63i32 }, None -> () };
    match @ms.cmark_nurs_sorted { Some(_) -> { failCase <- 64i32 }, None -> () };
    if (c_oom_live() != 0) { failCase <- 65i32 };

    // Case 7: Clean rebuild after double OOM succeeds with radix and 4/4 hits
    c_oom_arm(0, 0);
    if (!cmarkBuildSnapshotLocked()) { failCase <- 71i32 };
    match @ms.cmark_nurs_radix { Some(_) -> (), None -> { failCase <- 72i32 } };
    if (!verifyNursHits(ms, r0, r1, r2, r3)) { failCase <- 73i32 };
    cmarkFreeSnapshotLocked();
    if (c_oom_live() != 0) { failCase <- 74i32 };

    core.nurseries_head <- None;
    @failCase
}
EOF

cat > "$TMP_DIR/cmark_oom_harness.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int32_t run_cmark_oom_tests(void);

static uint64_t g_fail_mask = 0;
static size_t g_max_bytes = 0;
static uint64_t g_call_idx = 0;
static void *g_tracked[256];
static int64_t g_live = 0;

void cmark_oom_arm(int64_t fail_mask, int64_t max_bytes) {
    g_fail_mask = (uint64_t)fail_mask;
    g_max_bytes = (size_t)max_bytes;
    g_call_idx = 0;
}

int64_t cmark_oom_live(void) {
    return g_live;
}

static void track_ptr(void *p) {
    if (!p) return;
    for (int i = 0; i < 256; ++i) {
        if (g_tracked[i] == NULL) {
            g_tracked[i] = p;
            g_live++;
            return;
        }
    }
    abort();
}

void *test_cmark_calloc(size_t n, size_t sz) {
    uint64_t idx = g_call_idx++;
    size_t total = n * sz;
    if ((idx < 64 && ((g_fail_mask >> idx) & 1ULL)) || (g_max_bytes > 0 && total > g_max_bytes)) {
        return NULL;
    }
    void *p = calloc(n, sz);
    track_ptr(p);
    return p;
}

void *test_cmark_malloc(size_t sz) {
    uint64_t idx = g_call_idx++;
    if ((idx < 64 && ((g_fail_mask >> idx) & 1ULL)) || (g_max_bytes > 0 && sz > g_max_bytes)) {
        return NULL;
    }
    void *p = malloc(sz);
    track_ptr(p);
    return p;
}

void test_cmark_free(void *p) {
    if (!p) return;
    for (int i = 0; i < 256; ++i) {
        if (g_tracked[i] == p) {
            g_tracked[i] = NULL;
            g_live--;
            break;
        }
    }
    free(p);
}

int main(void) {
    int32_t rc = run_cmark_oom_tests();
    if (rc != 0 || g_live != 0) {
        fprintf(stderr, "FAIL [asan_cmark_nurs_oom_fallback]: rc=%d live=%lld\n", rc, (long long)g_live);
        return 1;
    }
    puts("CMARK_NURS_OOM_FALLBACK_OK");
    return 0;
}
EOF

"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e "$TMP_DIR/cmark_oom_driver.sdr" -o "$TMP_DIR/cmark_oom_driver.ll"
python3 - "$TMP_DIR/cmark_oom_driver.ll" "$TMP_DIR/cmark_oom_driver_asan.ll" << 'PYEOF'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
out_lines = []
in_build = False
in_free = False
decl_added = False
n_calloc = 0
n_malloc = 0
n_free = 0
for line in src.splitlines():
    if line.startswith("define ") and "nounwind {" in line:
        line = line.replace("nounwind {", "nounwind sanitize_address {")
    if line.startswith("define "):
        in_build = "@__sdr_fn_gc_pmark.cmarkBuildSnapshotLocked(" in line
        in_free = (
            "@__sdr_fn_gc_pmark.cmarkFreeSnapshotLocked(" in line
            or "@__sdr_fn_gc_pmark.cmarkFreeNursRadixLocked(" in line
        )
    elif line.strip() == "}":
        in_build = False
        in_free = False
    if in_build:
        line, c = re.subn(r"call ptr @calloc\(", "call ptr @test_cmark_calloc(", line)
        n_calloc += c
        line, c = re.subn(r"call ptr @malloc\(", "call ptr @test_cmark_malloc(", line)
        n_malloc += c
        line, c = re.subn(r"call void @free\(", "call void @test_cmark_free(", line)
        n_free += c
    elif in_free:
        line, c = re.subn(r"call void @free\(", "call void @test_cmark_free(", line)
        n_free += c
    if not decl_added and line.startswith("declare "):
        out_lines.append("declare ptr @test_cmark_calloc(i64, i64)")
        out_lines.append("declare ptr @test_cmark_malloc(i64)")
        out_lines.append("declare void @test_cmark_free(ptr)")
        decl_added = True
    out_lines.append(line)
assert n_calloc >= 4 and n_malloc >= 3 and n_free >= 4, f"unexpected rewrite counts: calloc={n_calloc} malloc={n_malloc} free={n_free}"
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(out_lines) + "\n")
PYEOF
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/cmark_oom_driver_asan.ll" -o "$TMP_DIR/cmark_oom_driver_asan.o"
"$CC" $RT_CFLAGS $ASAN_FLAGS -c "$TMP_DIR/cmark_oom_harness.c" -o "$TMP_DIR/cmark_oom_harness.o"
"$CC" $COMMON_CFLAGS $ASAN_FLAGS -pthread "$TMP_DIR/cmark_oom_harness.o" "$TMP_DIR/cmark_oom_driver_asan.o" \
    "$TMP_DIR/asan_sdr_pal.o" $HOST_CC_LIBS \
    -o "$TMP_DIR/cmark_oom_test_asan"
OUT_OOM_ASAN="$(ASAN_OPTIONS="$ASAN_ENV" UBSAN_OPTIONS="$UBSAN_ENV" "$TMP_DIR/cmark_oom_test_asan")"
if [ "$OUT_OOM_ASAN" != "CMARK_NURS_OOM_FALLBACK_OK" ]; then
    echo "FAIL [asan_cmark_nurs_oom_fallback]: expected CMARK_NURS_OOM_FALLBACK_OK, got '$OUT_OOM_ASAN'" >&2
    exit 1
fi
echo "PASS [asan_cmark_nurs_oom_fallback]: $OUT_OOM_ASAN (ASan+UBSan flat/radix-dir/1st-leaf/2nd-leaf/double OOM fallback + 0 leaks)"

echo "All ASan + UBSan + TSan runtime & LLVM IR stress checks passed with zero diagnostics!"
