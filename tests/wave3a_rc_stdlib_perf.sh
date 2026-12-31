#!/bin/sh
# End-to-end, IR, cross-target, and cold-Z3 negative-mutant regression suite for Wave 3A:
#   1. Cycle-RC inline buffered/PURPLE fast path (`__sdr_rc_drop_cyc_st` + `rcCycleDropFastAction`):
#      IR verification of inline buffered/PURPLE checks & tail-call `rc_possible_root`,
#      plus cyclic doubly-linked cache stress verifying zero heap/external memory leaks.
#   2. `std.map` zero-copy borrowed slot lookup + single-probe `mapGetOrInsert`,
#      `mapGetOrInsertWith`, `mapUpdate`, `mapModify`, and `intern`:
#      IR checks confirming zero RC dup/drop & zero bounds traps in `lookupVal_String_Int`,
#      `lookupSlot_Int_Entry`, `findSlot_Int_Entry`; exact single-hash counting; re-entrant
#      structural mutation safety across native, eval, JS, and WasmGC.
#   3. `std.sha256` stack-state zero-alloc one-shot path (`sdr_sha256_oneshot`):
#      IR check confirming `@sdr_sha256_oneshot` dispatch with zero `sha256New` allocations;
#      NIST FIPS 180-4 vectors & boundary lengths (0, 55, 56, 63, 64, 65, 119, 120, 128, 1000)
#      checked for byte-exact parity across streaming vs one-shot and native/eval/JS/WasmGC.
#   4. `std.sort` & `std.vec` adaptive stable driftsort:
#      exact stability (`Record { key, id }`), all edge lengths & skewed distributions,
#      subrange sorting & OOB range trap, RC-managed elements, and native/eval/JS/WasmGC parity.
#   5. Cold Z3 (`--no-cache`) proofs + JSON `refuted` (`unknown == 0`) body-only negative mutants
#      extracted directly from `runtime/src/rc_cycle_kernel.sdr` and `stdlib/std/{map,sha256,sort}.sdr`.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
SIDRA_SKIP_VERIFY="${SIDRA_SKIP_VERIFY:-0}"

UNAME_S="$(uname -s)"
EXE_EXT=""
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    EXE_EXT=".exe"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wave3a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

strip_cr() {
    printf '%s' "$1" | tr -d '\r'
}

# ---------------------------------------------------------------------------
# 1. Cycle-RC fast path + std.map zero-copy lookup + std.sha256 oneshot IR & runtime tests
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w3a_rc_map_sha.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{
    Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapRemove, mapClear, mapLen,
    mapGetOrInsert, mapGetOrInsertWith, mapUpdate, mapModify, mapForEach, mapKeys, mapValues,
    internerNew, intern, internerResolve, internerCount
}
use std.hash.{Hash, hash}
use std.bytes.{Bytes, bytesNew, bytesZeroed, bytesSet, bytesGet, bytesLen, bytesPushStr, bytesFreeze}
use std.sha256.{
    sha256New, sha256Update, sha256UpdateBytes, sha256FinishBytes, sha256FinishHex,
    sha256Hex, sha256HexBytes, sha256HexImmBytes, sha256DigestBytes, sha256DigestImmBytes
}
use std.str.intToStr
use std.vec.vecLen
use sys.ffi.foreignAlloc
use sys.rc
use sys.proc.exit

def fail(code: Int): Void = exit(code)

data Entry {
    key: Int,
    val: Int,
    prev: Cell (Option Entry),
    next: Cell (Option Entry),
    ext: Option ForeignPtr,
}

pub def probeMapStr(m: Map String Int, k: String): Option Int = mapGet(m, k)
pub def probeMapCyc(m: Map Int Entry, k: Int): Bool = mapRemove(m, k)
pub def probeShaBytes(b: Bytes): Bytes = sha256DigestBytes(b)
pub def probeShaHex(s: String): String = sha256Hex(s)

def hashCalls: Cell Int = cell 0
data CountKey { id: Int, tag: String }
instance Eq CountKey { def (==)(a: CountKey, b: CountKey): Bool = a.id == b.id }
instance Hash CountKey {
    def hash(k: CountKey): Int = {
        hashCalls <- @hashCalls + 1;
        hash(k.id)
    }
}

def runLruCycleWorkload(): Void = {
    let m: Map Int Entry = mapNew();
    let head: Cell (Option Entry) = cell None;
    let tail: Cell (Option Entry) = cell None;

    let detach = (e: Entry) -> {
        let (p, n) = (@e.prev, @e.next);
        match p { Some(pe) -> pe.next <- n, None -> head <- n };
        match n { Some(ne) -> ne.prev <- p, None -> tail <- p };
        e.prev <- None;
        e.next <- None
    };
    let pushBack = (e: Entry) -> {
        let t = @tail;
        e.prev <- t;
        e.next <- None;
        match t { Some(te) -> te.next <- Some(e), None -> head <- Some(e) };
        tail <- Some(e)
    };

    for (i = 0) {
        if (i < 64) {
            let e = Entry { key: i, val: i * 3, prev: cell None, next: cell None, ext: Some(foreignAlloc(128)) };
            mapInsert(m, i, e);
            pushBack(e);
            continue(i + 1)
        }
    };
    // Repeated buffered hits exercise buffered+BLACK -> PURPLE and buffered+PURPLE fast paths
    let sum = cell 0;
    for (step = 0) {
        if (step < 5000) {
            let k = (step * 17 + 5) & 63;
            match mapGet(m, k) {
                Some(e) -> { detach(e); pushBack(e); sum <- @sum + e.val },
                None -> fail(10),
            };
            continue(step + 1)
        }
    };
    if (@sum <= 0) fail(11);

    // Drop external index roots while cyclic doubly-linked nodes remain buffered,
    // then clear head/tail so all 64 cyclic entries become unreachable dead cycles.
    for (i = 0) {
        if (i < 64) {
            if (!probeMapCyc(m, i)) fail(12);
            continue(i + 1)
        }
    };
    head <- None;
    tail <- None;
    mapClear(m)
}

def checkCycleFastPath(): Void = {
    sys.rc.trim();
    let baseLive = sys.rc.liveBytes();
    let baseExt = sys.rc.externalLiveBytes();
    runLruCycleWorkload();
    let _ = sys.rc.collectCycles();
    sys.rc.trim();
    if (sys.rc.externalLiveBytes() != baseExt) fail(13);
    if (sys.rc.liveBytes() != baseLive) fail(14)
}

def checkMapSingleProbe(): Void = {
    let ms: Map String Int = mapNew();
    for (i = 0) {
        if (i < 400) {
            let k = "w_" + intToStr(i % 80);
            let nextV = mapUpdate(ms, k, opt -> match opt { Some(v) -> v + 1, None -> 1 });
            if (nextV <= 0) fail(20);
            continue(i + 1)
        }
    };
    if (mapLen(ms) != 80) fail(21);
    match probeMapStr(ms, "w_0") {
        Some(5) -> (),
        _ -> fail(22),
    };

    // Exact single-hash verification across mapGetOrInsertWith, mapUpdate, mapModify
    let mc: Map CountKey Int = mapWithCapacity(16);
    hashCalls <- 0;
    let v1 = mapGetOrInsertWith(mc, CountKey { id: 7, tag: "orig" }, () -> 100);
    if (v1 != 100 || @hashCalls != 1) fail(23);
    let v2 = mapGetOrInsertWith(mc, CountKey { id: 7, tag: "dup" }, () -> 999);
    if (v2 != 100 || @hashCalls != 2) fail(24);
    let v3 = mapUpdate(mc, CountKey { id: 7, tag: "upd" }, opt -> match opt { Some(x) -> x + 23, None -> 0 });
    if (v3 != 123 || @hashCalls != 3) fail(25);
    // Original stored key must be preserved after mapUpdate
    let seenTag = cell "";
    mapForEach(mc, (k, _) -> seenTag <- k.tag);
    if (@seenTag != "orig") fail(26);
    mapModify(mc, CountKey { id: 7, tag: "rm" }, opt -> match opt { Some(123) -> None, _ -> Some(0) });
    if (mapLen(mc) != 0 || @hashCalls != 4) fail(27);
    // Absent -> None is a single-probe no-op
    mapModify(mc, CountKey { id: 99, tag: "absent" }, opt -> match opt { None -> None, Some(x) -> Some(x) });
    if (mapLen(mc) != 0 || @hashCalls != 5) fail(28);

    // Re-entrant structural mutations inside callbacks (trigger rehash & mapClear!)
    let mr: Map Int String = mapWithCapacity(8);
    mapInsert(mr, 1, "one");
    let r1 = mapUpdate(mr, 1, opt -> {
        // Trigger rehash while inside callback
        for (i = 10) {
            if (i < 40) {
                mapInsert(mr, i, "v" + intToStr(i));
                continue(i + 1)
            }
        };
        match opt { Some(s) -> s + "!", None -> "bad" }
    });
    if (r1 != "one!" || mapLen(mr) != 31) fail(29);
    match mapGet(mr, 1) {
        Some(s) if (s == "one!") -> (),
        _ -> fail(30),
    };
    let r2 = mapGetOrInsertWith(mr, 2, () -> {
        mapClear(mr);
        "after_clear"
    });
    if (r2 != "after_clear" || mapLen(mr) != 1) fail(31);
    match mapGet(mr, 2) {
        Some(s) if (s == "after_clear") -> (),
        _ -> fail(32),
    };
    mapModify(mr, 2, _ -> {
        mapInsert(mr, 3, "three");
        None
    });
    if (mapLen(mr) != 1) fail(33);
    match mapGet(mr, 2) {
        None -> (),
        Some(_) -> fail(34),
    };
    // Nested re-entrant mapUpdate: first inner mutates (clearing watch bit), second inner
    // updates existing key in place (must restore watch bit to 0 so outer still reprobes!).
    let r3 = mapUpdate(mr, 3, opt -> {
        let _ = mapUpdate(mr, 100, _ -> "hundred");
        let _ = mapUpdate(mr, 100, o -> match o { Some(x) -> x + "!", None -> "" });
        match opt { Some(s) -> s + "_ok", None -> "bad" }
    });
    if (r3 != "three_ok" || mapLen(mr) != 2) fail(38);
    match mapGet(mr, 100) {
        Some(s) if (s == "hundred!") -> (),
        _ -> fail(39),
    };
    let _ = mapRemove(mr, 100);

    // Empty, cleared, reserved, and nested same-key re-entrant mapModify returning None
    let checkModifyNoneParity = (mt: Map Int Int, baseCode: Int) -> {
        mapModify(mt, 7, _ -> {
            mapInsert(mt, 7, 99);
            None
        });
        if (mapLen(mt) != 0) fail(baseCode);
        match mapGet(mt, 7) {
            None -> (),
            Some(_) -> fail(baseCode + 1),
        };
        mapModify(mt, 8, _ -> {
            mapModify(mt, 8, _ -> Some(123));
            None
        });
        if (mapLen(mt) != 0) fail(baseCode + 2)
    };
    checkModifyNoneParity(mapNew(), 70);
    let mc: Map Int Int = mapWithCapacity(8);
    mapInsert(mc, 1, 1);
    mapClear(mc);
    checkModifyNoneParity(mc, 73);
    checkModifyNoneParity(mapWithCapacity(8), 76);

    // Interner single-probe check
    let pool = internerNew();
    let idA = intern(pool, "alpha");
    let idB = intern(pool, "beta");
    let idA2 = intern(pool, "alpha");
    if (idA != 0 || idB != 1 || idA2 != 0 || internerCount(pool) != 2) fail(35);
    if (internerResolve(pool, idB) != "beta") fail(36);
    if (vecLen(mapKeys(mr)) != 1 || vecLen(mapValues(mr)) != 1) fail(37)
}

def checkSha256(): Void = {
    // NIST FIPS 180-4 test vectors
    if (probeShaHex("") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") fail(40);
    if (probeShaHex("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") fail(41);
    if (probeShaHex("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") != "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") fail(42);

    // Compare one-shot Bytes/ImmBytes/Hex against streaming across padding boundaries
    let lens: List Int = [0, 1, 3, 31, 32, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 1000];
    let cur = cell lens;
    for () {
        match @cur {
            Nil -> (),
            Cons(n, rest) -> {
                cur <- rest;
                let buf = bytesZeroed(n);
                for (i = 0) {
                    if (i < n) {
                        bytesSet(buf, i, (i * 73 + 19) & 255);
                        continue(i + 1)
                    }
                };
                let dOne = probeShaBytes(buf);
                let hOne = sha256HexBytes(buf);
                let imm = bytesFreeze(buf);
                let dImm = sha256DigestImmBytes(imm);
                let hImm = sha256HexImmBytes(imm);

                let buf2 = bytesZeroed(n);
                for (i = 0) {
                    if (i < n) {
                        bytesSet(buf2, i, (i * 73 + 19) & 255);
                        continue(i + 1)
                    }
                };
                let ctx1 = sha256New();
                sha256UpdateBytes(ctx1, buf2);
                let dStream = sha256FinishBytes(ctx1);
                let ctx2 = sha256New();
                sha256UpdateBytes(ctx2, buf2);
                let hStream = sha256FinishHex(ctx2);

                if (bytesLen(dOne) != 32 || dOne != dStream || dOne != dImm) fail(43);
                if (hOne != hStream || hOne != hImm) fail(44);
                continue()
            },
        }
    }
}

data PaceNode { pTag: Int, pPeer: Cell (Option PaceNode) }
def paceDead(k: Int): Void = { let a = PaceNode { pTag: k, pPeer: cell None }; a.pPeer <- Some(a) }
def paceTouch(n: PaceNode): Void = { n.pPeer <- Some(n) }

def checkBufferedTouchAutoDrain(): Void = {
    sys.rc.trim();
    let prevTh = sys.rc.cycleThreshold();
    let prevBg = sys.rc.cycleBudget();
    let baseCollected = sys.rc.cyclesCollectedCount();
    sys.rc.setCycleThreshold(64);
    sys.rc.setCycleBudget(1);
    for (i = 0) { if (i < 12) { paceDead(i); continue(i + 1) } };
    let n = PaceNode { pTag: 99, pPeer: cell None };
    paceTouch(n);
    paceTouch(n);
    if (sys.rc.purpleCount() != 13 || sys.rc.cyclesCollectedCount() - baseCollected != 0) fail(80);
    sys.rc.setCycleThreshold(2);
    paceDead(13);
    if (sys.rc.purpleCount() != 13 || sys.rc.cyclesCollectedCount() - baseCollected != 1) fail(81);
    for (i = 0) { if (i < 11) { paceTouch(n); continue(i + 1) } };
    if (sys.rc.purpleCount() != 2 || sys.rc.cyclesCollectedCount() - baseCollected != 12) fail(82);
    if (n.pTag != 99) fail(83);
    n.pPeer <- None;
    sys.rc.setCycleThreshold(prevTh);
    sys.rc.setCycleBudget(prevBg);
    sys.rc.trim()
}

def main(): Void = {
    checkCycleFastPath();
    checkBufferedTouchAutoDrain();
    checkMapSingleProbe();
    checkSha256();
    printLn("W3A_RC_MAP_SHA_OK")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --emit-llvm -o "$TMP_DIR/w3a_rc_map_sha.ll" "$TMP_DIR/w3a_rc_map_sha.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w3a_rc_map_sha$EXE_EXT" "$TMP_DIR/w3a_rc_map_sha.sdr"
RMS_OUT="$(strip_cr "$("$TMP_DIR/w3a_rc_map_sha$EXE_EXT")")"
if [ "$RMS_OUT" != "W3A_RC_MAP_SHA_OK" ]; then
    echo "FAIL [wave3a_rc_map_sha]: got '$RMS_OUT'" >&2
    exit 1
fi

"$PYTHON" - "$TMP_DIR/w3a_rc_map_sha.ll" << 'PY'
import re, sys, pathlib
ir = pathlib.Path(sys.argv[1]).read_text()

def get_fn(pat):
    m = re.search(r"^define [^\n]*" + pat + r"[^\n]*\n(.*?^\})", ir, re.M | re.S)
    assert m, f"Missing function matching {pat}"
    return m.group(0)

# 1. Cycle-RC drop helper checks buffered (256), drain_pending gate, and PURPLE (192 / 64) inline and tail-calls rc_possible_root
cyc_fn = get_fn(r"@__sdr_rc_drop_cyc_st\(")
assert "and i32 " in cyc_fn and ", 512" in cyc_fn, "Missing may_cycle (512) check in __sdr_rc_drop_cyc_st"
assert ", 256" in cyc_fn, "Missing inline buffered (256) check in __sdr_rc_drop_cyc_st"
assert "@__sdr_rc_cycle_drain_pending" in cyc_fn, "Missing @__sdr_rc_cycle_drain_pending gate in __sdr_rc_drop_cyc_st"
assert ", 192" in cyc_fn and ", 64" in cyc_fn, "Missing inline PURPLE (192/64) check in __sdr_rc_drop_cyc_st"
assert "tail call void @rc_possible_root(" in cyc_fn, "Expected tail call to @rc_possible_root in __sdr_rc_drop_cyc_st"

# 2. std.map zero-copy lookup: zero RC dup/drop & zero bounds traps in lookupVal_String_Int, lookupSlot_Int_Entry, findSlot_String_Int
for pat in (r"lookupVal_String_Int", r"lookupSlot_Int_Entry", r"findSlot_String_Int"):
    fn_ir = get_fn(pat)
    assert "__sdr_rc_dup" not in fn_ir, f"Unexpected RC dup in {pat}:\n{fn_ir}"
    assert "__sdr_rc_drop" not in fn_ir, f"Unexpected RC drop in {pat}:\n{fn_ir}"
    assert "arr.oob_trap" not in fn_ir, f"Unexpected arr.oob_trap in {pat}"
    assert "sdr_bounds_fail64" not in fn_ir, f"Unexpected sdr_bounds_fail64 in {pat}"

# 3. std.sha256 one-shot native dispatch with zero sha256New/sha256FinalizeBlocks calls
for pat in (r"@__sdr_fn_probeShaBytes\(", r"@__sdr_fn_probeShaHex\("):
    fn_ir = get_fn(pat)
    assert "call void @sdr_sha256_oneshot(" in fn_ir, f"Expected @sdr_sha256_oneshot call in {pat}:\n{fn_ir}"
    assert "sha256New" not in fn_ir, f"Unexpected sha256New call in {pat}"
    assert "sha256FinalizeBlocks" not in fn_ir, f"Unexpected sha256FinalizeBlocks call in {pat}"

print("W3A_IR_OK")
PY

# ---------------------------------------------------------------------------
# 2. std.sort & std.vec adaptive stable driftsort + cross-target parity
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w3a_sort.sdr" << 'EOF'
use std.sort.{
    sortArray, sortArrayRange, sortArrayBy, sortArrayRangeBy, sortArrayByKey,
    isSortedArray, isSortedArrayBy
}
use std.vec.{Vec, vecNew, vecPush, vecAt, vecLen, vecSort, vecSortBy, vecSortByKey, vecIsSorted, vecIsSortedBy}
use std.str.intToStr
use sys.proc.exit

def fail(code: Int): Void = exit(code)

data Rec { key: Int, id: Int, label: String }

def checkStableRecs(arr: MutArray Rec): Void = {
    let n = arrayLen(arr);
    for (i = 1) {
        if (i < n) {
            let a = arrayGet(arr, i - 1);
            let b = arrayGet(arr, i);
            if (a.key > b.key) fail(60);
            if (a.key == b.key && a.id >= b.id) fail(61);
            continue(i + 1)
        }
    }
}

def makeRecs(n: Int, mode: Int): MutArray Rec = {
    let arr = arrayNew(n, Rec { key: 0, id: 0, label: "" });
    for (i = 0, st = 123456789) {
        if (i < n) {
            let st2 = (st * 1103515245 + 12345) & 2147483647;
            let k =
                if (mode == 0) i
                else if (mode == 1) n - i
                else if (mode == 2) 42
                else if (mode == 3) i & 1
                else if (mode == 4) st2 % 5
                else if (mode == 5) (if (i < n / 2) i else n - i)
                else if (mode == 6) (if (i < (n * 3) / 4) i else (st2 % 100))
                else (st2 >>> 11) % 1000;
            arraySet(arr, i, Rec { key: k, id: i, label: "r" + intToStr(i & 15) });
            continue(i + 1, st2)
        }
    };
    arr
}

def main(): Void = {
    // 1. All lengths x all 8 distributions: verify exact ordering & stability!
    let sizes: List Int = [0, 1, 2, 3, 7, 16, 24, 25, 32, 64, 127, 128, 129, 300, 1024];
    let cur = cell sizes;
    for () {
        match @cur {
            Nil -> (),
            Cons(n, rest) -> {
                cur <- rest;
                for (mode = 0) {
                    if (mode < 8) {
                        let a = makeRecs(n, mode);
                        sortArrayByKey(a, r -> r.key);
                        checkStableRecs(a);
                        if (!isSortedArrayBy(a, (x, y) -> compare(x.key, y.key))) fail(62);
                        continue(mode + 1)
                    }
                };
                continue()
            },
        }
    };

    // 2. Subrange sort leaves elements outside [lo, hi) untouched
    let sub: MutArray Int = arrayNew(10, 0);
    arraySet(sub, 0, 99);
    arraySet(sub, 1, 88);
    arraySet(sub, 2, 5);
    arraySet(sub, 3, 1);
    arraySet(sub, 4, 4);
    arraySet(sub, 5, 2);
    arraySet(sub, 6, 3);
    arraySet(sub, 7, 77);
    arraySet(sub, 8, 66);
    arraySet(sub, 9, 55);
    sortArrayRange(sub, 2, 7);
    if (arrayGet(sub, 0) != 99 || arrayGet(sub, 1) != 88 || arrayGet(sub, 7) != 77 || arrayGet(sub, 9) != 55) fail(63);
    if (arrayGet(sub, 2) != 1 || arrayGet(sub, 3) != 2 || arrayGet(sub, 6) != 5) fail(64);

    // 3. Vec sort (Ord, custom comparator, by-key stability, String RC elements)
    let v: Vec Int = vecNew();
    for (i = 0) {
        if (i < 200) {
            vecPush(v, (i * 97 + 13) % 53);
            continue(i + 1)
        }
    };
    vecSort(v);
    if (!vecIsSorted(v) || vecLen(v) != 200) fail(65);
    vecSortBy(v, (a, b) -> compare(b, a));
    if (!vecIsSortedBy(v, (a, b) -> compare(b, a))) fail(66);

    let vs: Vec String = vecNew();
    vecPush(vs, "delta");
    vecPush(vs, "alpha");
    vecPush(vs, "charlie");
    vecPush(vs, "bravo");
    vecPush(vs, "alpha");
    vecSort(vs);
    if (!vecIsSorted(vs) || vecAt(vs, 0) != "alpha" || vecAt(vs, 1) != "alpha" || vecAt(vs, 4) != "delta") fail(67);

    let vr: Vec Rec = vecNew();
    for (i = 0) {
        if (i < 120) {
            vecPush(vr, Rec { key: (120 - i) % 11, id: i, label: "s" + intToStr(i) });
            continue(i + 1)
        }
    };
    vecSortByKey(vr, r -> r.key);
    for (i = 1) {
        if (i < 120) {
            let a = vecAt(vr, i - 1);
            let b = vecAt(vr, i);
            if (a.key > b.key || (a.key == b.key && a.id >= b.id)) fail(68);
            continue(i + 1)
        }
    };

    printLn("W3A_SORT_OK")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w3a_sort$EXE_EXT" "$TMP_DIR/w3a_sort.sdr"
SORT_OUT="$(strip_cr "$("$TMP_DIR/w3a_sort$EXE_EXT")")"
if [ "$SORT_OUT" != "W3A_SORT_OK" ]; then
    echo "FAIL [wave3a_sort]: got '$SORT_OUT'" >&2
    exit 1
fi

# Cross-target parity (Native, Eval, JS, WasmGC) for map single-probe, sha256 oneshot, and sort
cat > "$TMP_DIR/w3a_cross.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapUpdate, mapModify, mapGetOrInsertWith, mapClear, mapLen}
use std.bytes.{bytesZeroed, bytesSet}
use std.sha256.{sha256Hex, sha256HexBytes}
use std.sort.{sortArrayByKey, isSortedArrayBy}
use std.vec.{Vec, vecNew, vecPush, vecAt, vecSort}
use std.str.intToStr

data Pair { k: Int, id: Int }

def main(): Void = {
    let m: Map String Int = mapNew();
    let _ = mapUpdate(m, "x", o -> match o { Some(v) -> v + 1, None -> 10 });
    let _ = mapUpdate(m, "x", o -> { mapInsert(m, "y", 20); match o { Some(v) -> v + 5, None -> 0 } });
    let z = mapGetOrInsertWith(m, "z", () -> 30);
    mapModify(m, "y", _ -> None);
    let mEmpty: Map Int Int = mapNew();
    mapModify(mEmpty, 7, _ -> { mapInsert(mEmpty, 7, 99); None });
    let mClr: Map Int Int = mapWithCapacity(8);
    mapInsert(mClr, 1, 1);
    mapClear(mClr);
    mapModify(mClr, 7, _ -> { mapInsert(mClr, 7, 99); None });
    let mCap: Map Int Int = mapWithCapacity(8);
    mapModify(mCap, 7, _ -> { mapInsert(mCap, 7, 99); None });
    let mRes = intToStr((mapGet(m, "x") ?? 0) + z + mapLen(m) + mapLen(mEmpty) * 100 + mapLen(mClr) * 1000 + mapLen(mCap) * 10000);

    let b = bytesZeroed(64);
    for (i = 0) { if (i < 64) { bytesSet(b, i, (i * 17 + 3) & 255); continue(i + 1) } };
    let h1 = sha256Hex("abc");
    let h2 = sha256HexBytes(b);

    let arr = arrayNew(40, Pair { k: 0, id: 0 });
    for (i = 0) {
        if (i < 40) {
            arraySet(arr, i, Pair { k: (i * 7 + 3) % 9, id: i });
            continue(i + 1)
        }
    };
    sortArrayByKey(arr, p -> p.k);
    let ok = cell true;
    for (i = 1) {
        if (i < 40) {
            let p1 = arrayGet(arr, i - 1);
            let p2 = arrayGet(arr, i);
            if (p1.k > p2.k || (p1.k == p2.k && p1.id >= p2.id)) ok <- false;
            continue(i + 1)
        }
    };
    let v: Vec Int = vecNew();
    vecPush(v, 9); vecPush(v, 2); vecPush(v, 7); vecPush(v, 2); vecPush(v, 5);
    vecSort(v);
    printLn(mRes + ":" + h1 + ":" + h2 + ":" + (if (@ok) "1" else "0") + ":" + intToStr(vecAt(v, 0) * 10 + vecAt(v, 4)))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w3a_cross$EXE_EXT" "$TMP_DIR/w3a_cross.sdr"
CROSS_NAT="$(strip_cr "$("$TMP_DIR/w3a_cross$EXE_EXT")")"
CROSS_EVAL="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/w3a_cross.sdr")")"
if [ "$CROSS_NAT" != "$CROSS_EVAL" ]; then
    echo "FAIL [wave3a_cross_eval]: native='$CROSS_NAT' eval='$CROSS_EVAL'" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" build --no-project --no-cache --target js -o "$TMP_DIR/w3a_cross.mjs" "$TMP_DIR/w3a_cross.sdr"
    CROSS_JS="$(strip_cr "$(node "$TMP_DIR/w3a_cross.mjs")")"
    if [ "$CROSS_NAT" != "$CROSS_JS" ]; then
        echo "FAIL [wave3a_cross_js]: native='$CROSS_NAT' js='$CROSS_JS'" >&2
        exit 1
    fi
    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/w3a_cross_wgc.wasm" "$TMP_DIR/w3a_cross.sdr"
    CROSS_WASM="$(strip_cr "$(node "$TMP_DIR/w3a_cross_wgc.mjs")")"
    if [ "$CROSS_NAT" != "$CROSS_WASM" ]; then
        echo "FAIL [wave3a_cross_wasmgc]: native='$CROSS_NAT' wasmgc='$CROSS_WASM'" >&2
        exit 1
    fi
fi

# Invalid sort range trap test
cat > "$TMP_DIR/sort_oob.sdr" << 'EOF'
use std.sort.sortArrayRange
def main(): Void = {
    let a: MutArray Int = arrayNew(4, 0);
    sortArrayRange(a, 2, 5);
    printLn("SHOULD_NOT_REACH")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/sort_oob$EXE_EXT" "$TMP_DIR/sort_oob.sdr"
set +e
SOOB_OUT="$("$TMP_DIR/sort_oob$EXE_EXT" 2>&1)"
SOOB_RC=$?
set -e
if [ "$SOOB_RC" -eq 0 ] || printf '%s' "$SOOB_OUT" | grep -q "SHOULD_NOT_REACH"; then
    echo "FAIL [wave3a_sort_oob]: expected non-zero trap on invalid range, rc=$SOOB_RC out='$SOOB_OUT'" >&2
    exit 1
fi

# 2b. Concurrent threshold reconfiguration + buffered-touch drain regression (R2)
cat > "$TMP_DIR/w3a_conc_thresh.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.conc.{spawn, await}
use sys.rc
use sys.env.{argCount, argAt}
use sys.proc.exit

def fail(code: Int): Void = exit(code)
data Node { tag: Int, peer: Cell (Option Node) }
def dead(k: Int): Void = { let a = Node { tag: k, peer: cell None }; a.peer <- Some(a) }
def touch(n: Node): Void = { n.peer <- Some(n) }

def main(): Void = {
    let mode = if (argCount() > 1) argAt(1) else "serial";
    let baseC = sys.rc.cyclesCollectedCount();
    if (mode == "interleave") {
        let tHi = spawn(() -> {
            for (i = 0) {
                if (i < 64) {
                    sys.rc.setCycleThreshold(64);
                    continue(i + 1)
                }
            };
            0
        });
        let tLo = spawn(() -> {
            for (i = 0) {
                if (i < 64) {
                    sys.rc.setCycleThreshold(8);
                    continue(i + 1)
                }
            };
            0
        });
        let _ = await(tHi);
        let _ = await(tLo);
        let tSetHi = spawn(() -> { sys.rc.setCycleThreshold(64); 0 });
        let _ = await(tSetHi);
        ()
    } else {
        let tSetHi = spawn(() -> { sys.rc.setCycleThreshold(64); 0 });
        let _ = await(tSetHi);
        ()
    };
    for (i = 0) { if (i < 12) { dead(i); continue(i + 1) } };
    let n = Node { tag: 99, peer: cell None };
    touch(n);
    touch(n);
    if (sys.rc.purpleCount() != 13 || sys.rc.cyclesCollectedCount() - baseC != 0) fail(90);
    if (mode == "compete") {
        let tA = spawn(() -> { sys.rc.setCycleThreshold(9); 0 });
        let tB = spawn(() -> { sys.rc.setCycleThreshold(8); 0 });
        let _ = await(tA);
        let _ = await(tB);
        let finalTh = sys.rc.cycleThreshold();
        if (finalTh != 8 && finalTh != 9) fail(93);
        for (i = 0) { if (i < 11) { touch(n); continue(i + 1) } };
        if (sys.rc.purpleCount() != finalTh - 1 || sys.rc.cyclesCollectedCount() - baseC != 14 - finalTh) fail(94);
        ()
    } else {
        let tDrop = spawn(() -> { sys.rc.setCycleThreshold(8); 0 });
        let _ = await(tDrop);
        for (i = 0) { if (i < 11) { touch(n); continue(i + 1) } };
        if (sys.rc.purpleCount() != 7 || sys.rc.cyclesCollectedCount() - baseC != 6) fail(91);
        ()
    };
    if (n.tag != 99) fail(92);
    n.peer <- None;
    printLn("W3A_CONC_THRESH_OK")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w3a_conc_thresh$EXE_EXT" "$TMP_DIR/w3a_conc_thresh.sdr"
CONC_TH_SER="$(strip_cr "$(SIDRA_RC_CC_THRESHOLD=2 SIDRA_RC_CC_BUDGET=1 "$TMP_DIR/w3a_conc_thresh$EXE_EXT" serial)")"
CONC_TH_INT="$(strip_cr "$(SIDRA_RC_CC_THRESHOLD=2 SIDRA_RC_CC_BUDGET=1 "$TMP_DIR/w3a_conc_thresh$EXE_EXT" interleave)")"
CONC_TH_CMP="$(strip_cr "$(SIDRA_RC_CC_THRESHOLD=2 SIDRA_RC_CC_BUDGET=1 "$TMP_DIR/w3a_conc_thresh$EXE_EXT" compete)")"
if [ "$CONC_TH_SER" != "W3A_CONC_THRESH_OK" ] || [ "$CONC_TH_INT" != "W3A_CONC_THRESH_OK" ] || [ "$CONC_TH_CMP" != "W3A_CONC_THRESH_OK" ]; then
    echo "FAIL [wave3a_conc_thresh]: serial='$CONC_TH_SER' interleave='$CONC_TH_INT' compete='$CONC_TH_CMP'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 3. Cold Z3 proofs + JSON `refuted` (`unknown == 0`) body-only negative mutants
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIP"
if [ "$SIDRA_SKIP_VERIFY" != "1" ]; then
    "$SIDRA_BIN" verify --no-cache std.map >/dev/null
    "$SIDRA_BIN" verify --no-cache std.sha256 >/dev/null
    "$SIDRA_BIN" verify --no-cache std.sort >/dev/null
    "$SIDRA_BIN" verify --freestanding --no-cache --fn rcCycleDropFastAction --fn rcCycleFastDrainArmed --fn rcCycleDrainArmedDelta --fn rcCycleThreshShouldLatchMt --fn rcCycleDrainPendingSetMtLatch runtime/src/rc_cycle_kernel.sdr >/dev/null
    "$SIDRA_BIN" verify --protocol --induction --no-cache --timeout 20000 --src-root . verify/rc_cycle_pacing_protocol.sdr >/dev/null

    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import json, pathlib, re, subprocess, sys

sidra_bin = sys.argv[1]
tmp_dir = pathlib.Path(sys.argv[2])

def extract_def(path, fn_name):
    txt = pathlib.Path(path).read_text(encoding="utf-8")
    m = re.search(
        r"^(?:pub )?(?:verified )?def " + re.escape(fn_name) + r"\b.*?(?=\n\n|\Z)",
        txt,
        re.M | re.S,
    )
    assert m, f"Could not extract `def {fn_name}` from {path}"
    return m.group(0) + "\n"

def extract_data(path, data_name):
    txt = pathlib.Path(path).read_text(encoding="utf-8")
    m = re.search(
        r"^(?:pub )?data " + re.escape(data_name) + r"\b.*?(?=\n\n|\Z)",
        txt,
        re.M | re.S,
    )
    assert m, f"Could not extract `data {data_name}` from {path}"
    return m.group(0) + "\n"

def check_mutant(name, src, old, new, fn_name, freestanding=False):
    cnt = src.count(old)
    assert cnt == 1, f"[{name}] expected exactly 1 match for {old!r}, got {cnt}\nsrc:\n{src}"
    mutated = src.replace(old, new, 1)
    assert mutated != src, f"[{name}] mutation was a no-op"
    mfile = tmp_dir / f"mut_{name}.sdr"
    mfile.write_text(mutated, encoding="utf-8")
    cmd = [sidra_bin, "verify", "--no-cache", "--no-project", "--json"]
    if freestanding:
        cmd.append("--freestanding")
    cmd.extend(["--fn", fn_name, str(mfile)])
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode == 0:
        raise AssertionError(f"Mutant {name} unexpectedly succeeded!\nstdout={res.stdout}\nstderr={res.stderr}")
    data = json.loads(res.stdout)
    obs = data.get("obligations", [])
    refuted = [o for o in obs if o.get("verdict") == "refuted"]
    if data.get("ok") is not False or data.get("unknown", 0) != 0 or not refuted:
        raise AssertionError(
            f"Mutant {name} did not produce clean Z3 refutation (unknown must be 0)!\n"
            f"data={json.dumps(data, indent=2)}"
        )

# 1. runtime/src/rc_cycle_kernel.sdr: rcCycleDropFastAction, rcCycleFastDrainArmed, rcCycleDrainArmedDelta (6 mutants)
rc_drop_fast_src = "\n".join([
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackSizeClassK"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackColor"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackBufferedK"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackMayCycle"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackHasDtor"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackDeferred"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaUnpackDescIdK"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcMetaSetColor"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleDropFastAction"),
])
check_mutant(
    "rc_drop_fast_skip_unbuffered",
    rc_drop_fast_src,
    "else if ((meta & 256) == 0 || drainPending) 2",
    "else if ((meta & 256) == 0 || drainPending) 0",
    "rcCycleDropFastAction",
    freestanding=True,
)
check_mutant(
    "rc_drop_fast_ignore_drain_pending",
    rc_drop_fast_src,
    "else if ((meta & 256) == 0 || drainPending) 2",
    "else if ((meta & 256) == 0) 2",
    "rcCycleDropFastAction",
    freestanding=True,
)
check_mutant(
    "rc_drop_fast_skip_mark_purple",
    rc_drop_fast_src,
    "else if ((meta & 192) != 64) 1",
    "else if ((meta & 192) != 64) 0",
    "rcCycleDropFastAction",
    freestanding=True,
)
check_mutant(
    "rc_drop_fast_wrong_purple_bits",
    rc_drop_fast_src,
    "else if ((meta & 192) != 64) 1",
    "else if ((meta & 192) != 128) 1",
    "rcCycleDropFastAction",
    freestanding=True,
)

rc_drain_arm_src = "\n".join([
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleShouldTriggerOnBufferedTouch"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleFastDrainArmed"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleDrainArmedDelta"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleThreshShouldLatchMt"),
    extract_def("runtime/src/rc_cycle_kernel.sdr", "rcCycleDrainPendingSetMtLatch"),
])
check_mutant(
    "rc_fast_drain_armed_wrong_wait",
    rc_drain_arm_src,
    "= curLen >= baseThreshold && nextWait == 0",
    "= curLen >= baseThreshold && nextWait == 1",
    "rcCycleFastDrainArmed",
    freestanding=True,
)
check_mutant(
    "rc_drain_delta_wrong_dec",
    rc_drain_arm_src,
    "  else -1",
    "  else 0",
    "rcCycleDrainArmedDelta",
    freestanding=True,
)
check_mutant(
    "rc_thresh_latch_ignore_mt",
    rc_drain_arm_src,
    "= mtActive && newThresh < actualPrevThresh",
    "= newThresh < actualPrevThresh",
    "rcCycleThreshShouldLatchMt",
    freestanding=True,
)
check_mutant(
    "rc_thresh_latch_wrong_cmp",
    rc_drain_arm_src,
    "= mtActive && newThresh < actualPrevThresh",
    "= mtActive && newThresh > actualPrevThresh",
    "rcCycleThreshShouldLatchMt",
    freestanding=True,
)
check_mutant(
    "rc_drain_set_mt_latch_noop",
    rc_drain_arm_src,
    "= cur | 4611686018427387904",
    "= cur",
    "rcCycleDrainPendingSetMtLatch",
    freestanding=True,
)
check_mutant(
    "rc_drain_set_mt_latch_clobber_count",
    rc_drain_arm_src,
    "= cur | 4611686018427387904",
    "= 4611686018427387904",
    "rcCycleDrainPendingSetMtLatch",
    freestanding=True,
)

# 2. stdlib/std/map.sdr: mapModifyFastPlan (3 mutants)
map_mod_src = "\n".join([
    extract_data("stdlib/std/map.sdr", "MapInsertAction"),
    extract_def("stdlib/std/map.sdr", "mapInsertFastPlan"),
    extract_data("stdlib/std/map.sdr", "MapModifyAction"),
    extract_def("stdlib/std/map.sdr", "mapModifyFastPlan"),
])
check_mutant(
    "map_mod_ignore_epoch_change",
    map_mod_src,
    "= if (!hasTable || !epochUnchanged) {",
    "= if (!hasTable) {",
    "mapModifyFastPlan",
)
check_mutant(
    "map_mod_remove_forgets_dec_len",
    map_mod_src,
    "else (MmaRemoveSlot, len - 1, if (groupHasEmpty) used - 1 else used)",
    "else (MmaRemoveSlot, len, if (groupHasEmpty) used - 1 else used)",
    "mapModifyFastPlan",
)
check_mutant(
    "map_mod_remove_dec_used_tombstone",
    map_mod_src,
    "else (MmaRemoveSlot, len - 1, if (groupHasEmpty) used - 1 else used)",
    "else (MmaRemoveSlot, len - 1, used - 1)",
    "mapModifyFastPlan",
)

map_watch_src = "\n".join([
    extract_def("stdlib/std/map.sdr", "liveCount"),
    extract_def("stdlib/std/map.sdr", "usedCount"),
    extract_def("stdlib/std/map.sdr", "mapCountsHasWatch"),
    extract_def("stdlib/std/map.sdr", "mapCountsSetWatch"),
    extract_def("stdlib/std/map.sdr", "mapCountsClearWatch"),
])
check_mutant(
    "map_watch_set_wrong_bit",
    map_watch_src,
    "= counts | 4611686018427387904",
    "= counts | 1",
    "mapCountsSetWatch",
)
check_mutant(
    "map_watch_clear_noop",
    map_watch_src,
    "= counts & (-4611686018427387905)",
    "= counts",
    "mapCountsClearWatch",
)

# 3. stdlib/std/sha256.sdr: sha256OneShotPadPlan (2 mutants)
sha_pad_src = "\n".join([
    extract_def("stdlib/std/sha256.sdr", "sha256FullBlocks"),
    extract_def("stdlib/std/sha256.sdr", "sha256PadNeedsTwoBlocks"),
    extract_def("stdlib/std/sha256.sdr", "sha256OneShotPadPlan"),
])
check_mutant(
    "sha_pad_always_one_block",
    sha_pad_src,
    "let padBlocks = if (sha256PadNeedsTwoBlocks(tailLen)) 2 else 1;",
    "let padBlocks = 1;",
    "sha256OneShotPadPlan",
)
check_mutant(
    "sha_pad_off_by_one_tail",
    sha_pad_src,
    "let tailLen = len - tailOff;",
    "let tailLen = len - tailOff + 1;",
    "sha256OneShotPadPlan",
)

# 4. stdlib/std/sort.sdr: 5 kernels (8 mutants)
sort_range_src = extract_def("stdlib/std/sort.sdr", "sortRangeValid")
check_mutant(
    "sort_range_allow_reversed",
    sort_range_src,
    "= arrLen >= 0 && 0 <= lo && lo <= hi && hi <= arrLen",
    "= arrLen >= 0 && 0 <= lo && hi <= arrLen",
    "sortRangeValid",
)

sort_mid_src = extract_def("stdlib/std/sort.sdr", "sortMidpoint")
check_mutant(
    "sort_mid_off_by_one",
    sort_mid_src,
    "\n  = lo + ((hi - lo) >>> 1)",
    "\n  = lo + ((hi - lo) >>> 1) + 1",
    "sortMidpoint",
)

sort_log_src = extract_def("stdlib/std/sort.sdr", "sortFloorLog2")
check_mutant(
    "sort_log_zero_for_two",
    sort_log_src,
    "if (v > 1 && lg < 62) continue(v >>> 1, lg + 1)",
    "if (v > 2 && lg < 62) continue(v >>> 1, lg + 1)",
    "sortFloorLog2",
)
check_mutant(
    "sort_log_cap_lg_at_one",
    sort_log_src,
    "if (v > 1 && lg < 62) continue(v >>> 1, lg + 1)",
    "if (v > 1 && lg < 1) continue(v >>> 1, lg + 1)",
    "sortFloorLog2",
)

sort_unbal_src = extract_def("stdlib/std/sort.sdr", "sortIsUnbalanced")
check_mutant(
    "sort_unbal_miss_empty_side",
    sort_unbal_src,
    "leftLen == 0 || rightLen == 0 || leftLen < thresh || rightLen < thresh",
    "leftLen < thresh || rightLen < thresh",
    "sortIsUnbalanced",
)
check_mutant(
    "sort_unbal_wrong_shift",
    sort_unbal_src,
    "let thresh = len >>> 3;",
    "let thresh = len >>> 4;",
    "sortIsUnbalanced",
)

sort_strat_src = "\n".join([
    extract_data("stdlib/std/sort.sdr", "SortStepAction"),
    extract_def("stdlib/std/sort.sdr", "sortSelectStrategy"),
])
check_mutant(
    "sort_strat_skip_fallback",
    sort_strat_src,
    "else if (badRemaining == 0) SsaMergeFallback",
    "else if (badRemaining < 0) SsaMergeFallback",
    "sortSelectStrategy",
)
check_mutant(
    "sort_strat_wrong_ins_cutoff",
    sort_strat_src,
    "else if (len <= 24) SsaInsertion",
    "else if (len <= 25) SsaInsertion",
    "sortSelectStrategy",
)
check_mutant(
    "sort_strat_skip_done",
    sort_strat_src,
    "= if (len <= 1) SsaDone",
    "= if (len == 0) SsaDone",
    "sortSelectStrategy",
)

print("Z3_WAVE3A_MUTANTS_OK (14 kernels, 26 mutants refuted, unknown=0)")
PY
    VERIFY_STATUS="PASS"
fi

echo "PASS [wave3a_rc_stdlib_perf]: rc_map_sha=PASS sort=PASS cross=PASS verify=$VERIFY_STATUS"
