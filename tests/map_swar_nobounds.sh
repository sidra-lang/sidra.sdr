#!/bin/sh
# Regression suite for Wave 0-B: std.map 1-byte SWAR 8-way probing & zero inner-loop bounds traps
set -eu

SIDRA_TEST_PREFIX="sidra_map_swar_nobounds"
. "$(dirname "$0")/lib_llvm_test.sh"

cat > "$TMP_DIR/map_swar_ir.sdr" << 'EOF'
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapContains, mapRemove, mapLen, mapKeys, mapValues, mapEntries, mapMapValues, mapFilter}
use std.option.{Option, Some, None}
use std.str.intToStr
use std.vec.vecLen

pub def noInlineGetStr(m: Map String Int, k: String): Int = mapGet(m, k) ?? -1
pub def noInlineGetInt(m: Map Int Int, k: Int): Int = mapGet(m, k) ?? -1
pub def noInlinePutStr(m: Map String Int, k: String, v: Int): Void = mapInsert(m, k, v)
pub def noInlinePutInt(m: Map Int Int, k: Int, v: Int): Void = mapInsert(m, k, v)
pub def noInlineDelStr(m: Map String Int, k: String): Bool = mapRemove(m, k)
pub def noInlineDelInt(m: Map Int Int, k: Int): Bool = mapRemove(m, k)

def main(): Void = {
    let ms: Map String Int = mapNew();
    let mi: Map Int Int = mapWithCapacity(16);
    noInlinePutStr(ms, "alpha", 10);
    noInlinePutStr(ms, "beta", 20);
    noInlinePutInt(mi, 1, 100);
    noInlinePutInt(mi, 2, 200);
    let a = noInlineGetStr(ms, "alpha");
    let b = noInlineGetInt(mi, 2);
    let c = if (mapContains(ms, "beta")) 1 else 0;
    let d = if (noInlineDelStr(ms, "alpha")) 1 else 0;
    let e = if (noInlineDelInt(mi, 1)) 1 else 0;
    let m2 = mapMapValues(mi, v -> v + 1);
    let m3 = mapFilter(m2, (_, v) -> v > 150);
    printLn(intToStr(a + b + c + d + e + vecLen(mapKeys(m3)) + vecLen(mapValues(m3)) + vecLen(mapEntries(m3)) + mapLen(ms)))
}
EOF

# 1. Verify LLVM IR has 0 sdr_bounds_fail64 / 0 arr.oob_trap / 0 @.poll in SWAR probe/insert hot functions
"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/map_swar_ir.ll" "$TMP_DIR/map_swar_ir.sdr"
verify_ir "$TMP_DIR/map_swar_ir.ll"

"$PYTHON" - "$TMP_DIR/map_swar_ir.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1]).read()
funcs = {}
for block in ir.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    funcs[nm] = body.split("\n}", 1)[0]

zero_all = [
    "std.map.lookupSlot_String",
    "std.map.lookupSlot_Int",
    "std.map.findSlot_String",
    "std.map.findSlot_Int",
    "std.map.emptySlot",
    "std.map.putSlot_String_Int",
    "std.map.putSlot_Int_Int",
]
for pat in zero_all:
    matched = [k for k in funcs if pat in k]
    assert matched, f"Missing expected std.map function matching {pat}"
    for k in matched:
        body = funcs[k]
        bf = body.count("sdr_bounds_fail64")
        oob = body.count("arr.oob_trap")
        polls = body.count("@.poll")
        assert bf == 0, f"Expected 0 sdr_bounds_fail64 in {k}, got {bf}"
        assert oob == 0, f"Expected 0 arr.oob_trap in {k}, got {oob}"
        assert polls == 0, f"Expected 0 @.poll in {k}, got {polls}"

zero_oob_trap = [
    "std.map.mapGet_",
    "std.map.mapContains_",
    "std.map.mapInsert_",
    "std.map.rehash_",
]
for pat in zero_oob_trap:
    for k, body in funcs.items():
        if pat in k:
            oob = body.count("arr.oob_trap")
            assert oob == 0, f"Expected 0 arr.oob_trap in {k}, got {oob}"

print("PASS [map_swar_ir_zero_bounds_and_polls]: lookupSlot/findSlot/emptySlot/putSlot have 0 bounds traps & 0 polls; mapGet/mapInsert/rehash have 0 arr.oob_trap")
PYEOF
PASS=$((PASS + 1))

# 2. Comprehensive semantic & edge-case suite across Native (-O2, --contracts=check, GC stress), JS, WasmGC, and eval
cat > "$TMP_DIR/map_swar_sem.sdr" << 'EOF'
use std.hash.{Hash, hash}
use std.map.{
    Map, mapNew, mapWithCapacity, mapLen, mapIsEmpty, mapGet, mapContains,
    mapInsert, mapRemove, mapClear, mapEntries, mapKeys, mapValues,
    mapMapValues, mapFilter, Interner, internerNew, intern, internerResolve, internerCount,
}
use std.option.{Option, Some, None}
use std.vec.{vecLen, vecGetOr}
use std.str.intToStr

// Custom key with constant hash = 0 (forces full group saturation + multi-group triangular probing + tombstones)
data CollideKey(Int)
instance Eq CollideKey {
    def (==)(a: CollideKey, b: CollideKey): Bool = match (a, b) {
        (CollideKey(x), CollideKey(y)) -> x == y,
    }
}
instance Hash CollideKey {
    def hash(_: CollideKey): Int = 0
}

// Custom key testing negative 64-bit hashes, INT64_MIN, and adjacent SWAR h2 tags (tag and tag ^ 1)
data TagEdgeKey(Int, Int)
instance Eq TagEdgeKey {
    def (==)(a: TagEdgeKey, b: TagEdgeKey): Bool = match (a, b) {
        (TagEdgeKey(a1, a2), TagEdgeKey(b1, b2)) -> a1 == b1 && a2 == b2,
    }
}
instance Hash TagEdgeKey {
    def hash(k: TagEdgeKey): Int = match k {
        TagEdgeKey(h, _) -> h,
    }
}

// A. Empty, single-element, non-positive capacity, clear & re-use
def testBoundaries(): Bool = {
    let m0: Map String Int = mapNew();
    let mNeg: Map String Int = mapWithCapacity(-10);
    let mZero: Map String Int = mapWithCapacity(0);
    let ok0 = mapIsEmpty(m0) && mapIsEmpty(mNeg) && mapIsEmpty(mZero)
        && !mapContains(m0, "x") && !mapRemove(m0, "x")
        && vecLen(mapKeys(m0)) == 0 && vecLen(mapEntries(m0)) == 0;
    mapInsert(m0, "only", 42);
    let ok1 = mapLen(m0) == 1 && !mapIsEmpty(m0) && (mapGet(m0, "only") ?? -1) == 42;
    mapInsert(m0, "only", 99);
    let ok2 = mapLen(m0) == 1 && (mapGet(m0, "only") ?? -1) == 99;
    let rm1 = mapRemove(m0, "only");
    let rm2 = !mapRemove(m0, "only");
    let ok3 = rm1 && rm2 && mapIsEmpty(m0) && !mapContains(m0, "only");
    mapInsert(m0, "again", 7);
    mapClear(m0);
    mapInsert(m0, "fresh", 13);
    ok0 && ok1 && ok2 && ok3 && mapLen(m0) == 1 && (mapGet(m0, "fresh") ?? -1) == 13
}

// B. Heavy identical-hash collisions: fills entire 8-slot groups (including lane 7 / bit 63),
//    overflows via triangular probing, deletes in full groups (creating DELETED=0x40 tombstones),
//    verifies probes cross tombstones without losing downstream keys, reuses tombstones, and compacts.
def testHeavyCollisions(): Bool = {
    let m: Map CollideKey Int = mapNew();
    let i = cell 0;
    for () {
        if (@i < 64) {
            let k = @i;
            mapInsert(m, CollideKey(k), k * 10 + 1);
            i <- k + 1;
            continue()
        }
    };
    let ok = cell (mapLen(m) == 64);
    // Verify all 64 keys present
    i <- 0;
    for () {
        if (@i < 64) {
            let k = @i;
            if ((mapGet(m, CollideKey(k)) ?? -1) != k * 10 + 1) ok <- false;
            i <- k + 1;
            continue()
        }
    };
    // Remove first 48 keys (creates dense DELETED tombstones in full groups)
    i <- 0;
    for () {
        if (@i < 48) {
            let k = @i;
            if (!mapRemove(m, CollideKey(k))) ok <- false;
            i <- k + 1;
            continue()
        }
    };
    // Remaining keys 48..63 must still be found across tombstones!
    i <- 48;
    for () {
        if (@i < 64) {
            let k = @i;
            if ((mapGet(m, CollideKey(k)) ?? -1) != k * 10 + 1) ok <- false;
            i <- k + 1;
            continue()
        }
    };
    // Deleted keys 0..47 must all be absent
    i <- 0;
    for () {
        if (@i < 48) {
            let k = @i;
            if (mapContains(m, CollideKey(k))) ok <- false;
            i <- k + 1;
            continue()
        }
    };
    // Overwrite remaining keys and re-insert 0..47 + new 64..95 (triggers tombstone reuse + compaction + growth)
    i <- 48;
    for () {
        if (@i < 64) {
            let k = @i;
            mapInsert(m, CollideKey(k), k * 100);
            i <- k + 1;
            continue()
        }
    };
    i <- 0;
    for () {
        if (@i < 48) {
            let k = @i;
            mapInsert(m, CollideKey(k), k * 100);
            i <- k + 1;
            continue()
        }
    };
    i <- 64;
    for () {
        if (@i < 96) {
            let k = @i;
            mapInsert(m, CollideKey(k), k * 100);
            i <- k + 1;
            continue()
        }
    };
    if (mapLen(m) != 96) ok <- false;
    i <- 0;
    for () {
        if (@i < 96) {
            let k = @i;
            if ((mapGet(m, CollideKey(k)) ?? -1) != k * 100) ok <- false;
            i <- k + 1;
            continue()
        }
    };
    @ok
}

// C. SWAR adjacent-lane borrow edge case (h2 = 0x80 followed by h2 = 0x81 in same group,
//    plus negative 64-bit hashes and lane-7 sign-bit bit 63)
def testSwarBorrowAndLane7(): Bool = {
    let m: Map TagEdgeKey Int = mapWithCapacity(12); // cap=16, groups=2
    let minI64 = (-9223372036854775807) - 1;
    // All map to group 0 (even hashes), with adjacent h2 tags: 0, 1, 0, 1, 126, 127, 0, 1
    let k0 = TagEdgeKey(0 << 24, 0);
    let k1 = TagEdgeKey(1 << 24, 1);
    let k2 = TagEdgeKey(0 << 24, 2);
    let k3 = TagEdgeKey(1 << 24, 3);
    let k4 = TagEdgeKey(126 << 24, 4);
    let k5 = TagEdgeKey(127 << 24, 5);
    let k6 = TagEdgeKey(minI64, 6);        // negative 64-bit hash (bit 63 = 1 -> h2 mixes bit 57..63)
    let k7 = TagEdgeKey(-2, 7);            // negative even hash -> group 0, lane 7 (bit 63 of ctrl word!)
    mapInsert(m, k0, 10);
    mapInsert(m, k1, 11);
    mapInsert(m, k2, 12);
    mapInsert(m, k3, 13);
    mapInsert(m, k4, 14);
    mapInsert(m, k5, 15);
    mapInsert(m, k6, 16);
    mapInsert(m, k7, 17);
    let ok1 = mapLen(m) == 8
        && (mapGet(m, k0) ?? -1) == 10 && (mapGet(m, k1) ?? -1) == 11
        && (mapGet(m, k2) ?? -1) == 12 && (mapGet(m, k3) ?? -1) == 13
        && (mapGet(m, k4) ?? -1) == 14 && (mapGet(m, k5) ?? -1) == 15
        && (mapGet(m, k6) ?? -1) == 16 && (mapGet(m, k7) ?? -1) == 17
        && !mapContains(m, TagEdgeKey(0 << 24, 99))
        && !mapContains(m, TagEdgeKey(1 << 24, 99));
    // Remove lane 7 and lane 0, verify rest
    let ok2 = mapRemove(m, k7) && mapRemove(m, k0) && mapLen(m) == 6
        && !mapContains(m, k7) && !mapContains(m, k0)
        && (mapGet(m, k1) ?? -1) == 11 && (mapGet(m, k6) ?? -1) == 16;
    ok1 && ok2
}

// D. High-load churn (tombstone-free removal when group has EMPTY + tombstone compaction when full)
def testHighLoadChurn(): Bool = {
    let m: Map String Int = mapWithCapacity(100);
    let ok = cell true;
    for (round = 0) {
        if (round < 20) {
            let r = round;
            let i = cell 0;
            for () {
                if (@i < 80) {
                    let k = "r" + intToStr(r) + "_k" + intToStr(@i);
                    mapInsert(m, k, r * 1000 + @i);
                    i <- @i + 1;
                    continue()
                }
            };
            if (mapLen(m) != 80) ok <- false;
            i <- 0;
            for () {
                if (@i < 80) {
                    let k = "r" + intToStr(r) + "_k" + intToStr(@i);
                    if ((mapGet(m, k) ?? -1) != r * 1000 + @i) ok <- false;
                    if (!mapRemove(m, k)) ok <- false;
                    i <- @i + 1;
                    continue()
                }
            };
            if (!mapIsEmpty(m)) ok <- false;
            continue(r + 1)
        }
    };
    @ok
}

// E. mapMapValues, mapFilter, snapshots, and Interner
def testTransformsAndInterner(): Bool = {
    let m: Map String Int = mapNew();
    let i = cell 0;
    for () {
        if (@i < 40) {
            mapInsert(m, "s" + intToStr(@i), @i);
            i <- @i + 1;
            continue()
        }
    };
    // Remove some keys so mapMapValues / mapFilter traverse sparse + tombstone groups
    i <- 0;
    for () {
        if (@i < 20) {
            let _ = mapRemove(m, "s" + intToStr(@i * 2));
            i <- @i + 1;
            continue()
        }
    };
    let doubled = mapMapValues(m, v -> v * 2);
    let big = mapFilter(doubled, (_, v) -> v >= 50);
    let ok1 = mapLen(m) == 20 && mapLen(doubled) == 20
        && vecLen(mapKeys(doubled)) == 20 && vecLen(mapValues(doubled)) == 20 && vecLen(mapEntries(doubled)) == 20
        && (mapGet(doubled, "s39") ?? -1) == 78 && !mapContains(doubled, "s38")
        && mapLen(big) == 8 && (mapGet(big, "s25") ?? -1) == 50 && !mapContains(big, "s23");
    let pool = internerNew();
    let a = intern(pool, "foo");
    let b = intern(pool, "bar");
    let c = intern(pool, "foo");
    let ok2 = a == 0 && b == 1 && c == 0 && internerCount(pool) == 2
        && internerResolve(pool, 0) == "foo" && internerResolve(pool, 1) == "bar" && internerResolve(pool, 9) == "";
    ok1 && ok2
}

// F. Re-entrant callback mutation during mapMapValues & mapFilter:
//    covers H2 low 7 bits == 0 (0x80) and non-zero (0x85 bit6=0, 0xFF bit6=1),
//    saturated group overflowing to next group, delete+reinsert, and mapClear.
def checkAllKeysLookupAndOverwrite(m: Map TagEdgeKey Int, expectedOffset: Int): Bool = {
    let ks = mapKeys(m);
    let initLen = mapLen(m);
    let ok = cell (vecLen(ks) == initLen);
    let i = cell 0;
    for () {
        if (@i < vecLen(ks)) {
            let k = vecGetOr(ks, @i, TagEdgeKey(-1, -1));
            let id = match k { TagEdgeKey(_, n) -> n };
            if (!mapContains(m, k)) ok <- false;
            if ((mapGet(m, k) ?? -1) != id + expectedOffset) ok <- false;
            i <- @i + 1;
            continue()
        }
    };
    // Re-inserting every key must overwrite in-place and never grow mapLen
    i <- 0;
    for () {
        if (@i < vecLen(ks)) {
            let k = vecGetOr(ks, @i, TagEdgeKey(-1, -1));
            mapInsert(m, k, 999);
            if (mapLen(m) != initLen) ok <- false;
            if ((mapGet(m, k) ?? -1) != 999) ok <- false;
            i <- @i + 1;
            continue()
        }
    };
    @ok
}

def testCallbackMutationCase(fixedHash: Int): Bool = {
    let m: Map TagEdgeKey Int = mapWithCapacity(9); // 16 slots = 2 groups
    let i = cell 0;
    for () {
        if (@i < 9) {
            mapInsert(m, TagEdgeKey(fixedHash, @i), @i);
            i <- @i + 1;
            continue()
        }
    };
    // Delete same-group next key while processing key 0, and also clear/reinsert on later key
    let out1 = mapMapValues(m, v -> {
        if (v == 0) { let _ = mapRemove(m, TagEdgeKey(fixedHash, 1)); () }
        else if (v == 2) {
            let _ = mapRemove(m, TagEdgeKey(fixedHash, 0));
            mapInsert(m, TagEdgeKey(fixedHash, 0), 777);
            mapInsert(m, TagEdgeKey(fixedHash, 99), 888)
        } else ();
        v + 100
    });
    let ok1 = mapLen(out1) == 9
        && (mapGet(out1, TagEdgeKey(fixedHash, 8)) ?? -1) == 108
        && checkAllKeysLookupAndOverwrite(out1, 100);
    // Clear source map inside callback
    let m2: Map TagEdgeKey Int = mapWithCapacity(9);
    i <- 0;
    for () {
        if (@i < 9) {
            mapInsert(m2, TagEdgeKey(fixedHash, @i), @i);
            i <- @i + 1;
            continue()
        }
    };
    let out2 = mapMapValues(m2, v -> {
        if (v == 0) mapClear(m2) else ();
        v + 200
    });
    let ok2 = mapIsEmpty(m2) && mapLen(out2) == 9
        && (mapGet(out2, TagEdgeKey(fixedHash, 8)) ?? -1) == 208
        && checkAllKeysLookupAndOverwrite(out2, 200);
    // Re-entrant delete during mapFilter
    let m3: Map TagEdgeKey Int = mapWithCapacity(9);
    i <- 0;
    for () {
        if (@i < 9) {
            mapInsert(m3, TagEdgeKey(fixedHash, @i), @i);
            i <- @i + 1;
            continue()
        }
    };
    let out3 = mapFilter(m3, (_, v) -> {
        if (v == 0) { let _ = mapRemove(m3, TagEdgeKey(fixedHash, 1)); () };
        v != 3
    });
    let ok3 = (mapGet(out3, TagEdgeKey(fixedHash, 8)) ?? -1) == 8
        && !mapContains(out3, TagEdgeKey(fixedHash, 3))
        && checkAllKeysLookupAndOverwrite(out3, 0);
    ok1 && ok2 && ok3
}

def testCallbackMutations(): Bool =
    testCallbackMutationCase(0)               // H2 low 7 bits = 0 (0x80)
    && testCallbackMutationCase(5 << 24)      // H2 low 7 bits = 5 (0x85, bit 6 = 0)
    && testCallbackMutationCase(127 << 24)    // H2 low 7 bits = 127 (0xFF, bit 6 = 1)

pub def runAll(): String =
    (if (testBoundaries()) "1" else "0") + ":"
    + (if (testHeavyCollisions()) "1" else "0") + ":"
    + (if (testSwarBorrowAndLane7()) "1" else "0") + ":"
    + (if (testHighLoadChurn()) "1" else "0") + ":"
    + (if (testTransformsAndInterner()) "1" else "0") + ":"
    + (if (testCallbackMutations()) "1" else "0")

def main(): Void = printLn(runAll())
EOF

EXPECTED="1:1:1:1:1:1"

# Native -O2
"$ABS_SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/map_swar_sem_o2$EXE_EXT" "$TMP_DIR/map_swar_sem.sdr"
assert_eq "map_swar_sem_native_o2" "$EXPECTED" "$("$TMP_DIR/map_swar_sem_o2$EXE_EXT")"

# Native --contracts=check + GC stress
"$ABS_SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/map_swar_sem_chk$EXE_EXT" "$TMP_DIR/map_swar_sem.sdr"
assert_eq "map_swar_sem_contracts_check" "$EXPECTED" "$("$TMP_DIR/map_swar_sem_chk$EXE_EXT")"
assert_eq "map_swar_sem_gc_stress" "$EXPECTED" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/map_swar_sem_o2$EXE_EXT")"

# JS & WasmGC parity
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/map_swar_sem.mjs" "$TMP_DIR/map_swar_sem.sdr"
    assert_eq "map_swar_sem_js" "$EXPECTED" "$(node "$TMP_DIR/map_swar_sem.mjs")"
    "$ABS_SIDRA_BIN" --target wasm-gc -O2 -o "$TMP_DIR/map_swar_sem_wgc.wasm" "$TMP_DIR/map_swar_sem.sdr"
    assert_eq "map_swar_sem_wasmgc" "$EXPECTED" "$(node "$TMP_DIR/map_swar_sem_wgc.mjs")"
fi

# Eval / REPL parity
EVAL_OUT="$(printf ':load %s\nrunAll()\n:quit\n' "$TMP_DIR/map_swar_sem.sdr" | "$ABS_SIDRA_BIN" repl 2>&1)"
if ! printf '%s' "$EVAL_OUT" | grep -q '"1:1:1:1:1:1"'; then
    echo "FAIL [map_swar_sem_eval]: expected \"1:1:1:1:1:1\" in REPL output, got:" >&2
    printf '%s\n' "$EVAL_OUT" >&2
    exit 1
fi
echo "PASS [map_swar_sem_eval]: 1:1:1:1:1:1"
PASS=$((PASS + 1))

# Z3 formal verification of std.map (if z3 is available)
if command -v z3 >/dev/null 2>&1; then
    Z3_JSON="$("$ABS_SIDRA_BIN" verify --json std.map)"
    "$PYTHON" - "$Z3_JSON" << 'PYEOF'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["failed"] == 0 and d["unknown"] == 0 and d["proved"] >= 24, d
print(f"PASS [map_swar_z3_verify]: ok=True proved={d['proved']} failed=0 unknown=0")
PYEOF
    PASS=$((PASS + 1))
fi

echo "All $PASS Wave 0-B std.map SWAR & zero-bounds-check tests passed!"
