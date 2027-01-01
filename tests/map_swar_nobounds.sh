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
# Migrated map_swar_sem (native -O2, --contracts=check, GC stress, js, wasmgc) to tests/cases/migrated/map_swar_nobounds/

# Eval / REPL parity
EVAL_OUT="$(printf ':load %s\nrunAll()\n:quit\n' "$(dirname "$0")/cases/migrated/map_swar_nobounds/map_swar_sem_o2.sdr" | "$ABS_SIDRA_BIN" repl 2>&1)"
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
