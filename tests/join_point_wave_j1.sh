#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
CC="${CC:-clang}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_jp_j1.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

HOST_FLAGS=""
case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        HOST_FLAGS="-target $(uname -m)-apple-macosx14.0"
        ;;
esac

cmp_out() {
    expected_file="$1"
    actual_file="$2"
    tr -d '\r' < "$actual_file" > "$actual_file.lf"
    diff -u "$expected_file" "$actual_file.lf"
}

cat > "$TMP_DIR/expected.txt" << 'EOF'
sum=500000500007
bump=1000010
pair=1000008
swap=11,22|22,11
drain=1000042
list=36,21
vec=54
eff=48
uniform=F,32|T,16
EOF

cat > "$TMP_DIR/j1_chk_deep.sdr" << 'EOF'
use std.str.{intToStr}

def sumToNonNeg(n: Int, acc: Int): Int
    requires n >= 0
    ensures r -> r >= 0
    decreases n
=
    if (n == 0) acc
    else sumToNonNeg(n - 1, acc + n)

def drainNonNeg(target: Cell Int, n: Int): Void
    requires n >= 0
    decreases n
=
    if (n == 0) ()
    else {
        target <- @target + 1;
        drainNonNeg(target, n - 1)
    }

def main(): Void = {
    let n = 1000000;
    let s = sumToNonNeg(n, 7);
    if (s != 500000500007) panic("sumToNonNeg mismatch: " + intToStr(s));
    let t: Cell Int = cell 42;
    drainNonNeg(t, n);
    if (@t != 1000042) panic("drainNonNeg mismatch: " + intToStr(@t));
    printLn("ok=" + intToStr(s) + "," + intToStr(@t))
}
EOF

echo "ok=500000500007,1000042" > "$TMP_DIR/expected_chk_deep.txt"

echo "[1/6] Running join_point_j1_e2e.sdr (--contracts=erase, 10^6) and j1_chk_deep.sdr (--contracts=check, 10^6) on Native..."
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=erase --dev -o "$TMP_DIR/j1_dev_erase" tests/join_point_j1_e2e.sdr
"$TMP_DIR/j1_dev_erase" > "$TMP_DIR/out_dev_erase.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_dev_erase.txt"

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=erase -O2 -o "$TMP_DIR/j1_o2" tests/join_point_j1_e2e.sdr
"$TMP_DIR/j1_o2" > "$TMP_DIR/out_o2.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_o2.txt"

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check --dev -o "$TMP_DIR/j1_chk_deep_dev" "$TMP_DIR/j1_chk_deep.sdr"
"$TMP_DIR/j1_chk_deep_dev" > "$TMP_DIR/out_chk_deep_dev.txt"
cmp_out "$TMP_DIR/expected_chk_deep.txt" "$TMP_DIR/out_chk_deep_dev.txt"

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check -O2 -o "$TMP_DIR/j1_chk_deep_o2" "$TMP_DIR/j1_chk_deep.sdr"
"$TMP_DIR/j1_chk_deep_o2" > "$TMP_DIR/out_chk_deep_o2.txt"
cmp_out "$TMP_DIR/expected_chk_deep.txt" "$TMP_DIR/out_chk_deep_o2.txt"

echo "[2/6] Checking LLVM IR has zero legacy __tr_* / \$eff\$wab\$ cells and reporting alloca count..."
"$SIDRA_BIN" build --no-project --no-cache --contracts=erase -e -o "$TMP_DIR/j1.ll" tests/join_point_j1_e2e.sdr
"$SIDRA_BIN" build --no-project --no-cache --contracts=check -e -o "$TMP_DIR/j1_chk.ll" "$TMP_DIR/j1_chk_deep.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_FLAGS" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/j1.ll" "$TMP_DIR/j1_chk.ll"
python3 - "$TMP_DIR/j1.ll" "$TMP_DIR/j1_chk.ll" <<'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
ir_chk = open(sys.argv[2], encoding="utf-8").read()
for label, txt in (("erase", ir), ("check", ir_chk)):
    for banned in ("__tr_done_", "__tr_res_", "__tr_p_", "$eff$wab$"):
        assert banned not in txt, f"found legacy synthetic cell marker {banned!r} in j1 ({label})"
user_allocas = 0
found = 0
for fn in ("sumTo", "bumpCounter", "buildPairBox", "swapDown", "drainInto"):
    m = re.search(rf'define\b[^{{]*@"?[^"\s]*{fn}[^"\s]*"?[^{{]*\{{(.*?)\n\}}', ir, re.S)
    if m:
        found += 1
        c = m.group(1).count("alloca ")
        user_allocas += c
        print(f"  erase alloca[{fn}] = {c}")
assert found >= 3, f"expected at least 3 standalone tailrec functions in j1.ll, found {found}"
assert user_allocas == 0, f"expected 0 allocas in lowered tailrec functions (erase), got {user_allocas}"
total_allocas = ir.count(" alloca ") + ir.count("=alloca ")
chk_allocas = ir_chk.count(" alloca ") + ir_chk.count("=alloca ")
print(f"  alloca[tailrec_erase] = {user_allocas}, alloca[module_erase] = {total_allocas}, alloca[chk_deep_module] = {chk_allocas}")
for fn in ("sumToNonNeg", "drainNonNeg"):
    m = re.search(rf'define\b[^{{]*@"?[^"\s]*{fn}[^"\s]*"?[^{{]*\{{(.*?)\n\}}', ir_chk, re.S)
    assert m, f"missing function {fn} in j1_chk.ll"
    body = m.group(1)
    assert "joinrec" in body and "phi " in body, f"expected joinrec+phi in contracted {fn}:\n{body[:500]}"
    assert f"@{fn}(" not in body and f"__sdr_fn_{fn}(" not in body, f"unexpected recursive self-call in contracted {fn}"
print("  PASS [contracted_joinrec_phi_no_selfcall]")
PY

if command -v node >/dev/null 2>&1; then
    echo "[3/6] Running WasmGC backend under Node (--contracts=erase & check deep) and checking struct.new count..."
    "$SIDRA_BIN" build --no-project --no-cache --contracts=erase --target wasm-gc -O2 -o "$TMP_DIR/j1.wasm" tests/join_point_j1_e2e.sdr
    "$SIDRA_BIN" build --no-project --no-cache --contracts=check --target wasm-gc -O2 -o "$TMP_DIR/j1_chk.wasm" "$TMP_DIR/j1_chk_deep.sdr"
    # Count WasmGC struct.new (0xFB 0x00) / struct.new_default (0xFB 0x01) opcodes in binary
    python3 - "$TMP_DIR/j1.wasm" "$TMP_DIR/j1_chk.wasm" <<'PY'
import sys
for label, path in (("erase", sys.argv[1]), ("chk_deep", sys.argv[2])):
    b = open(path, "rb").read()
    snew = sum(1 for i in range(len(b) - 1) if b[i] == 0xFB and b[i + 1] in (0x00, 0x01))
    print(f"  wasm-gc[{label}] binary bytes={len(b)} struct.new*={snew}")
PY
    if [ -f "$TMP_DIR/j1.mjs" ] && [ -f "$TMP_DIR/j1_chk.mjs" ]; then
        (cd "$TMP_DIR" && node j1.mjs > out_wgc.txt && node j1_chk.mjs > out_wgc_chk.txt)
    else
        echo "FAIL [wasmgc_node]: expected companion .mjs glue alongside .wasm" >&2
        exit 1
    fi
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_wgc.txt"
    cmp_out "$TMP_DIR/expected_chk_deep.txt" "$TMP_DIR/out_wgc_chk.txt"
    echo "PASS [wasmgc_node]"

    echo "[4/6] Running JS ES Module backend under Node (--contracts=erase & check deep)..."
    "$SIDRA_BIN" build --no-project --no-cache --contracts=erase --target js -O2 -o "$TMP_DIR/j1_es.mjs" tests/join_point_j1_e2e.sdr
    "$SIDRA_BIN" build --no-project --no-cache --contracts=check --target js -O2 -o "$TMP_DIR/j1_es_chk.mjs" "$TMP_DIR/j1_chk_deep.sdr"
    (cd "$TMP_DIR" && node j1_es.mjs > out_js.txt && node j1_es_chk.mjs > out_js_chk.txt)
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_js.txt"
    cmp_out "$TMP_DIR/expected_chk_deep.txt" "$TMP_DIR/out_js_chk.txt"
    echo "PASS [js_node]"
else
    echo "SKIP [node not found]"
fi

echo "[5/6] Testing contracted tailrec failure paths & per-frame ensNeedsPerFrame equivalence (--contracts=check)..."
cat > "$TMP_DIR/j1_req_fail.sdr" << 'EOF'
def sumTo(n: Int, acc: Int): Int
    requires n >= 0
    ensures r -> r >= acc
    decreases n
= if (n == 0) acc else sumTo(n - 1, acc + n)

def main(): Void = {
    let _ = sumTo(-1, 0);
    ()
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check --dev -o "$TMP_DIR/j1_req_fail" "$TMP_DIR/j1_req_fail.sdr"
set +e
req_out="$("$TMP_DIR/j1_req_fail" 2>&1)"
req_rc=$?
set -e
if [ "$req_rc" -eq 0 ] || ! printf '%s\n' "$req_out" | grep -q "requires"; then
    echo "FAIL [req_fail]: expected requires panic, got rc=$req_rc out=$req_out" >&2
    exit 1
fi

cat > "$TMP_DIR/j1_old_fail.sdr" << 'EOF'
def badBump(c: Cell Int, n: Int): Int
    requires n >= 0
    ensures r -> r == old(@c) + n + 1
    decreases n
= if (n == 0) @c else { c <- @c + 1; badBump(c, n - 1) }

def main(): Void = {
    let c: Cell Int = cell 5;
    let _ = badBump(c, 100);
    ()
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check --dev -o "$TMP_DIR/j1_old_fail" "$TMP_DIR/j1_old_fail.sdr"
set +e
old_out="$("$TMP_DIR/j1_old_fail" 2>&1)"
old_rc=$?
set -e
if [ "$old_rc" -eq 0 ] || ! printf '%s\n' "$old_out" | grep -q "ensures"; then
    echo "FAIL [old_fail]: expected ensures panic, got rc=$old_rc out=$old_out" >&2
    exit 1
fi

cat > "$TMP_DIR/contract_mid.sdr" << 'EOF'
def f(n: Int): Int
    ensures r -> n != 1
= if (n == 0) 0 else f(n - 1)

def main(): Void = {
    let _ = f(2);
    printLn("returned")
}
EOF

cat > "$TMP_DIR/contract_old_mid.sdr" << 'EOF'
def f(c: Cell Int, n: Int): Int
    ensures r -> old(@c) != 1
= if (n == 0) @c else { c <- @c + 1; f(c, n - 1) }

def main(): Void = {
    let c = cell 0;
    let _ = f(c, 2);
    printLn("returned")
}
EOF

check_ens_fail_all() {
    case_name="$1"
    src_file="$2"
    "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check --dev -o "$TMP_DIR/${case_name}_dev" "$src_file"
    set +e; out="$("$TMP_DIR/${case_name}_dev" 2>&1)"; rc=$?; set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "Contract error: ensures violated"; then
        echo "FAIL [${case_name}_dev]: expected ensures violated, got rc=$rc out=$out" >&2
        exit 1
    fi
    "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --contracts=check -O2 -o "$TMP_DIR/${case_name}_o2" "$src_file"
    set +e; out="$("$TMP_DIR/${case_name}_o2" 2>&1)"; rc=$?; set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "Contract error: ensures violated"; then
        echo "FAIL [${case_name}_o2]: expected ensures violated, got rc=$rc out=$out" >&2
        exit 1
    fi
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" build --no-project --no-cache --contracts=check --target js -O2 -o "$TMP_DIR/${case_name}_js.mjs" "$src_file"
        set +e; out="$(cd "$TMP_DIR" && node "${case_name}_js.mjs" 2>&1)"; rc=$?; set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "Contract error: ensures violated"; then
            echo "FAIL [${case_name}_js]: expected ensures violated, got rc=$rc out=$out" >&2
            exit 1
        fi
        "$SIDRA_BIN" build --no-project --no-cache --contracts=check --target wasm-gc -O2 -o "$TMP_DIR/${case_name}_wgc.wasm" "$src_file"
        set +e; out="$(cd "$TMP_DIR" && node "${case_name}_wgc.mjs" 2>&1)"; rc=$?; set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "Contract error: ensures violated"; then
            echo "FAIL [${case_name}_wasmgc]: expected ensures violated, got rc=$rc out=$out" >&2
            exit 1
        fi
    fi
}
check_ens_fail_all "contract_mid" "$TMP_DIR/contract_mid.sdr"
check_ens_fail_all "contract_old_mid" "$TMP_DIR/contract_old_mid.sdr"
echo "  PASS [contract_mid_and_old_mid_all_backends]"

echo "[6/6] Building and running join_point_j1_eff_driver (direct L2/L3 effects on TmJoin/TmJump)..."
PARSEC_PKG_SRC="${PARSEC_PKG_SRC:-}"
if [ -n "$PARSEC_PKG_SRC" ] && [ -d "$PARSEC_PKG_SRC" ]; then
    :
elif [ -n "${PARSEC_SRC:-}" ] && [ -d "$PARSEC_SRC" ]; then
    PARSEC_PKG_SRC="$PARSEC_SRC"
else
    HASH12="$(python3 - sidra.lock parsec <<'PY'
import sys
path, target = sys.argv[1], sys.argv[2]
cur_name = None
for line in open(path, encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur_name = None
    elif s.startswith("name = "):
        cur_name = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur_name == target:
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    if [ -n "$HASH12" ]; then
        for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$HASH12"/src; do
            if [ -d "$cand" ]; then
                PARSEC_PKG_SRC="$cand"
                break
            fi
        done
    fi
fi
if [ -z "$PARSEC_PKG_SRC" ]; then
    echo "FAIL [join_point_wave_j1]: could not locate parsec package source" >&2
    exit 1
fi
cp tests/join_point_j1_eff_driver.sdr "$TMP_DIR/join_point_j1_eff_driver.sdr"
"$SIDRA_BIN" --dev --contracts=check --no-cache --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/j1_eff_driver" "$TMP_DIR/join_point_j1_eff_driver.sdr"
"$TMP_DIR/j1_eff_driver"

echo "PASS [join_point_wave_j1]"
