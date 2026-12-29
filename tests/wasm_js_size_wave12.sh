#!/bin/sh
# End-to-end regression suite for WasmGC & JS Backend Size Optimization (Wave 1 + Wave 2):
#   1. JS compactOpt + `-Oz` wiring + `_sdr_m()` helper + fixed-point dedup + lexical minification
#      (preserves exports, strings containing `$f_`/`//`, regexes, and `--contracts=check` readability)
#   2. Multi-variant payload & pure enum `: Eq` derive fast path (no `std.generic.Sum`/`Ctor` bloat)
#   3. WasmGC grouped locals, `local.set; local.get` -> `local.tee` peephole, `br_on_cast_fail`,
#      unconditional match last-arm pruning, local slot reuse, and hot function index reordering
#   4. Order independence, `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`, and incremental cache consistency

set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_rt.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wjs_wave12.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

# 1. Payload enum `: Eq` derive fast path (no `std.generic.Sum`/`Ctor` wrappers in Core IR)
cat > "$TMP_DIR/eq_enum_a.sdr" << 'EOF'
use std.str.{intToStr}

data Method {
    Get,
    Post,
    Put,
    Delete,
    Patch,
    Head,
    Options,
    Other(String),
} : Eq

data Solo { Solo } : Eq
data Rec { rx: Int, ry: String } : Eq
data Box a { Box(a) } : Eq

def matchSolo(s: Solo): Int = match s { Solo -> 7 }

def eqBool(b: Bool): String = if (b) "1" else "0"

pub def checkEq(a: Int): String = {
    let m1 = if (a == 0) Get else Other("$f_keep_me // not a comment");
    let m2 = Other("$f_keep_me // not a comment");
    let m3 = Post;
    let r1 = Rec { rx: 1, ry: "hi" };
    let r2 = Rec { rx: 1, ry: "hi" };
    let r3 = Rec { rx: 2, ry: "hi" };
    eqBool(Get == Get)
        + eqBool(Get == Post)
        + eqBool(m1 == m2)
        + eqBool(m1 == m3)
        + eqBool(Solo == Solo)
        + eqBool(r1 == r2)
        + eqBool(r1 == r3)
        + eqBool(Box(42) == Box(42))
        + eqBool(Box(42) == Box(43))
        + eqBool(Post != Options)
        + intToStr(matchSolo(Solo))
}

def main(): Void = printLn(checkEq(1))
EOF

# Swapped declaration order variant for order-independence check
cat > "$TMP_DIR/eq_enum_b.sdr" << 'EOF'
use std.str.{intToStr}

data Method {
    Other(String),
    Options,
    Head,
    Patch,
    Delete,
    Put,
    Post,
    Get,
} : Eq

data Solo { Solo } : Eq
data Rec { ry: String, rx: Int } : Eq
data Box a { Box(a) } : Eq

def matchSolo(s: Solo): Int = match s { Solo -> 7 }

def eqBool(b: Bool): String = if (b) "1" else "0"

pub def checkEq(a: Int): String = {
    let m1 = if (a == 0) Get else Other("$f_keep_me // not a comment");
    let m2 = Other("$f_keep_me // not a comment");
    let m3 = Post;
    let r1 = Rec { rx: 1, ry: "hi" };
    let r2 = Rec { rx: 1, ry: "hi" };
    let r3 = Rec { rx: 2, ry: "hi" };
    eqBool(Get == Get)
        + eqBool(Get == Post)
        + eqBool(m1 == m2)
        + eqBool(m1 == m3)
        + eqBool(Solo == Solo)
        + eqBool(r1 == r2)
        + eqBool(r1 == r3)
        + eqBool(Box(42) == Box(42))
        + eqBool(Box(42) == Box(43))
        + eqBool(Post != Options)
        + intToStr(matchSolo(Solo))
}

def main(): Void = printLn(checkEq(1))
EOF

EXPECT_EQ="10101101017"

"$SIDRA_BIN" build --no-project --no-cache -O2 --dump-core "$TMP_DIR/eq_enum_a.core" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/eq_enum_a$EXE_EXT" "$TMP_DIR/eq_enum_a.sdr"
assert_eq "eq_enum_native_a" "$EXPECT_EQ" "$("$TMP_DIR/eq_enum_a$EXE_EXT")"

"$PYTHON" - "$TMP_DIR/eq_enum_a.core" << 'PYEOF'
import sys
txt = open(sys.argv[1], encoding="utf-8").read()
assert "std.generic.Sum" not in txt, "Derived Eq leaked std.generic.Sum wrapper into Core IR"
assert "std.generic.Ctor" not in txt, "Derived Eq leaked std.generic.Ctor wrapper into Core IR"
print("PASS [eq_enum_no_generic_sum_core]")
PYEOF
PASS=$((PASS + 1))

# 2. JS backend: dedup + minification + `_sdr_m()` + `-Oz` + string/export preservation + `--contracts=check`
cat > "$TMP_DIR/js_dedup.sdr" << 'EOF'
use std.str.{intToStr}

data Token {
    TokInt(Int),
    TokStr(String),
    TokEmpty,
}

def dupA(x: Int): Int = {
    let t1 = x * 3 + 1;
    let t2 = t1 ^ 7;
    t2 + 5
}

def dupB(y: Int): Int = {
    let u1 = y * 3 + 1;
    let u2 = u1 ^ 7;
    u2 + 5
}

def matchTok(t: Token): String = match t {
    TokInt(n) -> intToStr(n),
    TokStr(s) -> s,
    _ -> "empty",
}

def literalGuard(k: Int): String = {
    let s1 = "$f_dupA $v_x // not comment";
    let s2 = matchTok(TokStr(s1));
    let s3 = matchTok(TokInt(dupA(k) + dupB(k)));
    let s4 = matchTok(TokEmpty);
    s2 + "|" + s3 + "|" + s4
}

pub def runCheck(k: Int): String = literalGuard(k)

def main(): Void = printLn(runCheck(4))
EOF

state_src="$(dirname "$0")/cases/run/state_for.sdr"
"$SIDRA_BIN" fmt --stdout "$state_src" > "$TMP_DIR/state_fmt.sdr"
"$SIDRA_BIN" fmt --check "$TMP_DIR/state_fmt.sdr"
grep -F 'continue(b, a, n - 1)' "$TMP_DIR/state_fmt.sdr" >/dev/null
assert_eq "state_eval" 21 "$("$SIDRA_BIN" eval --no-project 'for (a = 1, b = 2, n = 101) { if (n == 0) 10 * a + b else continue(b, a, n - 1) }')"

if command -v node >/dev/null 2>&1; then
    for opt in 0 2 z; do
        "$SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" -o "$TMP_DIR/state_js.mjs" "$state_src"
        assert_eq "state_js_o${opt}" "21 42 36 10 7 21 -1 34" "$(node "$TMP_DIR/state_js.mjs")"
        "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" -o "$TMP_DIR/state_gc.wasm" "$state_src"
        assert_eq "state_gc_o${opt}" "21 42 36 10 7 21 -1 34" "$(node "$TMP_DIR/state_gc.mjs")"
        "$SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" --export checkEq -o "$TMP_DIR/eq_a_o${opt}.mjs" "$TMP_DIR/eq_enum_a.sdr"
        "$SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" --export checkEq -o "$TMP_DIR/eq_b_o${opt}.mjs" "$TMP_DIR/eq_enum_b.sdr"
        assert_eq "eq_enum_js_a_o${opt}" "$EXPECT_EQ" "$(node "$TMP_DIR/eq_a_o${opt}.mjs")"
        assert_eq "eq_enum_js_b_o${opt}" "$EXPECT_EQ" "$(node "$TMP_DIR/eq_b_o${opt}.mjs")"
        "$SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" --export runCheck -o "$TMP_DIR/js_dedup_o${opt}.mjs" "$TMP_DIR/js_dedup.sdr"
        assert_eq "js_dedup_o${opt}" '$f_dupA $v_x // not comment|30|empty' "$(node "$TMP_DIR/js_dedup_o${opt}.mjs")"
    done

    # Check exported symbol preservation & string preservation & `_sdr_m()` helper & dedup & minification
    "$PYTHON" - "$TMP_DIR/js_dedup_o0.mjs" "$TMP_DIR/js_dedup_o2.mjs" "$TMP_DIR/js_dedup_oz.mjs" << 'PYEOF'
import sys
o0, o2, oz = [open(p, encoding="utf-8").read() for p in sys.argv[1:4]]
assert len(o2) < len(o0), f"Expected JS -O2 ({len(o2)}) smaller than -O0 ({len(o0)})"
assert len(oz) <= len(o2), f"Expected JS -Oz ({len(oz)}) <= -O2 ({len(o2)})"
assert "as runCheck }" in o2, "export name `runCheck` was not preserved in minified JS"
assert "export { _e_init as __sidra_init };" in o2, "export name `__sidra_init` was not preserved"
assert "$f_dupA $v_x // not comment" in o2, "string literal was corrupted by JS minifier"
assert "Sidra non-exhaustive match failure" in o2
assert o2.count("Sidra non-exhaustive match failure") == 1, "match failure error should appear once via _sdr_m()"
assert "function $f_dupA" not in o2 and "function $f_dupB" not in o2, "internal $f_* identifiers should be shortened at -O2"
assert o2.count("$f_dupA") == 1, "expected only the string literal occurrence of $f_dupA to remain"
assert o2.count("function ") < o0.count("function "), f"expected dedup to reduce function count: o2={o2.count('function ')} vs o0={o0.count('function ')}"
print("PASS [js_minify_dedup_invariants]")
PYEOF
    PASS=$((PASS + 1))

    # Verify WasmGC encoding invariants on `eq_enum_a` and `eq_enum_b`
    for opt in 2 z; do
        "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" --export checkEq -o "$TMP_DIR/eq_a_o${opt}.wasm" "$TMP_DIR/eq_enum_a.sdr"
        "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" --export checkEq -o "$TMP_DIR/eq_b_o${opt}.wasm" "$TMP_DIR/eq_enum_b.sdr"
        assert_eq "eq_enum_wgc_a_o${opt}" "$EXPECT_EQ" "$(node "$TMP_DIR/eq_a_o${opt}.mjs")"
        assert_eq "eq_enum_wgc_b_o${opt}" "$EXPECT_EQ" "$(node "$TMP_DIR/eq_b_o${opt}.mjs")"
    done

    # Check WasmGC binary: grouped locals (no duplicate type runs), `local.tee` (0x22), `br_on_cast_fail` (0xFB 0x19)
    "$PYTHON" - "$TMP_DIR/eq_a_o2.wasm" << 'PYEOF'
import sys
data = open(sys.argv[1], "rb").read()
assert data[:8] == b"\x00asm\x01\x00\x00\x00"

def read_uleb(buf, pos):
    v = 0; sh = 0
    while True:
        b = buf[pos]; pos += 1
        v |= (b & 0x7F) << sh
        if not (b & 0x80):
            return v, pos
        sh += 7

def read_valtype(buf, pos):
    b = buf[pos]; pos += 1
    if b in (0x63, 0x64):
        _, pos = read_uleb(buf, pos)
        return (b, buf[pos-1])
    return (b,)

pos = 8
code_sec = None
while pos < len(data):
    sec_id = data[pos]; pos += 1
    sec_len, pos = read_uleb(buf=data, pos=pos)
    if sec_id == 10:
        code_sec = data[pos:pos + sec_len]
    pos += sec_len

assert code_sec is not None
nf, p = read_uleb(code_sec, 0)
saw_tee = False
saw_br_on_cast_fail = False
for fi in range(nf):
    blen, p = read_uleb(code_sec, p)
    bend = p + blen
    nruns, q = read_uleb(code_sec, p)
    seen_types = set()
    for _ in range(nruns):
        cnt, q = read_uleb(code_sec, q)
        b0 = code_sec[q]; q += 1
        if b0 in (0x63, 0x64):
            ht_start = q
            while code_sec[q] & 0x80:
                q += 1
            q += 1
            key = (b0, code_sec[ht_start:q])
        else:
            key = (b0,)
        assert key not in seen_types, f"fn {fi}: duplicate local type run {key} (not grouped!)"
        seen_types.add(key)
    body = code_sec[q:bend]
    if b"\x22" in body:
        saw_tee = True
    if b"\xfb\x19" in body:
        saw_br_on_cast_fail = True
    p = bend

assert saw_tee, "expected local.tee (0x22) peephole in WasmGC output"
assert saw_br_on_cast_fail, "expected br_on_cast_fail (0xFB 0x19) in WasmGC output"
print(f"PASS [wasmgc_encoding_invariants]: {nf} fns all grouped, tee=yes, br_on_cast_fail=yes")
PYEOF
    PASS=$((PASS + 1))

    # 3. Hot function reordering (>128 functions) correctness on WasmGC
    "$PYTHON" - "$TMP_DIR/many_fns.sdr" << 'PYEOF'
import sys
lines = ["use std.str.{intToStr}\n"]
for i in range(150):
    lines.append(f"def f{i}(x: Int): Int = x + {i}\n")
lines.append("def hot(x: Int): Int = x * 2 + 1\n")
lines.append("def main(): Void = {\n")
lines.append("  let s = cell 0;\n")
for i in range(150):
    lines.append(f"  s <- @s + f{i}(hot(1));\n")
lines.append("  printLn(intToStr(@s))\n}\n")
open(sys.argv[1], "w", encoding="utf-8").write("".join(lines))
PYEOF
    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/many_fns.wasm" "$TMP_DIR/many_fns.sdr"
    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -Oz -o "$TMP_DIR/many_fns_oz.wasm" "$TMP_DIR/many_fns.sdr"
    EXPECTED_MANY="$((150 * 3 + 149 * 150 / 2))"
    assert_eq "wasmgc_hot_reorder_o2" "$EXPECTED_MANY" "$(node "$TMP_DIR/many_fns.mjs")"
    assert_eq "wasmgc_hot_reorder_oz" "$EXPECTED_MANY" "$(node "$TMP_DIR/many_fns_oz.mjs")"

    # 4. SIDRA_JOBS=1 vs SIDRA_JOBS=4 + incremental cache consistency
    CACHE_DIR="$TMP_DIR/cache"
    mkdir -p "$TMP_DIR/proj/src"
    cat > "$TMP_DIR/proj/sidra.toml" << 'EOF'
name = "wjs_inv"
version = "0.1.0"
entry = "src/main.sdr"
src_dir = "src"
[target.wasm-gc]
exports = ["checkEq"]
owns_main = false
[target.js]
exports = ["checkEq"]
owns_main = false
EOF
    cp "$TMP_DIR/eq_enum_a.sdr" "$TMP_DIR/proj/src/main.sdr"
    (cd "$TMP_DIR/proj" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$CACHE_DIR" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/j1.mjs")
    (cd "$TMP_DIR/proj" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$CACHE_DIR" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/j4.mjs")
    cmp -s "$TMP_DIR/j1.mjs" "$TMP_DIR/j4.mjs" || { echo "FAIL [js_jobs_1_vs_4_mismatch]" >&2; exit 1; }
    echo "PASS [js_jobs_1_vs_4_consistent]"
    PASS=$((PASS + 1))
    (cd "$TMP_DIR/proj" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$CACHE_DIR" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/w1.wasm")
    (cd "$TMP_DIR/proj" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$CACHE_DIR" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/w4.wasm")
    cmp -s "$TMP_DIR/w1.wasm" "$TMP_DIR/w4.wasm" || { echo "FAIL [wasmgc_jobs_1_vs_4_mismatch]" >&2; exit 1; }
    echo "PASS [wasmgc_jobs_1_vs_4_consistent]"
    PASS=$((PASS + 1))

    # 5. `--contracts=check` preserves readable `$f_*` function names in JS
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js --contracts=check -O2 -o "$TMP_DIR/chk.mjs" "$TMP_DIR/eq_enum_a.sdr"
    grep -q 'function \$f_checkEq(' "$TMP_DIR/chk.mjs" || { echo "FAIL [js_contracts_check_names]" >&2; exit 1; }
    echo "PASS [js_contracts_check_names_preserved]"
    PASS=$((PASS + 1))

    # 6. P1-1: WasmGC TRMC match-arm depth (uncond recursive, uncond base return, guarded arm)
    cat > "$TMP_DIR/trmc_match_depth.sdr" << 'EOF'
data Chain { End, Link(Int, Chain) }
data Flag { Stop, Continue }

def chainLen(c: Chain, acc: Int): Int = match c {
    End -> acc,
    Link(_, rest) -> chainLen(rest, acc + 1),
}

def buildChain(n: Int): Chain =
    match (if (n <= 0) Stop else Continue) {
        Stop -> End,
        _ -> Link(n, buildChain(n - 1)),
    }

def buildChainGuarded(n: Int, stopNow: Bool): Chain =
    match (if (n <= 0) Stop else Continue) {
        Stop if (stopNow) -> End,
        _ if (n <= 0) -> End,
        _ -> Link(n, buildChainGuarded(n - 1, stopNow)),
    }

def buildChainUncondBase(c: Chain): Chain =
    match c {
        Link(x, rest) -> Link(x + 10, buildChainUncondBase(rest)),
        _ -> End,
    }

def main(): Void = {
    let a = chainLen(buildChain(4), 0);
    let b = chainLen(buildChainGuarded(3, true), 0);
    let d = chainLen(buildChainGuarded(3, false), 0);
    let e = chainLen(buildChainUncondBase(buildChain(2)), 0);
    printLn(
        if (a == 4 && b == 3 && d == 3 && e == 2) "trmc-ok"
        else "trmc-bad"
    )
}
EOF
    for opt in 0 2 z; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" -o "$TMP_DIR/trmc_o${opt}.wasm" "$TMP_DIR/trmc_match_depth.sdr"
        node -e 'const fs=require("fs"); if(!WebAssembly.validate(fs.readFileSync(process.argv[1]))){console.error("INVALID WASM:", process.argv[1]); process.exit(1);}' "$TMP_DIR/trmc_o${opt}.wasm"
        assert_eq "trmc_match_depth_wgc_o${opt}" "trmc-ok" "$(node "$TMP_DIR/trmc_o${opt}.mjs")"
    done

    # 7. P1-2: JS minifier preserves explicit `pub extern` names with `$f_`/`$g_`/`$v_` prefixes & matches `.d.ts`
    MOD_DIR="$(cd "$TMP_DIR" && (pwd -W 2>/dev/null || pwd))"
    cat > "$TMP_DIR/js_export_prefixes.sdr" << 'EOF'
pub extern "$f_publicApi" def apiF(n: Int): Int = n + 1
pub extern "$g_publicApi" def apiG(n: Int): Int = n + 2
pub extern "$v_publicApi" def apiV(n: Int): Int = n + 3
EOF
    for opt in 0 1 2 z; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" -o "$TMP_DIR/jexp_o${opt}.mjs" "$TMP_DIR/js_export_prefixes.sdr"
        node --check "$TMP_DIR/jexp_o${opt}.mjs"
        OUT_EXP="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log([m.\$f_publicApi(1n), m.\$g_publicApi(1n), m.\$v_publicApi(1n)].join(','));" "$MOD_DIR/jexp_o${opt}.mjs")"
        assert_eq "js_export_prefixes_o${opt}" "2,3,4" "$OUT_EXP"
        grep -q 'export declare function \$f_publicApi(' "$TMP_DIR/jexp_o${opt}.d.ts" || { echo "FAIL [dts_f_missing_o${opt}]" >&2; exit 1; }
        grep -q 'export declare function \$g_publicApi(' "$TMP_DIR/jexp_o${opt}.d.ts" || { echo "FAIL [dts_g_missing_o${opt}]" >&2; exit 1; }
        grep -q 'export declare function \$v_publicApi(' "$TMP_DIR/jexp_o${opt}.d.ts" || { echo "FAIL [dts_v_missing_o${opt}]" >&2; exit 1; }
        echo "PASS [js_export_prefixes_dts_o${opt}]"
        PASS=$((PASS + 1))
    done

    # 8. P1-3: JS dedup preserves distinct JS object identity for first-class callbacks flowing to host
    cat > "$TMP_DIR/js_handler_id.sdr" << 'EOF'
extern "js:globalThis.reviewHandlers" def inspectHandlers(f: Int -> Int, g: Int -> Int): Int
def left(x: Int): Int = x + 1
def right(y: Int): Int = y + 1
pub def registered(): Int = inspectHandlers(left, right)
EOF
    for opt in 0 1 2 z; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" -o "$TMP_DIR/jhid_o${opt}.mjs" "$TMP_DIR/js_handler_id.sdr"
        OUT_HID="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; globalThis.reviewHandlers = (a, b) => { const s = new Set([a, b]); s.delete(a); return BigInt(s.size); }; const {registered} = await import(pathToFileURL(process.argv[1]).href); console.log(String(registered()));" "$MOD_DIR/jhid_o${opt}.mjs")"
        assert_eq "js_handler_identity_o${opt}" "1" "$OUT_HID"
    done

    # 9. Round 2 P1: Unicode `pub extern` names stay intact across dedup (`rewriteJsFnRefs`) & `minifyJsModule`
    cat > "$TMP_DIR/js_export_unicode.sdr" << 'EOF'
pub extern "$f_café" def api(n: Int): Int = n + 1
EOF
    cat > "$TMP_DIR/js_export_unicode_start.sdr" << 'EOF'
pub extern "α" def api(n: Int): Int = n + 1
EOF
    cat > "$TMP_DIR/js_export_dedup_unicode.sdr" << 'EOF'
extern "js:globalThis.reviewNumber" def number(n: Int): Int
def a(n: Int): Int = number(n) + 3
def b(n: Int): Int = number(n) + 3
pub extern "α" def api(n: Int): Int = a(n) + b(n)
EOF
    for opt in 0 1 2 z; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" -o "$TMP_DIR/juni_o${opt}.mjs" "$TMP_DIR/js_export_unicode.sdr"
        node --check "$TMP_DIR/juni_o${opt}.mjs"
        OUT_U1="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['\$f_café'](1n)));" "$MOD_DIR/juni_o${opt}.mjs")"
        assert_eq "js_export_unicode_cafe_o${opt}" "2" "$OUT_U1"
        grep -q 'export declare function \$f_café(' "$TMP_DIR/juni_o${opt}.d.ts" || { echo "FAIL [dts_unicode_cafe_o${opt}]" >&2; exit 1; }
        echo "PASS [dts_unicode_cafe_o${opt}]"
        PASS=$((PASS + 1))

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" -o "$TMP_DIR/justart_o${opt}.mjs" "$TMP_DIR/js_export_unicode_start.sdr"
        node --check "$TMP_DIR/justart_o${opt}.mjs"
        OUT_U2="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['α'](1n)));" "$MOD_DIR/justart_o${opt}.mjs")"
        assert_eq "js_export_unicode_start_o${opt}" "2" "$OUT_U2"
        grep -q 'export declare function α(' "$TMP_DIR/justart_o${opt}.d.ts" || { echo "FAIL [dts_unicode_start_o${opt}]" >&2; exit 1; }
        echo "PASS [dts_unicode_start_o${opt}]"
        PASS=$((PASS + 1))
    done
    for mode in "-O1" "-O1 --contracts=check" "-O2" "-Oz"; do
        TAG="$(echo "$mode" | tr -cd '[:alnum:]')"
        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jdu_${TAG}.mjs" "$TMP_DIR/js_export_dedup_unicode.sdr"
        node --check "$TMP_DIR/jdu_${TAG}.mjs"
        OUT_U3="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; globalThis.reviewNumber = (n) => n; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['α'](1n)));" "$MOD_DIR/jdu_${TAG}.mjs")"
        assert_eq "js_export_dedup_unicode_${TAG}" "8" "$OUT_U3"
    done

    # 10. Structural export footer: Unicode escapes (`\u03b1`, `\u{3b1}`) & short-name collision (`a`)
    cat > "$TMP_DIR/js_export_escape.sdr" << 'EOF'
pub extern "\\u03b1" def api(n: Int): Int = n + 1
EOF
    cat > "$TMP_DIR/js_export_escape_brace.sdr" << 'EOF'
pub extern "\\u{3b1}" def api(n: Int): Int = n + 1
EOF
    cat > "$TMP_DIR/js_export_dedup_escape.sdr" << 'EOF'
extern "js:globalThis.reviewNumber" def number(n: Int): Int
def a(n: Int): Int = number(n) + 3
def b(n: Int): Int = number(n) + 3
pub extern "\\u03b1" def api(n: Int): Int = a(n) + b(n)
EOF
    cat > "$TMP_DIR/js_export_short_a.sdr" << 'EOF'
def helper(n: Int): Int = n * 2
pub extern "a" def api(n: Int): Int = helper(n) + 1
EOF
    for mode in "-O0" "-O1" "-O1 --contracts=check" "-O2" "-Oz"; do
        TAG="$(echo "$mode" | tr -cd '[:alnum:]')"
        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jue_${TAG}.mjs" "$TMP_DIR/js_export_escape.sdr"
        node --check "$TMP_DIR/jue_${TAG}.mjs"
        OUT_E1="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['α'](1n)));" "$MOD_DIR/jue_${TAG}.mjs")"
        assert_eq "js_export_escape_${TAG}" "2" "$OUT_E1"
        grep -Fq 'export declare function \u03b1(' "$TMP_DIR/jue_${TAG}.d.ts" || { echo "FAIL [dts_escape_${TAG}]" >&2; exit 1; }

        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jueb_${TAG}.mjs" "$TMP_DIR/js_export_escape_brace.sdr"
        node --check "$TMP_DIR/jueb_${TAG}.mjs"
        OUT_E2="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['α'](1n)));" "$MOD_DIR/jueb_${TAG}.mjs")"
        assert_eq "js_export_escape_brace_${TAG}" "2" "$OUT_E2"
        grep -Fq 'export declare function \u{3b1}(' "$TMP_DIR/jueb_${TAG}.d.ts" || { echo "FAIL [dts_escape_brace_${TAG}]" >&2; exit 1; }

        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jude_${TAG}.mjs" "$TMP_DIR/js_export_dedup_escape.sdr"
        node --check "$TMP_DIR/jude_${TAG}.mjs"
        OUT_E3="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; globalThis.reviewNumber = (n) => n; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['α'](1n)));" "$MOD_DIR/jude_${TAG}.mjs")"
        assert_eq "js_export_dedup_escape_${TAG}" "8" "$OUT_E3"

        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jusa_${TAG}.mjs" "$TMP_DIR/js_export_short_a.sdr"
        node --check "$TMP_DIR/jusa_${TAG}.mjs"
        OUT_E4="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['a'](3n)));" "$MOD_DIR/jusa_${TAG}.mjs")"
        assert_eq "js_export_short_a_${TAG}" "7" "$OUT_E4"
        grep -q 'export declare function a(' "$TMP_DIR/jusa_${TAG}.d.ts" || { echo "FAIL [dts_short_a_${TAG}]" >&2; exit 1; }
    done

    # 11. Disjoint namespaces & zero-local-binding exports: `\u0061`, `\u{61}`, and 128 exports past `a0`
    cat > "$TMP_DIR/js_export_esc_ascii.sdr" << 'EOF'
pub extern "\\u0061" def api(n: Int): Int = n + 1
EOF
    cat > "$TMP_DIR/js_export_esc_ascii_brace.sdr" << 'EOF'
pub extern "\\u{61}" def api(n: Int): Int = n + 1
EOF
    "$PYTHON" - "$TMP_DIR/js_wide_exports.sdr" << 'PYEOF'
import sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    for i in range(128):
        f.write(f"pub def api{i}(n: Int): Int = n + {i}\n")
PYEOF
    for mode in "-O0" "-O1" "-O1 --contracts=check" "-O2" "-Oz"; do
        TAG="$(echo "$mode" | tr -cd '[:alnum:]')"
        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jea_${TAG}.mjs" "$TMP_DIR/js_export_esc_ascii.sdr"
        node --check "$TMP_DIR/jea_${TAG}.mjs"
        OUT_EA="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['a'](1n)));" "$MOD_DIR/jea_${TAG}.mjs")"
        assert_eq "js_export_esc_ascii_${TAG}" "2" "$OUT_EA"
        grep -Fq 'export declare function \u0061(' "$TMP_DIR/jea_${TAG}.d.ts" || { echo "FAIL [dts_esc_ascii_${TAG}]" >&2; exit 1; }

        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jeab_${TAG}.mjs" "$TMP_DIR/js_export_esc_ascii_brace.sdr"
        node --check "$TMP_DIR/jeab_${TAG}.mjs"
        OUT_EAB="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); console.log(String(m['a'](1n)));" "$MOD_DIR/jeab_${TAG}.mjs")"
        assert_eq "js_export_esc_ascii_brace_${TAG}" "2" "$OUT_EAB"
        grep -Fq 'export declare function \u{61}(' "$TMP_DIR/jeab_${TAG}.d.ts" || { echo "FAIL [dts_esc_ascii_brace_${TAG}]" >&2; exit 1; }

        # shellcheck disable=SC2086
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js $mode -o "$TMP_DIR/jwide_${TAG}.mjs" "$TMP_DIR/js_wide_exports.sdr"
        node --check "$TMP_DIR/jwide_${TAG}.mjs"
        OUT_WIDE="$(node --input-type=module -e "import { pathToFileURL } from 'node:url'; const m = await import(pathToFileURL(process.argv[1]).href); const names = Object.keys(m).filter(n => n.startsWith('api')); const bad = []; for (const name of names) { const r = m[name](7n); if (r !== 7n + BigInt(name.slice(3))) bad.push([name, String(r)]); } console.log(names.length + ':' + bad.length);" "$MOD_DIR/jwide_${TAG}.mjs")"
        assert_eq "js_wide_128_exports_${TAG}" "128:0" "$OUT_WIDE"
    done

    # 12. WasmGC `-Oz <= -O3` size invariant on tail-recursive multi-kernel module (raw & gzip)
    cat > "$TMP_DIR/wasmgc_oz_tailrec.sdr" << 'EOF'
use std.bytes.{Bytes, ImmBytes, bytesZeroed, bytesSet, bytesFreeze, immBytesLen, immBytesGet}
use std.simd.{U8x16, U32x4, splat, zero, extract, bitmask, anyNonZero, simdU8x16Swizzle, simdU8x16LoNib, simdU8x16Shr4, u8x16FromBytes, u32x4Pack, u32x4Rotr, (==~)}
use std.str.intToStr

data ScanState {
    ssCount: Int,
    ssHash: Int,
    ssFlag: Bool,
}

def mixH(h: Int, v: Int): Int = (h ^ v) * 0x100000001b3

def scanTail(b: ImmBytes, n: Int, i: Int, st: ScanState): ScanState =
    if (i >= n) st
    else {
        let ch = immBytesGet(b, i);
        let nextSt = match ch {
            10 -> ScanState { ssCount: st.ssCount + 1, ssHash: mixH(st.ssHash, i), ssFlag: true },
            44 -> ScanState { ssCount: st.ssCount + 1, ssHash: mixH(st.ssHash, ch), ssFlag: false },
            _ -> ScanState { ..st, ssHash: mixH(st.ssHash, ch) },
        };
        scanTail(b, n, i + 1, nextSt)
    }

def foldVecLoop(k: Int, v: U32x4, acc: Int): Int =
    if (k <= 0) acc ^ extract(v, 0) ^ extract(v, 3)
    else {
        let v1 = u32x4Rotr(v + splat(k), 16) ^ u32x4Rotr(v, 8);
        foldVecLoop(k - 1, v1, mixH(acc, extract(v1, 1)))
    }

def swizzleLoop(k: Int, tbl: U8x16, v: U8x16, acc: Int): Int =
    if (k <= 0) acc
    else {
        let r = simdU8x16Swizzle(tbl, simdU8x16LoNib(v)) & simdU8x16Swizzle(tbl, simdU8x16Shr4(v));
        let hit = if (anyNonZero(r)) bitmask(r ==~ splat(0)) else 0;
        swizzleLoop(k - 1, tbl, v + splat(1), mixH(acc, hit))
    }

def fillBuf(dst: Bytes, i: Int, n: Int): Void =
    if (i >= n) ()
    else {
        let v = if ((i & 7) == 0) 44 else if ((i & 15) == 15) 10 else 65 + (i & 15);
        bytesSet(dst, i, v);
        fillBuf(dst, i + 1, n)
    }

pub def runOzTailRec(): String = {
    let b = bytesZeroed(64);
    fillBuf(b, 0, 64);
    let imm = bytesFreeze(b);
    let st = scanTail(imm, immBytesLen(imm), 0, ScanState { ssCount: 0, ssHash: 1469598103934665603, ssFlag: false });
    let v0 = u32x4Pack(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A);
    let h1 = foldVecLoop(12, v0, st.ssHash);
    let tbl = u8x16FromBytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16);
    let h2 = swizzleLoop(8, tbl, u8x16FromBytes(0, 17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 187, 204, 221, 238, 255), h1);
    intToStr(st.ssCount) + ":" + intToStr(h2)
}

def main(): Void = printLn(runOzTailRec())
EOF
    EXPECT_OZ=""
    for opt in 0 2 3 z; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" --export runOzTailRec -o "$TMP_DIR/oz_tr_o${opt}.wasm" "$TMP_DIR/wasmgc_oz_tailrec.sdr"
        node -e 'const fs=require("fs"); if(!WebAssembly.validate(fs.readFileSync(process.argv[1]))){console.error("INVALID WASM:", process.argv[1]); process.exit(1);}' "$TMP_DIR/oz_tr_o${opt}.wasm"
        OUT_CUR="$(node "$TMP_DIR/oz_tr_o${opt}.mjs")"
        if [ -z "$EXPECT_OZ" ]; then
            EXPECT_OZ="$OUT_CUR"
        else
            assert_eq "wasmgc_oz_tailrec_parity_o${opt}" "$EXPECT_OZ" "$OUT_CUR"
        fi
    done
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -Oz --export runOzTailRec -o "$TMP_DIR/oz_tr_js_oz.mjs" "$TMP_DIR/wasmgc_oz_tailrec.sdr"
    assert_eq "js_oz_tailrec_parity" "$EXPECT_OZ" "$(node "$TMP_DIR/oz_tr_js_oz.mjs")"
    "$PYTHON" - "$TMP_DIR/oz_tr_o3.wasm" "$TMP_DIR/oz_tr_oz.wasm" << 'PYEOF'
import gzip, sys
b3 = open(sys.argv[1], "rb").read()
bz = open(sys.argv[2], "rb").read()
g3 = len(gzip.compress(b3, 9))
gz = len(gzip.compress(bz, 9))
assert len(bz) <= len(b3), f"WasmGC -Oz ({len(bz)} B) must be <= -O3 ({len(b3)} B)"
assert gz <= g3, f"WasmGC -Oz gzip ({gz} B) must be <= -O3 gzip ({g3} B)"
print(f"PASS [wasmgc_oz_le_o3]: -Oz={len(bz)} B ({gz} B gz) <= -O3={len(b3)} B ({g3} B gz)")
PYEOF
    PASS=$((PASS + 1))
fi

echo "All $PASS wasm_js_size_wave12 checks passed!"
