#!/bin/sh
# End-to-end regression suite for orthogonal `ToStr` (prelude natural text) vs `Show` (unambiguous Debug).
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_tostr_show.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        printf 'FAIL [%s]:\n  expected: %s\n  actual:   %s\n' "$name" "$expected" "$actual" >&2
        exit 1
    fi
}

run_all_backends() {
    name="$1"
    src="$2"
    expected="$3"

    "$SIDRA_BIN" check --no-project "$src" >/dev/null
    "$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/${name}${EXE_EXT}" "$src"
    assert_eq "${name}_native" "$expected" "$("$TMP_DIR/${name}${EXE_EXT}")"

    eval_out="$("$SIDRA_BIN" eval --no-project - < "$src")"
    assert_eq "${name}_eval" "$expected" "$eval_out"

    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --no-project --target js -o "$TMP_DIR/${name}_js.mjs" "$src"
        assert_eq "${name}_js" "$expected" "$(node "$TMP_DIR/${name}_js.mjs")"

        "$SIDRA_BIN" --no-project --target wasm-gc -o "$TMP_DIR/${name}_wgc.wasm" "$src"
        assert_eq "${name}_wasmgc" "$expected" "$(node "$TMP_DIR/${name}_wgc.mjs")"
    fi
}

# 1. Prelude `ToStr` / `toStr` without ANY `use` import (all 7 scalars, NUL char, polymorphic, custom instance)
cat > "$TMP_DIR/tostr_prelude.sdr" << 'EOF'
data UserId { id: Int }

instance ToStr UserId {
    def toStr(u) = "user-" + toStr(u.id)
}

def (ToStr a) => tag(label: String, x: a): String = label + "=" + toStr(x)

def main(): Void = {
    let i32v: Int32 = -42i32;
    let f32v: Float32 = 1.5f32;
    let nulS = toStr(intToChar(0));
    let nlS = toStr('\n');
    let qS = toStr('"');
    let sqS = toStr('\'');
    let bsS = toStr('\\');
    let rawS = toStr("hello \"world\" 你好");
    printLn(
        toStr(0) + "|" + toStr(-1234567890123) + "|" + toStr(i32v) + "|"
        + toStr(3.5) + "|" + toStr(f32v) + "|"
        + toStr(true) + "," + toStr(false) + "|"
        + rawS + "|"
        + toStr('A') + "," + qS + "," + sqS + "," + bsS + "|"
        + toStr(strLen(nulS)) + ":" + toStr(strByteAt(nulS, 0)) + ","
        + toStr(strLen(nlS)) + ":" + toStr(strByteAt(nlS, 0)) + "|"
        + tag("u", UserId { id: 7 }) + "|" + tag("n", 99)
    )
}
EOF
EXP_PRELUDE='0|-1234567890123|-42|3.5|1.5|true,false|hello "world" 你好|A,",'\'',\|1:0,1:10|u=user-7|n=99'
run_all_backends "tostr_prelude" "$TMP_DIR/tostr_prelude.sdr" "$EXP_PRELUDE"

# 2. Unambiguous Debug `Show` (`String`, `Char`, escapes, control bytes, UTF-8, nested containers, `{:?}` vs `{}`)
cat > "$TMP_DIR/show_debug.sdr" << 'EOF'
use std.show.{Show, show}
use std.vec.{Vec, vecNew, vecPush}
use std.bytes.{bytesNew, bytesPushByte, bytesPushStr, bytesToString}

def makeCtrlStr(): String = {
    let b = bytesNew();
    bytesPushStr(b, "a\"b\\c\nd\re\tf");
    bytesPushByte(b, 0);
    bytesPushByte(b, 1);
    bytesPushByte(b, 27);
    bytesPushByte(b, 31);
    bytesPushByte(b, 127);
    bytesPushStr(b, "'你好");
    bytesToString(b)
}

def main(): Void = {
    let s42 = show("42");
    let i42 = show(42);
    let disambigScalar = if (s42 != i42) "1" else "0";

    let listA = show(["a, b", "c"]);
    let listB = show(["a", "b", "c"]);
    let disambigList = if (listA != listB) "1" else "0";

    let ctrlShown = show(makeCtrlStr());

    let chars =
        show('a') + "|" + show('\0') + "|" + show('\n') + "|" + show('\r') + "|"
        + show('\t') + "|" + show('\\') + "|" + show('\'') + "|" + show('"') + "|"
        + show(intToChar(1)) + "|" + show(intToChar(127)) + "|" + show(intToChar(255));

    let v: Vec String = vecNew();
    vecPush(v, "x, y");
    vecPush(v, "z\"w");

    let optS: Option String = Some("hi");
    let resOk: Result String String = Ok("a\nb");
    let resErr: Result String String = Err("bad\"err");

    let nested = show(optS) + "|" + show(resOk) + "|" + show(resErr) + "|" + show(v) + "|" + show((1, "ok")) + "|" + show(('a', '\0'));
    let interp = f"{42}|{"42"}|{"42":?}|{optS:?}|{['a', '\0']:?}";

    printLn(
        disambigScalar + disambigList + "|" + show("") + "|" + s42 + "|" + i42 + "|"
        + listA + "|" + listB + "|" + ctrlShown + "|"
        + chars + "|" + nested + "|" + interp
    )
}
EOF
EXP_SHOW='11|""|"42"|42|["a, b", "c"]|["a", "b", "c"]|"a\"b\\c\nd\re\tf\0\x01\x1b\x1f\x7f'\''你好"|'\''a'\''|'\''\0'\''|'\''\n'\''|'\''\r'\''|'\''\t'\''|'\''\\'\''|'\''\'\'''\''|'\''"'\''|'\''\x01'\''|'\''\x7f'\''|'\''\xff'\''|Some("hi")|Ok("a\nb")|Err("bad\"err")|["x, y", "z\"w"]|(1, "ok")|('\''a'\'', '\''\0'\'')|42|42|"42"|Some("hi")|['\''a'\'', '\''\0'\'']'
run_all_backends "show_debug" "$TMP_DIR/show_debug.sdr" "$EXP_SHOW"

# 3. Negative compile-fail tests: containers, tuples, and Void MUST NOT implement `ToStr`
check_tostr_rejected() {
    case_name="$1"
    expr="$2"
    f="$TMP_DIR/neg_tostr_${case_name}.sdr"
    cat > "$f" << EOF
use std.vec.{Vec, vecNew}
def main(): Void = {
    let v: Vec Int = vecNew();
    let _ = v;
    printLn(toStr(${expr}))
}
EOF
    if "$SIDRA_BIN" check --no-project "$f" >/dev/null 2>&1; then
        echo "FAIL [neg_tostr_${case_name}]: expected compile error for toStr(${expr})" >&2
        exit 1
    fi
}

check_tostr_rejected "option" 'Some(1)'
check_tostr_rejected "result_ok" '(Ok(1): Result Int String)'
check_tostr_rejected "result_err" '(Err("e"): Result Int String)'
check_tostr_rejected "list" '[1, 2, 3]'
check_tostr_rejected "vec" 'v'
check_tostr_rejected "tuple" '(1, "a")'
check_tostr_rejected "void" '()'

# 4. User-defined shadowing & explicit `use std.fmt.{ToStr, toStr}` + order independence
cat > "$TMP_DIR/tostr_shadow_fn.sdr" << 'EOF'
use std.str.intToStr
def toStr(x: Int): String = "shadow:" + intToStr(x)
def main(): Void = printLn(toStr(42))
EOF
run_all_backends "tostr_shadow_fn" "$TMP_DIR/tostr_shadow_fn.sdr" "shadow:42"

cat > "$TMP_DIR/tostr_shadow_local.sdr" << 'EOF'
def main(): Void = {
    let toStr = (x: String) -> "local:" + x;
    printLn(toStr("ok"))
}
EOF
run_all_backends "tostr_shadow_local" "$TMP_DIR/tostr_shadow_local.sdr" "local:ok"

cat > "$TMP_DIR/tostr_shadow_concept.sdr" << 'EOF'
concept ToStr a {
    def toStr(x: a): String
}
data Custom { n: Int }
instance ToStr Custom {
    def toStr(_) = "user_concept"
}
def main(): Void = printLn(toStr(Custom { n: 1 }))
EOF
run_all_backends "tostr_shadow_concept" "$TMP_DIR/tostr_shadow_concept.sdr" "user_concept"

cat > "$TMP_DIR/tostr_order_a.sdr" << 'EOF'
use std.fmt.{ToStr, toStr}
data A { x: Int }
data B { y: String }
instance ToStr A { def toStr(a) = "A:" + toStr(a.x) }
instance ToStr B { def toStr(b) = "B:" + b.y }
def main(): Void = printLn(toStr(A { x: 1 }) + "|" + toStr(B { y: "hi" }))
EOF
cat > "$TMP_DIR/tostr_order_b.sdr" << 'EOF'
use std.fmt.{ToStr, toStr}
data B { y: String }
data A { x: Int }
instance ToStr B { def toStr(b) = "B:" + b.y }
instance ToStr A { def toStr(a) = "A:" + toStr(a.x) }
def main(): Void = printLn(toStr(A { x: 1 }) + "|" + toStr(B { y: "hi" }))
EOF
run_all_backends "tostr_order_a" "$TMP_DIR/tostr_order_a.sdr" "A:1|B:hi"
run_all_backends "tostr_order_b" "$TMP_DIR/tostr_order_b.sdr" "A:1|B:hi"

# 5. Deprecated std.str compatibility wrappers still work & doc comments reflect deprecation
cat > "$TMP_DIR/str_compat.sdr" << 'EOF'
use std.str.{intToStr, i32ToStr, floatToStr, boolToStr}
def main(): Void = {
    let ok =
        intToStr(-7) == toStr(-7)
        && i32ToStr(9i32) == toStr(9i32)
        && floatToStr(2.5) == toStr(2.5)
        && boolToStr(true) == toStr(true)
        && boolToStr(false) == toStr(false);
    printLn(if (ok) "compat_ok" else "compat_bad")
}
EOF
run_all_backends "str_compat" "$TMP_DIR/str_compat.sdr" "compat_ok"

DOC_STR="$("$SIDRA_BIN" doc std.str)"
if ! printf '%s' "$DOC_STR" | grep -q 'Deprecated: use `toStr` instead'; then
    echo "FAIL [doc_str_deprecated]: expected deprecation note in sidra doc std.str" >&2
    exit 1
fi
DOC_FMT="$("$SIDRA_BIN" doc std.fmt)"
if ! printf '%s' "$DOC_FMT" | grep -q 'pub concept ToStr a'; then
    echo "FAIL [doc_fmt_tostr]: expected pub concept ToStr a in sidra doc std.fmt" >&2
    exit 1
fi

# 6. Concurrency (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`) and incremental `.sdri` cache consistency
SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/tostr_prelude.sdr" >/dev/null
SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project "$TMP_DIR/tostr_prelude.sdr" >/dev/null
SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project "$TMP_DIR/show_debug.sdr" >/dev/null

echo "PASS [tostr_show_split]: all ToStr prelude & Show debug tests passed"
