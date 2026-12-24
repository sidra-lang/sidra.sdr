#!/bin/sh
# End-to-end tests for Sidra string interpolation (`f"..."` / `f"""..."""`),
# `std.fmt.Display` single-buffer protocol, compile-time format specifiers,
# multi-backend parity (Native, eval, JS, WasmGC), `sidra fmt`, `sidra lsp`,
# negative instances, shadowing, and incremental cache consistency.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${SIDRA_TEST_PYTHON:-${PYTHON:-}}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

TEST_DIR="$(cd "$(dirname "$0")" && pwd)"
"$PYTHON" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TEST_DIR" << 'PYEOF'
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sidra_bin = os.path.abspath(sys.argv[1])
sidra_rt = os.path.abspath(sys.argv[2])
test_dir = os.path.abspath(sys.argv[3])
sys.path.insert(0, test_dir)
from test_lsp import LspClient as BaseLspClient  # noqa: E402


class LspClient(BaseLspClient):
    def __init__(self, cwd: str) -> None:
        super().__init__(sidra_bin, cwd)

    def __enter__(self) -> "LspClient":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=5)


def run_cmd(args: list[str], cwd: Path, env_extra: dict[str, str] | None = None, stdin_text: str | None = None) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["SIDRA_RUNTIME"] = sidra_rt
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sidra_bin] + args,
        cwd=str(cwd),
        env=env,
        input=stdin_text,
        stdin=None if stdin_text is not None else subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )


def find_pos(src: str, needle: str, occurrence: int = 0) -> tuple[int, int]:
    start = 0
    idx = -1
    for _ in range(occurrence + 1):
        idx = src.find(needle, start)
        assert idx >= 0, f"could not find {needle!r} (occ={occurrence})"
        start = idx + 1
    line = src.count("\n", 0, idx)
    col = idx - (src.rfind("\n", 0, idx) + 1)
    return (line, col)


checks = 0
def ok(msg: str) -> None:
    global checks
    checks += 1
    print(f"  OK [{checks}]: {msg}")


with tempfile.TemporaryDirectory(prefix="sidra_fstring_") as tmp:
    work = Path(tmp)

    # =========================================================================
    # 1. Comprehensive Semantic & Multi-Backend Parity Suite (Native/eval/JS/WasmGC)
    # =========================================================================
    main_sdr = work / "fstring_all.sdr"
    main_src = r'''
use std.bytes.{Bytes, bytesPushStr, bytesPushInt}

data Point { x: Int, y: Int }

instance Display Point {
    def fmt(p, buf) = {
        bytesPushStr(buf, "(");
        bytesPushInt(buf, p.x);
        bytesPushStr(buf, ", ");
        bytesPushInt(buf, p.y);
        bytesPushStr(buf, ")")
    }
}

effect Log {
    def emit(msg: String): String
}

def fmtPair(a, b) = f"({a}, {b})"
def fmtDebug(v) = f"{v:?}"
def fmtHex4(n) = f"{n:04x}"
def fmtFixed2(x) = f"{x:.2}"
def fmtZPad6(x) = f"{x:06}"

def maybeNum(okFlag: Bool): Result Int String =
    if (okFlag) Ok(42) else Err("boom")

def tryInterp(okFlag: Bool): Result String String =
    Ok(f"got={maybeNum(okFlag)?:04}, raw={maybeNum(okFlag)?}")

def (::)(h: a, t: List a): List a = Cons(h, t)

def f(x: Int): Int = x * 2

def main(): Void = {
    // 1. Static, empty, escapes, plain strings unchanged, `f` not reserved
    let plain = "plain {not_interp}";
    let sEmpty = f"";
    let sTriEmpty = f"""""";
    let sStatic = f"hello {{world}}";
    let sBraces = f"{{{{}}}}";
    let sEsc = f"a\tb\nc\"d\\e";
    let sMulti = f"""line1 "q" ""qq""
line2 {1 + 2}
end "tail"""" ;
    let sId = "identity";
    let sDirect = f"{sId}";
    let fVal = f(21);
    printLn(f"1:{plain}|{sEmpty}|{sTriEmpty}|{sStatic}|{sBraces}|{sDirect}|{fVal}");
    printLn(f"1b:{sEsc}");
    printLn(f"1c:{sMulti}");

    // 2. All 7 built-in Display primitives
    let i64v: Int = -1234567890123;
    let i32v: Int32 = -42i32;
    let f64v: Float = 2.5;
    let f32v: Float32 = 1.25f32;
    let bv: Bool = true;
    let bv2: Bool = false;
    let cv: Char = 'Z';
    printLn(f"2:{sId}|{i64v}|{i32v}|{f64v}|{f32v}|{bv}|{bv2}|{cv}");

    // 3. Complex nested expressions: strings, nested f-strings, char '}', comments, records, blocks, cons `::`
    let p = Point { x: 3, y: 4 };
    let nested = f"outer {f"inner {7:03}"} { "a}b" } {'}'} { /* } */ 10 + 5 }";
    let recMatch = match f"{Point { x: 9, y: 8 }}" {
        "(9, 8)" -> "matched",
        other -> "bad:" + other,
    };
    let blk = f"{ { let a = 3; a * 7 } }:{ { let b = 5; b + 4 }:04}";
    let consDbg = f"{1 :: [2, 3]:?}";
    printLn(f"3:{p}|{nested}|{recMatch}|{blk}|{consDbg}");

    // 4. Evaluation order (strict left-to-right) + algebraic effect + `?`
    let counter = cell 0;
    let tick = () -> {
        let v = @counter + 1;
        counter <- v;
        v
    };
    let order = f"{tick()}-{tick()}-{tick()}";
    let effRes = match {
        f"eff={Log.emit("hi")}:{Log.emit("ok")}"
    } {
        v -> v,
        effect Log.emit(m) -> resume("[" + m + "]"),
    };
    let tr1 = match tryInterp(true) { Ok(s) -> s, Err(e) -> "ERR:" + e };
    let tr2 = match tryInterp(false) { Ok(s) -> s, Err(e) -> "ERR:" + e };
    printLn(f"4:{order}|{effRes}|{tr1}|{tr2}");

    // 5. Polymorphic inference & local lambda inference
    let locLam = x -> f"{x:.2}";
    printLn(f"5:{fmtPair(p, 99)}|{fmtPair("k", true)}|{fmtDebug(Some(7))}|{fmtHex4(255)}|{fmtHex4(15i32)}|{fmtFixed2(3.14159)}|{fmtFixed2(2.5f32)}|{fmtZPad6(42)}|{fmtZPad6(3.5)}|{locLam(1.236)}");

    // 6. Debug `{:?}` via auto-loaded `std.show`
    let optSome: Option Int = Some(10);
    let optNone: Option Int = None;
    let resOk: Result String Int = Ok("yes");
    let resErr: Result String Int = Err(5);
    let xs: List Int = [1, 2, 3];
    let pair = (1, false);
    printLn(f"6:{optSome:?}|{optNone:?}|{resOk:?}|{resErr:?}|{xs:?}|{pair:?}");

    // 7. Float precision `{:.N}` (rounding, carry, tiny, huge, negative zero, NaN/inf, f32)
    let negZero = -0.0;
    let infV = 1.0 / 0.0;
    let negInfV = -1.0 / 0.0;
    let nanV = 0.0 / 0.0;
    printLn(f"7a:{3.14159:.2}|{9.999:.2}|{3.14159:.0}|{2.5:.0}|{3.5:.0}|{0.009:.2}|{0.99:.0}|{1.5e-5:.6}");
    printLn(f"7b:{negZero:.2}|{1.0e20:.2}|{3.14159f32:.2}|{infV:.2}|{negInfV:.2}|{nanV:.2}|{infV:06.2}");

    // 8. Integer radix `x`/`X`/`b`/`o`/`d` (0, positive, negative, i32, INT64_MIN)
    let minI64 = 1 << 63;
    printLn(f"8a:{0:x}|{255:x}|{255:X}|{-255:x}|{-255:X}|{42i32:x}|{5:b}|{-5:b}|{64:o}|{-64:o}|{123:d}");
    printLn(f"8b:{minI64:x}|{minI64:o}|{minI64:d}");

    // 9. Zero-padding, width, alignment (`<`, `>`, `^`), custom fill, UTF-8 width, combined specs
    let hi = "hi";
    let utf = "你好";
    printLn(f"9a:{42:04}|{-42:04}|{255:04x}|{-255:05X}|{5:08b}|{3.14:06.2}|{-3.14:07.2}");
    printLn(f"9b:[{hi:>6}]|[{hi:<6}]|[{hi:^6}]|[{hi:^5}]|[{"hello":>3}]|[{hi:5}]|[{42:5}]");
    printLn(f"9c:[{hi:0>5}]|[{hi:_<5}]|[{hi:*^6}]|[{3.14159:>8.2}]|[{255:>6x}]|[{Some(1):>10?}]|[{utf:>4}]")
}
'''
    main_sdr.write_text(main_src, encoding="utf-8")

    # 1a. sidra check
    r_chk = run_cmd(["check", "--no-project", str(main_sdr)], work)
    assert r_chk.returncode == 0, f"sidra check failed:\n{r_chk.stdout}\n{r_chk.stderr}"
    ok("sidra check passed on full f-string program")

    # 1b. Native build & run
    nat_bin = work / "fstring_all"
    r_nat = run_cmd(["--no-project", "-o", str(nat_bin), str(main_sdr)], work)
    assert r_nat.returncode == 0, f"native compile failed:\n{r_nat.stdout}\n{r_nat.stderr}"
    r_nat_run = subprocess.run([str(nat_bin)], capture_output=True, text=True, check=True)
    nat_out = r_nat_run.stdout

    expected_lines = [
        '1:plain {not_interp}|||hello {world}|{{}}|identity|42',
        '1b:a\tb',
        'c"d\\e',
        '1c:line1 "q" ""qq""',
        'line2 3',
        'end "tail"',
        '2:identity|-1234567890123|-42|2.5|1.25|true|false|Z',
        '3:(3, 4)|outer inner 007 a}b } 15|matched|21:0009|[1, 2, 3]',
        '4:1-2-3|eff=[hi]:[ok]|got=0042, raw=42|ERR:boom',
        '5:((3, 4), 99)|(k, true)|Some(7)|00ff|000f|3.14|2.50|000042|0003.5|1.24',
        '6:Some(10)|None|Ok(yes)|Err(5)|[1, 2, 3]|(1, false)',
        '7a:3.14|10.00|3|2|4|0.01|1|0.000015',
        '7b:-0.00|100000000000000000000.00|3.14|inf|-inf|NaN|   inf',
        '8a:0|ff|FF|-ff|-FF|2a|101|-101|100|-100|123',
        '8b:-8000000000000000|-1000000000000000000000|-9223372036854775808',
        '9a:0042|-042|00ff|-00FF|00000101|003.14|-003.14',
        '9b:[    hi]|[hi    ]|[  hi  ]|[ hi  ]|[hello]|[hi   ]|[   42]',
        '9c:[000hi]|[hi___]|[**hi**]|[    3.14]|[    ff]|[   Some(1)]|[  你好]',
    ]
    expected_out = "\n".join(expected_lines) + "\n"
    assert nat_out == expected_out, f"Native output mismatch:\nGOT:\n{nat_out}\nEXPECTED:\n{expected_out}"
    ok("Native output matches expected byte-for-byte")

    # 1c. Core IR interpreter (`sidra eval -`)
    r_eval = run_cmd(["eval", "--no-project", "-"], work, stdin_text=main_src)
    assert r_eval.returncode == 0, f"sidra eval failed:\n{r_eval.stdout}\n{r_eval.stderr}"
    assert r_eval.stdout == expected_out, f"sidra eval mismatch:\nGOT:\n{r_eval.stdout}\nEXPECTED:\n{expected_out}"
    ok("sidra eval (Core interpreter) matches Native byte-for-byte")

    # 1d. JS backend (`--target js`) + WasmGC backend (`--target wasm-gc`)
    node_bin = shutil.which("node")
    if node_bin:
        js_out_file = work / "fstring_all.mjs"
        r_js = run_cmd(["--no-project", "--target", "js", "-o", str(js_out_file), str(main_sdr)], work)
        assert r_js.returncode == 0, f"JS compile failed:\n{r_js.stdout}\n{r_js.stderr}"
        r_js_run = subprocess.run([node_bin, str(js_out_file)], capture_output=True, text=True, check=True)
        assert r_js_run.stdout == expected_out, f"JS output mismatch:\nGOT:\n{r_js_run.stdout}\nEXPECTED:\n{expected_out}"
        ok("JS backend matches Native byte-for-byte")

        wgc_wasm = work / "fstring_all_wgc.wasm"
        wgc_mjs = work / "fstring_all_wgc.mjs"
        r_wgc = run_cmd(["--no-project", "--target", "wasm-gc", "-o", str(wgc_wasm), str(main_sdr)], work)
        assert r_wgc.returncode == 0, f"WasmGC compile failed:\n{r_wgc.stdout}\n{r_wgc.stderr}"
        r_wgc_run = subprocess.run([node_bin, str(wgc_mjs)], capture_output=True, text=True, check=True)
        assert r_wgc_run.stdout == expected_out, f"WasmGC output mismatch:\nGOT:\n{r_wgc_run.stdout}\nEXPECTED:\n{expected_out}"
        ok("WasmGC backend matches Native byte-for-byte")

    # =========================================================================
    # 2. Zero-Allocation Desugaring IR Verification (Static & Identity String)
    # =========================================================================
    ir_sdr = work / "fstring_zero_alloc.sdr"
    ir_sdr.write_text('''
pub def staticOnly(): String = f"hello {{world}}"
pub def singleStr(s: String): String = f"{s}"
def main(): Void = {
    printLn(staticOnly());
    printLn(singleStr("ok"))
}
''', encoding="utf-8")
    ir_ll = work / "fstring_zero_alloc.ll"
    r_ir = run_cmd(["--no-project", "-e", "-o", str(ir_ll), str(ir_sdr)], work)
    assert r_ir.returncode == 0, f"emit IR failed:\n{r_ir.stderr}"
    ir_text = ir_ll.read_text(encoding="utf-8")
    assert "bytesWithCap" not in ir_text, f"staticOnly / singleStr should not allocate Bytes:\n{ir_text}"
    ok("Static f-string & single-String f\"{s}\" lower with zero Bytes allocation")

    # =========================================================================
    # 3. Compile-Time Error Diagnostics (Lexer, Parser, Type & Spec Checks)
    # =========================================================================
    neg_cases = [
        ("unterminated_fstr", 'def s: String = f"hello', "unterminated interpolated string"),
        ("unterminated_triple", 'def s: String = f"""hello', "unterminated interpolated string"),
        ("unclosed_brace_eof", 'def main(): Void = { let s = f"hello {1 + 2', "unclosed '{'"),
        ("unclosed_brace_quote", 'def main(): Void = { let s = f"hello {1 + 2"; printLn(s) }', "unclosed '{'"),
        ("isolated_rbrace", 'def main(): Void = { let s = f"hello } world"; printLn(s) }', "unmatched '}'"),
        ("backslash_brace", r'def main(): Void = { let s = f"hello \{x\}"; printLn(s) }', "use '{{' or '}}'"),
        ("empty_interp", 'def main(): Void = { let s = f"a{}b"; printLn(s) }', "empty interpolation"),
        ("empty_interp_spec", 'def main(): Void = { let s = f"a{:04}b"; printLn(s) }', "empty interpolation"),
        ("empty_spec", 'def main(): Void = { let x = 1; let s = f"{x:}"; printLn(s) }', "empty format specifier"),
        ("unknown_spec", 'def main(): Void = { let x = 1; let s = f"{x:zzz}"; printLn(s) }', "invalid format specifier"),
        ("bad_prec_empty", 'def main(): Void = { let x = 1.5; let s = f"{x:.}"; printLn(s) }', "expected decimal precision"),
        ("bad_prec_alpha", 'def main(): Void = { let x = 1.5; let s = f"{x:.abc}"; printLn(s) }', "expected decimal precision"),
        ("bad_prec_range", 'def main(): Void = { let x = 1.5; let s = f"{x:.150}"; printLn(s) }', "between 0 and 100"),
        ("align_no_width", 'def main(): Void = { let s = f"{"hi":>}"; printLn(s) }', "requires a positive width"),
        ("align_plus_zeropad", 'def main(): Void = { let n = 5; let s = f"{n:>04}"; printLn(s) }', "cannot combine alignment with leading '0'"),
        ("prec_plus_hex", 'def main(): Void = { let x = 1.5; let s = f"{x:.2x}"; printLn(s) }', "cannot combine float precision"),
        ("zeropad_plus_debug", 'def main(): Void = { let x = 5; let s = f"{x:04?}"; printLn(s) }', "cannot combine zero-padding"),
        ("type_err_int_prec", 'def main(): Void = { let n: Int = 42; let s = f"{n:.2}"; printLn(s) }', "requires Float or Float32"),
        ("type_err_intlit_prec", 'def main(): Void = { let s = f"{42:.2}"; printLn(s) }', "FmtFloat"),
        ("type_err_str_prec", 'def main(): Void = { let s = f"{"hi":.2}"; printLn(s) }', "requires Float or Float32"),
        ("type_err_str_hex", 'def main(): Void = { let s = f"{"hi":x}"; printLn(s) }', "requires Int or Int32"),
        ("type_err_float_hex", 'def main(): Void = { let x: Float = 3.14; let s = f"{x:x}"; printLn(s) }', "requires Int or Int32"),
        ("type_err_str_zeropad", 'def main(): Void = { let s = f"{"hi":04}"; printLn(s) }', "zero-padding format specifier requires a numeric type"),
        ("neg_instance_display", 'data Secret(Int)\ninstance !Display Secret\ndef main(): Void = { let s = f"{Secret(1)}"; printLn(s) }', "Display"),
        ("missing_display", 'data OpaqueBox(Int)\ndef main(): Void = { let s = f"{OpaqueBox(1)}"; printLn(s) }', "Display"),
        ("poly_call_err_hex", 'def polyHex(x: a): String = f"{x:x}"\ndef main(): Void = { let _ = polyHex("hi"); () }', "FmtInt"),
        ("contract_purity_interp", 'def foo(x: Int): Int\n    requires f"{x}" == "1"\n= x\ndef main(): Void = ()', "Purity error"),
    ]
    for name, src_code, expected_substr in neg_cases:
        nf = work / f"neg_{name}.sdr"
        nf.write_text(src_code + "\n", encoding="utf-8")
        r = run_cmd(["check", "--no-project", str(nf)], work)
        combined = r.stdout + "\n" + r.stderr
        assert r.returncode != 0, f"expected compile error for {name}, but succeeded"
        assert expected_substr in combined, f"[{name}] expected {expected_substr!r} in:\n{combined}"
        assert "at byte " not in combined, f"[{name}] raw 'at byte' error leaked:\n{combined}"
    ok(f"All {len(neg_cases)} compile-time error diagnostics verified (1D span format, zero runtime panics)")

    # =========================================================================
    # 4. Compiler Invariants: Shadowing, Instance Order, Parallel & .sdri Cache
    # =========================================================================
    # 4a. Explicit FmtInt / FmtFloat / FmtZeroPad constrained polymorphic signatures + User shadowing
    explicit_sdr = work / "explicit_fmt_constraints.sdr"
    explicit_sdr.write_text('''
use std.fmt.{FmtInt, FmtFloat, FmtZeroPad}
def (FmtInt a) => myHex(n: a): String = f"{n:04x}"
def (FmtFloat a) => myFixed(x: a): String = f"{x:.2}"
def (FmtZeroPad a) => myPad(x: a): String = f"{x:06}"
def main(): Void = printLn(f"{myHex(15i32)}|{myFixed(3.14159)}|{myPad(42)}")
''', encoding="utf-8")
    r_exp = run_cmd(["run", "--no-project", str(explicit_sdr)], work)
    assert r_exp.returncode == 0 and r_exp.stdout.strip() == "000f|3.14|000042", f"explicit constraint test failed:\n{r_exp.stdout}\n{r_exp.stderr}"
    ok("Explicit FmtInt/FmtFloat/FmtZeroPad constrained polymorphic signatures verified")

    # 4b. User shadowing `Display` / `fmt` must not break `f"{42}"`
    shadow_sdr = work / "shadow_display.sdr"
    shadow_sdr.write_text('''
data Display(Int)
def fmt(x: Int): Int = x + 1
def main(): Void = {
    let d = Display(fmt(41));
    match d { Display(n) -> printLn(f"val={n}") }
}
''', encoding="utf-8")
    r_sh = run_cmd(["run", "--no-project", str(shadow_sdr)], work)
    assert r_sh.returncode == 0 and r_sh.stdout.strip() == "val=42", f"shadowing test failed:\n{r_sh.stdout}\n{r_sh.stderr}"
    ok("User-defined shadowing of Display/fmt does not break f-strings")

    # 4b. Instance declaration order independence + JOBS=1 vs JOBS=4 determinism
    ord_a = work / "ord_a.sdr"
    ord_b = work / "ord_b.sdr"
    ord_a.write_text('''
use std.bytes.{bytesPushStr, bytesPushInt}
data A(Int)
data B(Int)
instance Display A { def fmt(v, b) = match v { A(n) -> { bytesPushStr(b, "A:"); bytesPushInt(b, n) } } }
instance Display B { def fmt(v, b) = match v { B(n) -> { bytesPushStr(b, "B:"); bytesPushInt(b, n) } } }
def main(): Void = printLn(f"{A(1)}-{B(2)}")
''', encoding="utf-8")
    ord_b.write_text('''
use std.bytes.{bytesPushStr, bytesPushInt}
data A(Int)
data B(Int)
instance Display B { def fmt(v, b) = match v { B(n) -> { bytesPushStr(b, "B:"); bytesPushInt(b, n) } } }
instance Display A { def fmt(v, b) = match v { A(n) -> { bytesPushStr(b, "A:"); bytesPushInt(b, n) } } }
def main(): Void = printLn(f"{A(1)}-{B(2)}")
''', encoding="utf-8")
    ra = run_cmd(["run", "--no-project", str(ord_a)], work, {"SIDRA_JOBS": "1"})
    rb = run_cmd(["run", "--no-project", str(ord_b)], work, {"SIDRA_JOBS": "4"})
    assert ra.returncode == 0 and rb.returncode == 0 and ra.stdout == rb.stdout == "A:1-B:2\n", f"order/jobs mismatch: {ra.stdout!r} vs {rb.stdout!r}"
    ok("Instance order independence & SIDRA_JOBS=1 vs 4 consistency verified")

    # 4c. Multi-module incremental cache (.sdri) hit & invalidation on Display change
    proj = work / "inc_proj"
    (proj / "src").mkdir(parents=True)
    (proj / "sidra.toml").write_text('name = "inc_proj"\nversion = "0.1.0"\n', encoding="utf-8")
    (proj / "src" / "types.sdr").write_text('''
use std.bytes.{bytesPushStr, bytesPushInt}
pub data Tag(Int)
instance Display Tag {
    def fmt(t, buf) = match t { Tag(n) -> { bytesPushStr(buf, "v1#"); bytesPushInt(buf, n) } }
}
''', encoding="utf-8")
    (proj / "src" / "main.sdr").write_text('''
use types.Tag
def main(): Void = printLn(f"tag={Tag(7)}")
''', encoding="utf-8")
    r_b1 = run_cmd(["run"], proj)
    assert r_b1.returncode == 0 and r_b1.stdout.strip() == "tag=v1#7", f"inc v1 failed:\n{r_b1.stdout}\n{r_b1.stderr}"
    # Warm cache hit
    r_b2 = run_cmd(["run"], proj)
    assert r_b2.returncode == 0 and r_b2.stdout.strip() == "tag=v1#7", f"inc v1 warm failed:\n{r_b2.stdout}\n{r_b2.stderr}"
    # Modify Display instance in types.sdr -> must invalidate main.sdr's cache!
    (proj / "src" / "types.sdr").write_text('''
use std.bytes.{bytesPushStr, bytesPushInt}
pub data Tag(Int)
instance Display Tag {
    def fmt(t, buf) = match t { Tag(n) -> { bytesPushStr(buf, "v2#"); bytesPushInt(buf, n) } }
}
''', encoding="utf-8")
    r_b3 = run_cmd(["run"], proj)
    assert r_b3.returncode == 0 and r_b3.stdout.strip() == "tag=v2#7", f"inc v2 invalidation failed:\n{r_b3.stdout}\n{r_b3.stderr}"
    ok("Cross-module incremental cache hit & Display instance invalidation verified")

    # =========================================================================
    # 5. `sidra fmt` Formatting & Idempotency
    # =========================================================================
    fmt_sdr = work / "fmt_test.sdr"
    fmt_in = '''def demo(a: Int, b: Int, s: String): String = {
    let x = f"val={a+b*2:04}, neg={-a}, blk={ { let t=1; t+2 } }, nested={f"in {a+1:>4}"}";
    let m = f"""hello "world"
next {a+b}""";
    x + m + f"{s:>10}"
}
'''
    fmt_sdr.write_text(fmt_in, encoding="utf-8")
    r_fmt1 = run_cmd(["fmt", "--stdout", str(fmt_sdr)], work)
    assert r_fmt1.returncode == 0, f"sidra fmt failed:\n{r_fmt1.stderr}"
    formatted1 = r_fmt1.stdout
    assert 'f"val={a + b * 2:04}, neg={-a}, blk={ { let t = 1; t + 2 }}, nested={f"in {a + 1:>4}"}"' in formatted1, f"unexpected fmt output:\n{formatted1}"
    assert 'f"""hello "world"\nnext {a + b}"""' in formatted1, f"multiline f-string mangled:\n{formatted1}"
    assert 'f"{s:>10}"' in formatted1, f"width spec mangled:\n{formatted1}"
    # Idempotency check
    fmt_sdr.write_text(formatted1, encoding="utf-8")
    r_fmt2 = run_cmd(["fmt", "--stdout", str(fmt_sdr)], work)
    assert r_fmt2.returncode == 0 and r_fmt2.stdout == formatted1, f"sidra fmt not idempotent:\n1:\n{formatted1}\n2:\n{r_fmt2.stdout}"
    ok("sidra fmt normalizes f-strings/f\"\"\"...\"\"\" & inner {expr} idempotently")

    # =========================================================================
    # 6. `sidra lsp`: Hover, Go-to-Def, References, Rename, Inlay Hints
    # =========================================================================
    lsp_dir = work / "lsp_proj"
    lsp_dir.mkdir()
    lsp_file = lsp_dir / "main.sdr"
    lsp_src = '''def helper(val: Int): Int = val + 1

def main(): Void = {
    let count = 41;
    let hello = 99;
    let msg = f"hello {helper(count):04} and {count}";
    printLn(msg)
}
'''
    lsp_file.write_text(lsp_src, encoding="utf-8")
    lsp_uri = lsp_file.as_uri()

    with LspClient(str(lsp_dir)) as client:
        client.request("initialize", {"processId": None, "rootUri": lsp_dir.as_uri(), "capabilities": {}})
        client.notify_raw("initialized", {})
        client.notify_raw("textDocument/didOpen", {
            "textDocument": {"uri": lsp_uri, "languageId": "sidra", "version": 1, "text": lsp_src}
        })
        client.sync()

        # 6a. Hover on `{count}` inside f-string -> `count: Int`
        l_cnt, c_cnt = find_pos(lsp_src, "count):04")
        hov_cnt = client.request("textDocument/hover", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_cnt, "character": c_cnt + 1},
        }).get("result")
        assert hov_cnt and "Int" in hov_cnt["contents"]["value"], f"expected Int hover on count, got: {hov_cnt}"

        # 6b. Hover on static text word `hello` inside f-string -> `String` (NOT local var `hello: Int`!)
        l_lit, c_lit = find_pos(lsp_src, '"hello {')
        hov_lit = client.request("textDocument/hover", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_lit, "character": c_lit + 2},
        }).get("result")
        assert hov_lit and "String" in hov_lit["contents"]["value"] and "hello:" not in hov_lit["contents"]["value"], (
            f"static text hover should show String (not local hello: Int), got: {hov_lit}"
        )

        # 6c. Go-to-definition on `helper` inside `{helper(count):04}` -> jumps to line 0
        l_hlp, c_hlp = find_pos(lsp_src, "helper(count)")
        def_hlp = client.request("textDocument/definition", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_hlp, "character": c_hlp + 1},
        }).get("result")
        assert def_hlp, f"expected definition for helper inside f-string, got: {def_hlp}"
        def_loc = def_hlp[0] if isinstance(def_hlp, list) else def_hlp
        assert def_loc["range"]["start"]["line"] == 0, f"expected helper def at line 0, got: {def_loc}"

        # 6d. Find references on `count` -> declaration + BOTH uses inside f-string (3 total)
        l_decl, c_decl = find_pos(lsp_src, "count = 41")
        refs = client.request("textDocument/references", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_decl, "character": c_decl + 1},
            "context": {"includeDeclaration": True},
        }).get("result")
        assert refs and len(refs) == 3, f"expected 3 references to count (decl + 2 inside f-string), got: {refs}"

        # 6e. Rename `count` -> `total` updates decl + both uses inside f-string
        ren = client.request("textDocument/rename", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_cnt, "character": c_cnt + 1},
            "newName": "total",
        }).get("result")
        assert ren and "changes" in ren and len(ren["changes"][lsp_uri]) == 3, f"expected 3 rename edits, got: {ren}"

        # 6f. Inlay hints cover document cleanly (e.g. `let count`, `let msg`, and inside f-string call)
        hints = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": lsp_uri},
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": 8, "character": 0},
            },
        }).get("result")
        assert isinstance(hints, list) and len(hints) >= 1, f"expected inlay hints, got: {hints}"

        client.request("shutdown", {})
        client.notify_raw("exit", {})
    ok("sidra lsp hover, goto-def, references, rename, and inlay hints verified inside f-strings")

print(f"PASS [fstring_interp]: all {checks} checks passed!")
PYEOF
