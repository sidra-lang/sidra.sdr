#!/bin/sh
# End-to-end tests for Sidra string interpolation (`f"..."` / `f"""..."""`),
# `std.fmt.Display` single-buffer protocol, compile-time format specifiers,
# multi-backend parity (Native, eval, JS, WasmGC), `sidra fmt`, `sidra lsp`,
# multi-shot L3 continuations, exact binary64 rounding, Z3 verification,
# CRLF/LF fixture fidelity, negative instances, shadowing, and incremental cache.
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


def write_lf(path: Path, text: str) -> None:
    # Always write LF bytes so Windows Python text mode never injects CRLF into test fixtures.
    path.write_bytes(text.replace("\r\n", "\n").encode("utf-8"))


def norm_out(raw: bytes) -> str:
    return raw.decode("utf-8").replace("\r\n", "\n")


def run_cmd(
    args: list[str],
    cwd: Path,
    env_extra: dict[str, str] | None = None,
    stdin_text: str | None = None,
) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["SIDRA_RUNTIME"] = sidra_rt
    if env_extra:
        env.update(env_extra)
    p = subprocess.run(
        [sidra_bin] + args,
        cwd=str(cwd),
        env=env,
        input=stdin_text.replace("\r\n", "\n").encode("utf-8") if stdin_text is not None else None,
        stdin=None if stdin_text is not None else subprocess.DEVNULL,
        capture_output=True,
    )
    return (p.returncode, norm_out(p.stdout), norm_out(p.stderr))


def run_bin(cmd: list[str]) -> str:
    p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, check=True)
    return norm_out(p.stdout)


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
use std.bytes.{Bytes, bytesLen, bytesPushStr, bytesPushInt}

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

data ObsBox { c: Cell Int, calls: Cell Int }

instance Display ObsBox {
    def fmt(b, buf) = {
        b.calls <- @b.calls + 1;
        bytesPushStr(buf, "B#");
        bytesPushInt(buf, @b.c)
    }
}

data Position(Int)

instance Display Position {
    def fmt(_, buf) = bytesPushInt(buf, bytesLen(buf))
}

effect Log {
    def emit(msg: String): String
}

effect Pick {
    def value(): Int
}

effect Inner {
    def get(): Int
}

def unknownPos(): String / Inner = f"abc{Inner.get()}:{Position(0)}:{Inner.get()}"

def fmtPair(a, b) = f"({a}, {b})"
def fmtDebug(v) = f"{v:?}"
def fmtHex4(n) = f"{n:04x}"
def fmtFixed2(x) = f"{x:.2}"
def fmtZPad6(x) = f"{x:06}"
def pad5(x) = f"[{x:5}]"

def (<+>)(x: Int, fn: Int -> Int): Int = fn(x)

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

    // 3. Complex nested expressions: strings, nested f-strings, char '}', comments, records, blocks, cons `::`, lambda return/effect annots
    let p = Point { x: 3, y: 4 };
    let nested = f"outer {f"inner {7:03}"} { "a}b" } {'}'} { /* } */ 10 + 5 }";
    let recMatch = match f"{Point { x: 9, y: 8 }}" {
        "(9, 8)" -> "matched",
        other -> "bad:" + other,
    };
    let blk = f"{ { let a = 3; a * 7 } }:{ { let b = 5; b + 4 }:04}";
    let consDbg = f"{1 :: [2, 3]:?}";
    let lamRet = f"{1 <+> (y: Int): Int / {} -> y + 1}|{1 <+> (y: Int): Int / {} -> y + 1:04}|{1 <+> (y: Int): /* return type */ Int / {} -> (y + 1):04}|{(sId):->10}|{("x"):">4}|{("x"):'>4}|{("x"):(>4}|{("x"):/>4}|{("x"): >4}";
    let lamTri = f"""{1 <+> (y: Int):
        // return type
        Int / {} -> (y + 1):04}""";
    let lamMl = f"{1 <+> (y: Int):
        Int / {} -> y + 1}";
    printLn(f"3:{p}|{nested}|{recMatch}|{blk}|{consDbg}|{lamRet}|{lamTri}|{lamMl}");

    // 4. Evaluation order (strict left-to-right) + algebraic effect (L1 & multi-shot L3) + `?`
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
    let msSingle = match {
        f"prefix {Pick.value()} suffix"
    } {
        v -> v,
        effect Pick.value() -> resume(1) + " | " + resume(2),
    };
    let msPair = match {
        f"{Pick.value()}-{Pick.value()}"
    } {
        v -> v,
        effect Pick.value() -> resume(1) + "|" + resume(2),
    };
    let b1 = ObsBox { c: cell 10, calls: cell 0 };
    let b2 = ObsBox { c: cell 20, calls: cell 0 };
    let msObs = match {
        f"L:{b1} M:{Pick.value()} R:{b2}"
    } {
        v -> v,
        effect Pick.value() -> {
            b1.c <- 99;
            b2.c <- 21;
            let r1 = resume(1);
            b2.c <- 22;
            let r2 = resume(2);
            r1 + " / " + r2
        },
    };
    let msNested = match (
        match f"{Inner.get()}-{Inner.get()}" {
            effect Inner.get() -> resume(Pick.value()),
        }
    ) {
        v -> v,
        effect Pick.value() -> resume(1) + "|" + resume(2),
    };
    let escRef: Cell (() -> String / Pick) = cell (() -> "");
    let _ = match {
        let _ = Pick.value();
        let make = () -> f"{Pick.value()}-{Pick.value()}";
        escRef <- make;
        0
    } {
        v -> v,
        effect Pick.value() -> resume(0),
    };
    let msEsc = match (@escRef)() {
        v -> v,
        effect Pick.value() -> resume(1) + "|" + resume(2),
    };
    let c1 = cell 10;
    let c2 = cell 20;
    let msValCap = match {
        f"L:{@c1} M:{Pick.value()} R:{@c2}"
    } {
        v -> v,
        effect Pick.value() -> {
            c1 <- 99;
            c2 <- 21;
            let r1 = resume(1);
            c2 <- 22;
            let r2 = resume(2);
            r1 + " / " + r2
        },
    };
    let posInline = match f"abc{Inner.get()}:{Position(0)}:{Inner.get()}" {
        effect Inner.get() -> resume(1),
    };
    let posUnknown = match unknownPos() {
        effect Inner.get() -> resume(1),
    };
    let posMulti = match f"abc{Pick.value()}:{Position(0)}:{Pick.value()}" {
        v -> v,
        effect Pick.value() -> resume(1) + "|" + resume(2),
    };
    let tr1 = match tryInterp(true) { Ok(s) -> s, Err(e) -> "ERR:" + e };
    let tr2 = match tryInterp(false) { Ok(s) -> s, Err(e) -> "ERR:" + e };
    printLn(f"4a:{order}|{effRes}|{tr1}|{tr2}");
    printLn(f"4b:{msSingle}||{msPair}||{msObs}||{@b1.calls}:{@b2.calls}||{msValCap}");
    printLn(f"4c:{msNested}||{msEsc}||{posInline}=={posUnknown}||{posMulti}");

    // 5. Polymorphic inference, local lambda inference & polymorphic vs concrete bare width parity
    let locLam = x -> f"{x:.2}";
    let n12: Int = 12;
    let n12i32: Int32 = 12i32;
    let f15: Float = 1.5;
    printLn(f"5a:{fmtPair(p, 99)}|{fmtPair("k", true)}|{fmtDebug(Some(7))}|{fmtHex4(255)}|{fmtHex4(15i32)}|{fmtFixed2(3.14159)}|{fmtFixed2(2.5f32)}|{fmtZPad6(42)}|{fmtZPad6(3.5)}|{locLam(1.236)}");
    printLn(f"5b:{pad5(n12)}==[{n12:5}]|{pad5(n12i32)}==[{n12i32:5}]|{pad5(f15)}==[{f15:5}]|{pad5("hi")}==[{"hi":5}]");

    // 6. Debug `{:?}` via auto-loaded `std.show`
    let optSome: Option Int = Some(10);
    let optNone: Option Int = None;
    let resOk: Result String Int = Ok("yes");
    let resErr: Result String Int = Err(5);
    let xs: List Int = [1, 2, 3];
    let pair = (1, false);
    printLn(f"6:{optSome:?}|{optNone:?}|{resOk:?}|{resErr:?}|{xs:?}|{pair:?}");

    // 7. Exact single-rounding binary64 float precision `{:.N}`
    let negZero = -0.0;
    let infV = 1.0 / 0.0;
    let negInfV = -1.0 / 0.0;
    let nanV = 0.0 / 0.0;
    printLn(f"7a:{3.14159:.2}|{9.999:.2}|{3.14159:.0}|{0.5:.0}|{1.5:.0}|{2.5:.0}|{3.5:.0}|{0.009:.2}|{0.99:.0}|{1.5e-5:.6}");
    printLn(f"7b:{1.015:.2}|{2.675:.2}|{0.1:.20}|{1000000000000000100.0:.2}|{-0.001:.2}");
    printLn(f"7c:{negZero:.2}|{1.0e20:.2}|{3.14159f32:.2}|{infV:.2}|{negInfV:.2}|{nanV:.2}|{infV:06.2}");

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

def trailingUnusedLam = (x: Int) -> x
'''
    write_lf(main_sdr, main_src)

    # 1a. sidra check
    rc, out, err = run_cmd(["check", "--no-project", str(main_sdr)], work)
    assert rc == 0, f"sidra check failed:\n{out}\n{err}"
    ok("sidra check passed on full f-string program")

    # 1b. Native build & run
    exe_ext = ".exe" if os.name == "nt" else ""
    nat_bin = work / f"fstring_all{exe_ext}"
    rc, out, err = run_cmd(["--no-project", "-o", str(nat_bin), str(main_sdr)], work)
    assert rc == 0, f"native compile failed:\n{out}\n{err}"
    nat_out = run_bin([str(nat_bin)])

    expected_lines = [
        '1:plain {not_interp}|||hello {world}|{{}}|identity|42',
        '1b:a\tb',
        'c"d\\e',
        '1c:line1 "q" ""qq""',
        'line2 3',
        'end "tail"',
        '2:identity|-1234567890123|-42|2.5|1.25|true|false|Z',
        '3:(3, 4)|outer inner 007 a}b } 15|matched|21:0009|[1, 2, 3]|2|0002|0002|--identity|"""x|\'\'\'x|(((x|///x|   x|0002|2',
        '4a:1-2-3|eff=[hi]:[ok]|got=0042, raw=42|ERR:boom',
        '4b:prefix 1 suffix | prefix 2 suffix||1-1|1-2|2-1|2-2||L:B#99 M:1 R:B#21 / L:B#99 M:2 R:B#22||2:2||L:10 M:1 R:21 / L:10 M:2 R:22',
        '4c:1-1|1-2|2-1|2-2||1-1|1-2|2-1|2-2||abc1:5:1==abc1:5:1||abc1:5:1|abc1:5:2|abc2:5:1|abc2:5:2',
        '5a:((3, 4), 99)|(k, true)|Some(7)|00ff|000f|3.14|2.50|000042|0003.5|1.24',
        '5b:[   12]==[   12]|[   12]==[   12]|[  1.5]==[  1.5]|[hi   ]==[hi   ]',
        '6:Some(10)|None|Ok(yes)|Err(5)|[1, 2, 3]|(1, false)',
        '7a:3.14|10.00|3|0|2|2|4|0.01|1|0.000015',
        '7b:1.01|2.67|0.10000000000000000555|1000000000000000128.00|-0.00',
        '7c:-0.00|100000000000000000000.00|3.14|inf|-inf|NaN|   inf',
        '8a:0|ff|FF|-ff|-FF|2a|101|-101|100|-100|123',
        '8b:-8000000000000000|-1000000000000000000000|-9223372036854775808',
        '9a:0042|-042|00ff|-00FF|00000101|003.14|-003.14',
        '9b:[    hi]|[hi    ]|[  hi  ]|[ hi  ]|[hello]|[hi   ]|[   42]',
        '9c:[000hi]|[hi___]|[**hi**]|[    3.14]|[    ff]|[   Some(1)]|[  你好]',
    ]
    expected_out = "\n".join(expected_lines) + "\n"
    assert nat_out == expected_out, f"Native output mismatch:\nGOT:\n{nat_out}\nEXPECTED:\n{expected_out}"
    ok("Native output matches expected byte-for-byte (incl. multi-shot L3, exact binary64, lambda annot, poly align)")

    # 1c. Core IR interpreter (`sidra eval -`)
    rc, ev_out, ev_err = run_cmd(["eval", "--no-project", "-"], work, stdin_text=main_src)
    assert rc == 0, f"sidra eval failed:\n{ev_out}\n{ev_err}"
    assert ev_out == expected_out, f"sidra eval mismatch:\nGOT:\n{ev_out}\nEXPECTED:\n{expected_out}"
    ok("sidra eval (Core interpreter) matches Native byte-for-byte")

    # 1d. JS backend (`--target js`) + WasmGC backend (`--target wasm-gc`)
    node_bin = shutil.which("node")
    if node_bin:
        js_out_file = work / "fstring_all.mjs"
        rc, j_out, j_err = run_cmd(["--no-project", "--target", "js", "-o", str(js_out_file), str(main_sdr)], work)
        assert rc == 0, f"JS compile failed:\n{j_out}\n{j_err}"
        js_run_out = run_bin([node_bin, str(js_out_file)])
        assert js_run_out == expected_out, f"JS output mismatch:\nGOT:\n{js_run_out}\nEXPECTED:\n{expected_out}"
        ok("JS backend matches Native byte-for-byte")

        wgc_wasm = work / "fstring_all_wgc.wasm"
        wgc_mjs = work / "fstring_all_wgc.mjs"
        rc, w_out, w_err = run_cmd(["--no-project", "--target", "wasm-gc", "-o", str(wgc_wasm), str(main_sdr)], work)
        assert rc == 0, f"WasmGC compile failed:\n{w_out}\n{w_err}"
        wgc_run_out = run_bin([node_bin, str(wgc_mjs)])
        assert wgc_run_out == expected_out, f"WasmGC output mismatch:\nGOT:\n{wgc_run_out}\nEXPECTED:\n{expected_out}"
        ok("WasmGC backend matches Native byte-for-byte")

    # =========================================================================
    # 2. Explicit LF vs CRLF & Verbatim Indentation Preservation in f"""..."""
    # =========================================================================
    lf_sdr = work / "line_lf.sdr"
    lf_sdr.write_bytes(
        b'def main(): Void = {\n'
        b'    let s = f"""a\nb""";\n'
        b'    let lead = f"""\n  hi\n""";\n'
        b'    printLn(f"{strLen(s)}|{strByteAt(s, 1)}|{strByteAt(s, 2)}|{strLen(lead)}|{strByteAt(lead, 0)}|{strByteAt(lead, 1)}")\n'
        b'}\n'
    )
    crlf_sdr = work / "line_crlf.sdr"
    crlf_sdr.write_bytes(
        b'def main(): Void = {\r\n'
        b'    let s = f"""a\r\nb""";\r\n'
        b'    printLn(f"{strLen(s)}|{strByteAt(s, 1)}|{strByteAt(s, 2)}")\r\n'
        b'}\r\n'
    )
    rc_lf, out_lf, err_lf = run_cmd(["run", "--no-project", str(lf_sdr)], work)
    assert rc_lf == 0 and out_lf.strip() == "3|10|98|6|10|32", f"LF fixture failed: {out_lf!r}\n{err_lf}"
    rc_crlf, out_crlf, err_crlf = run_cmd(["run", "--no-project", str(crlf_sdr)], work)
    assert rc_crlf == 0 and out_crlf.strip() == "4|13|10", f"CRLF fixture failed: {out_crlf!r}\n{err_crlf}"
    ok("Explicit LF (3|10|98), CRLF (4|13|10), and verbatim triple-quote indentation verified")

    # =========================================================================
    # 3. Zero-Allocation Desugaring IR Verification (Static & Identity String)
    # =========================================================================
    ir_sdr = work / "fstring_zero_alloc.sdr"
    write_lf(ir_sdr, '''
pub def staticOnly(): String = f"hello {{world}}"
pub def singleStr(s: String): String = f"{s}"
def main(): Void = {
    printLn(staticOnly());
    printLn(singleStr("ok"))
}
''')
    ir_ll = work / "fstring_zero_alloc.ll"
    rc, _, err = run_cmd(["--no-project", "-e", "-o", str(ir_ll), str(ir_sdr)], work)
    assert rc == 0, f"emit IR failed:\n{err}"
    ir_text = ir_ll.read_text(encoding="utf-8")
    assert "bytesWithCap" not in ir_text, f"staticOnly / singleStr should not allocate Bytes:\n{ir_text}"
    ok("Static f-string & single-String f\"{s}\" lower with zero Bytes allocation")

    # 3b. L1 single-shot 32-hole f-string stays single-buffer (1 bytesWithCap(32768))
    l1_cap_sdr = work / "fstring_l1_cap32.sdr"
    holes32 = "".join(["{E.get():1024}"] * 32)
    write_lf(l1_cap_sdr, f'''
effect E {{ def get(): Int }}
pub def buildL1(): String = match f"{holes32}" {{
    effect E.get() -> resume(1),
}}
def main(): Void = if (strLen(buildL1()) == 32768) printLn("32768") else printLn("bad")
''')
    l1_ll = work / "fstring_l1_cap32.ll"
    rc, _, err = run_cmd(["--no-project", "-O0", "-e", "-o", str(l1_ll), str(l1_cap_sdr)], work)
    assert rc == 0, f"emit L1 IR failed:\n{err}"
    l1_ir = l1_ll.read_text(encoding="utf-8")
    import re as _re
    l1_caps = _re.findall(r"call\b[^\n]*bytesWithCap[^\n]*\(i64\s*(\d+|%[^\s,)]+)", l1_ir)
    assert l1_caps == ["32768"], f"expected single bytesWithCap(32768) for 32 L1 holes, got {l1_caps}"
    rc, out_l1, err_l1 = run_cmd(["run", "--no-project", str(l1_cap_sdr)], work)
    assert rc == 0 and out_l1.strip() == "32768", f"buildL1 run failed: {out_l1!r}\n{err_l1}"
    ok("32-hole L1 effect f-string allocates exactly 1 Bytes buffer (32768 B, zero O(N^2) prefix copies)")

    # 3c. Unknown-handler / multi-shot 8-hole f-string ALSO stays single-buffer (1 bytesWithCap(8192))
    ms_cap_sdr = work / "fstring_ms_cap8.sdr"
    holes8 = "".join(["{E.get():1024}"] * 8)
    write_lf(ms_cap_sdr, f'''
effect E {{ def get(): Int }}
pub def buildUnknown(): String / E = f"{holes8}"
def main(): Void = {{
    let s = match buildUnknown() {{ effect E.get() -> resume(1) }};
    if (strLen(s) == 8192) printLn("8192") else printLn("bad")
}}
''')
    ms_ll = work / "fstring_ms_cap8.ll"
    rc, _, err = run_cmd(["--no-project", "-O0", "-e", "-o", str(ms_ll), str(ms_cap_sdr)], work)
    assert rc == 0, f"emit unknown-handler IR failed:\n{err}"
    ms_ir = ms_ll.read_text(encoding="utf-8")
    ms_caps = _re.findall(r"call\b[^\n]*bytesWithCap[^\n]*\(i64\s*(\d+|%[^\s,)]+)", ms_ir)
    assert ms_caps == ["8192"], f"expected single bytesWithCap(8192) for 8 unknown-handler holes, got {ms_caps}"
    rc, out_ms, err_ms = run_cmd(["run", "--no-project", str(ms_cap_sdr)], work)
    assert rc == 0 and out_ms.strip() == "8192", f"buildUnknown run failed: {out_ms!r}\n{err_ms}"
    ok("8-hole unknown-handler/multi-shot f-string allocates exactly 1 Bytes buffer (8192 B, zero segmentation)")

    # =========================================================================
    # 4. SMT Verification of `std.fmt` (zero failed / zero unknown)
    # =========================================================================
    z3_bin = shutil.which("z3")
    if z3_bin:
        rc_v, out_v, err_v = run_cmd(["verify", "--all", "--no-cache", "--json", "--solver", z3_bin, "std.fmt"], work)
        assert rc_v == 0, f"sidra verify std.fmt failed:\n{out_v}\n{err_v}"
        vdata = json.loads(out_v)
        assert vdata["ok"] is True and vdata["failed"] == 0 and vdata["unknown"] == 0, vdata
        ok(f"sidra verify --all std.fmt passed ({vdata['proved']} obligations proved, 0 failed, 0 unknown)")

    # =========================================================================
    # 5. Compile-Time Error Diagnostics (Lexer, Parser, Type & Spec Checks)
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
        ("quote_fill_bad_with_trailing_lam", 'def main(): Void = printLn(f"{("x"):"bad}")\ndef unused = (x: Int) -> x', "invalid format specifier"),
        ("block_comment_bad_spec_with_trailing_lam", 'def main(): Void = printLn(f"{("x"):/*bad}")\ndef unused = (x: Int) -> x', "invalid format specifier"),
        ("ident_bad_spec_with_trailing_lam", 'def main(): Void = printLn(f"{(1):zzz}")\ndef unused = (x: Int) -> x', "invalid format specifier"),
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
        write_lf(nf, src_code + "\n")
        rc, out, err = run_cmd(["check", "--no-project", str(nf)], work)
        combined = out + "\n" + err
        assert rc != 0, f"expected compile error for {name}, but succeeded"
        assert expected_substr in combined, f"[{name}] expected {expected_substr!r} in:\n{combined}"
        assert "at byte " not in combined, f"[{name}] raw 'at byte' error leaked:\n{combined}"
    ok(f"All {len(neg_cases)} compile-time error diagnostics verified (1D span format, zero runtime panics)")

    # =========================================================================
    # 6. Compiler Invariants: Standalone Prelude `fmt`, Explicit Constraints,
    #    Shadowing, Instance Order, Parallel & .sdri Cache
    # =========================================================================
    # 6a. Standalone `fmt(42, b)` without f-string or `use std.fmt` (P2-3)
    lone_fmt_sdr = work / "lone_fmt.sdr"
    write_lf(lone_fmt_sdr, '''
use std.bytes.{bytesNew, bytesToString}
def main(): Void = {
    let b = bytesNew();
    fmt(42, b);
    printLn(bytesToString(b))
}
''')
    rc, out, err = run_cmd(["run", "--no-project", str(lone_fmt_sdr)], work)
    assert rc == 0 and out.strip() == "42", f"standalone prelude fmt failed:\n{out}\n{err}"
    ok("Standalone prelude fmt(42, b) auto-loads std.fmt without f-string or explicit use")

    # 6b. Explicit FmtInt / FmtFloat / FmtZeroPad constrained polymorphic signatures
    explicit_sdr = work / "explicit_fmt_constraints.sdr"
    write_lf(explicit_sdr, '''
use std.fmt.{FmtInt, FmtFloat, FmtZeroPad}
def (FmtInt a) => myHex(n: a): String = f"{n:04x}"
def (FmtFloat a) => myFixed(x: a): String = f"{x:.2}"
def (FmtZeroPad a) => myPad(x: a): String = f"{x:06}"
def main(): Void = printLn(f"{myHex(15i32)}|{myFixed(3.14159)}|{myPad(42)}")
''')
    rc, out, err = run_cmd(["run", "--no-project", str(explicit_sdr)], work)
    assert rc == 0 and out.strip() == "000f|3.14|000042", f"explicit constraint test failed:\n{out}\n{err}"
    ok("Explicit FmtInt/FmtFloat/FmtZeroPad constrained polymorphic signatures verified")

    # 6c. User shadowing `Display` / `fmt` must not break `f"{42}"`
    shadow_sdr = work / "shadow_display.sdr"
    write_lf(shadow_sdr, '''
data Display(Int)
def fmt(x: Int): Int = x + 1
def main(): Void = {
    let d = Display(fmt(41));
    match d { Display(n) -> printLn(f"val={n}") }
}
''')
    rc, out, err = run_cmd(["run", "--no-project", str(shadow_sdr)], work)
    assert rc == 0 and out.strip() == "val=42", f"shadowing test failed:\n{out}\n{err}"
    ok("User-defined shadowing of Display/fmt does not break f-strings")

    # 6d. Instance declaration order independence + JOBS=1 vs JOBS=4 determinism
    ord_a = work / "ord_a.sdr"
    ord_b = work / "ord_b.sdr"
    write_lf(ord_a, '''
use std.bytes.{bytesPushStr, bytesPushInt}
data A(Int)
data B(Int)
instance Display A { def fmt(v, b) = match v { A(n) -> { bytesPushStr(b, "A:"); bytesPushInt(b, n) } } }
instance Display B { def fmt(v, b) = match v { B(n) -> { bytesPushStr(b, "B:"); bytesPushInt(b, n) } } }
def main(): Void = printLn(f"{A(1)}-{B(2)}")
''')
    write_lf(ord_b, '''
use std.bytes.{bytesPushStr, bytesPushInt}
data A(Int)
data B(Int)
instance Display B { def fmt(v, b) = match v { B(n) -> { bytesPushStr(b, "B:"); bytesPushInt(b, n) } } }
instance Display A { def fmt(v, b) = match v { A(n) -> { bytesPushStr(b, "A:"); bytesPushInt(b, n) } } }
def main(): Void = printLn(f"{A(1)}-{B(2)}")
''')
    rca, outa, _ = run_cmd(["run", "--no-project", str(ord_a)], work, {"SIDRA_JOBS": "1"})
    rcb, outb, _ = run_cmd(["run", "--no-project", str(ord_b)], work, {"SIDRA_JOBS": "4"})
    assert rca == 0 and rcb == 0 and outa == outb == "A:1-B:2\n", f"order/jobs mismatch: {outa!r} vs {outb!r}"
    ok("Instance order independence & SIDRA_JOBS=1 vs 4 consistency verified")

    # 6e. Multi-module incremental cache (.sdri) hit & invalidation on Display change
    proj = work / "inc_proj"
    (proj / "src").mkdir(parents=True)
    write_lf(proj / "sidra.toml", 'name = "inc_proj"\nversion = "0.1.0"\n')
    write_lf(proj / "src" / "types.sdr", '''
use std.bytes.{bytesPushStr, bytesPushInt}
pub data Tag(Int)
instance Display Tag {
    def fmt(t, buf) = match t { Tag(n) -> { bytesPushStr(buf, "v1#"); bytesPushInt(buf, n) } }
}
''')
    write_lf(proj / "src" / "main.sdr", '''
use types.Tag
def main(): Void = printLn(f"tag={Tag(7)}")
''')
    rc1, out1, err1 = run_cmd(["run"], proj)
    assert rc1 == 0 and out1.strip() == "tag=v1#7", f"inc v1 failed:\n{out1}\n{err1}"
    rc2, out2, err2 = run_cmd(["run"], proj)
    assert rc2 == 0 and out2.strip() == "tag=v1#7", f"inc v1 warm failed:\n{out2}\n{err2}"
    write_lf(proj / "src" / "types.sdr", '''
use std.bytes.{bytesPushStr, bytesPushInt}
pub data Tag(Int)
instance Display Tag {
    def fmt(t, buf) = match t { Tag(n) -> { bytesPushStr(buf, "v2#"); bytesPushInt(buf, n) } }
}
''')
    rc3, out3, err3 = run_cmd(["run"], proj)
    assert rc3 == 0 and out3.strip() == "tag=v2#7", f"inc v2 invalidation failed:\n{out3}\n{err3}"
    ok("Cross-module incremental cache hit & Display instance invalidation verified")

    # =========================================================================
    # 7. `sidra fmt` Formatting & Idempotency
    # =========================================================================
    fmt_sdr = work / "fmt_test.sdr"
    fmt_in = '''def (<+>)(x: Int, fn: Int -> Int): Int = fn(x)

def demo(a: Int, b: Int, s: String): String = {
    let x = f"val={a+b*2:04}, neg={-a}, blk={ { let t=1; t+2 } }, lam={1<+>(y: Int): /* ret */ Int / {}->y+1}, qfill={("x"):">4}, sfill={("x"):/>4}, nested={f"in {a+1:>4}"}";
    let m = f"""hello "world"
next {a+b}""";
    x + m + f"{s:>10}"
}

def trailingLam = (z: Int) -> z
'''
    write_lf(fmt_sdr, fmt_in)
    rc1, formatted1, err1 = run_cmd(["fmt", "--stdout", str(fmt_sdr)], work)
    assert rc1 == 0, f"sidra fmt failed:\n{err1}"
    assert 'f"val={a + b * 2:04}, neg={-a}, blk={ { let t = 1; t + 2 } }, lam={1 <+> (y: Int): /* ret */ Int / {} -> y + 1}, qfill={("x"):">4}, sfill={("x"):/>4}, nested={f"in {a + 1:>4}"}"' in formatted1, f"unexpected fmt output:\n{formatted1}"
    assert 'f"""hello "world"\nnext {a + b}"""' in formatted1, f"multiline f-string mangled:\n{formatted1}"
    assert 'f"{s:>10}"' in formatted1, f"width spec mangled:\n{formatted1}"
    write_lf(fmt_sdr, formatted1)
    rc2, formatted2, err2 = run_cmd(["fmt", "--stdout", str(fmt_sdr)], work)
    assert rc2 == 0 and formatted2 == formatted1, f"sidra fmt not idempotent:\n1:\n{formatted1}\n2:\n{formatted2}"
    ok("sidra fmt normalizes f-strings/f\"\"\"...\"\"\", { { ... } }, & lambda annots idempotently")

    # =========================================================================
    # 8. `sidra lsp`: Hover, Go-to-Def, References, Rename, Inlay Hints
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
    write_lf(lsp_file, lsp_src)
    lsp_uri = lsp_file.as_uri()

    with LspClient(str(lsp_dir)) as client:
        client.request("initialize", {"processId": None, "rootUri": lsp_dir.as_uri(), "capabilities": {}})
        client.notify_raw("initialized", {})
        client.notify_raw("textDocument/didOpen", {
            "textDocument": {"uri": lsp_uri, "languageId": "sidra", "version": 1, "text": lsp_src}
        })
        client.sync()

        # 8a. Hover on `{count}` inside f-string -> `count: Int`
        l_cnt, c_cnt = find_pos(lsp_src, "count):04")
        hov_cnt = client.request("textDocument/hover", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_cnt, "character": c_cnt + 1},
        }).get("result")
        assert hov_cnt and "Int" in hov_cnt["contents"]["value"], f"expected Int hover on count, got: {hov_cnt}"

        # 8b. Hover on static text word `hello` inside f-string -> `String` (NOT local var `hello: Int`!)
        l_lit, c_lit = find_pos(lsp_src, '"hello {')
        hov_lit = client.request("textDocument/hover", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_lit, "character": c_lit + 2},
        }).get("result")
        assert hov_lit and "String" in hov_lit["contents"]["value"] and "hello:" not in hov_lit["contents"]["value"], (
            f"static text hover should show String (not local hello: Int), got: {hov_lit}"
        )

        # 8c. Go-to-definition on `helper` inside `{helper(count):04}` -> jumps to line 0
        l_hlp, c_hlp = find_pos(lsp_src, "helper(count)")
        def_hlp = client.request("textDocument/definition", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_hlp, "character": c_hlp + 1},
        }).get("result")
        assert def_hlp, f"expected definition for helper inside f-string, got: {def_hlp}"
        def_loc = def_hlp[0] if isinstance(def_hlp, list) else def_hlp
        assert def_loc["range"]["start"]["line"] == 0, f"expected helper def at line 0, got: {def_loc}"

        # 8d. Find references on `count` -> declaration + BOTH uses inside f-string (3 total)
        l_decl, c_decl = find_pos(lsp_src, "count = 41")
        refs = client.request("textDocument/references", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_decl, "character": c_decl + 1},
            "context": {"includeDeclaration": True},
        }).get("result")
        assert refs and len(refs) == 3, f"expected 3 references to count (decl + 2 inside f-string), got: {refs}"

        # 8e. Rename `count` -> `total` updates decl + both uses inside f-string
        ren = client.request("textDocument/rename", {
            "textDocument": {"uri": lsp_uri},
            "position": {"line": l_cnt, "character": c_cnt + 1},
            "newName": "total",
        }).get("result")
        assert ren and "changes" in ren and len(ren["changes"][lsp_uri]) == 3, f"expected 3 rename edits, got: {ren}"

        # 8f. Inlay hints cover document cleanly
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
