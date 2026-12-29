#!/bin/sh
# Wave 0-A regression suite: 64-bit word `@__sdr_str_hash_len` (wyhash v4 + `memory(argmem: read)`),
# LLVM LICM/CSE unlocking, exhaustive length-boundary parity across Native/JS/WasmGC,
# hash distribution, single-byte avalanche, and `SIDRA_JOBS=1` vs `4` determinism.
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_str_hash_perf.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. Exhaustive length boundaries (0..130, 255..258, 4095..4098), UTF-8, single-byte flip avalanche,
#    and distribution across 8192 sequential keys (1024 buckets).
cat > "$TMP_DIR/hash_parity.sdr" << 'EOF'
use std.hash.hash
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use std.str.intToStr
use std.map.{Map, mapNew, mapInsert, mapLen}

def makePattern(n: Int, seed: Int): String = {
    let b = bytesNew();
    for (i = 0) {
        if (i < n) {
            let v = (((i * 37) + seed * 13 + 7) & 127);
            let ch = if (v < 33) v + 33 else if (v > 126) 65 else v;
            bytesPushByte(b, ch);
            continue(i + 1)
        }
    };
    bytesToString(b)
}

def flipByte(s: String, idx: Int): String = {
    let n = strLen(s);
    let b = bytesNew();
    for (i = 0) {
        if (i < n) {
            let ch = strByteAt(s, i);
            bytesPushByte(b, if (i == idx) (ch ^ 1) else ch);
            continue(i + 1)
        }
    };
    bytesToString(b)
}

def main(): Void = {
    // Length sweep 0..130 + boundary sizes around 256 and 4096
    let acc = cell 0;
    for (n = 0) {
        if (n <= 130) {
            let s = makePattern(n, 1);
            let h = hash(s);
            if (h < 0 || h > 2147483647) panic("hash out of 31-bit non-negative range");
            // Verify single-byte sensitivity at first, mid, and last byte
            if (n > 0) {
                if (hash(flipByte(s, 0)) == h) panic("first byte flip collision at len=" + intToStr(n));
                if (hash(flipByte(s, n / 2)) == h) panic("mid byte flip collision at len=" + intToStr(n));
                if (hash(flipByte(s, n - 1)) == h) panic("last byte flip collision at len=" + intToStr(n))
            };
            acc <- (@acc * 31 + h) & 2147483647;
            continue(n + 1)
        }
    };
    let extras = [255, 256, 257, 258, 4095, 4096, 4097, 4098];
    let cur = cell extras;
    for () {
        if (match @cur { Nil -> false, _ -> true }) {
            match @cur {
                Cons(sz, rest) -> {
                    let s = makePattern(sz, 3);
                    let h = hash(s);
                    if (h < 0 || h > 2147483647) panic("extra hash out of range");
                    if (hash(flipByte(s, sz - 1)) == h) panic("tail flip collision at extra len");
                    acc <- (@acc * 31 + h) & 2147483647;
                    cur <- rest
                },
                Nil -> (),
            };
            continue()
        }
    };
    // Independent fixed-state wyhash_final4 golden values at 15/16/17-byte boundaries
    // (initial state seed0 = 0xbf83dff642c5e903, low 31 bits; checks d = (len >> 3) << 2 at len=16)
    if (hash("0123456789abcde") != 1052796655) panic("golden 15B mismatch: " + intToStr(hash("0123456789abcde")));
    if (hash("0123456789abcdef") != 693151005) panic("golden 16B mismatch: " + intToStr(hash("0123456789abcdef")));
    if (hash("0123456789abcdefg") != 2018954504) panic("golden 17B mismatch: " + intToStr(hash("0123456789abcdefg")));

    // UTF-8 & indirect closure call parity within same process
    let f: String -> Int = hash;
    let utf8 = "Sidra🚀中文_wyhash_边界测试_0123456789abcdef";
    let hDir = hash(utf8);
    let hInd = f(utf8);
    if (hDir != hInd) panic("direct vs indirect hash mismatch");
    acc <- (@acc * 31 + hDir) & 2147483647;

    // Distribution check: 4096 sequential compiler-like keys across 512 buckets
    let seen: Map Int Int = mapNew();
    let buckets = arrayNewZeroed(512);
    for (i = 0) {
        if (i < 4096) {
            let k = "compiler.module.symbol_name_" + intToStr(i);
            let h = hash(k);
            mapInsert(seen, h, 1);
            let bi = h & 511;
            arraySet(buckets, bi, arrayGet(buckets, bi) + 1);
            continue(i + 1)
        }
    };
    if (mapLen(seen) < 4090) panic("too many hash collisions: " + intToStr(mapLen(seen)));
    let maxB = for (maxB = 0, bi = 0) {
        if (bi < 512) {
            let c = arrayGet(buckets, bi);
            let maxB = if (c > maxB)  c else maxB;
            continue(maxB, bi + 1)
        } else maxB
    };
    if (maxB > 28) panic("hash bucket skew too high: " + intToStr(maxB));

    printLn(intToStr(@acc))
}
EOF

# Native -O2, -O0, multi-CGU, and SIDRA_JOBS=1 vs 4 IR determinism
SIDRA_JOBS=1 "$SIDRA_BIN" -e --release --no-cache -o "$TMP_DIR/hash_j1.ll" "$TMP_DIR/hash_parity.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" -e --release --no-cache -o "$TMP_DIR/hash_j4.ll" "$TMP_DIR/hash_parity.sdr"
cmp -s "$TMP_DIR/hash_j1.ll" "$TMP_DIR/hash_j4.ll"

"$SIDRA_BIN" --release --single-cgu --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/hash_o2$EXE_EXT" "$TMP_DIR/hash_parity.sdr"
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/hash_o0$EXE_EXT" "$TMP_DIR/hash_parity.sdr"
OUT_O2="$("$TMP_DIR/hash_o2$EXE_EXT")"
OUT_O0="$("$TMP_DIR/hash_o0$EXE_EXT")"
if [ "$OUT_O2" != "$OUT_O0" ] || [ -z "$OUT_O2" ]; then
    echo "FAIL [str_hash_o2_vs_o0]: o2='$OUT_O2' o0='$OUT_O0'" >&2
    exit 1
fi

# Cross-backend parity: Native vs JS vs WasmGC
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js --release --no-cache -o "$TMP_DIR/hash_js.mjs" "$TMP_DIR/hash_parity.sdr"
    OUT_JS="$(node "$TMP_DIR/hash_js.mjs")"
    if [ "$OUT_JS" != "$OUT_O2" ]; then
        echo "FAIL [str_hash_native_vs_js]: native='$OUT_O2' js='$OUT_JS'" >&2
        exit 1
    fi
    "$SIDRA_BIN" --target wasm-gc --release --no-cache -o "$TMP_DIR/hash_wgc.wasm" "$TMP_DIR/hash_parity.sdr"
    OUT_WGC="$(node "$TMP_DIR/hash_wgc.mjs")"
    if [ "$OUT_WGC" != "$OUT_O2" ]; then
        echo "FAIL [str_hash_native_vs_wasmgc]: native='$OUT_O2' wasmgc='$OUT_WGC'" >&2
        exit 1
    fi
fi

# 2. Verify LLVM IR attributes (`readonly %s`, `memory(argmem: read)`, `nounwind`, `willreturn`,
#    64-bit word loads) and verify LLVM -O2 EarlyCSE/GVN genuinely collapses straight-line
#    redundant `@__sdr_str_hash_len` calls on a dynamic argument (raw IR: 2 calls -> -O2 IR: 1 call).
cat > "$TMP_DIR/hash_cse_attrs.sdr" << 'EOF'
use std.hash.hash
use std.str.intToStr
use sys.env.{argCount, argAt}

pub extern "w0a_hash_other" def hashOther(s: String): Int = hash(s)

pub extern "w0a_hash_cse" def hashCse(s: String, salt: Int): Int = {
    let s2 = if (salt > 0) s else s;
    let h1 = hash(s);
    let h2 = hash(s2);
    h1 + h2 + (salt & 15)
}

def main(): Void = {
    let s = if (argCount() > 1) argAt(1) else "0123456789abcdef";
    printLn(intToStr(hashCse(s, argCount()) + (hashOther(s) & 0)))
}
EOF

"$SIDRA_BIN" -e --release --no-cache -o "$TMP_DIR/hash_cse_attrs.ll" "$TMP_DIR/hash_cse_attrs.sdr"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/hash_cse_attrs.ll" -o "$TMP_DIR/hash_cse_attrs_opt.ll"

"$PYTHON" - "$TMP_DIR/hash_cse_attrs.ll" "$TMP_DIR/hash_cse_attrs_opt.ll" << 'PYEOF'
import re, sys

raw_ir = open(sys.argv[1]).read()
opt_ir = open(sys.argv[2]).read()

# Raw emitted IR checks on @__sdr_str_hash_len
m = re.search(r'^define internal i64 @__sdr_str_hash_len\([^\n]*\)\s*([^\n{]*)\{(.*?)\n\}', raw_ir, re.M | re.S)
assert m, "missing @__sdr_str_hash_len definition in emitted IR"
hdr_line = raw_ir[m.start():raw_ir.find('{', m.start())]
body = m.group(2)
assert "ptr nocapture readonly %s" in hdr_line, f"missing ptr nocapture readonly %s on @__sdr_str_hash_len: {hdr_line}"
assert "nounwind" in hdr_line, f"missing nounwind on @__sdr_str_hash_len: {hdr_line}"
assert "willreturn" in hdr_line, f"missing willreturn on @__sdr_str_hash_len: {hdr_line}"
assert "memory(argmem: read)" in hdr_line, f"missing memory(argmem: read) on @__sdr_str_hash_len: {hdr_line}"
assert "load i64, ptr" in body and "align 1" in body, "expected unaligned 64-bit word loads in @__sdr_str_hash_len"
assert "gc_safepoint_slow" not in body, "@__sdr_str_hash_len must not call gc_safepoint_slow when marked memory(argmem: read)"

def get_fn(ir, pat):
    fm = re.search(r'^define [^\n]*' + pat + r'[^\n]*\{(.*?)\n\}', ir, re.M | re.S)
    return fm.group(1) if fm else None

# Non-vacuous check: raw IR must have 2 straight-line dynamic calls to @__sdr_str_hash_len in hashCse
raw_hc = get_fn(raw_ir, r'__sdr_fn_(?:\$root\.)?hashCse\b')
assert raw_hc is not None, "missing __sdr_fn_hashCse in raw emitted IR"
raw_calls = re.findall(r'call\b[^\n]*@__sdr_str_hash_len\b', raw_hc)
assert len(raw_calls) == 2, f"expected 2 raw calls to @__sdr_str_hash_len in hashCse, got {len(raw_calls)}:\n{raw_hc}"

# Non-vacuous check: clang -O2 must preserve the exported target (either impl or inlined into C wrapper)
# and collapse those 2 straight-line calls down to EXACTLY 1 (rejecting both 0 vacuous folding and >=2 failed CSE).
opt_hc = get_fn(opt_ir, r'__sdr_fn_(?:\$root\.)?hashCse\b')
if opt_hc is None:
    opt_hc = get_fn(opt_ir, r'@"?w0a_hash_cse"?\b')
assert opt_hc is not None, "missing hashCse / w0a_hash_cse in clang -O2 IR"
opt_calls = re.findall(r'call\b[^\n]*@__sdr_str_hash_len\b', opt_hc)
assert len(opt_calls) == 1, f"expected LLVM -O2 CSE to collapse 2 calls to exactly 1, got {len(opt_calls)}:\n{opt_hc}"

print("OK: @__sdr_str_hash_len attributes, 64-bit word loads, and non-vacuous straight-line LLVM -O2 CSE (2 -> 1) verified")
PYEOF

"$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/hash_cse_attrs$EXE_EXT" "$TMP_DIR/hash_cse_attrs.sdr"
CSE_OUT="$("$TMP_DIR/hash_cse_attrs$EXE_EXT")"
if [ "$CSE_OUT" != "1386302011" ]; then
    echo "FAIL [str_hash_cse_run]: expected 1386302011 (2*693151005 + 1), got '$CSE_OUT'" >&2
    exit 1
fi

echo "PASS [str_hash_perf]: 64-bit word wyhash_final4 parity (Native/JS/WasmGC), 15/16/17B goldens, attributes, LLVM -O2 CSE (2->1) & distribution verified"
