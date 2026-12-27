#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

# 1. Physical offset sharing, distinct offset/type isolation, and cascade dedup
#    of polymorphic list loops.
cat > "$TMPDIR/helpers_and_dedup.sdr" << 'EOF'
use std.list.listLen
use std.str.intToStr

data SmallPair { SmallPair(Int32, Int32) }
data BigPair { BigPair(Int, Int) }
data TagI { TagI0, TagI1(Int, Int32) }
data TagS { TagS0, TagS1(String, Int32) }
data WideNode { WNil, WCons(Int, Int, WideNode) }

// Recursive ADTs stay boxed (GC `ptr`), so `List BoxA` / `List BoxB` place `tail`
// at physical byte offset 8, matching `List Int` and `List String`.
data BoxA { BA0, BA1(Int, BoxA) }
data BoxB { BB0, BB1(Int, String, BoxB) }

def sumSmall(p: SmallPair): Int = match p {
    SmallPair(a, b) -> i32ToInt(a) + i32ToInt(b),
}

def sumBig(p: BigPair): Int = match p {
    BigPair(a, b) -> a + b,
}

def tagISnd(x: TagI): Int = match x {
    TagI0 -> 0,
    TagI1(_, b) -> i32ToInt(b),
}

def tagSSnd(x: TagS): Int = match x {
    TagS0 -> 0,
    TagS1(_, b) -> i32ToInt(b),
}

def wideLen(xs: WideNode, acc: Int): Int = match xs {
    WNil -> acc,
    WCons(_, _, rest) -> wideLen(rest, acc + 1),
}

def identityPair(x, y, n: Int) =
    if (n <= 0) (x, y) else identityPair(x, y, n - 1)

def main(): Int = {
    let li: List Int = Cons(1, Cons(2, Cons(3, Nil)));
    let ls: List String = Cons("a", Cons("bb", Cons("ccc", Cons("d", Nil))));
    let la: List BoxA = Cons(BA1(1, BA0), Cons(BA0, Nil));
    let lb: List BoxB = Cons(BB1(1, "x", BB0), Nil);
    let wn: WideNode = WCons(1, 2, WCons(3, 4, WCons(5, 6, WNil)));
    let (sa, sb) = identityPair("hi", "there", listLen(li));
    let c1: Cell Int = cell 10;
    let c2: Cell Int = cell 20;
    let (ca, cb) = identityPair(c1, c2, listLen(ls));
    let sp = sumSmall(SmallPair(3i32, 4i32));
    let bp = sumBig(BigPair(5, 6));
    let ti = tagISnd(TagI1(100, 7i32));
    let ts = tagSSnd(TagS1("ok", 8i32));
    let ba2 = match BA1(1, BA0) { BA0 -> 0, BA1(x, _) -> x + 1 };
    let bb2 = match BB1(1, "n", BB0) { BB0 -> 0, BB1(x, s, _) -> x + 2 + strLen(s) };
    let total = listLen(li) + listLen(ls) + listLen(la) + listLen(lb)
        + wideLen(wn, 0) + strLen(sa) + strLen(sb) + @ca + @cb
        + sp + bp + ti + ts + ba2 + bb2;
    printLn(intToStr(total));
    0
}
EOF

"$SIDRA_BIN" -e -o "$TMPDIR/helpers_and_dedup.ll" "$TMPDIR/helpers_and_dedup.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMPDIR/helpers_and_dedup$EXE_EXT" "$TMPDIR/helpers_and_dedup.sdr"
OUT="$("$TMPDIR/helpers_and_dedup$EXE_EXT")"
if [ "$OUT" != "89" ]; then
    echo "FAIL: expected runtime output 89, got '$OUT'" >&2
    exit 1
fi

# 2. Order-independence test: swap declaration order and call order.
cat > "$TMPDIR/order_swapped.sdr" << 'EOF'
use std.list.listLen
use std.str.intToStr

data BoxB { BB0, BB1(Int, String, BoxB) }
data BoxA { BA0, BA1(Int, BoxA) }
data WideNode { WNil, WCons(Int, Int, WideNode) }
data TagS { TagS0, TagS1(String, Int32) }
data TagI { TagI0, TagI1(Int, Int32) }
data BigPair { BigPair(Int, Int) }
data SmallPair { SmallPair(Int32, Int32) }

def identityPair(x, y, n: Int) =
    if (n <= 0) (x, y) else identityPair(x, y, n - 1)

def tagSSnd(x: TagS): Int = match x {
    TagS0 -> 0,
    TagS1(_, b) -> i32ToInt(b),
}

def tagISnd(x: TagI): Int = match x {
    TagI0 -> 0,
    TagI1(_, b) -> i32ToInt(b),
}

def sumBig(p: BigPair): Int = match p {
    BigPair(a, b) -> a + b,
}

def sumSmall(p: SmallPair): Int = match p {
    SmallPair(a, b) -> i32ToInt(a) + i32ToInt(b),
}

def wideLen(xs: WideNode, acc: Int): Int = match xs {
    WNil -> acc,
    WCons(_, _, rest) -> wideLen(rest, acc + 1),
}

def main(): Int = {
    let lb: List BoxB = Cons(BB1(1, "x", BB0), Nil);
    let la: List BoxA = Cons(BA1(1, BA0), Cons(BA0, Nil));
    let ls: List String = Cons("a", Cons("bb", Cons("ccc", Cons("d", Nil))));
    let li: List Int = Cons(1, Cons(2, Cons(3, Nil)));
    let c1: Cell Int = cell 10;
    let c2: Cell Int = cell 20;
    let (ca, cb) = identityPair(c1, c2, listLen(ls));
    let (sa, sb) = identityPair("hi", "there", listLen(li));
    let wn: WideNode = WCons(1, 2, WCons(3, 4, WCons(5, 6, WNil)));
    let ts = tagSSnd(TagS1("ok", 8i32));
    let ti = tagISnd(TagI1(100, 7i32));
    let bp = sumBig(BigPair(5, 6));
    let sp = sumSmall(SmallPair(3i32, 4i32));
    let ba2 = match BA1(1, BA0) { BA0 -> 0, BA1(x, _) -> x + 1 };
    let bb2 = match BB1(1, "n", BB0) { BB0 -> 0, BB1(x, s, _) -> x + 2 + strLen(s) };
    let total = listLen(li) + listLen(ls) + listLen(la) + listLen(lb)
        + wideLen(wn, 0) + strLen(sa) + strLen(sb) + @ca + @cb
        + sp + bp + ti + ts + ba2 + bb2;
    printLn(intToStr(total));
    0
}
EOF

"$SIDRA_BIN" -e -o "$TMPDIR/order_swapped.ll" "$TMPDIR/order_swapped.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMPDIR/order_swapped$EXE_EXT" "$TMPDIR/order_swapped.sdr"
OUT2="$("$TMPDIR/order_swapped$EXE_EXT")"
if [ "$OUT2" != "89" ]; then
    echo "FAIL: expected swapped runtime output 89, got '$OUT2'" >&2
    exit 1
fi

# 3. Conservative header attribute intersection soundness:
#    identical-body generic function across String (readonly, dereferenceable_or_null(8)),
#    Cell Int (mutable, dereferenceable_or_null(8)), and Bytes (nonnull, dereferenceable(24)).
cat > "$TMPDIR/attr_meet.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesLen}

data SmallBox { SB0, SB1(Int, SmallBox) }
data LargeBox { LB0, LB1(Int, Int, Int, Int, LargeBox) }

def passThrough(x, n: Int) =
    if (n <= 0) x else passThrough(x, n - 1)

def main(): Int = {
    let s = passThrough("hello", 2);
    let c: Cell Int = cell 42;
    let c2 = passThrough(c, 3);
    let b = bytesNew();
    let b2 = passThrough(b, 6);
    let sb = passThrough(SB1(1, SB0), 4);
    let lb = passThrough(LB1(2, 3, 4, 5, LB0), 5);
    let v1 = match sb { SB0 -> 0, SB1(x, _) -> x };
    let v2 = match lb { LB0 -> 0, LB1(a, b, d, e, _) -> a + b + d + e };
    printLn(intToStr(strLen(s) + @c2 + bytesLen(b2) + v1 + v2));
    0
}
EOF

"$SIDRA_BIN" -e -o "$TMPDIR/attr_meet.ll" "$TMPDIR/attr_meet.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMPDIR/attr_meet$EXE_EXT" "$TMPDIR/attr_meet.sdr"
OUT3="$("$TMPDIR/attr_meet$EXE_EXT")"
if [ "$OUT3" != "62" ]; then
    echo "FAIL: expected attr_meet runtime output 62, got '$OUT3'" >&2
    exit 1
fi

# 4. Freestanding mixed-array C ABI regression (both array width orderings):
#    { i32, [2 x i32], [2 x i64] } (offsetof(xs) == 4) and
#    { i32, [2 x i64], [2 x i32] } (offsetof(ys) == 8).
cat > "$TMPDIR/mixed_abi.sdr" << 'EOF'
extern data Mixed32First {
    tag: Int32,
    xs: CArray N2 Int32,
    ys: CArray N2 Int,
}
extern data Mixed64First {
    tag: Int32,
    ys: CArray N2 Int,
    xs: CArray N2 Int32,
}
pub extern "read_mixed32" def readMixed32(p: Cell Mixed32First): Int =
    i32ToInt(@__rtArrayElem(p.xs, 0))
pub extern "read_mixed64" def readMixed64(p: Cell Mixed64First): Int =
    @__rtArrayElem(p.ys, 0)
EOF

cat > "$TMPDIR/mixed_abi.c" << 'EOF'
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct Mixed32First {
    int32_t tag;
    int32_t xs[2];
    int64_t ys[2];
};
struct Mixed64First {
    int32_t tag;
    int64_t ys[2];
    int32_t xs[2];
};

extern int64_t read_mixed32(struct Mixed32First *p);
extern int64_t read_mixed64(struct Mixed64First *p);

int main(void) {
    struct Mixed32First m32 = { 7, { 11, 22 }, { 33, 44 } };
    struct Mixed64First m64 = { 9, { 55, 66 }, { 77, 88 } };
    if (offsetof(struct Mixed32First, xs) != 4 || offsetof(struct Mixed64First, ys) != 8) {
        fprintf(stderr, "unexpected C offsetof: %zu %zu\n",
                offsetof(struct Mixed32First, xs), offsetof(struct Mixed64First, ys));
        return 2;
    }
    int64_t r32 = read_mixed32(&m32);
    int64_t r64 = read_mixed64(&m64);
    printf("%lld|%lld\n", (long long)r32, (long long)r64);
    return (r32 == 11 && r64 == 55) ? 0 : 1;
}
EOF

"$SIDRA_BIN" --freestanding --no-project -e -o "$TMPDIR/mixed_abi.ll" "$TMPDIR/mixed_abi.sdr"
"$CC" -O0 -Wno-override-module -x ir "$TMPDIR/mixed_abi.ll" -x c "$TMPDIR/mixed_abi.c" -o "$TMPDIR/mixed_abi_o0$EXE_EXT"
"$CC" -O2 -Wno-override-module -x ir "$TMPDIR/mixed_abi.ll" -x c "$TMPDIR/mixed_abi.c" -o "$TMPDIR/mixed_abi_o2$EXE_EXT"
M_O0="$("$TMPDIR/mixed_abi_o0$EXE_EXT")"
M_O2="$("$TMPDIR/mixed_abi_o2$EXE_EXT")"
if [ "$M_O0" != "11|55" ] || [ "$M_O2" != "11|55" ]; then
    echo "FAIL: mixed C ABI mismatch: -O0='$M_O0', -O2='$M_O2' (expected '11|55')" >&2
    exit 1
fi

# 5. Same-offset (8) same-LLVM-type (`ptr`) TBAA / invariant.group isolation:
#    CFnPtr (noscan scalar, invariant.group) vs String (GC ptr, mutable TBAA).
cat > "$TMPDIR/tbaa_iso.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
use std.str.intToStr
extern ptr def cfn_invoke(fn: CFnPtr (Int -> Int), x: Int): Int
def plus1(x: Int): Int = x + 1
data FNode { FDone, FStep(Int, CFnPtr (Int -> Int), FNode) }
data GNode { GEnd, GNext(Int, String, GNode) }
def fsum(t: FNode, n: Int): Int = match t {
    FDone -> n,
    FStep(a, cb, r) -> fsum(r, n + cfn_invoke(cb, a)),
}
def gsum(t: GNode, n: Int): Int = match t {
    GEnd -> n,
    GNext(a, s, r) -> gsum(r, n + strLen(s) + a),
}
def main(): Int = {
    let cb = fnPtrTyped(plus1);
    printLn(intToStr(fsum(FStep(5, cb, FDone), 0) + gsum(GNext(2, "abcd", GEnd), 0)));
    0
}
EOF
cat > "$TMPDIR/tbaa_iso.c" << 'EOF'
#include <stdint.h>
int64_t cfn_invoke(int64_t (*cb)(int64_t), int64_t x) { return cb(x); }
EOF
"$SIDRA_BIN" -e -o "$TMPDIR/tbaa_iso.ll" "$TMPDIR/tbaa_iso.sdr"
"$CC" -c -O2 "$TMPDIR/tbaa_iso.c" -o "$TMPDIR/tbaa_iso_c.o"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 "$TMPDIR/tbaa_iso_c.o" -o "$TMPDIR/tbaa_iso$EXE_EXT" "$TMPDIR/tbaa_iso.sdr"
TBAA_OUT="$("$TMPDIR/tbaa_iso$EXE_EXT")"
if [ "$TBAA_OUT" != "12" ]; then
    echo "FAIL: tbaa_iso expected 12, got '$TBAA_OUT'" >&2
    exit 1
fi

# Verify IR invariants via Python (with balanced-paren signature parsing)
"$PYTHON" - "$TMPDIR/helpers_and_dedup.ll" "$TMPDIR/order_swapped.ll" "$TMPDIR/attr_meet.ll" "$TMPDIR/mixed_abi.ll" "$TMPDIR/tbaa_iso.ll" << 'PYEOF'
import re, sys

def split_top_level_commas(s):
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "({[<": depth += 1
        elif ch in ")}]>": depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append("".join(cur).strip())
    return parts

def split_define_header(hdr):
    """Return (ret_prefix, sym, params_list, fn_attrs) using balanced parens."""
    m = re.search(r"(@(?:\"[^\"]+\"|[^\s(]+))\s*\(", hdr)
    assert m, f"cannot locate symbol in define header: {hdr}"
    ret_prefix = hdr[:m.start()].strip()
    sym = m.group(1)
    open_idx = m.end() - 1
    depth = 0
    close_idx = -1
    for i in range(open_idx, len(hdr)):
        if hdr[i] == "(": depth += 1
        elif hdr[i] == ")":
            depth -= 1
            if depth == 0:
                close_idx = i
                break
    assert close_idx > open_idx, f"unbalanced parens in define header: {hdr}"
    params_str = hdr[open_idx + 1:close_idx].strip()
    params = split_top_level_commas(params_str) if params_str else []
    fn_attrs = hdr[close_idx + 1:].strip()
    return ret_prefix, sym, params, fn_attrs

def parse_fns(path):
    fns = {}
    cur_sym = None
    cur_hdr = None
    cur_body = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("define "):
                _, sym, _, _ = split_define_header(s)
                cur_sym = sym
                cur_hdr = s
                cur_body = []
            elif cur_sym is not None:
                if s == "}":
                    fns[cur_sym] = (cur_hdr, cur_body)
                    cur_sym = None
                else:
                    cur_body.append(s)
    return fns

def check_ir(path, label):
    fns = parse_fns(path)
    # (a) Physical field helpers (@.f* / #0): no two load/store helpers share identical
    #     (op, byteOffset, load/store instruction incl. invGroup, tbaa, valTy, align).
    hlp_sigs = {}
    for sym, (hdr, body) in fns.items():
        if not (hdr.endswith("#0 {") or sym.startswith("@.f")):
            continue
        geps = [l for l in body if "getelementptr inbounds i8," in l]
        loads = [l for l in body if re.search(r"=\s*load\b", l)]
        stores = [l for l in body if re.match(r"^store\b", l)]
        if len(loads) == 1 and not stores and len(geps) <= 1:
            off = 0
            if geps:
                mo = re.search(r"i64\s+(\d+)", geps[0])
                off = int(mo.group(1)) if mo else geps[0]
            norm_l = re.sub(r",ptr\s+%[A-Za-z0-9_]+", ",ptr %P", loads[0])
            norm_l = re.sub(r",\s*ptr\s+%[A-Za-z0-9_]+", ", ptr %P", norm_l)
            norm_l = re.sub(r"^%[A-Za-z0-9_]+\s*=\s*", "", norm_l)
            key = ("load", off, norm_l)
            assert key not in hlp_sigs, f"[{label}] duplicate physical load helper {sym} and {hlp_sigs[key]}: {key}"
            hlp_sigs[key] = sym
        elif len(stores) == 1 and not loads and len(geps) <= 1:
            off = 0
            if geps:
                mo = re.search(r"i64\s+(\d+)", geps[0])
                off = int(mo.group(1)) if mo else geps[0]
            norm_s = re.sub(r",ptr\s+%[A-Za-z0-9_]+", ",ptr %P", stores[0])
            norm_s = re.sub(r",\s*ptr\s+%[A-Za-z0-9_]+", ", ptr %P", norm_s)
            key = ("store", off, norm_s)
            assert key not in hlp_sigs, f"[{label}] duplicate physical store helper {sym} and {hlp_sigs[key]}: {key}"
            hlp_sigs[key] = sym

    # (b) Distinct physical offsets: offset 8 (List tail) and offset 16 (WideNode tail).
    load_offsets = {k[1] for k in hlp_sigs if k[0] == "load"}
    assert 8 in load_offsets, f"[{label}] expected offset-8 physical load helper, got {load_offsets}"
    assert 16 in load_offsets, f"[{label}] expected offset-16 physical load helper for WideNode, got {load_offsets}"

    # (c) Cascade dedup: List String, List BoxA, List BoxB all have tail at offset 8
    #     and MUST collapse into ONE surviving pointer-generic `std.list.lenLoop`
    #     (while scalar `List Int` may have a separate pure-scalar region specialization)!
    len_loops = [(sym, hdr) for sym, (hdr, _) in fns.items() if "std.list.lenLoop" in sym and "$gs$region$" not in sym]
    assert len(len_loops) == 1, f"[{label}] expected non-region lenLoop to cascade-dedup to 1, got {len(len_loops)}: {len_loops}"

    # (e) `identityPair` merged String (readonly) and Cell Int (mutable): verify params strictly!
    id_pairs = [(sym, hdr) for sym, (hdr, _) in fns.items() if "identityPair" in sym]
    assert len(id_pairs) == 1, f"[{label}] expected identityPair to dedup to 1, got {len(id_pairs)}: {id_pairs}"
    ip_ret, _, ip_params, ip_attrs = split_define_header(id_pairs[0][1])
    assert len(ip_params) == 3, f"[{label}] unexpected identityPair params: {ip_params}"
    for pi in (0, 1):
        assert "readonly" not in ip_params[pi], f"[{label}] UNSOUND: param {pi} kept readonly: {ip_params[pi]}"
        assert "dereferenceable_or_null(8)" in ip_params[pi], f"[{label}] expected dereferenceable_or_null(8) on param {pi}: {ip_params[pi]}"
        assert "nonnull" not in ip_params[pi], f"[{label}] UNSOUND: nonnull on param {pi}: {ip_params[pi]}"

    return (ip_ret, ip_params, ip_attrs), split_define_header(len_loops[0][1])

ip1, ll1 = check_ir(sys.argv[1], "normal")
ip2, ll2 = check_ir(sys.argv[2], "swapped")
assert (ll1[0], ll1[2], ll1[3]) == (ll2[0], ll2[2], ll2[3]), f"order-dependent lenLoop signature: {ll1} vs {ll2}"
assert ip1 == ip2, f"order-dependent identityPair signature: {ip1} vs {ip2}"

# Check attr_meet with balanced-paren parsing:
# - fastcc group: String (readonly, dereferenceable_or_null(8)), Cell Int (mutable, dereferenceable_or_null(8)),
#   and Bytes (nonnull, dereferenceable(24)) MUST merge into 1 `fastcc` fn:
#   - Return MUST have exact `dereferenceable_or_null(8)` (NO `nonnull`, NO `dereferenceable(24)`)
#   - Param 0 MUST have exact `dereferenceable_or_null(8)` (NO `readonly`, NO `nonnull`, NO `dereferenceable(24)`)
# - ccc (%fvs) group: SmallBox & LargeBox merge into 1 `%fvs` fn (never merged with fastcc).
afns = parse_fns(sys.argv[3])
pts_fast = [(sym, hdr) for sym, (hdr, _) in afns.items() if "passThrough" in sym and "fastcc" in hdr]
pts_cls = [(sym, hdr) for sym, (hdr, _) in afns.items() if "passThrough" in sym and "fastcc" not in hdr]
assert len(pts_fast) == 1, f"expected String/Cell/Bytes fastcc passThrough to dedup to 1 fn, got {len(pts_fast)}: {pts_fast}"
assert len(pts_cls) == 1, f"expected SmallBox/LargeBox %fvs passThrough to dedup to 1 fn, got {len(pts_cls)}: {pts_cls}"
pt_ret, _, pt_params, _ = split_define_header(pts_fast[0][1])
assert len(pt_params) == 2, f"unexpected passThrough params: {pt_params}"
assert "dereferenceable_or_null(8)" in pt_ret, f"expected exact dereferenceable_or_null(8) on return: {pt_ret}"
assert "nonnull" not in pt_ret and "dereferenceable(" not in pt_ret, f"UNSOUND return attrs: {pt_ret}"
assert "readonly" not in pt_params[0], f"UNSOUND: merged passThrough kept readonly on mutable Cell param: {pt_params[0]}"
assert "nonnull" not in pt_params[0] and "dereferenceable(" not in pt_params[0], f"UNSOUND param 0 attrs: {pt_params[0]}"
assert "dereferenceable_or_null(8)" in pt_params[0], f"expected exact dereferenceable_or_null(8) on param 0: {pt_params[0]}"

# Check mixed_abi.ll: generic struct field 1 MUST use typed GEP (NOT `i8, i64 8` heuristic).
mfns = parse_fns(sys.argv[4])
r32 = [(sym, body) for sym, (_, body) in mfns.items() if "readMixed32" in sym]
assert len(r32) == 1, f"expected readMixed32 in mixed_abi.ll, got {list(mfns.keys())}"
r32_body = "\n".join(r32[0][1])
assert "getelementptr inbounds i8, ptr" not in r32_body, f"UNSOUND: readMixed32 used byte-offset heuristic GEP:\n{r32_body}"
assert "i32 0, i32 1" in r32_body or "i32 0,i32 1" in r32_body, f"expected typed field-1 GEP in readMixed32:\n{r32_body}"

# Check tbaa_iso.ll: CFnPtr (noscan scalar, invariant.group) vs String (GC ptr, mutable TBAA)
# at identical offset 8 and identical LLVM type `ptr` MUST stay in distinct load/store helpers!
tfns = parse_fns(sys.argv[5])
off8_loads = []
off8_stores = []
for sym, (hdr, body) in tfns.items():
    if not (hdr.endswith("#0 {") or sym.startswith("@.f")):
        continue
    if any("i64 8" in l and "getelementptr inbounds i8," in l for l in body):
        for l in body:
            if re.search(r"=\s*load ptr,", l):
                off8_loads.append((sym, l))
            elif re.match(r"^store ptr\b", l):
                off8_stores.append((sym, l))
for kind, items in (("load", off8_loads), ("store", off8_stores)):
    tbaa_tags = set()
    has_inv = False
    has_mut = False
    for sym, instr in items:
        mt = re.search(r"!tbaa\s*(!\d+)", instr)
        assert mt, f"tbaa_iso: expected !tbaa on off-8 ptr {kind} helper {sym}: {instr}"
        tbaa_tags.add(mt.group(1))
        if "!invariant.group" in instr:
            has_inv = True
        else:
            has_mut = True
    assert len(tbaa_tags) >= 2 and has_inv and has_mut, (
        f"tbaa_iso: expected distinct TBAA + inv/mut off-8 ptr {kind} helpers for CFnPtr vs String, got: {items}"
    )

print("PASS: physical fieldHelper sharing, offset/type/CFnPtr-vs-String TBAA isolation, lenLoop cascade dedup, order independence, balanced-paren attr meet, and mixed-array C ABI verified!")
PYEOF
