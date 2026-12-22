#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

# 1. Test physical offset sharing, non-merging of distinct offset/align/TBAA,
#    and cascade deduplication of polymorphic list loops.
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

# 3. Dedicated test for dedup header attribute conservative intersection soundness:
#    identical-body generic function across String (readonly, dereferenceable_or_null(8)),
#    Cell Int (mutable), SmallBox (8B), and LargeBox (32B).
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

# Verify IR invariants via Python
"$PYTHON" - "$TMPDIR/helpers_and_dedup.ll" "$TMPDIR/order_swapped.ll" "$TMPDIR/attr_meet.ll" << 'PYEOF'
import re, sys

def parse_fns(path):
    fns = {}
    cur_sym = None
    cur_hdr = None
    cur_body = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("define "):
                m = re.match(r"^define\s+.*?(@(?:\"[^\"]+\"|[^\s(]+))\s*\(", s)
                assert m, f"cannot parse define: {s}"
                cur_sym = m.group(1)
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

    # (b) Verify distinct physical offsets: offset 8 (List Int/String/BoxA/BoxB tail)
    #     and offset 16 (WideNode tail) exist as separate helpers (never conflated).
    load_offsets = {k[1] for k in hlp_sigs if k[0] == "load"}
    assert 8 in load_offsets, f"[{label}] expected offset-8 physical load helper, got {load_offsets}"
    assert 16 in load_offsets, f"[{label}] expected offset-16 physical load helper for WideNode, got {load_offsets}"
    # Verify non-merging of scalar (invariant.group / scalar tbaa) vs ptr (mutable / ptr tbaa)
    off8_loads = [k for k in hlp_sigs if k[0] == "load" and k[1] == 8]
    assert len(off8_loads) >= 2 or any(
        "!invariant.group" in k[2] for k in hlp_sigs
    ), f"[{label}] expected scalar vs ptr TBAA separation among helpers: {hlp_sigs}"

    # (c) Verify cascade dedup: List Int, List String, List BoxA, List BoxB all have tail
    #     at physical offset 8 and MUST collapse into ONE surviving `std.list.lenLoop`!
    len_loops = [(sym, hdr) for sym, (hdr, _) in fns.items() if "std.list.lenLoop" in sym]
    assert len(len_loops) == 1, f"[{label}] expected List Int/String/BoxA/BoxB lenLoop to cascade-dedup to 1, got {len(len_loops)}: {len_loops}"

    # (d) Verify `identityPair` merged String (readonly) and Cell Int (mutable) safely.
    id_pairs = [(sym, hdr) for sym, (hdr, _) in fns.items() if "identityPair" in sym]
    assert len(id_pairs) == 1, f"[{label}] expected identityPair to dedup to 1, got {len(id_pairs)}: {id_pairs}"
    ip_params = id_pairs[0][1].split("(", 1)[1].split(")", 1)[0]
    assert "readonly" not in ip_params, f"[{label}] UNSOUND: identityPair kept readonly on mutable Cell param: {id_pairs[0][1]}"

    return hlp_sigs, len_loops, id_pairs

h1, ll1, ip1 = check_ir(sys.argv[1], "normal")
h2, ll2, ip2 = check_ir(sys.argv[2], "swapped")
assert ll1[0][1].split("@", 1)[0] == ll2[0][1].split("@", 1)[0], f"order-dependent lenLoop ret attrs: {ll1[0][1]} vs {ll2[0][1]}"
assert ll1[0][1].split("(", 1)[1] == ll2[0][1].split("(", 1)[1], f"order-dependent lenLoop param attrs: {ll1[0][1]} vs {ll2[0][1]}"
assert ip1[0][1].split("@", 1)[0] == ip2[0][1].split("@", 1)[0], f"order-dependent identityPair ret attrs: {ip1[0][1]} vs {ip2[0][1]}"
assert ip1[0][1].split("(", 1)[1] == ip2[0][1].split("(", 1)[1], f"order-dependent identityPair param attrs: {ip1[0][1]} vs {ip2[0][1]}"

# Check attr_meet:
# - fastcc group: String (readonly, dereferenceable_or_null(8)), Cell Int (mutable, dereferenceable_or_null(8)),
#   and Bytes (nonnull, dereferenceable(24)) MUST merge into 1 `fastcc` fn with conservative meet:
#   NO `readonly`, NO `nonnull`, and `dereferenceable_or_null(8)` (min(8, 24) = 8)!
# - ccc (%fvs) group: SmallBox & LargeBox (region-allocated) MUST merge into 1 `%fvs` fn,
#   never conflated with the `fastcc` group (calling convention soundness)!
afns = parse_fns(sys.argv[3])
pts_fast = [(sym, hdr) for sym, (hdr, _) in afns.items() if "passThrough" in sym and "fastcc" in hdr]
pts_cls = [(sym, hdr) for sym, (hdr, _) in afns.items() if "passThrough" in sym and "fastcc" not in hdr]
assert len(pts_fast) == 1, f"expected String/Cell/Bytes fastcc passThrough to dedup to 1 fn, got {len(pts_fast)}: {pts_fast}"
assert len(pts_cls) == 1, f"expected SmallBox/LargeBox %fvs passThrough to dedup to 1 fn, got {len(pts_cls)}: {pts_cls}"
pt_hdr = pts_fast[0][1]
param_part = pt_hdr.split("(", 1)[1].split(")", 1)[0]
assert "readonly" not in param_part, f"UNSOUND: merged passThrough kept readonly on mutable Cell param: {pt_hdr}"
assert "nonnull" not in pt_hdr, f"UNSOUND: merged passThrough kept nonnull when a member is nullable: {pt_hdr}"
for m in re.finditer(r"dereferenceable(?:_or_null)?\((\d+)\)", pt_hdr):
    assert int(m.group(1)) <= 8, f"UNSOUND: merged passThrough kept dereferenceable({m.group(1)}) > min(8): {pt_hdr}"
assert "dereferenceable(" not in pt_hdr, f"UNSOUND: merged passThrough kept non-null dereferenceable(N) when a member is or_null: {pt_hdr}"

print("PASS: physical fieldHelper sharing, offset/type/TBAA isolation, lenLoop cascade dedup, order independence, and conservative attr meet verified!")
print("  lenLoop:", ll1[0][1])
print("  identityPair:", ip1[0][1])
print("  passThrough:", pt_hdr)
PYEOF
