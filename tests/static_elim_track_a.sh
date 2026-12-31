#!/bin/sh
# Residual per-function IR & JOBS=1/4 determinism checks for static_elim_track_a
# (runtime tests live in tests/suites/static_elim_track_a.sdr; strict signature/module IR checks
# live in tests/cases/migrated/static_elim_track_a/).
set -eu

SIDRA_TEST_PREFIX="sidra_static_elim_ta"
. "$(dirname "$0")/lib_llvm_test.sh"

cat > "$TMP_DIR/per_fn_checks.sdr" << 'EOF'
use std.str.intToStr
use std.control.{Mappable, Filterable, Foldable, Len, (|>), map, filter, foldl, any, findMap, len}
use std.option.{Option, Some, None}
use std.vec.Vec
use std.map.{Map, mapKeys}

extern "sdr_sys_getpid" def c_getpid(): Int
data BoxedPair { BoxedPair(Int, String) }
pub def makeAndRead(k: Int): Int = {
    let p = BoxedPair(k, "s" + intToStr(k));
    let pid = c_getpid();
    match p { BoxedPair(a, s) -> a + strLen(s) + (if (pid > 0) 1 else 0) }
}
pub def readMutArrStr(a: MutArray String, i: Int): Int = strLen(arrayGet(a, i))
data InlineHost { InlineHost(Cell String, String) }
pub def readInlineHostBoth(h: InlineHost): Int = match h {
    InlineHost(mc, imm) -> { mc <- imm + "!"; strLen(@mc) + strLen(imm) },
}
pub def pipeList(xs: List Int): Int =
    xs |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))
pub def pipeVec(v: Vec Int): Int =
    v |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))
pub def pipeMutArr(a: MutArray Int): Int =
    a |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))
pub def pipeImmArr(a: ImmArray Int): Int =
    a |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))
pub def pipeMutArrLen(a: MutArray Int): Int =
    a |> (s -> map(s, x -> x + 1)) |> (s -> len(s))
pub def pipeImmArrFilterLen(a: ImmArray Int): Int =
    a |> (s -> map(s, x -> x * 2 + 1)) |> (s -> filter(s, y -> y > 5)) |> (s -> len(s))
pub def pipeVecAnyFind(v: Vec Int): Int = {
    let hit = v |> (s -> map(s, x -> x * 10)) |> (s -> filter(s, y -> y >= 20)) |> (s -> any(s, y -> y == 30));
    let fm = v |> (s -> map(s, x -> x + 1)) |> (s -> findMap(s, y -> if (y == 4) Some(y * 10) else None));
    (if (hit) 1 else 0) + (fm ?? 0)
}
pub def pipeMapKeysPipe(m: Map Int Int): Int =
    mapKeys(m) |> (s -> map(s, k -> k * 2)) |> (s -> filter(s, x -> x >= 4)) |> (s -> foldl(s, 0, (a, b) -> a + b))
def main(): Void = ()
EOF

SIDRA_JOBS=1 "$SIDRA_BIN" -c --no-project --no-cache -e -o "$TMP_DIR/per_fn_j1.ll" "$TMP_DIR/per_fn_checks.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" -c --no-project --no-cache -e -o "$TMP_DIR/per_fn_j4.ll" "$TMP_DIR/per_fn_checks.sdr"
diff -u "$TMP_DIR/per_fn_j1.ll" "$TMP_DIR/per_fn_j4.ll"

"$PYTHON" - "$TMP_DIR/per_fn_j1.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
assert "call i64 @sdr_sched_enter_blocking(" not in ll
assert "call void @sdr_sched_leave_blocking(" not in ll
m_mr = re.search(r"define [^\n]*@__sdr_fn_makeAndRead\([^\n]*\{(.*?)\n\}", ll, re.S)
assert m_mr and "@__sdr_rc_dup_mt(" not in m_mr.group(1) and "@__sdr_rc_drop_mt(" not in m_mr.group(1)
b_mut = re.search(r"define [^\n]*@__sdr_fn_readMutArrStr\([^\n]*\{(.*?)\n\}", ll, re.S).group(1)
assert any("load ptr," in ln for ln in b_mut.splitlines())
assert not any("load ptr," in ln and "!invariant.group" in ln for ln in b_mut.splitlines())
b_ih = re.search(r"define [^\n]*@__sdr_fn_readInlineHostBoth\([^\n]*\{(.*?)\n\}", ll, re.S).group(1)
assert not any("load ptr," in ln and "!invariant.group" in ln for ln in b_ih.splitlines())
helpers = re.findall(r"@(\.f[A-Z]\w*)\(", b_ih)
extra = []
for h in helpers:
    mh = re.search(rf"define internal [^\n]*@{re.escape(h)}\([^\n]*\{{(.*?)\n\}}", ll, re.S)
    if mh:
        extra.append(mh.group(1))
b_ih_full = b_ih + "\n" + "\n".join(extra)
assert any("load ptr," in ln and re.search(r"!invariant\.group\s*!0\b", ln) for ln in b_ih_full.splitlines())
for fn in ["pipeList", "pipeVec", "pipeMutArr", "pipeImmArr", "pipeMutArrLen", "pipeImmArrFilterLen", "pipeVecAnyFind", "pipeMapKeysPipe"]:
    m = re.search(rf"(define [^\n]*@__sdr_fn_{fn}\([^\n]*)\n(.*?)\n\}}", ll, re.S)
    assert m, f"{fn} missing"
    hdr, body = m.group(1), m.group(2)
    for forbidden in ("rc_alloc", "vecWithCap", "arrayNewZeroed", "listMap", "listFilter", "Mappable", "Filterable", "bar_gt"):
        assert forbidden not in body, f"{fn} not fused ({forbidden}):\n{body}"
    if fn == "pipeMutArrLen":
        assert "willreturn memory(read) nosync nofree" in hdr, hdr
PY
echo "PASS [static_elim_track_a_residual]: per-function IR invariants + JOBS=1/4 diff OK"
