#!/bin/sh
# Regression & soundness tests for:
#   1. Inline large-array card-table write barrier (`.wbs`, `headerLargeCardBit`)
#   2. Static non-young value & fresh-allocation write barrier elimination
#   3. Round-1 P1 soundness regressions (direct runtime intrinsics, match guard fallthrough,
#      shadowed leaf builtin inside loop, nullable/switch pattern binder shadowing)
#   4. `parTabulate` per-slot write barrier (including >4 KB array with minor GC during callback)
#   5. TRMC `fcLoopDepth` (TLAB inline + TLS hoist) & null-base vs dynamic-base backfill WB
set -eu

SIDRA_TEST_PREFIX="sidra_large_arr_wb"
. "$(dirname "$0")/lib_llvm_test.sh"

extract_fn_ir() {
    ll_file="$1"
    fn_pat="$2"
    awk -v pat="$fn_pat" '
        $0 ~ "^define .*" pat "\\(" { in_fn = 1 }
        in_fn { print }
        in_fn && /^}/ { in_fn = 0 }
    ' "$ll_file"
}

cat > "$TMP_DIR/wb_suite.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.control.map
use std.list.listAppend
use std.vec.{Vec, vecWithCap, vecPush, vecSet, vecGetOr, vecLen}
use std.str.{intToStr, floatToStr}
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesLen}
use sys.gc.{trim, setThresholds}

extern "rc_total_alloc_count" def rcAllocCount(): Int

data ThreeTok {
    TNone,
    TOne(String),
    TTwo(String),
}

// User-defined function shadowing leaf builtin `bitAnd` that allocates & triggers GC (P1-3).
def bitAnd(a: Int, b: Int): Int = {
    let junk = for (junk = (arrayNew(4096, "ba")), j = 0) {
        if (j < 12) {
            let junk = arrayNew(4096, "ba-" + intToStr(j));
            continue(junk, j + 1)
        } else junk
    };
    let _ = junk;
    trim();
    if (a == b) a else (a + b) - a - b + (a % 2)
}

pub def oldConstWrite(arr: MutArray (Option String), n: Int): Int = {
    for (i = 0) {
        if (i < n) {
            let k = i;
            arraySet(arr, k, if ((k & 1) == 0) None else Some("const-val"));
            continue(k + 1)
        }
    };
    n
}

pub def freshFillCopy(src: MutArray String, n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    for (i = 0) {
        if (i < n) {
            let k = i;
            arraySet(dst, k, arrayGet(src, k));
            continue(k + 1)
        }
    };
    dst
}

pub def freshFillScoped(src: MutArray String, n: Int): Int = {
    let dst: MutArray String = arrayNewZeroed(n);
    for (i = 0) {
        if (i < n) {
            let k = i;
            arraySet(dst, k, arrayGet(src, k));
            continue(k + 1)
        }
    };
    arrayLen(dst)
}

pub def freshAllocRhs(n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    for (i = 0) {
        if (i < n) {
            let k = i;
            arraySet(dst, k, "dyn-" + intToStr(k));
            continue(k + 1)
        }
    };
    dst
}

// P1-1: `gcTrim()` followed by `floatToStr` (allocCopyNulStr) writing into a just-allocated array.
pub def gcTrimAndFloatToStr(f: Float): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    trim();
    arraySet(dst, 0, floatToStr(f));
    dst
}

// Round 2 regression 1: `inlinedFmtOpt` / `tryEmitInlinedIntToStrAlloc` emits `@gc_alloc_atomic_uninit`
// directly via `emitAtomicBytes`; `emitBlockLine` must automatically invalidate `dst`.
pub def inlinedIntToStrFreshWrite(x: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    arraySet(dst, 0, intToStr(x));
    dst
}

// Round 2 regression 2: `floatedBytesPushOpt` emits `ensureExtra`/`bytesPushStr` via
// `emitDirectVoidCall2` (inside a dedicated sub-block so `TmLet`'s body is directly
// `TmApplyDir`); `emitBlockLine` must automatically invalidate `dst`.
pub def floatedBytesPushFreshWrite(buf: Bytes, dyn: String): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    {
        let tmp = "pfx-" + dyn;
        bytesPushStr(buf, tmp)
    };
    arraySet(dst, 0, dyn);
    dst
}

def guardForceGc(x: Int): Bool = {
    let junk = for (junk = (arrayNew(4096, "g")), j = 0) {
        if (j < 12) {
            let junk = arrayNew(4096, "g-" + intToStr(j));
            continue(junk, j + 1)
        } else junk
    };
    let _ = junk;
    trim();
    x < 0
}

// P1-2: First arm guard triggers GC and returns false; fallback arm must still emit `.wbs`.
pub def guardFailFreshWrite(x: Int, dyn: String): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    match x {
        v if (guardForceGc(v)) -> arraySet(dst, 0, "never"),
        _ -> arraySet(dst, 0, dyn),
    };
    dst
}

// P1-3: Loop invokes shadowed `bitAnd` after writing `dst`; next iteration can find `dst` Old.
pub def shadowedLeafInLoop(src: MutArray String, n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let k = i;
            arraySet(dst, k, arrayGet(src, k));
            let acc = acc + bitAnd(k, 1);
            continue(k + 1, acc)
        } else acc
    };
    if (acc < 0) panic("impossible");
    dst
}

pub def shadowedStaticWrite(arr: MutArray String, opt: Option String): Void = {
    let s = "const-outer";
    let v = match opt {
        Some(s) -> s,
        None -> s,
    };
    arraySet(arr, 0, v)
}

pub def shadowedStaticWrite2(arr: MutArray String, dyn: String): Void = {
    let s = "const-outer";
    let s = dyn;
    arraySet(arr, 0, s)
}

// P1-4a: Nullable niche `Some(s)` arm directly writes shadowed dynamic `s` into an Old array.
pub def nullableShadowDirectWrite(arr: MutArray String, opt: Option String): Void = {
    let s = "const-outer";
    match opt {
        None -> (),
        Some(s) -> arraySet(arr, 0, s),
    }
}

// P1-4b: ADT switch arms directly write shadowed dynamic `s` into an Old array.
pub def switchShadowDirectWrite(arr: MutArray String, tok: ThreeTok): Void = {
    let s = "const-outer";
    match tok {
        TNone -> (),
        TOne(s) -> arraySet(arr, 0, s),
        TTwo(s) -> arraySet(arr, 1, s),
    }
}

pub def freshEscapedInLoop(holder: Cell (MutArray String), src: MutArray String, n: Int): Void = {
    let dst: MutArray String = arrayNewZeroed(n);
    for (i = 0) {
        if (i < n) {
            let k = i;
            if (k == 0) {
                holder <- dst
            };
            arraySet(dst, k, arrayGet(src, k));
            continue(k + 1)
        }
    }
}

pub def heavyTrmcListMap(xs: List Int): List Int =
    map(xs, x -> (x + 1) ^ ((x * 3) + 7))

pub def customTrmcMap(xs: List Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons((h + 1) ^ ((h * 3) + 7), customTrmcMap(t)),
}

pub def dynTailListAppend(xs: List Int, tail: List Int): List Int =
    listAppend(xs, tail)

pub def parTabulateStrings(n: Int): ImmArray String =
    parTabulate(n, i -> "p-" + intToStr(i))

pub def parTabulateLargeWithGc(n: Int): ImmArray String =
    parTabulate(n, i -> {
        let tag = intToStr(i);
        // Trigger heap churn across chunks so minor GC fires during parTabulate callbacks.
        if ((i % 16) == 0) {
            let _ = arrayNew(2048, "pt-" + tag);
            ()
        };
        "lp-" + tag
    })

def forcePromote(): Void = {
    let junk = for (junk = (arrayNew(8192, "j")), j = 0) {
        if (j < 80) {
            let junk = arrayNew(8192, "j-" + intToStr(j));
            continue(junk, j + 1)
        } else junk
    };
    let _ = junk;
    ()
}

def listNthOr(xs: List Int, idx: Int, fallback: Int): Int = {
    let cur = cell xs;
    let i = cell 0;
    let out = cell fallback;
    let running = cell true;
    for () {
        if (@running) {
            match @cur {
                Nil -> { running <- false },
                Cons(h, rest) ->
                    if (@i == idx) {
                        out <- h;
                        running <- false
                    } else {
                        cur <- rest;
                        i <- @i + 1
                    },
            };
            continue()
        }
    };
    @out
}

def main(): Void = {
    let n = 2048;
    let ptrArr: MutArray (Option String) = arrayNew(n, None);
    let structArr: MutArray (Int, String) = arrayNew(n, (0, ""));
    let vec: Vec (Option String) = vecWithCap(n);
    for (i0 = 0) {
        if (i0 < n) {
            vecPush(vec, None);
            continue(i0 + 1)
        }
    };
    forcePromote();

    // Multi-round old large array mutations across minor GCs (verifies per-card & straddling 16B elems)
    for (r = 0) {
        if (r < 12) {
            let tag = intToStr(r);
            for (k = 0) {
                if (k < n) {
                    let idx = k;
                    let s = "v-" + tag + "-" + intToStr(idx);
                    arraySet(ptrArr, idx, Some(s));
                    arraySet(structArr, idx, (idx + r, s));
                    vecSet(vec, idx, Some(s));
                    continue(idx + 1)
                }
            };
            let g = for (g = (arrayNew(4096, "g")), j = 0) {
                if (j < 20) {
                    let g = arrayNew(4096, "g-" + tag + "-" + intToStr(j));
                    continue(g, j + 1)
                } else g
            };
            let _ = g;
            let checkIdx = (r * 97) & (n - 1);
            let expected = "v-" + tag + "-" + intToStr(checkIdx);
            let ok1 = match arrayGet(ptrArr, checkIdx) {
                Some(s) -> s == expected,
                None -> false,
            };
            let (sv, ss) = arrayGet(structArr, checkIdx);
            let ok2 = sv == checkIdx + r && ss == expected;
            let ok3 = match vecGetOr(vec, checkIdx, None) {
                Some(s) -> s == expected,
                None -> false,
            };
            if (!ok1 || !ok2 || !ok3) panic("old large array corruption");
            continue(r + 1)
        }
    };

    // Exercise constant, fresh, P1-1..P1-4, P2-1 parTabulate (>4 KB + minor GC), and P2-2 TRMC helpers
    let _ = oldConstWrite(ptrArr, n);
    let src: MutArray String = arrayNew(64, "seed");
    let copied = freshFillCopy(src, 64);
    let scopedLen = freshFillScoped(src, 64);
    let dynArr = freshAllocRhs(64);
    forcePromote();

    let trimArr = gcTrimAndFloatToStr(3.5);
    let inlIntArr = inlinedIntToStrFreshWrite(123456);
    let fbuf = bytesNew();
    let floatPushArr = floatedBytesPushFreshWrite(fbuf, "fp-" + intToStr(55));
    let gDyn = "gdyn-" + intToStr(42);
    let guardArr = guardFailFreshWrite(7, gDyn);
    let shadowLoopArr = shadowedLeafInLoop(src, 16);

    shadowedStaticWrite(dynArr, Some("dyn-s"));
    shadowedStaticWrite2(dynArr, "dyn-s2");
    nullableShadowDirectWrite(dynArr, Some("null-dyn-" + intToStr(9)));
    let nullRes = arrayGet(dynArr, 0);
    switchShadowDirectWrite(dynArr, TOne("sw1-" + intToStr(11)));
    let sw1Res = arrayGet(dynArr, 0);
    switchShadowDirectWrite(dynArr, TTwo("sw2-" + intToStr(13)));
    let sw2Res = arrayGet(dynArr, 1);

    let holder: Cell (MutArray String) = cell dynArr;
    freshEscapedInLoop(holder, src, 64);
    let ptab = parTabulateStrings(128);

    // P2-1: >4 KB parTabulate (1024 ptr elems = 8200 B > 4096 B) with concurrent RC churn during callback
    setThresholds(65536, 16777216);
    let allocBefore = rcAllocCount();
    let ptabLg = parTabulateLargeWithGc(1024);
    let allocAfter = rcAllocCount();
    if (allocAfter <= allocBefore) panic("expected RC allocations during large parTabulate");
    let okPtabLg = for (okPtabLg = true, pi = 0) {
        if (pi < 1024) {
            let idx = pi;
            let okPtabLg = if (immArrayGet(ptabLg, idx) != "lp-" + intToStr(idx)) {
                 false
            } else okPtabLg;
            continue(okPtabLg, idx + 1)
        } else okPtabLg
    };

    let base = [1, 2, 3, 4, 5];
    let base2 = [10, 20, 30];
    let mapped = heavyTrmcListMap(base);
    let mapped2 = heavyTrmcListMap(base2);
    let trmcCustom = customTrmcMap(base);
    let app = dynTailListAppend(base, [6, 7]);
    let okConst = match arrayGet(ptrArr, 0) { None -> true, Some(_) -> false }
        && match arrayGet(ptrArr, 1) { Some(s) -> s == "const-val", None -> false };
    let okApp = listNthOr(app, 0, -1) == 1
        && listNthOr(app, 4, -1) == 5
        && listNthOr(app, 5, -1) == 6
        && listNthOr(app, 6, -1) == 7
        && listNthOr(app, 7, -1) == -1;
    let okRest = arrayGet(copied, 63) == "seed"
        && scopedLen == 64
        && arrayGet(trimArr, 0) == "3.5"
        && arrayGet(inlIntArr, 0) == "123456"
        && arrayGet(floatPushArr, 0) == "fp-55"
        && bytesLen(fbuf) == 9
        && arrayGet(guardArr, 0) == gDyn
        && arrayGet(shadowLoopArr, 15) == "seed"
        && nullRes == "null-dyn-9"
        && sw1Res == "sw1-11"
        && sw2Res == "sw2-13"
        && arrayGet(@holder, 63) == "seed"
        && immArrayGet(ptab, 127) == "p-127"
        && okPtabLg
        && match mapped { Cons(h, _) -> h == ((1 + 1) ^ ((1 * 3) + 7)), Nil -> false }
        && match mapped2 { Cons(h, _) -> h == ((10 + 1) ^ ((10 * 3) + 7)), Nil -> false }
        && match trmcCustom { Cons(h, _) -> h == ((1 + 1) ^ ((1 * 3) + 7)), Nil -> false }
        && okApp;
    if (okConst && okRest) printLn("WB_TRMC_OK")
    else panic("helper check failed")
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/wb_suite.sdr" -o "$TMP_DIR/wb_suite.ll"
"$CC" $HOST_CC_TARGET -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/wb_suite.ll" -o "$TMP_DIR/wb_suite_opt.ll"

# 1. Pure Perceus RC eliminates ALL generational GC write barriers (`@.wb`, `@.wbs`, `@gc_write_barrier*`)
if grep -qE "@\.wbs?\(|@gc_write_barrier|@__sdr_tlab_alloc|@gc_alloc" "$TMP_DIR/wb_suite.ll"; then
    echo "FAIL [rc_zero_legacy_wb]: unexpected legacy GC write barrier or TLAB symbol in wb_suite.ll" >&2
    exit 1
fi

# 2. Verify Round 2 regression IR shapes really hit direct inline intToStr & floated Bytes push paths
INL_INT_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_fn_inlinedIntToStrFreshWrite")"
if ! printf '%s\n' "$INL_INT_IR" | grep -qE "@rc_alloc(?:_small)?\("; then
    echo "FAIL [r2_inlined_int_shape]: expected direct @rc_alloc in inlinedIntToStrFreshWrite" >&2
    printf '%s\n' "$INL_INT_IR" >&2
    exit 1
fi
FLT_PUSH_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_fn_floatedBytesPushFreshWrite")"
"$PYTHON" - "$FLT_PUSH_IR" << 'PYEOF'
import re, sys
body = sys.argv[1]
assert body, "missing floatedBytesPushFreshWrite IR"
m_ens = re.search(r"call fastcc void @[^\n]*(?:ensureExtra|growExtraSlow)[^\n]*", body)
assert m_ens is not None, f"missing ensureExtra/growExtraSlow call in floatedBytesPushFreshWrite:\n{body}"
pushes = list(re.finditer(r"call fastcc void @[^\n]*bytesPushStr[^\n]*", body))
assert len(pushes) == 2, f"expected 2 segmented bytesPushStr calls in floatedBytesPushFreshWrite, got {len(pushes)}:\n{body}"
assert m_ens.start() < pushes[0].start() < pushes[1].start(), (
    f"unexpected instruction order in floatedBytesPushFreshWrite:\n{body}"
)
PYEOF

# 3. Verify custom TRMC (`customTrmcMap`) emits `trmc.loop` and `std.list.{listMap,listAppend}` (plus their callees) emit O(1)-stack loops with zero legacy write barriers
"$PYTHON" - "$TMP_DIR/wb_suite.ll" "$TMP_DIR/wb_suite_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

def parse_fns(txt: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for m in re.finditer(r'^define [^\n]*@"?([^"\s(]+)"?\([^\n]*\n(.*?^\})', txt, re.M | re.S):
        out[m.group(1)] = m.group(2)
    return out

pre_fns = parse_fns(pre_ir)
opt_fns = parse_fns(opt_ir)

def build_call_graph(fns: dict[str, str]) -> dict[str, set[str]]:
    known = set(fns.keys())
    return {
        k: set(re.findall(r'\bcall\b[^\n]*@"?([^"\s(]+)"?\(', body)) & known
        for k, body in fns.items()
    }

def find_call_cycle(graph: dict[str, set[str]], start: str) -> list[str] | None:
    pending = [(nxt, [start, nxt]) for nxt in graph.get(start, ())]
    seen = set()
    while pending:
        node, path = pending.pop()
        if node == start:
            return path
        if node in seen:
            continue
        seen.add(node)
        for nxt in graph.get(node, ()):
            pending.append((nxt, path + [nxt]))
    return None

opt_graph = build_call_graph(opt_fns)

m_custom = re.search(r'^(define [^\n]*customTrmcMap[^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_custom is not None, "missing customTrmcMap in pre-O2 IR"
cbody = m_custom.group(1)
assert "trmc.loop" in cbody, f"expected TRMC loop in customTrmcMap:\n{cbody}"
assert "@.wb(" not in cbody and "@gc_write_barrier" not in cbody, f"unexpected legacy WB in customTrmcMap:\n{cbody}"

for fn_pat in [r"heavyTrmcListMap", r"dynTailListAppend"]:
    matched = [(nm, body) for nm, body in pre_fns.items() if re.search(fn_pat, nm)]
    assert matched, f"missing {fn_pat} in pre-O2 IR"
    for fn_nm, body in matched:
        assert re.search(r'\bcall\b[^\n]*@"?%s"?\(' % re.escape(fn_nm), body) is None, f"unexpected self-call in {fn_nm}:\n{body}"
        assert "@.wb(" not in body and "@gc_write_barrier" not in body, f"unexpected legacy WB in {fn_nm}:\n{body}"
        # Trace all `std.list.*` / `std.control` List instance callees invoked by the wrapper and verify no non-tail recursion
        # in pre-O2 IR and zero call cycles (including `.cold.*` split functions) after LLVM -O2.
        callees = sorted(set(
            c for c in re.findall(r'\bcall\b[^\n]*@"?([^"\s(]+)"?\(', body)
            if c.startswith("__sdr_fn_std.list.") or c.startswith("__sdr_fn___inst_std$control$")
        ))
        assert ("joinrec" in body or "trmc.loop" in body or callees), (
            f"{fn_nm} neither inlined a loop nor called std.list.*/std.control instance:\n{body}"
        )
        for c in callees:
            assert c in pre_fns, f"missing callee {c} in pre-O2 IR"
            cb = pre_fns[c]
            assert "@.wb(" not in cb and "@gc_write_barrier" not in cb, f"unexpected legacy WB in {c}:\n{cb}"
            for line in cb.splitlines():
                if re.search(r'\bcall\b[^\n]*@"?%s"?\(' % re.escape(c), line):
                    assert "tail call" in line, f"non-tail self-call in {c}: {line}"
            if c in opt_fns:
                cyc = find_call_cycle(opt_graph, c)
                assert cyc is None, f"{c} still has recursive call cycle after -O2: {cyc}"
        if fn_nm in opt_fns:
            cyc = find_call_cycle(opt_graph, fn_nm)
            assert cyc is None, f"{fn_nm} still has recursive call cycle after -O2: {cyc}"
PYEOF

# 4. Execute end-to-end under pure Perceus RC to verify large-array/Bytes/parTabulate/TRMC soundness
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/wb_suite.sdr" -o "$TMP_DIR/wb_suite$EXE_EXT"
OUT="$("$TMP_DIR/wb_suite$EXE_EXT")"
if [ "$OUT" != "WB_TRMC_OK" ]; then
    echo "FAIL [wb_suite_exec]: expected WB_TRMC_OK, got: $OUT" >&2
    exit 1
fi
echo "PASS [large_array_wb_trmc]: pure Perceus RC 0-WB verification, floatedBytesPush, parTabulate >4KB & TRMC"
