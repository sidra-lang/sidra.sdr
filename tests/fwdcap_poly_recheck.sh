#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;;
esac
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_rt.a}"
CC="${CC:-cc}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_fwdcap_poly.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. Polymorphic concept callers (explicit constraint, parameter-annotated + unannotated, with fundep)
#    MUST NOT be re-checked (cleanUpd=0) when a cap-free instance carries a closure field (parsec Cursor pattern).
cat > "$TMP_DIR/poly_capfree.sdr" << 'EOF'
concept Cursor s snap | s -> snap {
    def curSave(s: s): snap
    def curOffset(s: s): Int
    def curMoved(s: s, snap: snap): Bool
}

data TokCursor t {
    idx: Cell Int,
    sample: t,
    describeTok: t -> String,
}

data TokSnap {
    sIdx: Int,
}

def (Cursor s snap) => pOne(c: s): Int = {
    let sn = curSave(c);
    if (curMoved(c, sn)) curOffset(c) else 0
}

def (Cursor s snap) => pTwo(c: s): Int = pOne(c) + curOffset(c)
def pUnann(c) = curOffset(c)
def pUnann2(c) = { let sn = curSave(c); if (curMoved(c, sn)) curOffset(c) else 1 }

instance Cursor (TokCursor t) TokSnap {
    def curSave(s: TokCursor t): TokSnap = TokSnap { sIdx: @s.idx }
    def curOffset(s: TokCursor t): Int = @s.idx
    def curMoved(s: TokCursor t, snap: TokSnap): Bool = {
        let f = s.describeTok;
        @s.idx != snap.sIdx || strLen(f(s.sample)) > 0
    }
}

def main(): Int = 0
EOF

OUT_CAPFREE="$(SIDRA_TIME_PHASES=1 SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/poly_capfree.sdr" 2>&1)"
if ! printf '%s\n' "$OUT_CAPFREE" | grep -q "cleanUpd=0"; then
    echo "FAIL [fwdcap_poly_capfree]: expected cleanUpd=0, got: $OUT_CAPFREE" >&2
    exit 1
fi

# 1b. Closure-returning instance method (distinguishes baseline cleanUpd=2 vs HEAD cleanUpd=0
#     under both JOBS=1 and JOBS=4, and both instance declaration orders).
cat > "$TMP_DIR/poly_closure_ret_after.sdr" << 'EOF'
concept Foo a { def foo(x: a): Int -> Int }
data A { f: Int -> Int }
def (Foo a) => poly(x: a): Int -> Int = foo(x)
def polyU(x) = foo(x)
instance Foo A { def foo(x: A): Int -> Int = (y: Int) -> y + (x.f)(2) }
def main(): Int = 0
EOF

cat > "$TMP_DIR/poly_closure_ret_before.sdr" << 'EOF'
concept Foo a { def foo(x: a): Int -> Int }
data A { f: Int -> Int }
instance Foo A { def foo(x: A): Int -> Int = (y: Int) -> y + (x.f)(2) }
def (Foo a) => poly(x: a): Int -> Int = foo(x)
def polyU(x) = foo(x)
def main(): Int = 0
EOF

for cls_case in poly_closure_ret_after poly_closure_ret_before; do
    for j in 1 4; do
        OUT_CLS="$(SIDRA_TIME_PHASES=1 SIDRA_JOBS="$j" "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${cls_case}.sdr" 2>&1)"
        if ! printf '%s\n' "$OUT_CLS" | grep -q "cleanUpd=0"; then
            echo "FAIL [fwdcap_${cls_case}_j${j}]: expected cleanUpd=0 (baseline=2), got: $OUT_CLS" >&2
            exit 1
        fi
    done
done

# 2. Cap-bearing instance capturing a non-Send global Cell:
#    - Polymorphic Cursor functions STILL get cleanUpd=0 (not re-checked!)
#    - Concrete Send-constrained caller instantiating TokCursor MUST be rejected!
cat > "$TMP_DIR/poly_capbearing_ok.sdr" << 'EOF'
def gState: Cell Int = cell 0

concept Cursor s snap | s -> snap {
    def curSave(s: s): snap
    def curOffset(s: s): Int
}

data TokCursor {
    idx: Int,
}

data TokSnap {
    sIdx: Int,
}

def (Cursor s snap) => pOne(c: s): Int = {
    let _ = curSave(c);
    curOffset(c)
}

def (Cursor s snap) => pTwo(c: s): Int = pOne(c) + 1
def pUnann(c) = curOffset(c)

instance Cursor TokCursor TokSnap {
    def curSave(s: TokCursor): TokSnap = TokSnap { sIdx: s.idx + @gState }
    def curOffset(s: TokCursor): Int = s.idx + @gState
}

def main(): Int = pTwo(TokCursor { idx: 5 })
EOF

OUT_CAPBEARING="$(SIDRA_TIME_PHASES=1 SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/poly_capbearing_ok.sdr" 2>&1)"
if ! printf '%s\n' "$OUT_CAPBEARING" | grep -q "cleanUpd=0"; then
    echo "FAIL [fwdcap_poly_capbearing]: expected cleanUpd=0 for polymorphic callers, got: $OUT_CAPBEARING" >&2
    exit 1
fi

cat > "$TMP_DIR/poly_capbearing_send_neg.sdr" << 'EOF'
def gState: Cell Int = cell 0

concept Cursor s snap | s -> snap {
    def curSave(s: s): snap
    def curOffset(s: s): Int
}

data TokCursor {
    idx: Int,
}

data TokSnap {
    sIdx: Int,
}

def (Cursor s snap) => pOne(c: s): Int = {
    let _ = curSave(c);
    curOffset(c)
}

def callSend(f: () ->[Send] Int): Int = f()
def badCaller(): Int = callSend(() -> pOne(TokCursor { idx: 5 }))

instance Cursor TokCursor TokSnap {
    def curSave(s: TokCursor): TokSnap = TokSnap { sIdx: s.idx + @gState }
    def curOffset(s: TokCursor): Int = s.idx + @gState
}

def main(): Int = badCaller()
EOF

set +e
OUT_SEND_NEG="$(SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/poly_capbearing_send_neg.sdr" 2>&1)"
RC_SEND_NEG=$?
set -e
if [ "$RC_SEND_NEG" -eq 0 ] || ! printf '%s\n' "$OUT_SEND_NEG" | grep -q "Send"; then
    echo "FAIL [fwdcap_poly_capbearing_send_neg]: expected Send rejection, rc=$RC_SEND_NEG out=$OUT_SEND_NEG" >&2
    exit 1
fi

# 3. Legitimate forward placeholder + multi-instance concept (no unique-instance improvement)
#    MUST record unresolved concept and reject non-Send capture!
cat > "$TMP_DIR/fwd_placeholder_neg.sdr" << 'EOF'
concept Foo a { def foo(x: a): Int }
data Bar { Bar }
data Baz { Baz }

def callSend(f: () ->[Send] Int): Int = f()
def caller(): Int = callSend(() -> foo(makeBar()))
def makeBar() = Bar

instance Foo Bar { def foo(x: Bar): Int = helper() }
instance Foo Baz { def foo(x: Baz): Int = 0 }
def helper() = @gState
def gState: Cell Int = cell 7

def main(): Int = caller()
EOF

for mode in check emit; do
    set +e
    if [ "$mode" = "check" ]; then
        OUT_FWD="$(SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/fwd_placeholder_neg.sdr" 2>&1)"
    else
        OUT_FWD="$(SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -e "$TMP_DIR/fwd_placeholder_neg.sdr" -o "$TMP_DIR/fwd_placeholder_neg.ll" 2>&1)"
    fi
    RC_FWD=$?
    set -e
    if [ "$RC_FWD" -eq 0 ] || ! printf '%s\n' "$OUT_FWD" | grep -q "Send"; then
        echo "FAIL [fwd_placeholder_neg:$mode]: expected Send rejection, rc=$RC_FWD out=$OUT_FWD" >&2
        exit 1
    fi
done

# 4. Transitive fundep chain through forward unannotated placeholder:
#    `Step ?ph_makeA ?b` + `Foo ?b` MUST propagate outer-var taint and reject Send!
cat > "$TMP_DIR/fwd_fundep_chain_neg.sdr" << 'EOF'
concept Step a b | a -> b { def step(x: a): b }
concept Foo b { def foo(x: b): Int }
data A1 { A1 }
data A2 { A2 }
data B1 { B1 }
data B2 { B2 }

def callSend(f: () ->[Send] Int): Int = f()
def caller(): Int = callSend(() -> foo(step(makeA())))
def makeA() = A1

instance Step A1 B1 { def step(x: A1): B1 = B1 }
instance Step A2 B2 { def step(x: A2): B2 = B2 }
instance Foo B1 { def foo(x: B1): Int = @gState }
instance Foo B2 { def foo(x: B2): Int = 0 }
def gState: Cell Int = cell 1

def main(): Int = caller()
EOF

set +e
OUT_CHAIN="$(SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/fwd_fundep_chain_neg.sdr" 2>&1)"
RC_CHAIN=$?
set -e
if [ "$RC_CHAIN" -eq 0 ] || ! printf '%s\n' "$OUT_CHAIN" | grep -q "Send"; then
    echo "FAIL [fwd_fundep_chain_neg]: expected Send rejection, rc=$RC_CHAIN out=$OUT_CHAIN" >&2
    exit 1
fi

# 5. Instance declaration order independence (cap-free before cap-bearing vs swapped):
#    both orders MUST reject Send identically.
cat > "$TMP_DIR/order_a.sdr" << 'EOF'
concept Foo a { def foo(x: a): Int }
data Bar { Bar }
data Baz { Baz }

def callSend(f: () ->[Send] Int): Int = f()
def caller(): Int = callSend(() -> foo(makeBar()))
def makeBar() = Bar

instance Foo Baz { def foo(x: Baz): Int = 0 }
instance Foo Bar { def foo(x: Bar): Int = @gState }
def gState: Cell Int = cell 7
def main(): Int = caller()
EOF

cat > "$TMP_DIR/order_b.sdr" << 'EOF'
concept Foo a { def foo(x: a): Int }
data Bar { Bar }
data Baz { Baz }

def callSend(f: () ->[Send] Int): Int = f()
def caller(): Int = callSend(() -> foo(makeBar()))
def makeBar() = Bar

instance Foo Bar { def foo(x: Bar): Int = @gState }
instance Foo Baz { def foo(x: Baz): Int = 0 }
def gState: Cell Int = cell 7
def main(): Int = caller()
EOF

for ord in order_a order_b; do
    set +e
    OUT_ORD="$(SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${ord}.sdr" 2>&1)"
    RC_ORD=$?
    set -e
    if [ "$RC_ORD" -eq 0 ] || ! printf '%s\n' "$OUT_ORD" | grep -q "Send"; then
        echo "FAIL [fwdcap_${ord}]: expected Send rejection, rc=$RC_ORD out=$OUT_ORD" >&2
        exit 1
    fi
done

# 6. Explicit negative auto-concept instance + parallel determinism (JOBS=1 vs JOBS=4)
cat > "$TMP_DIR/par_det.sdr" << 'EOF'
concept Cursor s snap | s -> snap {
    def curSave(s: s): snap
    def curOffset(s: s): Int
}
data TokCursor { idx: Int }
data TokSnap { sIdx: Int }
data OpaqueBox { v: Int }
instance !Send OpaqueBox

def (Cursor s snap) => pOne(c: s): Int = {
    let _ = curSave(c);
    curOffset(c)
}
def pUnann(c) = curOffset(c)

instance Cursor TokCursor TokSnap {
    def curSave(s: TokCursor): TokSnap = TokSnap { sIdx: s.idx }
    def curOffset(s: TokCursor): Int = s.idx
}

def main(): Int = {
    let b = OpaqueBox { v: pOne(TokCursor { idx: 42 }) };
    b.v
}
EOF
"$PYTHON" - "$TMP_DIR/par_det.sdr" << 'PYEOF'
import sys
with open(sys.argv[1], "a", encoding="utf-8") as f:
    for i in range(1, 80):
        f.write(f"def (Cursor s snap) => polyHelper{i}(c: s): Int = pOne(c) + {i}\n")
PYEOF

SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/par_det.sdr" -o "$TMP_DIR/par_det_j1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/par_det.sdr" -o "$TMP_DIR/par_det_j4.ll"
cmp -s "$TMP_DIR/par_det_j1.ll" "$TMP_DIR/par_det_j4.ll" || {
    echo "FAIL [fwdcap_par_det]: SIDRA_JOBS=1 vs SIDRA_JOBS=4 IR mismatch" >&2
    exit 1
}

OUT_PAR_CLEAN="$(SIDRA_TIME_PHASES=1 SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/par_det.sdr" 2>&1)"
if ! printf '%s\n' "$OUT_PAR_CLEAN" | grep -q "cleanUpd=0"; then
    echo "FAIL [fwdcap_par_clean]: expected cleanUpd=0 under JOBS=4, got: $OUT_PAR_CLEAN" >&2
    exit 1
fi

# 6b. Explicit `!Send OpaqueBox` negative auto-concept obligation MUST be rejected when Send is required.
cat > "$TMP_DIR/neg_send_opaque.sdr" << 'EOF'
data OpaqueBox { v: Int }
instance !Send OpaqueBox
def callSend(f: () ->[Send] Int): Int = f()
def main(): Int = {
    let b = OpaqueBox { v: 42 };
    callSend(() -> b.v)
}
EOF
set +e
OUT_NEG_OPAQUE="$(SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/neg_send_opaque.sdr" 2>&1)"
RC_NEG_OPAQUE=$?
set -e
if [ "$RC_NEG_OPAQUE" -eq 0 ] || ! printf '%s\n' "$OUT_NEG_OPAQUE" | grep -q "Send"; then
    echo "FAIL [fwdcap_neg_send_opaque]: expected Send rejection for !Send OpaqueBox, rc=$RC_NEG_OPAQUE out=$OUT_NEG_OPAQUE" >&2
    exit 1
fi

# 7. Cross-module .sdri module-level incremental reuse (dirty_mods=1 clean_mods=1) vs --no-cache consistency
mkdir -p "$TMP_DIR/pkg/src"
cat > "$TMP_DIR/pkg/sidra.toml" << 'EOF'
[package]
name = "fwdcap_cache_pkg"
version = "0.1.0"
EOF
cat > "$TMP_DIR/pkg/src/lib.sdr" << 'EOF'
pub concept Cursor s snap | s -> snap {
    def curSave(s: s): snap
    def curOffset(s: s): Int
}
pub data TokCursor { idx: Int }
pub data TokSnap { sIdx: Int }
pub def (Cursor s snap) => pOne(c: s): Int = {
    let _ = curSave(c);
    curOffset(c)
}
instance Cursor TokCursor TokSnap {
    def curSave(s: TokCursor): TokSnap = TokSnap { sIdx: s.idx }
    def curOffset(s: TokCursor): Int = s.idx
}
EOF
cat > "$TMP_DIR/pkg/src/main.sdr" << 'EOF'
use lib.{TokCursor, pOne}
def main(): Int = pOne(TokCursor { idx: 7 })
EOF
(cd "$TMP_DIR/pkg" && SIDRA_JOBS=1 "$SIDRA_BIN" check >/dev/null 2>&1)
cat > "$TMP_DIR/pkg/src/main.sdr" << 'EOF'
use lib.{TokCursor, pOne}
def main(): Int = pOne(TokCursor { idx: 54 })
EOF
OUT_SDRI_HIT="$(cd "$TMP_DIR/pkg" && SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$OUT_SDRI_HIT" | grep -q "check=sdri_hit" || ! printf '%s\n' "$OUT_SDRI_HIT" | grep -q "dirty_mods=1 clean_mods=1"; then
    echo "FAIL [fwdcap_sdri_hit]: expected check=sdri_hit dirty_mods=1 clean_mods=1, got: $OUT_SDRI_HIT" >&2
    exit 1
fi
(cd "$TMP_DIR/pkg" && SIDRA_JOBS=1 "$SIDRA_BIN" check --no-cache >/dev/null 2>&1)

echo "PASS [fwdcap_poly_recheck]: polymorphic cleanUpd=0, cap-bearing concrete rejection, forward placeholder & fundep-chain soundness, instance order independence, negative instance, .sdri cache & JOBS=1/4 determinism verified"
