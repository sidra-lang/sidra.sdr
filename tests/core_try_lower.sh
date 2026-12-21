#!/bin/sh
# Typed `ExTry` Inference & Core `try_lower` Comprehensive Test Suite
# Covers:
# 1. Effect operation guard boundaries (direct `?` rejected; lifted-handler continuation in guard rejected;
#    ordinary guard + defer cleanup + nested lambda `?` accepted).
# 2. Type-driven, strictly fail-closed non-tail `ExHandle` lifting (homogeneous joins & aliases accepted;
#    mixed branches, tuple-pack-unpack, nested-handle escape, closure capture, outer-k mix, defer use rejected
#    consistently in both `sidra check` and `sidra build`).
# 3. Linear O(n) consecutive refutable `?`-guard lowering (ordinary 8-arm, `for`+`break` 8-arm,
#    `for`+`continue` 8-arm, pattern-binding 8-arm: exact Core match & `g` reference counts).
# 4. Typed `ExTry` semantics: multi-hop type aliases, `std.convert.From`, `ExFor.annot` preservation,
#    single-pass script mode, `defer`/contract/`assert`/`assume` boundaries, `sidra verify` parity.
# 5. Multi-module `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` and `.sdri` incremental cache hit consistency.

set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
case "$SIDRA_BIN" in /*) ;; *) SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;; esac
case "$SIDRA_RUNTIME" in /*) ;; *) SIDRA_RUNTIME="$(pwd)/$SIDRA_RUNTIME" ;; esac
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_core_try_lower.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    label="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$label]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_contains() {
    label="$1"
    needle="$2"
    haystack="$3"
    case "$haystack" in
        *"$needle"*) PASS=$((PASS + 1)) ;;
        *)
            echo "FAIL [$label]: expected output to contain '$needle', got:" >&2
            echo "$haystack" >&2
            exit 1
            ;;
    esac
}

run_all_backends() {
    name="$1"
    src="$2"
    expected="$3"

    # 1. check
    "$SIDRA_BIN" check --no-project --no-cache "$src" >/dev/null
    PASS=$((PASS + 1))

    # 2. eval
    out_eval="$("$SIDRA_BIN" eval --no-project - < "$src")"
    assert_eq "${name}_eval" "$expected" "$out_eval"

    # 3. native -O2
    "$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    out_o2="$("$TMP_DIR/${name}_o2$EXE_EXT")"
    assert_eq "${name}_native_o2" "$expected" "$out_o2"

    # 4. native --dev
    "$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_dev$EXE_EXT"
    out_dev="$("$TMP_DIR/${name}_dev$EXE_EXT")"
    assert_eq "${name}_native_dev" "$expected" "$out_dev"

    # 5. JS & WasmGC (when node is available)
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --no-project --target js "$src" -o "$TMP_DIR/${name}.mjs"
        out_js="$(node "$TMP_DIR/${name}.mjs")"
        assert_eq "${name}_js" "$expected" "$out_js"

        "$SIDRA_BIN" --no-project --target wasm-gc "$src" -o "$TMP_DIR/${name}_wgc.wasm"
        out_wgc="$(node "$TMP_DIR/${name}_wgc.mjs")"
        assert_eq "${name}_wasmgc" "$expected" "$out_wgc"
    fi
}

assert_reject_check_and_build() {
    name="$1"
    src="$2"
    needle="$3"

    set +e
    chk_out="$("$SIDRA_BIN" check --no-project --no-cache "$src" 2>&1)"
    chk_rc=$?
    bld_out="$("$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_bad$EXE_EXT" 2>&1)"
    bld_rc=$?
    evl_out="$("$SIDRA_BIN" eval --no-project - < "$src" 2>&1)"
    evl_rc=$?
    vfy_out="$("$SIDRA_BIN" verify --no-project "$src" 2>&1)"
    vfy_rc=$?
    set -e

    if [ "$chk_rc" -eq 0 ]; then
        echo "FAIL [${name}_check_reject]: expected sidra check to fail, but it succeeded" >&2
        exit 1
    fi
    if [ "$bld_rc" -eq 0 ]; then
        echo "FAIL [${name}_build_reject]: expected sidra build to fail, but it succeeded" >&2
        exit 1
    fi
    if [ "$evl_rc" -eq 0 ]; then
        echo "FAIL [${name}_eval_reject]: expected sidra eval to fail, but it succeeded" >&2
        exit 1
    fi
    if [ "$vfy_rc" -eq 0 ]; then
        echo "FAIL [${name}_verify_reject]: expected sidra verify to fail, but it succeeded" >&2
        exit 1
    fi
    assert_contains "${name}_check_msg" "$needle" "$chk_out"
    assert_contains "${name}_build_msg" "$needle" "$bld_out"
    assert_contains "${name}_eval_msg" "$needle" "$evl_out"
    assert_contains "${name}_verify_msg" "$needle" "$vfy_out"
}

echo "--- [core_try_lower] 1. Effect operation guard boundaries ---"

# 1a. Direct `?` in effect operation guard (mixed implicit/explicit arm) rejected
cat > "$TMP_DIR/t1a_eff_guard_try.sdr" << 'EOF'
effect Ask { def ask(): Int }
def choose(g: Option Bool): Option Int = match Ask.ask() {
    v -> Some(v),
    effect Ask.ask() if (g?) -> resume(1),
    effect Ask.ask(), k -> resumeWith(k, 2),
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t1a_eff_guard_try" "$TMP_DIR/t1a_eff_guard_try.sdr" "operation guard"

# 1b. R3 P1-1: non-tail lifted handler guard calling implicit `resume(true)` rejected
cat > "$TMP_DIR/t1b_lifted_guard_imp_resume.sdr" << 'EOF'
effect Ask { def ask(): Bool }
def choose(x: Option Bool): Option Bool = {
    let n = match Ask.ask() && x? {
        effect Ask.ask() if (resume(true)) -> true,
        effect Ask.ask(), _k -> false,
    };
    Some(n)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t1b_lifted_guard_imp_resume" "$TMP_DIR/t1b_lifted_guard_imp_resume.sdr" "operation guard"

# 1c. R3 P1-1: non-tail lifted handler guard calling explicit `resumeWith(k, true)` rejected
cat > "$TMP_DIR/t1c_lifted_guard_exp_resume.sdr" << 'EOF'
effect Ask { def ask(): Bool }
def choose(x: Option Bool): Option Bool = {
    let n = match Ask.ask() && x? {
        effect Ask.ask(), k if (resumeWith(k, true)) -> true,
        effect Ask.ask(), _k -> false,
    };
    Some(n)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t1c_lifted_guard_exp_resume" "$TMP_DIR/t1c_lifted_guard_exp_resume.sdr" "operation guard"

# 1d. Nested inner handler guard calling outer lifted handler's continuation rejected
cat > "$TMP_DIR/t1d_nested_guard_outer_resume.sdr" << 'EOF'
effect Outer { def ask(): Bool }
effect Inner { def ping(): Bool }
def choose(x: Option Bool): Option Bool = {
    let n = match Outer.ask() && x? {
        effect Outer.ask(), kOuter -> match Inner.ping() {
            effect Inner.ping(), _kInner if (resumeWith(kOuter, true)) -> true,
            effect Inner.ping(), _kInner -> false,
        },
    };
    Some(n)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t1d_nested_guard_outer_resume" "$TMP_DIR/t1d_nested_guard_outer_resume.sdr" "operation guard"

# 1e. Positive: ordinary guard + defer cleanup + outer Fail + nested lambda `?` in guard
cat > "$TMP_DIR/t1e_eff_guard_ok.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(v: Int): Int }
effect Fail { def fail(msg: String): Never }

def runMixedInner(flag: Bool, doFail: Bool, x: Option Int, log: Cell Int): Option Int / Fail = {
    let n = match {
        defer { log <- @log + 1 };
        Ask.ask(10) + x?
    } {
        v -> v,
        effect Ask.ask(v) if (if (doFail) Fail.fail("stop") else flag) -> @log * 10 + v,
        effect Ask.ask(_), k -> resumeWith(k, 2),
    };
    Some(n)
}

def runMixed(flag: Bool, doFail: Bool, x: Option Int): String = {
    let log = cell 0;
    let res = match runMixedInner(flag, doFail, x, log) {
        Some(n) -> intToStr(n),
        None -> "N",
        effect Fail.fail(m) -> m,
    };
    res + "/" + intToStr(@log)
}

def nestedLamInGuard(x: Option Int): Option Int = {
    let n = match Ask.ask(10) + x? {
        v -> v,
        effect Ask.ask(v) if (match ((o: Option Int) -> Some(o? + 1))(Some(v)) { Some(11) -> true, _ -> false }) -> resume(10),
        effect Ask.ask(_) -> resume(20),
    };
    Some(n)
}

def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }

def main(): Void = {
    let a = runMixed(true, false, Some(5));
    let b = runMixed(false, false, Some(5));
    let c = runMixed(false, false, None);
    let d = runMixed(true, true, Some(5));
    let e = fmtOpt(nestedLamInGuard(Some(5))) + "," + fmtOpt(nestedLamInGuard(None));
    printLn(a + "|" + b + "|" + c + "|" + d + "|" + e)
}
EOF
run_all_backends "t1e_eff_guard_ok" "$TMP_DIR/t1e_eff_guard_ok.sdr" "20/1|7/1|N/1|stop/1|15,N"

echo "--- [core_try_lower] 2. Type-driven fail-closed non-tail ExHandle lifting ---"

# 2a. Positive: direct resume (tail + non-tail), explicit k, saved alias, reverse order,
#     discontinue/tryDiscontinue aliases, homogeneous if/match joins, shadowing
cat > "$TMP_DIR/t2a_lifted_handle_pos.sdr" << 'EOF'
use std.str.intToStr
effect Step { def get(): Int }

def runImp(x: Option Int): Option Int = {
    let n = match { let a = Step.get(); a + x? } {
        v -> v,
        effect Step.get() -> {
            let v = resume(10);
            v + 1
        },
    };
    Some(n)
}

def runExpAliasOrderA(x: Option Int): Option Int = {
    let n = match { let a = Step.get(); a + x? } {
        v -> v,
        effect Step.get(), k -> {
            let saved = k;
            let f = resumeWith;
            f(saved, 20)
        },
    };
    Some(n + 1)
}

def runExpAliasOrderB(x: Option Int): Option Int = {
    let n = match { let a = Step.get(); a + x? } {
        v -> v,
        effect Step.get(), k -> {
            let f = resumeWith;
            let saved = k;
            f(saved, 20)
        },
    };
    Some(n + 1)
}

def runDiscAliases(useTry: Bool, x: Option Int): Option Int = {
    let log = cell 0;
    let n = match {
        defer { log <- @log + 1 };
        let a = Step.get();
        a + x?
    } {
        v -> v,
        effect Step.get(), k -> {
            if (useTry) {
                let td = tryDiscontinue;
                let _ = td(k);
                100 + @log
            } else {
                let d = discontinue;
                d(k);
                200 + @log
            }
        },
    };
    Some(n)
}

def runHomogeneousJoin(pick: Bool, tag: Int, x: Option Int): Option Int = {
    let n = match Step.get() + x? {
        v -> v,
        effect Step.get() -> {
            let s1 = resume;
            let s2 = resume;
            let g1 = if (pick) s1 else s2;
            let g2 = match tag { 0 -> g1, _ -> s2 };
            g2(60)
        },
    };
    Some(n)
}

def runShadowed(x: Option Int): Option Int = {
    let n = match Step.get() + x? {
        v -> v,
        effect Step.get() -> {
            let resume = (y: Int) -> y + 10;
            resume(5)
        },
    };
    Some(n)
}

def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }

def main(): Void = {
    let out =
        fmtOpt(runImp(Some(5))) + "," + fmtOpt(runImp(None)) + "|"
        + fmtOpt(runExpAliasOrderA(Some(5))) + "," + fmtOpt(runExpAliasOrderB(Some(5))) + "," + fmtOpt(runExpAliasOrderB(None)) + "|"
        + fmtOpt(runDiscAliases(true, Some(5))) + "," + fmtOpt(runDiscAliases(false, Some(5))) + "|"
        + fmtOpt(runHomogeneousJoin(true, 0, Some(6))) + "," + fmtOpt(runHomogeneousJoin(false, 1, Some(6))) + "," + fmtOpt(runHomogeneousJoin(true, 0, None)) + "|"
        + fmtOpt(runShadowed(Some(5)));
    printLn(out)
}
EOF
run_all_backends "t2a_lifted_handle_pos" "$TMP_DIR/t2a_lifted_handle_pos.sdr" "16,N|26,26,N|101,201|66,66,N|15"

# 2b. Negative (R2 split.sdr): mixing implicit resume with normal function in `if`
cat > "$TMP_DIR/t2b_split_if.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(pick: Bool, x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            let g = if (pick) resume else ((y: Int) -> y + 10);
            g(60)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2b_split_if" "$TMP_DIR/t2b_split_if.sdr" "cannot mix"

# 2c. Negative (R3 tuplejoin.sdr): packing saved continuation into tuple and unpacking inside `if`
cat > "$TMP_DIR/t2c_tuple_pack_if.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(pick: Bool, x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            let saved = resume;
            let g = if (pick)
                (match (saved, 1) { pair -> match pair { (h, _) -> h } })
                else ((y: Int) -> y + 10);
            g(60)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2c_tuple_pack_if" "$TMP_DIR/t2c_tuple_pack_if.sdr" "handler continuation"

# 2d. Negative (R3 tuplematch.sdr): packing saved continuation into tuple inside `match`
cat > "$TMP_DIR/t2d_tuple_pack_match.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(pick: Bool, x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            let saved = resume;
            let g = match pick {
                true -> match (saved, 1) { pair -> match pair { (h, _) -> h } },
                false -> ((y: Int) -> y + 10),
            };
            g(60)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2d_tuple_pack_match" "$TMP_DIR/t2d_tuple_pack_match.sdr" "handler continuation"

# 2e. Negative (R3 nestedjoin.sdr): returning saved continuation through inner handler
cat > "$TMP_DIR/t2e_nested_handle_escape.sdr" << 'EOF'
effect Ask { def ask(): Int }
effect Ping { def ping(): Int }
def run(pick: Bool, x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            let saved = resume;
            let g = if (pick)
                (match Ping.ping() { _ -> saved, effect Ping.ping() -> saved })
                else ((y: Int) -> y + 10);
            g(60)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2e_nested_handle_escape" "$TMP_DIR/t2e_nested_handle_escape.sdr" "handler continuation"

# 2f. Negative: closure capturing lifted continuation
cat > "$TMP_DIR/t2f_closure_capture.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            let th = () -> resume(60);
            th()
        },
    };
    Some(n)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2f_closure_capture" "$TMP_DIR/t2f_closure_capture.sdr" "capture"

# 2g. Negative: mixing lifted explicit `k` with outer non-lifted `kOuter` of same type
cat > "$TMP_DIR/t2g_mix_outer_k.sdr" << 'EOF'
effect Outer { def get(): Int }
effect Inner { def get(): Int }
def run(pick: Bool, x: Option Int): Option Int =
    match Outer.get() {
        v -> Some(v),
        effect Outer.get(), kOuter -> {
            let n = match Inner.get() + x? {
                v -> v,
                effect Inner.get(), kInner -> {
                    let k2 = if (pick) kInner else kOuter;
                    resumeWith(k2, 1)
                },
            };
            Some(n)
        },
    }
def main(): Void = ()
EOF
# Note: here kOuter has Resume Int (Option Int) while kInner has Resume Int Int, so infer already rejects;
# also test same-answer-type outer non-lifted handler returning Int:
cat > "$TMP_DIR/t2g_mix_outer_k_same_ty.sdr" << 'EOF'
effect Outer { def get(): Int }
effect Inner { def get(): Int }
def outerHelper(pick: Bool, x: Option Int): Int =
    match Outer.get() {
        v -> v,
        effect Outer.get(), kOuter -> {
            let step = () -> {
                let n = match Inner.get() + x? {
                    v -> v,
                    effect Inner.get(), kInner -> {
                        let k2 = if (pick) kInner else kOuter;
                        resumeWith(k2, 1)
                    },
                };
                Some(n)
            };
            match step() { Some(v) -> v, None -> 0 }
        },
    }
def main(): Void = ()
EOF
assert_reject_check_and_build "t2g_mix_outer_k_same_ty" "$TMP_DIR/t2g_mix_outer_k_same_ty.sdr" "cannot mix"

# 2h. Negative: lifted continuation used in `defer` cleanup
cat > "$TMP_DIR/t2h_defer_cont.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        v -> v,
        effect Ask.ask() -> {
            defer { let _ = resume(1); () };
            2
        },
    };
    Some(n)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2h_defer_cont" "$TMP_DIR/t2h_defer_cont.sdr" "defer"

# 2i-2m. R1 P1-1: locally shadowed `resumeWith` (direct, aliased, renamed, top-level, plain control)
cat > "$TMP_DIR/t2i_shadowed_resume_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def choose(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let resumeWith = (c: Resume Int Int {}, v: Int) -> { discontinue(c); v + 5 };
            resumeWith(k, 10)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2i_shadowed_resume_neg" "$TMP_DIR/t2i_shadowed_resume_neg.sdr" "handler continuation"

cat > "$TMP_DIR/t2j_shadowed_resume_alias_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def choose(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let resumeWith = (c: Resume Int Int {}, v: Int) -> { discontinue(c); v + 5 };
            let f = resumeWith;
            f(k, 10)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2j_shadowed_resume_alias_neg" "$TMP_DIR/t2j_shadowed_resume_alias_neg.sdr" "handler continuation"

cat > "$TMP_DIR/t2k_fake_resume_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def choose(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let fake = (c: Resume Int Int {}, v: Int) -> { discontinue(c); v + 5 };
            fake(k, 10)
        },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2k_fake_resume_neg" "$TMP_DIR/t2k_fake_resume_neg.sdr" "handler continuation"

cat > "$TMP_DIR/t2l_top_shadowed_resume_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def resumeWith(c: Resume Int Int {}, v: Int): Int = { discontinue(c); v + 5 }
def choose(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> resumeWith(k, 10),
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2l_top_shadowed_resume_neg" "$TMP_DIR/t2l_top_shadowed_resume_neg.sdr" "handler continuation"

cat > "$TMP_DIR/t2m_shadowed_resume_plain_pos.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def choose(): Int = {
    let n = match Ask.ask() + 0 {
        effect Ask.ask(), k -> {
            let resumeWith = (c: Resume Int Int {}, v: Int) -> { discontinue(c); v + 5 };
            resumeWith(k, 10)
        },
    };
    n + 1
}
def main(): Void = printLn(intToStr(choose()) + "," + intToStr(choose()))
EOF
run_all_backends "t2m_shadowed_resume_plain_pos" "$TMP_DIR/t2m_shadowed_resume_plain_pos.sdr" "16,16"

# 2n. R1 P1-2: `.try_join` preserves active effect row for `if`, `match`, and `ExHandle.scrut`
cat > "$TMP_DIR/t2n_try_join_effect_row.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }

def testIf(x: Option Int, take: Bool): Option Int / Ask = {
    if (take) { let _ = x?; () } else ();
    Some(Ask.ask())
}

def testMatch(x: Option Int, take: Bool): Option Int / Ask = {
    match take {
        true -> { let _ = x?; () },
        false -> (),
    };
    Some(Ask.ask())
}

def testScrut(x: Option Int, take: Bool): Option Int =
    match {
        if (take) { let _ = x?; () } else ();
        Ask.ask()
    } {
        v -> Some(v),
        effect Ask.ask() -> resume(42),
    }

def runWithAsk(f: () -> Option Int / Ask): Option Int =
    match f() {
        v -> v,
        effect Ask.ask() -> resume(42),
    }

def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }

def main(): Void = {
    let a = fmtOpt(runWithAsk(() -> testIf(Some(1), true))) + "," + fmtOpt(runWithAsk(() -> testIf(None, true))) + "," + fmtOpt(runWithAsk(() -> testIf(None, false)));
    let b = fmtOpt(runWithAsk(() -> testMatch(Some(1), true))) + "," + fmtOpt(runWithAsk(() -> testMatch(None, true))) + "," + fmtOpt(runWithAsk(() -> testMatch(None, false)));
    let c = fmtOpt(testScrut(Some(1), true)) + "," + fmtOpt(testScrut(None, true)) + "," + fmtOpt(testScrut(None, false));
    printLn(a + "|" + b + "|" + c)
}
EOF
run_all_backends "t2n_try_join_effect_row" "$TMP_DIR/t2n_try_join_effect_row.sdr" "42,N,42|42,N,42|42,N,42"

# 2o-2r. R1 P1-3: lifted continuation forbidden inside unshadowed `assert`/`assume` (never hoisted under --contracts=erase)
cat > "$TMP_DIR/t2o_assert_lifted_resume_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let calls = cell 0;
    let n = match { let v = Ask.ask(); calls <- @calls + 1; v + x? } {
        effect Ask.ask() -> { assert(resume(10) > 0); 33 },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2o_assert_lifted_resume_neg" "$TMP_DIR/t2o_assert_lifted_resume_neg.sdr" "assert"

cat > "$TMP_DIR/t2p_assume_lifted_resume_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let calls = cell 0;
    let n = match { let v = Ask.ask(); calls <- @calls + 1; v + x? } {
        effect Ask.ask() -> { assume(resume(10) > 0); 33 },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2p_assume_lifted_resume_neg" "$TMP_DIR/t2p_assume_lifted_resume_neg.sdr" "assume"

cat > "$TMP_DIR/t2q_assert_lifted_exp_k_neg.sdr" << 'EOF'
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> { assert(resumeWith(k, 10) > 0); 33 },
    };
    Some(n + 1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t2q_assert_lifted_exp_k_neg" "$TMP_DIR/t2q_assert_lifted_exp_k_neg.sdr" "assert"

cat > "$TMP_DIR/t2r_shadowed_assert_lifted_pos.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): String = {
    let calls = cell 0;
    let r = (() -> {
        let n = match { let v = Ask.ask(); calls <- @calls + 1; v + x? } {
            effect Ask.ask() -> {
                let assert = (_: Bool) -> ();
                assert(resume(10) > 0);
                33
            },
        };
        Some(n + 1)
    })();
    (match r { Some(v) -> intToStr(v), None -> "N" }) + "/" + intToStr(@calls)
}
def main(): Void = printLn(run(Some(0)) + "," + run(None))
EOF
"$SIDRA_BIN" -O2 --contracts=erase --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t2r_shadowed_assert_lifted_pos.sdr" -o "$TMP_DIR/t2r_erase$EXE_EXT"
assert_eq "t2r_shadowed_assert_erase" "34/1,N/1" "$("$TMP_DIR/t2r_erase$EXE_EXT")"
"$SIDRA_BIN" -O2 --contracts=check --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t2r_shadowed_assert_lifted_pos.sdr" -o "$TMP_DIR/t2r_check$EXE_EXT"
assert_eq "t2r_shadowed_assert_check" "34/1,N/1" "$("$TMP_DIR/t2r_check$EXE_EXT")"

cat > "$TMP_DIR/t2s_plain_assert_erase_ctrl.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(): String = {
    let calls = cell 0;
    let n = match { let v = Ask.ask(); calls <- @calls + 1; v } {
        effect Ask.ask() -> { assert(resume(10) > 0); 33 },
    };
    intToStr(n + 1) + "/" + intToStr(@calls)
}
def main(): Void = printLn(run())
EOF
"$SIDRA_BIN" -O2 --contracts=erase --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t2s_plain_assert_erase_ctrl.sdr" -o "$TMP_DIR/t2s_erase$EXE_EXT"
assert_eq "t2s_plain_assert_erase_o2" "34/0" "$("$TMP_DIR/t2s_erase$EXE_EXT")"
"$SIDRA_BIN" -O2 --contracts=check --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t2s_plain_assert_erase_ctrl.sdr" -o "$TMP_DIR/t2s_check$EXE_EXT"
assert_eq "t2s_plain_assert_check_o2" "34/1" "$("$TMP_DIR/t2s_check$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=erase --no-project --target js "$TMP_DIR/t2s_plain_assert_erase_ctrl.sdr" -o "$TMP_DIR/t2s_erase.mjs"
    assert_eq "t2s_plain_assert_erase_js" "34/0" "$(node "$TMP_DIR/t2s_erase.mjs")"
    "$SIDRA_BIN" --contracts=check --no-project --target js "$TMP_DIR/t2s_plain_assert_erase_ctrl.sdr" -o "$TMP_DIR/t2s_check.mjs"
    assert_eq "t2s_plain_assert_check_js" "34/1" "$(node "$TMP_DIR/t2s_check.mjs")"
fi

# 2t. R2 P1: recursive local `let resumeWith = (c, v) -> ...` shadows builtin `resumeWith` inside its own RHS
cat > "$TMP_DIR/t2t_recursive_local_resume_shadow.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(): Int = {
    let resumeWith = (c: Resume Int Int {}, v: Int) -> {
        discontinue(c);
        if (v == 0) 5 else {
            let inner = (x: Option Int) -> {
                let n = match Ask.ask() + x? {
                    effect Ask.ask(), k -> resumeWith(k, 0),
                };
                Some(n + 1)
            };
            match inner(Some(1)) { Some(z) -> z, None -> -1 }
        }
    };
    match Ask.ask() {
        effect Ask.ask(), k -> resumeWith(k, 1),
    }
}
def main(): Void = printLn(intToStr(run()))
EOF
assert_reject_check_and_build "t2t_recursive_local_resume_shadow" "$TMP_DIR/t2t_recursive_local_resume_shadow.sdr" "first-class value"

# 2u. Renamed control (`myFn`) rejects identically across all 4 entry points
cat > "$TMP_DIR/t2u_recursive_local_renamed_shadow.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(): Int = {
    let myFn = (c: Resume Int Int {}, v: Int) -> {
        discontinue(c);
        if (v == 0) 5 else {
            let inner = (x: Option Int) -> {
                let n = match Ask.ask() + x? {
                    effect Ask.ask(), k -> myFn(k, 0),
                };
                Some(n + 1)
            };
            match inner(Some(1)) { Some(z) -> z, None -> -1 }
        }
    };
    match Ask.ask() {
        effect Ask.ask(), k -> myFn(k, 1),
    }
}
def main(): Void = printLn(intToStr(run()))
EOF
assert_reject_check_and_build "t2u_recursive_local_renamed_shadow" "$TMP_DIR/t2u_recursive_local_renamed_shadow.sdr" "first-class value"

# 2v. Non-`?` recursive local `resumeWith` control succeeds across all 5 backends
cat > "$TMP_DIR/t2v_recursive_local_resume_ctrl.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(): Int = {
    let resumeWith = (c: Resume Int Int {}, v: Int) -> {
        discontinue(c);
        if (v == 0) 5 else {
            let inner = (x: Option Int) -> {
                let n = match Ask.ask() + 1 {
                    effect Ask.ask(), k -> resumeWith(k, 0),
                };
                Some(n + 1)
            };
            match inner(Some(1)) { Some(z) -> z, None -> -1 }
        }
    };
    match Ask.ask() {
        effect Ask.ask(), k -> resumeWith(k, 1),
    }
}
def main(): Void = printLn(intToStr(run()))
EOF
run_all_backends "t2v_recursive_local_resume_ctrl" "$TMP_DIR/t2v_recursive_local_resume_ctrl.sdr" "6"

# 2w. R2 P1: recursive local `let assert = (b) -> ...` shadows builtin `assert` inside its own RHS (allowed)
cat > "$TMP_DIR/t2w_recursive_local_assert_shadow.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(n: Int): Int = {
    let c = cell 0;
    let assert = (b: Bool) -> {
        if (b) { c <- @c + 1 } else {
            let f = (x: Option Int) -> {
                let v = match Ask.ask() + x? {
                    effect Ask.ask() -> { assert(resume(2) > 0); 0 },
                };
                Some(v)
            };
            let _ = f(Some(n));
            ()
        }
    };
    assert(false);
    @c
}
def main(): Void = printLn(intToStr(run(1)))
EOF
run_all_backends "t2w_recursive_local_assert_shadow" "$TMP_DIR/t2w_recursive_local_assert_shadow.sdr" "1"
"$SIDRA_BIN" -O2 --contracts=erase --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t2w_recursive_local_assert_shadow.sdr" -o "$TMP_DIR/t2w_erase$EXE_EXT"
assert_eq "t2w_recursive_local_assert_erase_o2" "1" "$("$TMP_DIR/t2w_erase$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=erase --no-project --target js "$TMP_DIR/t2w_recursive_local_assert_shadow.sdr" -o "$TMP_DIR/t2w_erase.mjs"
    assert_eq "t2w_recursive_local_assert_erase_js" "1" "$(node "$TMP_DIR/t2w_erase.mjs")"
fi

# 2x. Renamed recursive `checker` control matches `t2w` identically
cat > "$TMP_DIR/t2x_recursive_local_assert_ctrl.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(n: Int): Int = {
    let c = cell 0;
    let checker = (b: Bool) -> {
        if (b) { c <- @c + 1 } else {
            let f = (x: Option Int) -> {
                let v = match Ask.ask() + x? {
                    effect Ask.ask() -> { checker(resume(2) > 0); 0 },
                };
                Some(v)
            };
            let _ = f(Some(n));
            ()
        }
    };
    checker(false);
    @c
}
def main(): Void = printLn(intToStr(run(1)))
EOF
run_all_backends "t2x_recursive_local_assert_ctrl" "$TMP_DIR/t2x_recursive_local_assert_ctrl.sdr" "1"

# 2y. Recursive local `resumeWith` inside explicit-k lifted arm shadows builtin `resumeWith` in RHS & body
cat > "$TMP_DIR/t2y_recursive_local_resume_in_arm.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let resumeWith = (m: Int) -> if (m <= 0) 7 else resumeWith(m - 1);
            discontinue(k);
            resumeWith(3)
        },
    };
    Some(n)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(1))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2y_recursive_local_resume_in_arm" "$TMP_DIR/t2y_recursive_local_resume_in_arm.sdr" "7,7"

# 2z. Non-recursive `let resumeWith = resumeWith` (non-ExAbs RHS) preserves outer builtin `resumeWith`
cat > "$TMP_DIR/t2z_nonrec_resume_alias.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let resumeWith = resumeWith;
            resumeWith(k, 10)
        },
    };
    Some(n + 1)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(5))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2z_nonrec_resume_alias" "$TMP_DIR/t2z_nonrec_resume_alias.sdr" "16,N"

# 2aa. R3 P1: implicit-resume arm with recursive local `let resume = (m) -> ...` (does not invoke outer continuation)
cat > "$TMP_DIR/t2aa_implicit_arm_recursive_resume.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask() -> {
            let resume = (m: Int) -> if (m <= 0) 7 else resume(m - 1);
            resume(3)
        },
    };
    Some(n)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(1))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2aa_implicit_arm_recursive_resume" "$TMP_DIR/t2aa_implicit_arm_recursive_resume.sdr" "7,7"

# 2ab. R3 P1: implicit-resume arm saving outer `resume` before shadowing with recursive local `resume`
cat > "$TMP_DIR/t2ab_implicit_arm_saved_then_rec_resume.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask() -> {
            let saved = resume;
            let resume = (m: Int) -> if (m <= 0) 7 else resume(m - 1);
            saved(resume(3))
        },
    };
    Some(n)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(1))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2ab_implicit_arm_saved_then_rec_resume" "$TMP_DIR/t2ab_implicit_arm_saved_then_rec_resume.sdr" "8,N"

# 2ac. R3 P1: nested closure defining recursive local `k` does not falsely capture outer continuation `k`
cat > "$TMP_DIR/t2ac_nested_closure_rec_k.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            discontinue(k);
            let calc = () -> { let k = (m: Int) -> if (m <= 0) 7 else k(m - 1); k(3) };
            calc()
        },
    };
    Some(n)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(1))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2ac_nested_closure_rec_k" "$TMP_DIR/t2ac_nested_closure_rec_k.sdr" "7,7"

# 2ad. Non-recursive `let k = k` preserves outer continuation `k`
cat > "$TMP_DIR/t2ad_nonrec_k_alias.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def run(x: Option Int): Option Int = {
    let n = match Ask.ask() + x? {
        effect Ask.ask(), k -> {
            let k = k;
            resumeWith(k, 10)
        },
    };
    Some(n)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(run(Some(1))) + "," + fmtOpt(run(None)))
EOF
run_all_backends "t2ad_nonrec_k_alias" "$TMP_DIR/t2ad_nonrec_k_alias.sdr" "11,N"

echo "--- [core_try_lower] 3. Linear O(n) consecutive refutable ?-guard matches ---"

# 3a. 8-arm ordinary match (value + pattern bindings)
cat > "$TMP_DIR/t3a_linear8_ordinary.sdr" << 'EOF'
use std.str.intToStr
def f8(v: Option Int, g: Option Bool): Option Int = match v {
    None -> Some(0),
    Some(x) if (g? && x == 0) -> Some(x + 100),
    Some(x) if (g? && x == 1) -> Some(x + 101),
    Some(x) if (g? && x == 2) -> Some(x + 102),
    Some(x) if (g? && x == 3) -> Some(x + 103),
    Some(x) if (g? && x == 4) -> Some(x + 104),
    Some(x) if (g? && x == 5) -> Some(x + 105),
    Some(x) if (g? && x == 6) -> Some(x + 106),
    Some(x) if (g? && x == 7) -> Some(x + 107),
    Some(x) -> Some(x),
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(f8(None, Some(true))) + "," + fmtOpt(f8(Some(7), Some(true))) + "," + fmtOpt(f8(Some(7), Some(false))) + "," + fmtOpt(f8(Some(7), None)))
EOF
run_all_backends "t3a_linear8_ordinary" "$TMP_DIR/t3a_linear8_ordinary.sdr" "0,114,7,N"

# 3b. 8-arm for + break
cat > "$TMP_DIR/t3b_linear8_break.sdr" << 'EOF'
use std.str.intToStr
def break8(g: Option Bool): Option Int = {
    let acc = cell 0;
    for i in [0, 7, 8, 9] {
        match i {
            0 if (g?) -> acc <- @acc + 10,
            1 if (g?) -> acc <- @acc + 11,
            2 if (g?) -> acc <- @acc + 12,
            3 if (g?) -> acc <- @acc + 13,
            4 if (g?) -> acc <- @acc + 14,
            5 if (g?) -> acc <- @acc + 15,
            6 if (g?) -> acc <- @acc + 16,
            7 if (g?) -> acc <- @acc + 17,
            _ -> break,
        }
    };
    Some(@acc)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(break8(Some(true))) + "," + fmtOpt(break8(Some(false))) + "," + fmtOpt(break8(None)))
EOF
run_all_backends "t3b_linear8_break" "$TMP_DIR/t3b_linear8_break.sdr" "27,0,N"

# 3c. 8-arm for + continue (with pattern-binding refutable arms too!)
cat > "$TMP_DIR/t3c_linear8_continue.sdr" << 'EOF'
use std.str.intToStr
def cont8(g: Option Bool): Option Int = {
    let acc = cell 0;
    for i in [Some(0), Some(7), Some(8), None] {
        match i {
            Some(x) if (g? && x == 0) -> acc <- @acc + x + 10,
            Some(x) if (g? && x == 1) -> acc <- @acc + x + 11,
            Some(x) if (g? && x == 2) -> acc <- @acc + x + 12,
            Some(x) if (g? && x == 3) -> acc <- @acc + x + 13,
            Some(x) if (g? && x == 4) -> acc <- @acc + x + 14,
            Some(x) if (g? && x == 5) -> acc <- @acc + x + 15,
            Some(x) if (g? && x == 6) -> acc <- @acc + x + 16,
            Some(x) if (g? && x == 7) -> acc <- @acc + x + 17,
            _ -> { acc <- @acc + 1; continue },
        }
    };
    Some(@acc)
}
def fmtOpt(o: Option Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def main(): Void = printLn(fmtOpt(cont8(Some(true))) + "," + fmtOpt(cont8(Some(false))) + "," + fmtOpt(cont8(None)))
EOF
run_all_backends "t3c_linear8_continue" "$TMP_DIR/t3c_linear8_continue.sdr" "36,4,N"

# Linearity assertion on minimal 8-arm functions (ordinary, for+break, for+continue) via `--dev --dump-core -e`
cat > "$TMP_DIR/probe_ord8.sdr" << 'EOF'
def f(v: Option Int, g: Option Bool): Option Int = match v {
    None -> Some(0),
    Some(x) if (g? && x == 0) -> Some(0),
    Some(x) if (g? && x == 1) -> Some(1),
    Some(x) if (g? && x == 2) -> Some(2),
    Some(x) if (g? && x == 3) -> Some(3),
    Some(x) if (g? && x == 4) -> Some(4),
    Some(x) if (g? && x == 5) -> Some(5),
    Some(x) if (g? && x == 6) -> Some(6),
    Some(x) if (g? && x == 7) -> Some(7),
    Some(x) -> Some(x),
}
def main(): Void = { let _ = f(Some(0), Some(false)); () }
EOF
cat > "$TMP_DIR/probe_brk8.sdr" << 'EOF'
def f(g: Option Bool): Option Int = {
    for i in [8] {
        match i {
            0 if (g?) -> (),
            1 if (g?) -> (),
            2 if (g?) -> (),
            3 if (g?) -> (),
            4 if (g?) -> (),
            5 if (g?) -> (),
            6 if (g?) -> (),
            7 if (g?) -> (),
            _ -> break,
        }
    };
    Some(0)
}
def main(): Void = { let _ = f(Some(false)); () }
EOF
cat > "$TMP_DIR/probe_cnt8.sdr" << 'EOF'
def f(g: Option Bool): Option Int = {
    for i in [8] {
        match i {
            0 if (g?) -> (),
            1 if (g?) -> (),
            2 if (g?) -> (),
            3 if (g?) -> (),
            4 if (g?) -> (),
            5 if (g?) -> (),
            6 if (g?) -> (),
            7 if (g?) -> (),
            _ -> continue,
        }
    };
    Some(0)
}
def main(): Void = { let _ = f(Some(false)); () }
EOF

"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_ord8.sdrcore" -e "$TMP_DIR/probe_ord8.sdr" -o "$TMP_DIR/probe_ord8.ll"
"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_brk8.sdrcore" -e "$TMP_DIR/probe_brk8.sdr" -o "$TMP_DIR/probe_brk8.ll"
"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_cnt8.sdrcore" -e "$TMP_DIR/probe_cnt8.sdr" -o "$TMP_DIR/probe_cnt8.ll"

"$PYTHON" - "$TMP_DIR/probe_ord8.sdrcore" "$TMP_DIR/probe_brk8.sdrcore" "$TMP_DIR/probe_cnt8.sdrcore" << 'PY'
import re, sys

for path in sys.argv[1:]:
    txt = open(path).read()
    matches = len(re.findall(r'\(match\b', txt))
    g_refs = len(re.findall(r'\(var "g"\)', txt))
    print(f"  [linear-core] {path.split('/')[-1]}: match={matches}, g_refs={g_refs}, bytes={len(txt)}")
    assert g_refs == 8, f"{path}: expected exactly 8 (var \"g\") refs (linear), got {g_refs}"
    assert matches <= 40, f"{path}: expected linear match count <= 40, got {matches}"
PY
PASS=$((PASS + 1))

# 3d. Single-evaluation refutable guard test (Result + counter)
cat > "$TMP_DIR/t3d_refutable_guard_eval_once.sdr" << 'EOF'
use std.str.intToStr
def testRefutable(v: Option Int, calls: Cell Int): Result Int String =
    match v {
        None -> Ok(0),
        Some(x) if ({
            calls <- @calls + 1;
            if (x < 0) Err("neg") else Ok(x > 10)
        }?) -> Ok(x * 10),
        Some(x) -> Ok(x + 1),
    }
def fmt(r: Result Int String): String = match r { Ok(n) -> "O:" + intToStr(n), Err(e) -> "E:" + e }
def main(): Void = {
    let c = cell 0;
    let out = fmt(testRefutable(None, c)) + "," + fmt(testRefutable(Some(20), c)) + "," + fmt(testRefutable(Some(5), c)) + "," + fmt(testRefutable(Some(-3), c)) + ",c=" + intToStr(@c);
    printLn(out)
}
EOF
run_all_backends "t3d_refutable_guard_eval_once" "$TMP_DIR/t3d_refutable_guard_eval_once.sdr" "O:0,O:200,O:6,E:neg,c=3"

echo "--- [core_try_lower] 4. Typed ExTry semantics: aliases, From, ExFor.annot, scripts, verify ---"

# 4a. Multi-hop type aliases + std.convert.From + ExFor.annot + defer LIFO
cat > "$TMP_DIR/t4a_alias_from_for.sdr" << 'EOF'
use std.str.intToStr

type Maybe a = Option a
type Maybe2 a = Maybe a

data ErrA(Int)
data ErrB(Int)
data AppErr(Int)

instance From ErrA AppErr { def from(e: ErrA): AppErr = match e { ErrA(n) -> AppErr(n + 100) } }
instance From ErrB AppErr { def from(e: ErrB): AppErr = match e { ErrB(n) -> AppErr(n + 200) } }

type AppRes a = Result a AppErr

def stepOpt(x: Int): Maybe2 Int = if (x < 0) None else Some(x * 2)

def sumOpt(xs: List Int): Maybe2 Int = {
    let acc = cell 0;
    for x in xs {
        acc <- @acc + stepOpt(x)?
    };
    Some(@acc)
}

def stepA(x: Int): Result Int ErrA = if (x < 0) Err(ErrA(-x)) else Ok(x)
def stepB(x: Int): Result Int ErrB = if (x > 10) Err(ErrB(x)) else Ok(x + 1)

def runApp(xs: List Int): AppRes Int = {
    let log = cell 0;
    defer { log <- @log + 10 };
    let acc = cell 0;
    for x in xs {
        let a = stepA(x)?;
        let b = stepB(a)?;
        acc <- @acc + b
    };
    Ok(@acc + @log)
}

def fmtOpt(o: Maybe2 Int): String = match o { Some(v) -> intToStr(v), None -> "N" }
def fmtRes(r: AppRes Int): String = match r { Ok(v) -> "O:" + intToStr(v), Err(AppErr(e)) -> "E:" + intToStr(e) }

def main(): Void = {
    let s =
        fmtOpt(sumOpt([1, 2, 3])) + "," + fmtOpt(sumOpt([1, -1, 3])) + "|"
        + fmtRes(runApp([1, 2, 3])) + "," + fmtRes(runApp([1, -4, 2])) + "," + fmtRes(runApp([1, 15, 2]));
    printLn(s)
}
EOF
run_all_backends "t4a_alias_from_for" "$TMP_DIR/t4a_alias_from_for.sdr" "12,N|O:9,E:104,E:215"

# 4b. Single-pass script mode (Option & Result scripts + mismatch rejection)
cat > "$TMP_DIR/t4b_script_opt.sdr" << 'EOF'
use std.str.intToStr
def get(x: Int): Option Int = if (x > 0) Some(x) else None
let a = get(20)?;
let b = get(22)?;
printLn(intToStr(a + b))
EOF
assert_eq "t4b_script_opt_eval" "42" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/t4b_script_opt.sdr")"
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t4b_script_opt.sdr" -o "$TMP_DIR/t4b_script_opt$EXE_EXT"
assert_eq "t4b_script_opt_o2" "42" "$("$TMP_DIR/t4b_script_opt$EXE_EXT")"

cat > "$TMP_DIR/t4b_script_res.sdr" << 'EOF'
use std.str.intToStr
def get(x: Int): Result Int String = if (x > 0) Ok(x) else Err("bad")
let a = get(20)?;
let b = get(22)?;
printLn(intToStr(a + b))
EOF
assert_eq "t4b_script_res_eval" "42" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/t4b_script_res.sdr")"

cat > "$TMP_DIR/t4b_script_mismatch.sdr" << 'EOF'
def get(x: Int): Result Int String = Ok(x)
let a = get(1)?;
Some(a)
EOF
assert_reject_check_and_build "t4b_script_mismatch" "$TMP_DIR/t4b_script_mismatch.sdr" "cannot return Option"

# 4c. Negative: `?` inside defer, assert, assume, requires; Positive: lambda inside defer
cat > "$TMP_DIR/t4c_defer_try_bad.sdr" << 'EOF'
def f(x: Option Int): Option Int = {
    defer { let _ = x?; () };
    Some(1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t4c_defer_try_bad" "$TMP_DIR/t4c_defer_try_bad.sdr" "defer"

cat > "$TMP_DIR/t4c_assert_try_bad.sdr" << 'EOF'
def f(x: Option Bool): Option Int = {
    assert(x?);
    Some(1)
}
def main(): Void = ()
EOF
assert_reject_check_and_build "t4c_assert_try_bad" "$TMP_DIR/t4c_assert_try_bad.sdr" "assert"

cat > "$TMP_DIR/t4c_contract_try_bad.sdr" << 'EOF'
def f(x: Option Bool): Option Int
    requires x?
= Some(1)
def main(): Void = ()
EOF
assert_reject_check_and_build "t4c_contract_try_bad" "$TMP_DIR/t4c_contract_try_bad.sdr" "contract"

cat > "$TMP_DIR/t4c_defer_nested_lam_ok.sdr" << 'EOF'
use std.str.intToStr
def f(x: Option Int): Option Int = {
    let out = cell 0;
    defer {
        let g = (o: Option Int) -> Some(o? + 1);
        match g(x) { Some(v) -> out <- v, None -> out <- -1 }
    };
    let v = x?;
    Some(v * 10 + @out)
}
def main(): Void = match f(Some(4)) { Some(v) -> printLn(intToStr(v)), None -> printLn("N") }
EOF
run_all_backends "t4c_defer_nested_lam_ok" "$TMP_DIR/t4c_defer_nested_lam_ok.sdr" "40"

# 4d. Verified def with `?` (cross-mode parity: check, -e, verify)
cat > "$TMP_DIR/t4d_verify_try.sdr" << 'EOF'
pub verified def safeInc(x: Option Int): Option Int
    ensures r -> match x { Some(v) -> match r { Some(rv) -> rv == v + 1, None -> false }, None -> match r { None -> true, Some(_) -> false } }
= {
    let v = x?;
    Some(v + 1)
}
def main(): Void = ()
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t4d_verify_try.sdr" >/dev/null
PASS=$((PASS + 1))
if command -v z3 >/dev/null 2>&1; then
    ver_out="$("$SIDRA_BIN" verify --no-project "$TMP_DIR/t4d_verify_try.sdr" 2>&1)"
    assert_contains "t4d_verify_try" "VERIFIED:" "$ver_out"
    echo "  [verify-z3] t4d_verify_try verified via Z3"
else
    echo "  [verify-z3] skipped (z3 not on PATH)"
fi

# 4e. Tier A unification invariants: freestanding zero-$EffRes/$EffSlot, non-tail defer LIFO & shadowing hygiene
cat > "$TMP_DIR/t4e_freestanding_try_zero_effres.sdr" << 'EOF'
pub def fsOptLoop(a: Option Int, b: Option Int, n: Int): Option Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let v = if (@i == 0) a? else b?;
        acc <- @acc + v;
        i <- @i + 1
    };
    Some(@acc)
}

pub def fsResLoop(a: Result Int Int, b: Result Int Int, n: Int): Result Int Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let v = if (@i == 0) a? else b?;
        acc <- @acc + v;
        i <- @i + 1
    };
    Ok(@acc)
}
EOF
"$SIDRA_BIN" --freestanding --no-project --no-cache -e "$TMP_DIR/t4e_freestanding_try_zero_effres.sdr" -o "$TMP_DIR/t4e_fs.ll"
"$PYTHON" - "$TMP_DIR/t4e_fs.ll" << 'PY'
import sys
ll = open(sys.argv[1]).read()
assert "EffRes" not in ll, "Tier A freestanding '?' IR unexpectedly contains EffRes"
assert "EffSlot" not in ll, "Tier A freestanding '?' IR unexpectedly contains EffSlot"
assert "sdr_eff_" not in ll, "Tier A freestanding '?' IR unexpectedly calls sdr_eff_*"
PY
PASS=$((PASS + 1))

cat > "$TMP_DIR/t4f_nontail_defer_shadow_hygiene.sdr" << 'EOF'
use std.str.intToStr

def nonTailDeferAndShadow(x: Option Int, y: Option Int): String = {
    let log = cell "";
    let r = (() -> {
        let a = 10;
        let v = {
            defer { log <- @log + "A" };
            let a = x?;
            defer { log <- @log + "B" };
            let b = y?;
            a + b
        };
        log <- @log + "C";
        Some(a + v)
    })();
    (match r { Some(n) -> intToStr(n), None -> "N" }) + ":" + @log
}

def loopNonTailDeferTry(xs: List (Option Int)): String = {
    let log = cell "";
    let r = (() -> {
        let acc = cell 0;
        for o in xs {
            let v = {
                defer { log <- @log + "D" };
                let x = o?;
                if (x == 0) continue;
                if (x < 0) break;
                x
            };
            acc <- @acc + v
        };
        Some(@acc)
    })();
    (match r { Some(n) -> intToStr(n), None -> "N" }) + ":" + @log
}

def main(): Void = {
    let a = nonTailDeferAndShadow(Some(3), Some(4));
    let b = nonTailDeferAndShadow(None, Some(4));
    let c = nonTailDeferAndShadow(Some(3), None);
    let d = loopNonTailDeferTry([Some(2), Some(0), Some(5), Some(-1), Some(9)]);
    let e = loopNonTailDeferTry([Some(2), None, Some(5)]);
    printLn(a + "|" + b + "|" + c + "|" + d + "|" + e)
}
EOF
run_all_backends "t4f_nontail_defer_shadow_hygiene" "$TMP_DIR/t4f_nontail_defer_shadow_hygiene.sdr" "17:BAC|N:A|N:BA|7:DDDD|N:DD"

# 4g. PR #320 R1 P1: ExStructUpdate strict left-to-right eval order (base before field `?` / `exit`,
#     mutable Cell `..(@p)` aliasing, Option/Result/reify/boundary, explicit pre-bind & base-`?` controls)
cat > "$TMP_DIR/t4g_struct_update_eval_order.sdr" << 'EOF'
use std.show.show
use std.str.intToStr

data Rec { a: Int, b: Int }

def mkBase(log: Cell String): Rec = { log <- @log + "B"; Rec { a: 1, b: 2 } }
def mkFieldOpt(log: Cell String, x: Option Int): Option Int = { log <- @log + "F"; x }
def mkFieldRes(log: Cell String, x: Result Int String): Result Int String = { log <- @log + "F"; x }

def updOpt(log: Cell String, x: Option Int): Option Int = {
    let r = Rec { ..mkBase(log), a: mkFieldOpt(log, x)? };
    Some(r.a + r.b)
}

def updRes(log: Cell String, x: Result Int String): Result Int String = {
    let r = Rec { ..mkBase(log), a: mkFieldRes(log, x)? };
    Ok(r.a + r.b)
}

def updExplicit(log: Cell String, x: Option Int): Option Int = {
    let old = mkBase(log);
    let r = Rec { ..old, a: mkFieldOpt(log, x)? };
    Some(r.a + r.b)
}

def updBaseTry(log: Cell String, x: Option Int): Option Int = {
    let r = Rec { ..Some(mkBase(log))?, a: mkFieldOpt(log, x)? };
    Some(r.a + r.b)
}

def updCellAlias(x: Option Int): Option Int = {
    let p = cell (Rec { a: 1, b: 2 });
    let mutField = (v: Option Int) -> { p <- Rec { a: 9, b: 99 }; v };
    let r = Rec { ..(@p), a: mutField(x)? };
    Some(r.b)
}

def updBoundary(log: Cell String, doExit: Bool): Int = boundary done {
    let r = Rec { ..mkBase(log), a: if (doExit) { log <- @log + "F"; exit done 99 } else { log <- @log + "F"; 3 } };
    r.a + r.b
}

def updReify(log: Cell String, x: Result Int String): Result Int String = reify {
    let r = Rec { ..mkBase(log), a: mkFieldRes(log, x)? };
    r.a + r.b
}

def main(): Void = {
    let l1 = cell "";
    let o1 = updOpt(l1, Some(3));
    l1 <- @l1 + "|";
    let o2 = updOpt(l1, None);

    let l2 = cell "";
    let r1 = updRes(l2, Ok(3));
    l2 <- @l2 + "|";
    let r2 = updRes(l2, Err("bad"));

    let l3 = cell "";
    let _ = updExplicit(l3, Some(3));
    l3 <- @l3 + "|";
    let _ = updExplicit(l3, None);

    let l4 = cell "";
    let _ = updBaseTry(l4, Some(3));
    l4 <- @l4 + "|";
    let _ = updBaseTry(l4, None);

    let ca = updCellAlias(Some(3));
    let cb = updCellAlias(None);

    let l5 = cell "";
    let b1 = updBoundary(l5, false);
    l5 <- @l5 + "|";
    let b2 = updBoundary(l5, true);

    let l6 = cell "";
    let f1 = updReify(l6, Ok(3));
    l6 <- @l6 + "|";
    let f2 = updReify(l6, Err("e"));

    printLn(
        @l1 + ":" + show(o1) + "," + show(o2)
        + "/" + @l2 + ":" + show(r1) + "," + show(r2)
        + "/" + @l3
        + "/" + @l4
        + "/" + show(ca) + "," + show(cb)
        + "/" + @l5 + ":" + intToStr(b1) + "," + intToStr(b2)
        + "/" + @l6 + ":" + show(f1) + "," + show(f2)
    )
}
EOF
T4G_EXP="BF|BF:Some(5),None/BF|BF:Ok(5),Err(bad)/BF|BF/BF|BF/Some(2),None/BF|BF:5,99/BF|BF:Ok(5),Err(e)"
run_all_backends "t4g_struct_update_eval_order" "$TMP_DIR/t4g_struct_update_eval_order.sdr" "$T4G_EXP"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --no-project --target js -O0 "$TMP_DIR/t4g_struct_update_eval_order.sdr" -o "$TMP_DIR/t4g_js_o0.mjs"
    assert_eq "t4g_struct_update_eval_order_js_o0" "$T4G_EXP" "$(node "$TMP_DIR/t4g_js_o0.mjs")"
    "$SIDRA_BIN" --no-project --target wasm-gc -O0 "$TMP_DIR/t4g_struct_update_eval_order.sdr" -o "$TMP_DIR/t4g_wgc_o0.wasm"
    assert_eq "t4g_struct_update_eval_order_wgc_o0" "$T4G_EXP" "$(node "$TMP_DIR/t4g_wgc_o0.mjs")"
fi

echo "--- [core_try_lower] 5. Concurrency (JOBS=1 vs JOBS=4) & .sdri cache consistency ---"

PROJ_DIR="$TMP_DIR/proj_sdri"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "try_cache_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PROJ_DIR/src/types.sdr" << 'EOF'
pub data LowErr(Int)
pub data HighErr(Int)
pub type HighRes a = Result a HighErr
instance From LowErr HighErr {
    def from(e: LowErr): HighErr = match e { LowErr(n) -> HighErr(n + 50) }
}
pub def parseLow(n: Int): Result Int LowErr = if (n < 0) Err(LowErr(-n)) else Ok(n * 2)
EOF
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{HighRes, HighErr, parseLow}

def compute(xs: List Int): HighRes Int = {
    let acc = cell 0;
    for x in xs {
        acc <- @acc + parseLow(x)?
    };
    Ok(@acc)
}

def main(): Void = match compute([1, 2, 3, 4]) {
    Ok(v) -> printLn(intToStr(v)),
    Err(HighErr(e)) -> printLn("E:" + intToStr(e)),
}
EOF

CACHE_DIR="$TMP_DIR/cache"
mkdir -p "$CACHE_DIR"

j1_out="$(cd "$PROJ_DIR" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$CACHE_DIR/j1" "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME")"
j4_out="$(cd "$PROJ_DIR" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$CACHE_DIR/j4" "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME")"
assert_eq "t5_jobs_1_vs_4" "$j1_out" "$j4_out"
assert_eq "t5_jobs_val" "20" "$j1_out"

c1="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_cold" "check=miss" "$c1"

c2="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_warm" "check=hit" "$c2"

# Edit only main.sdr so `types.sdr` hits `.sdri` cache while `main.sdr` is dirty
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{HighRes, HighErr, parseLow}

def compute(xs: List Int): HighRes Int = {
    let acc = cell 0;
    for x in xs {
        acc <- @acc + parseLow(x)?
    };
    Ok(@acc + 8)
}

def main(): Void = match compute([1, 2, 3, 4]) {
    Ok(v) -> printLn(intToStr(v)),
    Err(HighErr(e)) -> printLn("E:" + intToStr(e)),
}
EOF

c3="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_inc" "check=sdri_hit" "$c3"
assert_contains "t5_sdri_dirty1" "dirty_mods=1" "$c3"

(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/proj_bin$EXE_EXT")
assert_eq "t5_sdri_native" "28" "$("$TMP_DIR/proj_bin$EXE_EXT")"

echo "All $PASS core_try_lower assertions passed!"
