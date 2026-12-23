import CoreSidra.OptSoundness
import CoreSidra.VCG

/-!
# Core Sidra: Model-Level Soundness & Red-Line Boundaries for P8 Core IR Passes

Zero-`sorry`, zero-custom-axiom operational proofs and non-vacuity counterexamples
for **CoreSidra** semantic models of the Core IR rewrites and lowering patterns in
`src/core/` and `src/codegen.sdr`. Each theorem proves operational equivalence
(`ObsEquiv`, `Steps`↔`StepsUnchecked` parity under explicit fallback parity, or
heap-location bisimulation) under explicit semantic premises rather than verifying
the compiler's static/dataflow heuristics (`fuseCoreStreams`,
`bceIsSafeContainerIndex`, `analyzeFnReuse`, etc.) themselves:

1. **String Append Reassociation (`src/codegen.sdr`) & Stream Map Fusion (`src/core/fusion.sdr`)**:
   - Associativity (`strConcat_assoc_obsEquiv`) and left identity
     (`strConcat_empty_left_obsEquiv`) of `strConcat` under left-to-right
     effectful and trapping evaluation (modeling string-append reassociation in
     `flattenStrAddParts`/`emitStrConcatN` at `src/codegen.sdr`).
   - Two-pass pure-total ADT list mapping fusion (`stream_map_fusion_obsEquiv`)
     parameterized by closed element-domain predicates `P`, `Q`, `R`,
     eliminating intermediate cons-cell allocations without requiring callbacks
     to accept untyped values outside their domain (note: `src/core/fusion.sdr`
     also permits an effectful outer consumer with a pure producer, which is
     not modeled here).
   - Red-line counterexample (`fusion_impure_interleave_counterexample`) showing
     unsound store mutation reordering when impure callbacks are interleaved.

2. **CPR Worker-Wrapper & Associative 64-Bit Tail-Accumulator (`src/core/cpr_accum.sdr`)**:
   - Known-constructor pattern elimination & recursive CPR worker-wrapper
     unboxing (`cpr_known_ctor_match_obsEquiv`, `cpr_worker_wrapper_obsEquiv`),
     plus mixed-tag non-vacuity counterexample (`cpr_mixed_tags_counterexample`).
   - Monoid associativity of 64-bit two's-complement (`Int64`) arithmetic &
     bitwise operators (`evalIntOpPure_assoc`, `evalBinOp_mkIntLit`—matching
     `CoreSidra`'s 64-bit `Int64` payload on both `Lit.int` and `Lit.int64`;
     target `Int32` wrapping in `src/core/cpr_accum.sdr` is outside this model),
     short-circuit `&&`/`||` lowering to `if_` (`short_circuit_and_obsEquiv`,
     `short_circuit_or_obsEquiv`), right-recursive associative tail-accumulator
     equivalence (`accum_right_rec_obsEquiv`), and impure RHS reordering
     counterexample (`accum_impure_rhs_order_counterexample`).

3. **PureTotal LICM & Cross-Safepoint CSE (`src/core/pure_licm.sdr`)**:
   - Zero-trip-safe `PureTotal` invariant hoisting out of `while_` loops
     (`licm_while_pureTotal_hoist_obsEquiv`) and negative 0-trip trap /
     mutable-cell counterexamples (`licm_impure_zero_trip_counterexample`,
     `licm_mutable_cell_counterexample`).
   - `PureTotal` CSE across arbitrary effects and `Cell` CSE across disjoint
     `cellSet` writes (`cse_pureTotal_reuse_obsEquiv`,
     `cse_disjoint_cellGet_sound`), paired with the aliasing mutation
     counterexample (`cse_aliasing_cellSet_counterexample`).

4. **Compile-Time Function Evaluation (`src/core/ctfe.sdr`)**:
   - Store-invariance of `storeFreeExpr` evaluation under `StoreFreeFunEnv`
     (`storeFree_steps_shift`) yielding `ObsEquiv` between a compile-time
     evaluated expression and its resulting value (`ctfe_pure_eval_obsEquiv`),
     plus stateful `cellNew` counterexample (`ctfe_stateful_cellNew_counterexample`).

5. **Interval Refinement, Branch Folding & Bounds Elision (`src/core/refinement.sdr`, `src/core/bce.sdr`)**:
   - Exact equivalence of `evalBinOp` and `evalBinOpUnchecked` under non-zero
     intervals (`refinement_interval_div_rem_agree`), constant-condition branch
     folding (`refinement_const_branch_true_obsEquiv`,
     `refinement_const_branch_false_obsEquiv`), literal-premise interval
     bounds-check folding (`bce_interval_guard_obsEquiv`, modeling the post-facto
     check rather than deriving it from `bceIsSafeContainerIndex`), per-semantics
     guarded division reduction (`guarded_div_fallback_reduction`), cross-semantics
     guarded division parity under an explicit fallback parity hypothesis
     (`guarded_div_checked_eq_unchecked`), and zero-in-interval / out-of-bounds
     counterexamples.

6. **Exclusive Local ADT In-Place Reuse / FBIP (`src/core/reuse.sdr`)**:
   - Heap-location bisimulation (`LocMapBijective`, `ExprLocRel`, `StoreLocRel`)
     proving literal/trap observational equivalence between in-place `cellSet`
     slot reuse and fresh `cellNew` allocation under explicit non-aliasing and
     locality hypotheses (`fbip_exclusive_reuse_sound`, not bridging to
     `analyzeFnReuse`), paired with an aliased snapshot corruption
     counterexample (`fbip_aliased_snapshot_unsound`).
-/

namespace CoreSidra

/-! ## Shared Observational Equivalence & Evaluation Helpers -/

/-- An expression that deterministically evaluates on every store `σ` to the
    same closed value `v` (`freeVars v = []`) without modifying the store or
    trapping (the input expression itself need not be syntactically closed, e.g.
    `if true then () else free` evaluates to closed `()`). -/
def PureTotal (Δ : AdtEnv) (Φ : FunEnv) (e : Expr) : Prop :=
  ∃ v, IsValue v ∧ freeVars v = [] ∧ ∀ σ : Store, Steps Δ Φ e σ v σ

/-- Well-formed runtime value heap: every heap slot stores a closed `IsValue`. -/
def ValueStore (σ : Store) : Prop :=
  ∀ e ∈ σ, IsValue e ∧ freeVars e = []

theorem valueStore_get? {σ : Store} (hvs : ValueStore σ) {l : Loc} {v : Expr}
    (hget : σ[l]? = some v) : IsValue v ∧ freeVars v = [] :=
  hvs v (List.mem_of_getElem? hget)

theorem pureTotal_of_val {Δ : AdtEnv} {Φ : FunEnv} {v : Expr}
    (hv : IsValue v) (hcl : freeVars v = []) : PureTotal Δ Φ v :=
  ⟨v, hv, hcl, fun σ => .refl v σ⟩

theorem pureTotal_obsEquiv_val {Δ : AdtEnv} {Φ : FunEnv} {e v : Expr}
    (hv : IsValue v) (hsteps : ∀ σ : Store, Steps Δ Φ e σ v σ) :
    ObsEquiv Δ Φ Φ e v := by
  intro σ σ' out hout
  constructor
  · intro h1
    rcases steps_terminal_det h1 hout (hsteps σ) (Or.inl hv) with ⟨rfl, rfl⟩
    exact .refl _ _
  · intro h2
    cases h2 with
    | refl => exact hsteps σ
    | trans hs _ => exact False.elim (isValue_no_step hv hs)

theorem pureTotal_let_obsEquiv {Δ : AdtEnv} {Φ : FunEnv}
    {x : Ident} {e1 v body : Expr} (hv : IsValue v)
    (hsteps : ∀ σ : Store, Steps Δ Φ e1 σ v σ) :
    ObsEquiv Δ Φ Φ (.let_ x e1 body) (subst x v body) := by
  intro σ σ' out hout
  rw [steps_let_terminal_iff hout]
  constructor
  · rintro (⟨t, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hbody⟩)
    · rcases steps_terminal_det htr (Or.inr ⟨t, rfl⟩) (hsteps σ) (Or.inl hv) with ⟨hEq, _⟩
      exact False.elim (isValue_ne_trap hv t hEq.symm)
    · rcases steps_terminal_det hs1 (Or.inl hv1) (hsteps σ) (Or.inl hv) with ⟨rfl, rfl⟩
      exact hbody
  · intro hbody
    exact Or.inr ⟨v, σ, hv, hsteps σ, hbody⟩

theorem steps_blockCons_val {Δ : AdtEnv} {Φ : FunEnv}
    {e1 v1 e2 : Expr} {es : List Expr} {σ1 σ2 : Store}
    (hv1 : IsValue v1) (h1 : Steps Δ Φ e1 σ1 v1 σ2) :
    Steps Δ Φ (.block (e1 :: e2 :: es)) σ1 (.block (e2 :: es)) σ2 :=
  Steps.append
    (Steps.liftCongr (fun x => .block (x :: e2 :: es)) (fun hs => .blockConsStep hs) h1)
    (Steps.single (.blockConsVal hv1))

theorem steps_if_terminal_iff {Δ : AdtEnv} {Φ : FunEnv}
    {c t e out : Expr} {σ σ' : Store} (hout : IsTerminal out) :
    Steps Δ Φ (.if_ c t e) σ out σ' ↔
      (∃ tr, out = .trap tr ∧ Steps Δ Φ c σ (.trap tr) σ') ∨
      (∃ σ1, Steps Δ Φ c σ (.lit (.bool true)) σ1 ∧ Steps Δ Φ t σ1 out σ') ∨
      (∃ σ1, Steps Δ Φ c σ (.lit (.bool false)) σ1 ∧ Steps Δ Φ e σ1 out σ') := by
  constructor
  · intro h
    generalize hfull : Expr.if_ c t e = full at h
    induction h generalizing c with
    | refl =>
      subst hfull
      rcases hout with hv | ⟨tr, htr⟩
      · cases hv
      · cases htr
    | trans hs hrest ih =>
      subst hfull
      cases hs with
      | ifStep hs1 =>
        rcases ih hout rfl with ⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩
        · exact Or.inl ⟨tr, rfl, .trans hs1 htr⟩
        · exact Or.inr (Or.inl ⟨σ1, .trans hs1 hc, ht⟩)
        · exact Or.inr (Or.inr ⟨σ1, .trans hs1 hc, he⟩)
      | ifTrap =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, rfl, .refl _ _⟩
      | ifTrue => exact Or.inr (Or.inl ⟨_, .refl _ _, hrest⟩)
      | ifFalse => exact Or.inr (Or.inr ⟨_, .refl _ _, hrest⟩)
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩)
    · exact Steps.append (Steps.liftCongr (fun c' => .if_ c' t e) (fun h => .ifStep h) htr)
        (Steps.single .ifTrap)
    · exact Steps.append (Steps.liftCongr (fun c' => .if_ c' t e) (fun h => .ifStep h) hc)
        (.trans .ifTrue ht)
    · exact Steps.append (Steps.liftCongr (fun c' => .if_ c' t e) (fun h => .ifStep h) hc)
        (.trans .ifFalse he)

theorem steps_bin_strict_terminal_iff {Δ : AdtEnv} {Φ : FunEnv}
    {op : BinOp} (hnoAnd : op ≠ .and) (hnoOr : op ≠ .or)
    {e1 e2 out : Expr} {σ σ' : Store} (hout : IsTerminal out) :
    Steps Δ Φ (.bin op e1 e2) σ out σ' ↔
      (∃ tr, out = .trap tr ∧ Steps Δ Φ e1 σ (.trap tr) σ') ∨
      (∃ v1 σ1, IsValue v1 ∧ Steps Δ Φ e1 σ v1 σ1 ∧
        ((∃ tr, out = .trap tr ∧ Steps Δ Φ e2 σ1 (.trap tr) σ') ∨
         (∃ v2, IsValue v2 ∧ Steps Δ Φ e2 σ1 v2 σ' ∧
           Step Δ Φ emptyPool (.bin op v1 v2) σ' out σ' .none))) := by
  constructor
  · intro h
    generalize hfull : Expr.bin op e1 e2 = full at h
    induction h generalizing e1 e2 with
    | refl =>
      subst hfull
      rcases hout with hv | ⟨tr, htr⟩
      · cases hv
      · cases htr
    | trans hs hrest ih =>
      subst hfull
      cases hs with
      | binLeft hs1 =>
        rcases ih hout rfl with
          ⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs_v1, hrest2⟩
        · exact Or.inl ⟨tr, rfl, .trans hs1 htr⟩
        · exact Or.inr ⟨v1, σ1, hv1, .trans hs1 hs_v1, hrest2⟩
      | binLeftTrap =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, rfl, .refl _ _⟩
      | binAndFalse | binAndTrue => exact False.elim (hnoAnd rfl)
      | binOrTrue | binOrFalse => exact False.elim (hnoOr rfl)
      | binRight _ _ hv1 hs2 =>
        rcases ih hout rfl with
          ⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1', hs_v1, hrest2⟩
        · exact False.elim (isValue_ne_trap hv1 tr (steps_of_isTerminal (Or.inl hv1) htr).1.symm)
        · rcases steps_of_isTerminal (Or.inl hv1) hs_v1 with ⟨rfl, rfl⟩
          rcases hrest2 with ⟨tr, rfl, htr2⟩ | ⟨v2, hv2, hs_v2, hfin⟩
          · exact Or.inr ⟨v1, _, hv1, .refl _ _, Or.inl ⟨tr, rfl, .trans hs2 htr2⟩⟩
          · exact Or.inr ⟨v1, _, hv1, .refl _ _, Or.inr ⟨v2, hv2, .trans hs2 hs_v2, hfin⟩⟩
      | binRightTrap _ _ hv1 =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inr ⟨e1, _, hv1, .refl _ _, Or.inl ⟨_, rfl, .refl _ _⟩⟩
      | binVal hval =>
        rcases steps_of_isTerminal (Or.inl (.lit _)) hrest with ⟨rfl, rfl⟩
        exact Or.inr ⟨.lit _, _, .lit _, .refl _ _, Or.inr ⟨.lit _, .lit _, .refl _ _, .binVal hval⟩⟩
      | binTrap htrp =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inr ⟨.lit _, _, .lit _, .refl _ _, Or.inr ⟨.lit _, .lit _, .refl _ _, .binTrap htrp⟩⟩
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hrest⟩)
    · exact Steps.append (Steps.liftCongr (fun x => .bin op x e2) (fun h => .binLeft h) htr)
        (Steps.single .binLeftTrap)
    · refine Steps.append (Steps.liftCongr (fun x => .bin op x e2) (fun h => .binLeft h) hs1) ?_
      rcases hrest with ⟨tr, rfl, htr2⟩ | ⟨v2, hv2, hs2, hfin⟩
      · exact Steps.append (Steps.liftCongr (fun y => .bin op v1 y) (fun h => .binRight hnoAnd hnoOr hv1 h) htr2)
          (Steps.single (.binRightTrap hnoAnd hnoOr hv1))
      · exact Steps.append (Steps.liftCongr (fun y => .bin op v1 y) (fun h => .binRight hnoAnd hnoOr hv1 h) hs2)
          (Steps.single hfin)

theorem steps_match_terminal_iff {Δ : AdtEnv} {Φ : FunEnv}
    {s : Expr} {arms : List (Pat × Expr)} {out : Expr} {σ σ' : Store} (hout : IsTerminal out) :
    Steps Δ Φ (.match_ s arms) σ out σ' ↔
      (∃ tr, out = .trap tr ∧ Steps Δ Φ s σ (.trap tr) σ') ∨
      (∃ v σ1, IsValue v ∧ Steps Δ Φ s σ v σ1 ∧ Steps Δ Φ (.match_ v arms) σ1 out σ') := by
  constructor
  · intro h
    generalize hfull : Expr.match_ s arms = full at h
    induction h generalizing s with
    | refl =>
      subst hfull
      rcases hout with hv | ⟨tr, htr⟩
      · cases hv
      · cases htr
    | trans hs hrest ih =>
      subst hfull
      cases hs with
      | matchScrut hs1 =>
        rcases ih hout rfl with ⟨tr, rfl, htr⟩ | ⟨v, σ1, hv, hs_v, hm⟩
        · exact Or.inl ⟨tr, rfl, .trans hs1 htr⟩
        · exact Or.inr ⟨v, σ1, hv, .trans hs1 hs_v, hm⟩
      | matchScrutTrap =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, rfl, .refl _ _⟩
      | matchEmpty hv => exact Or.inr ⟨s, _, hv, .refl _ _, .trans (.matchEmpty hv) hrest⟩
      | matchHit hv hmatch => exact Or.inr ⟨s, _, hv, .refl _ _, .trans (.matchHit hv hmatch) hrest⟩
      | matchMiss hv hmiss => exact Or.inr ⟨s, _, hv, .refl _ _, .trans (.matchMiss hv hmiss) hrest⟩
  · rintro (⟨tr, rfl, htr⟩ | ⟨v, σ1, hv, hs1, hm⟩)
    · exact Steps.append (Steps.liftCongr (fun x => .match_ x arms) (fun h => .matchScrut h) htr)
        (Steps.single .matchScrutTrap)
    · exact Steps.append (Steps.liftCongr (fun x => .match_ x arms) (fun h => .matchScrut h) hs1) hm

theorem obsEquiv_if_congr {Δ : AdtEnv} {Φ : FunEnv} {c1 c2 t1 t2 e1 e2 : Expr}
    (hc : ObsEquiv Δ Φ Φ c1 c2) (ht : ObsEquiv Δ Φ Φ t1 t2) (he : ObsEquiv Δ Φ Φ e1 e2) :
    ObsEquiv Δ Φ Φ (.if_ c1 t1 e1) (.if_ c2 t2 e2) := by
  intro σ σ' out hout
  rw [steps_if_terminal_iff hout, steps_if_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc1, ht1⟩ | ⟨σ1, hc1, he1⟩)
    · exact Or.inl ⟨tr, rfl, (hc σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mp htr⟩
    · exact Or.inr (Or.inl ⟨σ1, (hc σ σ1 _ (Or.inl (.lit _))).mp hc1, (ht σ1 σ' out hout).mp ht1⟩)
    · exact Or.inr (Or.inr ⟨σ1, (hc σ σ1 _ (Or.inl (.lit _))).mp hc1, (he σ1 σ' out hout).mp he1⟩)
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc2, ht2⟩ | ⟨σ1, hc2, he2⟩)
    · exact Or.inl ⟨tr, rfl, (hc σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mpr htr⟩
    · exact Or.inr (Or.inl ⟨σ1, (hc σ σ1 _ (Or.inl (.lit _))).mpr hc2, (ht σ1 σ' out hout).mpr ht2⟩)
    · exact Or.inr (Or.inr ⟨σ1, (hc σ σ1 _ (Or.inl (.lit _))).mpr hc2, (he σ1 σ' out hout).mpr he2⟩)

theorem obsEquiv_let_congr {Δ : AdtEnv} {Φ : FunEnv} {x : Ident} {a1 a2 b1 b2 : Expr}
    (ha : ObsEquiv Δ Φ Φ a1 a2)
    (hb : ∀ v, IsValue v → ObsEquiv Δ Φ Φ (subst x v b1) (subst x v b2)) :
    ObsEquiv Δ Φ Φ (.let_ x a1 b1) (.let_ x a2 b2) := by
  intro σ σ' out hout
  rw [steps_let_terminal_iff hout, steps_let_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hbody1⟩)
    · exact Or.inl ⟨tr, rfl, (ha σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mp htr⟩
    · exact Or.inr ⟨v1, σ1, hv1, (ha σ σ1 v1 (Or.inl hv1)).mp hs1, (hb v1 hv1 σ1 σ' out hout).mp hbody1⟩
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs2, hbody2⟩)
    · exact Or.inl ⟨tr, rfl, (ha σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mpr htr⟩
    · exact Or.inr ⟨v1, σ1, hv1, (ha σ σ1 v1 (Or.inl hv1)).mpr hs2, (hb v1 hv1 σ1 σ' out hout).mpr hbody2⟩


/-! ## Part 1: Stream & String Concatenation Fusion (`src/core/fusion.sdr`) -/

/-- Exact monoid associativity of `strConcat` under `evalBinOp`. -/
theorem evalBinOp_strConcat_assoc (a b c : String) :
    evalBinOp .strConcat (.str (a ++ b)) (.str c) =
      evalBinOp .strConcat (.str a) (.str (b ++ c)) := by
  simp [evalBinOp, String.append_assoc]

/-- Predicate classifying expressions that, from any store `σ`, either trap or
    evaluate to a `.str` literal in some store `σ'`. -/
def StringExpr (Δ : AdtEnv) (Φ : FunEnv) (e : Expr) : Prop :=
  ∀ σ : Store,
    (∃ tr σ', Steps Δ Φ e σ (.trap tr) σ') ∨
    (∃ s σ', Steps Δ Φ e σ (.lit (.str s)) σ')

theorem step_bin_strict_val_inv {Δ : AdtEnv} {Φ : FunEnv}
    {op : BinOp} (hnoAnd : op ≠ .and) (hnoOr : op ≠ .or)
    {v1 v2 out : Expr} (hv1 : IsValue v1) (hv2 : IsValue v2)
    {σ σ' : Store} (hs : Step Δ Φ emptyPool (.bin op v1 v2) σ out σ' .none) :
    ∃ l1 l2 : Lit, v1 = .lit l1 ∧ v2 = .lit l2 ∧ σ' = σ ∧
      ((∃ l', out = .lit l' ∧ evalBinOp op l1 l2 = some (.val l')) ∨
       (∃ tr, out = .trap tr ∧ evalBinOp op l1 l2 = some (.trap tr))) := by
  cases hs with
  | binLeft hs1 => exact False.elim (isValue_no_step hv1 hs1)
  | binLeftTrap => exact False.elim (isValue_ne_trap hv1 _ rfl)
  | binAndFalse | binAndTrue => exact False.elim (hnoAnd rfl)
  | binOrTrue | binOrFalse => exact False.elim (hnoOr rfl)
  | binRight _ _ _ hs2 => exact False.elim (isValue_no_step hv2 hs2)
  | binRightTrap _ _ _ => exact False.elim (isValue_ne_trap hv2 _ rfl)
  | binVal hval => exact ⟨_, _, rfl, rfl, rfl, Or.inl ⟨_, rfl, hval⟩⟩
  | binTrap htrp => exact ⟨_, _, rfl, rfl, rfl, Or.inr ⟨_, rfl, htrp⟩⟩

private theorem steps_strConcat_3_left {Δ : AdtEnv} {Φ : FunEnv}
    {e1 e2 e3 out : Expr} {σ σ' : Store}
    (hout : IsTerminal out)
    (h : Steps Δ Φ (.bin .strConcat (.bin .strConcat e1 e2) e3) σ out σ') :
    Steps Δ Φ (.bin .strConcat e1 (.bin .strConcat e2 e3)) σ out σ' := by
  have hnoAnd : BinOp.strConcat ≠ .and := by decide
  have hnoOr : BinOp.strConcat ≠ .or := by decide
  rw [steps_bin_strict_terminal_iff hnoAnd hnoOr hout] at h
  rw [steps_bin_strict_terminal_iff hnoAnd hnoOr hout]
  rcases h with ⟨tr, rfl, htr⟩ | ⟨v12, σ12, hv12, hs12, hrest3⟩
  · rw [steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inr ⟨tr, rfl⟩)] at htr
    rcases htr with ⟨tr', hEq, htr1⟩ | ⟨v1, σ1, hv1, hs_e1, hrest2⟩
    · injection hEq with hEq; subst hEq
      exact Or.inl ⟨tr, rfl, htr1⟩
    · rcases hrest2 with ⟨tr', hEq, htr2⟩ | ⟨v2, hv2, hs_e2, hfin⟩
      · injection hEq with hEq; subst hEq
        refine Or.inr ⟨v1, σ1, hv1, hs_e1, Or.inl ⟨tr, rfl, ?_⟩⟩
        exact Steps.append
          (Steps.liftCongr (fun x => .bin .strConcat x e3) (fun hs => .binLeft hs) htr2)
          (Steps.single .binLeftTrap)
      · rcases step_bin_strict_val_inv hnoAnd hnoOr hv1 hv2 hfin with
          ⟨l1, l2, _, _, _, ⟨_, hval, _⟩ | ⟨tr', _, htrp⟩⟩
        · cases hval
        · cases l1 <;> cases l2 <;> simp [evalBinOp] at htrp
  · rw [steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inl hv12)] at hs12
    rcases hs12 with ⟨tr, hEq, _⟩ | ⟨v1, σ1, hv1, hs_e1, hrest2⟩
    · exact False.elim (isValue_ne_trap hv12 tr hEq)
    · rcases hrest2 with ⟨tr, hEq, _⟩ | ⟨v2, hv2, hs_e2, hfin12⟩
      · exact False.elim (isValue_ne_trap hv12 tr hEq)
      · rcases step_bin_strict_val_inv hnoAnd hnoOr hv1 hv2 hfin12 with
          ⟨l1, l2, rfl, rfl, _, ⟨_, rfl, hval12⟩ | ⟨_, hBad, _⟩⟩
        · cases l1 <;> cases l2 <;> simp [evalBinOp] at hval12
          rename_i s1 s2; subst hval12
          rcases hrest3 with ⟨tr, rfl, htr3⟩ | ⟨v3, hv3, hs_e3, hfin123⟩
          · refine Or.inr ⟨.lit (.str s1), σ1, .lit _, hs_e1, Or.inl ⟨tr, rfl, ?_⟩⟩
            exact (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inr ⟨tr, rfl⟩)).mpr
              (Or.inr ⟨.lit (.str s2), σ12, .lit _, hs_e2, Or.inl ⟨tr, rfl, htr3⟩⟩)
          · rcases step_bin_strict_val_inv hnoAnd hnoOr (.lit _) hv3 hfin123 with
              ⟨_, l3, hEq1, rfl, _, ⟨_, rfl, hval123⟩ | ⟨_, _, htrp⟩⟩
            · injection hEq1 with hEq1; subst hEq1
              cases l3 <;> simp [evalBinOp] at hval123
              rename_i s3; subst hval123
              refine Or.inr ⟨.lit (.str s1), σ1, .lit _, hs_e1, Or.inr ⟨.lit (.str (s2 ++ s3)), .lit _, ?_, ?_⟩⟩
              · exact (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inl (.lit _))).mpr
                  (Or.inr ⟨.lit (.str s2), σ12, .lit _, hs_e2,
                    Or.inr ⟨.lit (.str s3), .lit _, hs_e3, .binVal (by rfl)⟩⟩)
              · rw [String.append_assoc]; exact .binVal (by rfl)
            · injection hEq1 with hEq1; subst hEq1
              cases l3 <;> simp [evalBinOp] at htrp
        · exact False.elim (isValue_ne_trap hv12 _ hBad)

private theorem steps_strConcat_3_right {Δ : AdtEnv} {Φ : FunEnv}
    {e1 e2 e3 out : Expr} {σ σ' : Store}
    (hs1 : StringExpr Δ Φ e1) (hs2 : StringExpr Δ Φ e2)
    (hout : IsTerminal out)
    (h : Steps Δ Φ (.bin .strConcat e1 (.bin .strConcat e2 e3)) σ out σ') :
    Steps Δ Φ (.bin .strConcat (.bin .strConcat e1 e2) e3) σ out σ' := by
  have hnoAnd : BinOp.strConcat ≠ .and := by decide
  have hnoOr : BinOp.strConcat ≠ .or := by decide
  rw [steps_bin_strict_terminal_iff hnoAnd hnoOr hout] at h
  rw [steps_bin_strict_terminal_iff hnoAnd hnoOr hout]
  rcases h with ⟨tr, rfl, htr1⟩ | ⟨v1, σ1, hv1, hs_e1, hrest23⟩
  · refine Or.inl ⟨tr, rfl, ?_⟩
    exact (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inr ⟨tr, rfl⟩)).mpr (Or.inl ⟨tr, rfl, htr1⟩)
  · rcases hrest23 with ⟨tr, rfl, htr23⟩ | ⟨v23, hv23, hs23, hfin123⟩
    · rw [steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inr ⟨tr, rfl⟩)] at htr23
      rcases htr23 with ⟨tr', hEq, htr2⟩ | ⟨v2, σ2, hv2, hs_e2, hrest3⟩
      · injection hEq with hEq; subst hEq
        exact Or.inl ⟨tr, rfl, (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inr ⟨tr, rfl⟩)).mpr
          (Or.inr ⟨v1, σ1, hv1, hs_e1, Or.inl ⟨tr, rfl, htr2⟩⟩)⟩
      · rcases hrest3 with ⟨tr', hEq, htr3⟩ | ⟨v3, hv3, hs_e3, hfin23⟩
        · injection hEq with hEq; subst hEq
          rcases hs1 σ with ⟨tr1, σ1', htr1'⟩ | ⟨s1, σ1', hs1'⟩
          · rcases steps_terminal_det hs_e1 (Or.inl hv1) htr1' (Or.inr ⟨tr1, rfl⟩) with ⟨hEq, _⟩
            exact False.elim (isValue_ne_trap hv1 tr1 hEq)
          · rcases steps_terminal_det hs_e1 (Or.inl hv1) hs1' (Or.inl (.lit _)) with ⟨rfl, rfl⟩
            rcases hs2 σ1 with ⟨tr2, σ2', htr2'⟩ | ⟨s2, σ2', hs2'⟩
            · rcases steps_terminal_det hs_e2 (Or.inl hv2) htr2' (Or.inr ⟨tr2, rfl⟩) with ⟨hEq, _⟩
              exact False.elim (isValue_ne_trap hv2 tr2 hEq)
            · rcases steps_terminal_det hs_e2 (Or.inl hv2) hs2' (Or.inl (.lit _)) with ⟨rfl, rfl⟩
              refine Or.inr ⟨.lit (.str (s1 ++ s2)), σ2, .lit _, ?_, Or.inl ⟨tr, rfl, htr3⟩⟩
              exact (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inl (.lit _))).mpr
                (Or.inr ⟨.lit (.str s1), σ1, .lit _, hs_e1,
                  Or.inr ⟨.lit (.str s2), .lit _, hs_e2, .binVal (by rfl)⟩⟩)
        · rcases step_bin_strict_val_inv hnoAnd hnoOr hv2 hv3 hfin23 with
            ⟨l2, l3, _, _, _, ⟨_, hval, _⟩ | ⟨_, _, htrp⟩⟩
          · cases hval
          · cases l2 <;> cases l3 <;> simp [evalBinOp] at htrp
    · rw [steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inl hv23)] at hs23
      rcases hs23 with ⟨tr, hEq, _⟩ | ⟨v2, σ2, hv2, hs_e2, hrest3⟩
      · exact False.elim (isValue_ne_trap hv23 tr hEq)
      · rcases hrest3 with ⟨tr, hEq, _⟩ | ⟨v3, hv3, hs_e3, hfin23⟩
        · exact False.elim (isValue_ne_trap hv23 tr hEq)
        · rcases step_bin_strict_val_inv hnoAnd hnoOr hv2 hv3 hfin23 with
            ⟨l2, l3, rfl, rfl, _, ⟨_, rfl, hval23⟩ | ⟨_, hBad, _⟩⟩
          · rcases step_bin_strict_val_inv hnoAnd hnoOr hv1 hv23 hfin123 with
              ⟨l1, _, rfl, hEq2, _, ⟨_, rfl, hval123⟩ | ⟨_, _, htrp⟩⟩
            · injection hEq2 with hEq2; subst hEq2
              cases l2 <;> cases l3 <;> simp [evalBinOp] at hval23
              rename_i s2 s3; subst hval23
              cases l1 <;> simp [evalBinOp] at hval123
              rename_i s1; subst hval123
              refine Or.inr ⟨.lit (.str (s1 ++ s2)), σ2, .lit _, ?_,
                Or.inr ⟨.lit (.str s3), .lit _, hs_e3, ?_⟩⟩
              · exact (steps_bin_strict_terminal_iff hnoAnd hnoOr (Or.inl (.lit _))).mpr
                  (Or.inr ⟨.lit (.str s1), σ1, .lit _, hs_e1,
                    Or.inr ⟨.lit (.str s2), .lit _, hs_e2, .binVal (by rfl)⟩⟩)
              · rw [← String.append_assoc]; exact .binVal (by rfl)
            · injection hEq2 with hEq2; subst hEq2
              cases l2 <;> cases l3 <;> simp [evalBinOp] at hval23
              subst hval23; cases l1 <;> simp [evalBinOp] at htrp
          · exact False.elim (isValue_ne_trap hv23 _ hBad)

/-- **Soundness of String Append Associativity (`flattenStrAddParts`/`emitStrConcatN`, `src/codegen.sdr`)**:
    Models reassociating string append chains `(e1 ++ e2) ++ e3` to
    `e1 ++ (e2 ++ e3)` (and `"" ++ e ~ e` below) under left-to-right effectful
    and trapping Core evaluation (`ObsEquiv`). -/
theorem strConcat_assoc_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {e1 e2 e3 : Expr}
    (hs1 : StringExpr Δ Φ e1) (hs2 : StringExpr Δ Φ e2) :
    ObsEquiv Δ Φ Φ
      (.bin .strConcat (.bin .strConcat e1 e2) e3)
      (.bin .strConcat e1 (.bin .strConcat e2 e3)) := fun _ _ _ hout =>
  ⟨steps_strConcat_3_left hout, steps_strConcat_3_right hs1 hs2 hout⟩

/-- Left monoid identity `"" ++ e ~ e` for string expressions (including trapping `e`). -/
theorem strConcat_empty_left_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {e : Expr}
    (hs : StringExpr Δ Φ e) :
    ObsEquiv Δ Φ Φ (.bin .strConcat (.lit (.str "")) e) e := by
  have hnoAnd : BinOp.strConcat ≠ .and := by decide
  have hnoOr : BinOp.strConcat ≠ .or := by decide
  intro σ σ' out hout
  rw [steps_bin_strict_terminal_iff hnoAnd hnoOr hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hrest⟩)
    · exact False.elim (isValue_ne_trap (.lit (.str "")) tr
        (steps_of_isTerminal (Or.inl (.lit (.str ""))) htr).1.symm)
    · rcases steps_of_isTerminal (Or.inl (.lit (.str ""))) hs1 with ⟨rfl, rfl⟩
      rcases hrest with ⟨tr, rfl, htr2⟩ | ⟨v2, hv2, hs2, hfin⟩
      · exact htr2
      · rcases step_bin_strict_val_inv hnoAnd hnoOr (.lit _) hv2 hfin with
          ⟨_, l2, hEq1, rfl, _, ⟨_, rfl, hval⟩ | ⟨_, _, htrp⟩⟩
        · injection hEq1 with hEq1; subst hEq1
          cases l2 <;> simp [evalBinOp] at hval; subst hval; exact hs2
        · injection hEq1 with hEq1; subst hEq1
          cases l2 <;> simp [evalBinOp] at htrp
  · intro he
    rcases hs σ with ⟨tr, σt, htr⟩ | ⟨s, σs, hs_s⟩
    · rcases steps_terminal_det he hout htr (Or.inr ⟨tr, rfl⟩) with ⟨rfl, rfl⟩
      exact Or.inr ⟨.lit (.str ""), σ, .lit _, .refl _ _, Or.inl ⟨tr, rfl, he⟩⟩
    · rcases steps_terminal_det he hout hs_s (Or.inl (.lit _)) with ⟨rfl, rfl⟩
      exact Or.inr ⟨.lit (.str ""), σ, .lit _, .refl _ _,
        Or.inr ⟨.lit (.str s), .lit _, he, .binVal (by simp [evalBinOp])⟩⟩

/-- Well-formed closed list ADT value (`0` = Nil, `1` = Cons) whose elements satisfy `P`. -/
inductive IsAdtListVal (adt : Ident) (P : Expr → Prop := fun _ => True) : Expr → Prop where
  | nil : IsAdtListVal adt P (.makeData adt 0 [])
  | cons {h t : Expr} :
      P h → IsValue h → freeVars h = [] → IsAdtListVal adt P t →
      IsAdtListVal adt P (.makeData adt 1 [h, t])

private theorem isAdtNilVal {adt : Ident} : IsValue (.makeData adt 0 []) :=
  .makeData _ 0 (fun _ m => by cases m)

theorem IsAdtListVal.isValue {adt : Ident} {P : Expr → Prop} {xs : Expr}
    (h : IsAdtListVal adt P xs) : IsValue xs := by
  induction h with
  | nil => exact isAdtNilVal
  | cons _ hv _ _ _ =>
    refine .makeData _ 1 (fun e he => ?_)
    simp at he
    rcases he with rfl | rfl <;> assumption

theorem IsAdtListVal.closed {adt : Ident} {P : Expr → Prop} {xs : Expr}
    (h : IsAdtListVal adt P xs) : freeVars xs = [] := by
  induction h with
  | nil => rfl
  | cons _ _ hcl _ ih => simp [freeVars, freeVarsList, hcl, ih]

/-- Core IR recursive `map` body over an ADT list `xs`. -/
def mkListMapBody (adt mapName fnName : Ident) : Expr :=
  .match_ (.var "xs")
    [(.ctor adt 0 [], .makeData adt 0 []),
     (.ctor adt 1 [.var "h", .var "t"],
      .makeData adt 1 [.applyDir fnName [.var "h"], .applyDir mapName [.var "t"]])]

/-- Fused single-pass `map(g ∘ f, xs)` body eliminating the intermediate ADT list. -/
def mkFusedListMapBody (adt mapName fName gName : Ident) : Expr :=
  .match_ (.var "xs")
    [(.ctor adt 0 [], .makeData adt 0 []),
     (.ctor adt 1 [.var "h", .var "t"],
      .makeData adt 1 [.applyDir gName [.applyDir fName [.var "h"]], .applyDir mapName [.var "t"]])]

private theorem match_list_cons_subst {adt : Ident} {P : Expr → Prop} {h t armH armT : Expr}
    (hv : IsValue h) (htl : IsAdtListVal adt P t)
    {Δ : AdtEnv} {Φ : FunEnv} {σ : Store} :
    Steps Δ Φ
      (.match_ (.makeData adt 1 [h, t])
        [(.ctor adt 0 [], .makeData adt 0 []),
         (.ctor adt 1 [.var "h", .var "t"], .makeData adt 1 [armH, armT])]) σ
      (.makeData adt 1 [subst "t" t (subst "h" h armH), subst "t" t (subst "h" h armT)]) σ := by
  have hvs : IsValue (.makeData adt 1 [h, t]) :=
    .makeData adt 1 (fun _ m => by simp at m; rcases m with rfl | rfl <;> (first | exact hv | exact htl.isValue))
  refine .trans (.matchMiss hvs (by simp [matchPat])) ?_
  have hHit := Step.matchHit (Δ := Δ) (Φ := Φ) (pool := emptyPool) hvs
    (p := .ctor adt 1 [.var "h", .var "t"])
    (body := .makeData adt 1 [armH, armT]) (rest := [])
    (env := [("h", h), ("t", t)]) (σ := σ) (by simp [matchPat, matchPats])
  dsimp [substMany, subst, substList] at hHit
  exact Steps.single hHit

private theorem listMap_pure_eval {Δ : AdtEnv} {Φ : FunEnv} {adt mapName : Ident}
    {P Q : Expr → Prop} {stepTemplate : Expr → Expr} {bodyFn : Expr}
    (hBody : Φ mapName = some { name := mapName, params := [("xs", .adt adt)], retTy := .adt adt,
                                body := .match_ (.var "xs")
                                  [(.ctor adt 0 [], .makeData adt 0 []),
                                   (.ctor adt 1 [.var "h", .var "t"],
                                    .makeData adt 1 [bodyFn, .applyDir mapName [.var "t"]])] })
    (hSubT : ∀ xs h t, IsValue h → freeVars h = [] → freeVars t = [] →
      subst "t" t (subst "h" h (subst "xs" xs bodyFn)) = stepTemplate h)
    (hStep : ∀ v, P v → IsValue v → freeVars v = [] →
      ∃ vh, Q vh ∧ IsValue vh ∧ freeVars vh = [] ∧ ∀ σ : Store, Steps Δ Φ (stepTemplate v) σ vh σ)
    {xs : Expr} (hxs : IsAdtListVal adt P xs) :
    ∃ res, IsAdtListVal adt Q res ∧ ∀ σ : Store, Steps Δ Φ (.applyDir mapName [xs]) σ res σ := by
  induction hxs with
  | nil =>
    refine ⟨.makeData adt 0 [], .nil, fun σ => ?_⟩
    refine .trans (.applyDirBeta hBody (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
    simp [substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
    exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
  | @cons h t hP hv hcl htail ih =>
    rcases ih with ⟨resT, hresT, hsT⟩
    rcases hStep h hP hv hcl with ⟨vh, hvhQ, hvh, hvhCl, hsH⟩
    refine ⟨.makeData adt 1 [vh, resT], .cons hvhQ hvh hvhCl hresT, fun σ => ?_⟩
    have hBeta := Step.applyDirBeta (Δ := Δ) (Φ := Φ) (pool := emptyPool) hBody
      (args := [.makeData adt 1 [h, t]]) (σ := σ)
      (fun _ m => by simp at m; subst m; exact (IsAdtListVal.cons hP hv hcl htail).isValue) rfl
    simp [substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames] at hBeta
    refine .trans hBeta ?_
    have hMatch := match_list_cons_subst hv htail (Δ := Δ) (Φ := Φ) (σ := σ)
      (armH := subst "xs" (.makeData adt 1 [h, t]) bodyFn) (armT := .applyDir mapName [.var "t"])
    have hht : subst "t" t (subst "h" h (.applyDir mapName [.var "t"])) = .applyDir mapName [t] := by
      simp [subst, substList]
    rw [hSubT (.makeData adt 1 [h, t]) h t hv hcl htail.closed, hht] at hMatch
    refine Steps.append hMatch ?_
    exact Steps.append
      (Steps.liftCongr (fun e => .makeData adt 1 [e, .applyDir mapName [t]])
        (fun s => .makeDataStep (.head s)) (hsH σ))
      (Steps.liftCongr (fun e => .makeData adt 1 [vh, e])
        (fun s => .makeDataStep (.tail hvh (.head s))) (hsT σ))

/-- **Model-Level Two-Pass Map Fusion Rewrite (`stream_map_fusion_obsEquiv`, modeled after `src/core/fusion.sdr`)**:
    Given element-domain predicates `P`, `Q`, `R` and closed-value callbacks `f`
    (`P ↦ Q`) and `g` (`Q ↦ R`) that preserve purity and totality on their
    respective element domains, two-pass list mapping `map_g (map_f xs)` is
    `ObsEquiv` to single-pass fused `map_{g ∘ f} xs`.
    Note: this theorem models the pure-callback core rewrite; it does not prove
    soundness of `fuseCoreStreams` heuristic selection or its effectful-outer /
    pure-inner relaxation in `src/core/fusion.sdr`. -/
theorem stream_map_fusion_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {adt : Ident}
    {P Q R : Expr → Prop} {mapF mapG mapFG fName gName : Ident}
    (hMapF : Φ mapF = some { name := mapF, params := [("xs", .adt adt)], retTy := .adt adt,
                             body := mkListMapBody adt mapF fName })
    (hMapG : Φ mapG = some { name := mapG, params := [("xs", .adt adt)], retTy := .adt adt,
                             body := mkListMapBody adt mapG gName })
    (hMapFG : Φ mapFG = some { name := mapFG, params := [("xs", .adt adt)], retTy := .adt adt,
                               body := mkFusedListMapBody adt mapFG fName gName })
    (hfPure : ∀ v, P v → IsValue v → freeVars v = [] →
      ∃ vh, Q vh ∧ IsValue vh ∧ freeVars vh = [] ∧ ∀ σ, Steps Δ Φ (.applyDir fName [v]) σ vh σ)
    (hgPure : ∀ v, Q v → IsValue v → freeVars v = [] →
      ∃ w, R w ∧ IsValue w ∧ freeVars w = [] ∧ ∀ σ, Steps Δ Φ (.applyDir gName [v]) σ w σ)
    {xs : Expr} (hxs : IsAdtListVal adt P xs) :
    ObsEquiv Δ Φ Φ (.applyDir mapG [.applyDir mapF [xs]]) (.applyDir mapFG [xs]) := by
  have hgF : ∀ v, P v → IsValue v → freeVars v = [] →
      ∃ w, R w ∧ IsValue w ∧ freeVars w = [] ∧ ∀ σ, Steps Δ Φ (.applyDir gName [.applyDir fName [v]]) σ w σ := by
    intro v hvP hv hcl
    rcases hfPure v hvP hv hcl with ⟨vh, hvhQ, hvh, hvhCl, hsF⟩
    rcases hgPure vh hvhQ hvh hvhCl with ⟨w, hwR, hw, hwCl, hsG⟩
    exact ⟨w, hwR, hw, hwCl, fun σ => Steps.append
      (Steps.liftCongr (fun e => .applyDir gName [e]) (fun s => .applyDirArgs (.head s)) (hsF σ))
      (hsG σ)⟩
  have hMapFSteps : ∀ (zs : Expr), IsAdtListVal adt P zs →
      ∃ res, IsAdtListVal adt Q res ∧ ∀ σ, Steps Δ Φ (.applyDir mapF [zs]) σ res σ :=
    fun _ hzs => listMap_pure_eval (stepTemplate := fun v => .applyDir fName [v]) hMapF
      (fun xs h t _ hcl _ => by simp [subst, substList, subst_not_mem_freeVars _ (by simp [hcl] : "t" ∉ freeVars h)])
      hfPure hzs
  have hMapGSteps : ∀ (zs : Expr), IsAdtListVal adt Q zs →
      ∃ res, IsAdtListVal adt R res ∧ ∀ σ, Steps Δ Φ (.applyDir mapG [zs]) σ res σ :=
    fun _ hzs => listMap_pure_eval (stepTemplate := fun v => .applyDir gName [v]) hMapG
      (fun xs h t _ hcl _ => by simp [subst, substList, subst_not_mem_freeVars _ (by simp [hcl] : "t" ∉ freeVars h)])
      hgPure hzs
  have hMapFGSteps : ∀ (zs : Expr), IsAdtListVal adt P zs →
      ∃ res, IsAdtListVal adt R res ∧ ∀ σ, Steps Δ Φ (.applyDir mapFG [zs]) σ res σ :=
    fun _ hzs => listMap_pure_eval (stepTemplate := fun v => .applyDir gName [.applyDir fName [v]]) hMapFG
      (fun xs h t _ hcl _ => by simp [subst, substList, subst_not_mem_freeVars _ (by simp [hcl] : "t" ∉ freeVars h)])
      hgF hzs
  suffices hSame : ∀ (zs : Expr), IsAdtListVal adt P zs →
      ∃ res, IsAdtListVal adt R res ∧
        (∀ σ, Steps Δ Φ (.applyDir mapG [.applyDir mapF [zs]]) σ res σ) ∧
        (∀ σ, Steps Δ Φ (.applyDir mapFG [zs]) σ res σ) by
    rcases hSame xs hxs with ⟨res, hres, h2, h1⟩
    exact ObsEquiv.trans (pureTotal_obsEquiv_val hres.isValue h2)
      (ObsEquiv.symm (pureTotal_obsEquiv_val hres.isValue h1))
  intro zs hzs
  induction hzs with
  | nil =>
    rcases hMapFGSteps (.makeData adt 0 []) .nil with ⟨resFG, hresFG, hsFG⟩
    have hNilFG : resFG = .makeData adt 0 [] := by
      have hd : Steps Δ Φ (.applyDir mapFG [.makeData adt 0 []]) [] (.makeData adt 0 []) [] := by
        refine .trans (.applyDirBeta hMapFG (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
        simp [mkFusedListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
        exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
      exact (steps_terminal_det (hsFG []) (Or.inl hresFG.isValue) hd (Or.inl isAdtNilVal)).1
    subst hNilFG
    refine ⟨.makeData adt 0 [], .nil, ?_, hsFG⟩
    intro σ
    have hdF : Steps Δ Φ (.applyDir mapF [.makeData adt 0 []]) σ (.makeData adt 0 []) σ := by
      refine .trans (.applyDirBeta hMapF (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
      simp [mkListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
      exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
    have hdG : Steps Δ Φ (.applyDir mapG [.makeData adt 0 []]) σ (.makeData adt 0 []) σ := by
      refine .trans (.applyDirBeta hMapG (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
      simp [mkListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
      exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
    exact Steps.append
      (Steps.liftCongr (fun e => .applyDir mapG [e]) (fun s => .applyDirArgs (.head s)) hdF)
      hdG
  | @cons h t hP hv hcl htail ih =>
    rcases ih with ⟨resT, hresT, hs2T, hs1T⟩
    rcases hMapFSteps t htail with ⟨midT, hmidT, hsMidT⟩
    rcases hMapGSteps midT hmidT with ⟨resGT, hresGT, hsGT⟩
    have hResTEq : resGT = resT := by
      have hTwo := Steps.append
        (Steps.liftCongr (fun e => .applyDir mapG [e]) (fun s => .applyDirArgs (.head s)) (hsMidT []))
        (hsGT [])
      exact (steps_terminal_det hTwo (Or.inl hresGT.isValue) (hs2T []) (Or.inl hresT.isValue)).1
    subst hResTEq
    rcases hfPure h hP hv hcl with ⟨vh, hvhQ, hvh, hvhCl, hsH⟩
    rcases hgPure vh hvhQ hvh hvhCl with ⟨w, hwR, hw, hwCl, hsW⟩
    refine ⟨.makeData adt 1 [w, resGT], .cons hwR hw hwCl hresGT, ?_, ?_⟩
    · intro σ
      have hFCons : Steps Δ Φ (.applyDir mapF [.makeData adt 1 [h, t]]) σ (.makeData adt 1 [vh, midT]) σ := by
        refine .trans (.applyDirBeta hMapF
          (fun _ m => by simp at m; subst m; exact (IsAdtListVal.cons hP hv hcl htail).isValue) rfl) ?_
        simp [mkListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
        have hm := match_list_cons_subst hv htail (Δ := Δ) (Φ := Φ) (σ := σ)
          (armH := .applyDir fName [.var "h"]) (armT := .applyDir mapF [.var "t"])
        simp [subst, substList, subst_not_mem_freeVars _ (by simp [hcl] : "t" ∉ freeVars h)] at hm
        refine Steps.append hm ?_
        exact Steps.append
          (Steps.liftCongr (fun e => .makeData adt 1 [e, .applyDir mapF [t]])
            (fun s => .makeDataStep (.head s)) (hsH σ))
          (Steps.liftCongr (fun e => .makeData adt 1 [vh, e])
            (fun s => .makeDataStep (.tail hvh (.head s))) (hsMidT σ))
      have hGCons : Steps Δ Φ (.applyDir mapG [.makeData adt 1 [vh, midT]]) σ (.makeData adt 1 [w, resGT]) σ := by
        refine .trans (.applyDirBeta hMapG
          (fun _ m => by simp at m; subst m; exact (IsAdtListVal.cons hvhQ hvh hvhCl hmidT).isValue) rfl) ?_
        simp [mkListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
        have hm := match_list_cons_subst hvh hmidT (Δ := Δ) (Φ := Φ) (σ := σ)
          (armH := .applyDir gName [.var "h"]) (armT := .applyDir mapG [.var "t"])
        simp [subst, substList, subst_not_mem_freeVars _ (by simp [hvhCl] : "t" ∉ freeVars vh)] at hm
        refine Steps.append hm ?_
        exact Steps.append
          (Steps.liftCongr (fun e => .makeData adt 1 [e, .applyDir mapG [midT]])
            (fun s => .makeDataStep (.head s)) (hsW σ))
          (Steps.liftCongr (fun e => .makeData adt 1 [w, e])
            (fun s => .makeDataStep (.tail hw (.head s))) (hsGT σ))
      exact Steps.append
        (Steps.liftCongr (fun e => .applyDir mapG [e]) (fun s => .applyDirArgs (.head s)) hFCons)
        hGCons
    · intro σ
      refine .trans (.applyDirBeta hMapFG
        (fun _ m => by simp at m; subst m; exact (IsAdtListVal.cons hP hv hcl htail).isValue) rfl) ?_
      simp [mkFusedListMapBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
      have hm := match_list_cons_subst hv htail (Δ := Δ) (Φ := Φ) (σ := σ)
        (armH := .applyDir gName [.applyDir fName [.var "h"]]) (armT := .applyDir mapFG [.var "t"])
      simp [subst, substList, subst_not_mem_freeVars _ (by simp [hcl] : "t" ∉ freeVars h)] at hm
      refine Steps.append hm ?_
      have hGFStep := Steps.append
        (Steps.liftCongr (fun e => .applyDir gName [e]) (fun s => .applyDirArgs (.head s)) (hsH σ))
        (hsW σ)
      exact Steps.append
        (Steps.liftCongr (fun e => .makeData adt 1 [e, .applyDir mapFG [t]])
          (fun s => .makeDataStep (.head s)) hGFStep)
        (Steps.liftCongr (fun e => .makeData adt 1 [w, e])
          (fun s => .makeDataStep (.tail hw (.head s))) (hs1T σ))

/-- **Red-Line Counterexample (`fusion_impure_interleave_counterexample`)**:
    Interleaving two stateful callbacks `(cell *= 2)` and `(cell += 1)` over a
    2-element sequence without `Pure` isolation mutates `Cell 0` from
    `((5*2)*2)+1+1 = 22` to `(((5*2)+1)*2)+1 = 23`, violating `ObsEquiv`. -/
theorem fusion_impure_interleave_counterexample :
    let dbl := Expr.cellSet (.loc 0) (.bin .mul (.cellGet (.loc 0)) (.lit (.int 2)))
    let inc := Expr.cellSet (.loc 0) (.bin .add (.cellGet (.loc 0)) (.lit (.int 1)))
    let eTwoPass := Expr.block [dbl, dbl, inc, inc, .cellGet (.loc 0)]
    let eInterleaved := Expr.block [dbl, inc, dbl, inc, .cellGet (.loc 0)]
    Steps (fun _ => none) (fun _ => none) eTwoPass [.lit (.int 5)] (.lit (.int 22)) [.lit (.int 22)] ∧
    Steps (fun _ => none) (fun _ => none) eInterleaved [.lit (.int 5)] (.lit (.int 23)) [.lit (.int 23)] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) eTwoPass eInterleaved := by
  let dbl := Expr.cellSet (.loc 0) (.bin .mul (.cellGet (.loc 0)) (.lit (.int 2)))
  let inc := Expr.cellSet (.loc 0) (.bin .add (.cellGet (.loc 0)) (.lit (.int 1)))
  let eTwoPass := Expr.block [dbl, dbl, inc, inc, .cellGet (.loc 0)]
  let eInterleaved := Expr.block [dbl, inc, dbl, inc, .cellGet (.loc 0)]
  have hDbl : ∀ n : Int64, Steps (fun _ => none) (fun _ => none) dbl [.lit (.int n)]
      (.lit .unit) [.lit (.int (n * 2))] := fun n =>
    .trans (.cellSetRight (.loc 0) (.binLeft (.cellGetVal (by rfl))))
      (.trans (.cellSetRight (.loc 0) (.binVal (by simp [evalBinOp])))
        (.single (.cellSetVal (by simp) (.lit _))))
  have hInc : ∀ n : Int64, Steps (fun _ => none) (fun _ => none) inc [.lit (.int n)]
      (.lit .unit) [.lit (.int (n + 1))] := fun n =>
    .trans (.cellSetRight (.loc 0) (.binLeft (.cellGetVal (by rfl))))
      (.trans (.cellSetRight (.loc 0) (.binVal (by simp [evalBinOp])))
        (.single (.cellSetVal (by simp) (.lit _))))
  have h1 : Steps (fun _ => none) (fun _ => none) eTwoPass [.lit (.int 5)] (.lit (.int 22)) [.lit (.int 22)] := by
    refine Steps.append (steps_blockCons_val (.lit .unit) (hDbl 5)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hDbl 10)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hInc 20)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hInc 21)) ?_
    exact .trans .blockSingle (.single (.cellGetVal (by rfl)))
  have h2 : Steps (fun _ => none) (fun _ => none) eInterleaved [.lit (.int 5)] (.lit (.int 23)) [.lit (.int 23)] := by
    refine Steps.append (steps_blockCons_val (.lit .unit) (hDbl 5)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hInc 10)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hDbl 11)) ?_
    refine Steps.append (steps_blockCons_val (.lit .unit) (hInc 22)) ?_
    exact .trans .blockSingle (.single (.cellGetVal (by rfl)))
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inl (.lit _))
    (Or.inl (by rintro ⟨⟩))⟩


/-! ## Part 2: CPR Worker-Wrapper & Associative Tail-Accumulator (`src/core/cpr_accum.sdr`) -/

/-- **CPR Known-Constructor Elimination (`cpr_known_ctor_match_obsEquiv`, `src/core/cpr_accum.sdr`)**:
    Matching immediately on a `makeData adt tag [v₁, v₂]` eliminates constructor
    boxing and pattern dispatch. -/
theorem cpr_known_ctor_match_obsEquiv {Δ : AdtEnv} {Φ : FunEnv}
    {adt : Ident} {tag : Nat} {x1 x2 : Ident} {v1 v2 body : Expr}
    (hv1 : IsValue v1) (hv2 : IsValue v2) (hne : x1 ≠ x2) (hnot : x1 ∉ freeVars v2)
    (rest : List (Pat × Expr)) :
    ObsEquiv Δ Φ Φ
      (.match_ (.makeData adt tag [v1, v2]) ((.ctor adt tag [.var x1, .var x2], body) :: rest))
      (.let_ x1 v1 (.let_ x2 v2 body)) := by
  have hvAdt : IsValue (.makeData adt tag [v1, v2]) :=
    .makeData adt tag (fun e he => by simp at he; rcases he with rfl | rfl <;> assumption)
  have hMatchStep : ∀ σ, Step Δ Φ emptyPool
      (.match_ (.makeData adt tag [v1, v2]) ((.ctor adt tag [.var x1, .var x2], body) :: rest)) σ
      (substMany [(x1, v1), (x2, v2)] body) σ .none := fun σ =>
    .matchHit hvAdt (by simp [matchPat, matchPats])
  refine ObsEquiv.trans (obsEquiv_of_det_step hMatchStep) ?_
  have hbeq : (x2 == x1) = false := beq_false_of_ne (Ne.symm hne)
  have hsubV2 : subst x1 v1 v2 = v2 := subst_not_mem_freeVars v2 hnot
  intro σ σ' out hout
  rw [steps_let_terminal_iff hout]
  constructor
  · intro h1
    refine Or.inr ⟨v1, σ, hv1, .refl _ _, ?_⟩
    simp [subst, hbeq, hsubV2]
    rw [steps_let_terminal_iff hout]
    exact Or.inr ⟨v2, σ, hv2, .refl _ _, by simpa [substMany] using h1⟩
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1', σ1, hv1', hs1, hrest2⟩)
    · exact False.elim (isValue_ne_trap hv1 tr (steps_of_isTerminal (Or.inl hv1) htr).1.symm)
    · rcases steps_of_isTerminal (Or.inl hv1) hs1 with ⟨rfl, rfl⟩
      simp [subst, hbeq, hsubV2] at hrest2
      rw [steps_let_terminal_iff hout] at hrest2
      rcases hrest2 with ⟨tr, rfl, htr2⟩ | ⟨v2', σ2, hv2', hs2, hrest3⟩
      · exact False.elim (isValue_ne_trap hv2 tr (steps_of_isTerminal (Or.inl hv2) htr2).1.symm)
      · rcases steps_of_isTerminal (Or.inl hv2) hs2 with ⟨rfl, rfl⟩
        simpa [substMany] using hrest3

/-- **CPR Worker-Wrapper Soundness (`cpr_worker_wrapper_obsEquiv`, `src/core/cpr_accum.sdr`)**:
    When a producer wrapper returns a single known 2-field ADT constructor
    `.makeData adt tag [eA, eB]` computed identically by an unboxed tuple worker
    `.tuple [eA, eB]`, unpacking the worker tuple preserves exact `ObsEquiv`. -/
theorem cpr_worker_wrapper_obsEquiv {Δ : AdtEnv} {Φ : FunEnv}
    {adt : Ident} {tag : Nat} {x1 x2 : Ident} {wCtor wTup eA eB body : Expr}
    (ha : PureTotal Δ Φ eA) (hb : PureTotal Δ Φ eB)
    (hwCtor : ObsEquiv Δ Φ Φ wCtor (.makeData adt tag [eA, eB]))
    (hwTup : ObsEquiv Δ Φ Φ wTup (.tuple [eA, eB])) :
    ObsEquiv Δ Φ Φ
      (.match_ wCtor [(.ctor adt tag [.var x1, .var x2], body)])
      (.match_ wTup [(.tuple [.var x1, .var x2], body)]) := by
  rcases ha with ⟨va, hva, _, hsa⟩
  rcases hb with ⟨vb, hvb, _, hsb⟩
  have hCtorVal : ∀ σ, Steps Δ Φ (.makeData adt tag [eA, eB]) σ (.makeData adt tag [va, vb]) σ := fun σ =>
    Steps.append
      (Steps.liftCongr (fun x => .makeData adt tag [x, eB]) (fun s => .makeDataStep (.head s)) (hsa σ))
      (Steps.liftCongr (fun x => .makeData adt tag [va, x]) (fun s => .makeDataStep (.tail hva (.head s))) (hsb σ))
  have hTupVal : ∀ σ, Steps Δ Φ (.tuple [eA, eB]) σ (.tuple [va, vb]) σ := fun σ =>
    Steps.append
      (Steps.liftCongr (fun x => .tuple [x, eB]) (fun s => .tupleStep (.head s)) (hsa σ))
      (Steps.liftCongr (fun x => .tuple [va, x]) (fun s => .tupleStep (.tail hva (.head s))) (hsb σ))
  have hvAdt : IsValue (.makeData adt tag [va, vb]) :=
    .makeData adt tag (fun e he => by simp at he; rcases he with rfl | rfl <;> assumption)
  have hvTup : IsValue (.tuple [va, vb]) :=
    .tuple (fun e he => by simp at he; rcases he with rfl | rfl <;> assumption)
  have hwc : ObsEquiv Δ Φ Φ wCtor (.makeData adt tag [va, vb]) :=
    ObsEquiv.trans hwCtor (pureTotal_obsEquiv_val hvAdt hCtorVal)
  have hwt : ObsEquiv Δ Φ Φ wTup (.tuple [va, vb]) :=
    ObsEquiv.trans hwTup (pureTotal_obsEquiv_val hvTup hTupVal)
  intro σ σ' out hout
  rw [steps_match_terminal_iff hout, steps_match_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨vc, σ1, hvc, hsc, hmc⟩)
    · have htr' := (hwc σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mp htr
      exact False.elim (isValue_ne_trap hvAdt tr (steps_of_isTerminal (Or.inl hvAdt) htr').1.symm)
    · have hsc' := (hwc σ σ1 vc (Or.inl hvc)).mp hsc
      rcases steps_of_isTerminal (Or.inl hvAdt) hsc' with ⟨hvcEq, hσ1Eq⟩
      subst hvcEq; rw [hσ1Eq] at hmc
      have hSub : Steps Δ Φ (substMany [(x1, va), (x2, vb)] body) σ out σ' := by
        cases hmc with
        | refl =>
          rcases hout with hv | ⟨tr, htr⟩
          · cases hv
          · cases htr
        | trans hs hr =>
          cases hs with
          | matchScrut hs' => exact False.elim (isValue_no_step hvAdt hs')
          | matchHit _ hm => simp [matchPat, matchPats] at hm; subst hm; exact hr
          | matchMiss _ hm => simp [matchPat, matchPats] at hm
      refine Or.inr ⟨.tuple [va, vb], σ, hvTup, (hwt σ σ (.tuple [va, vb]) (Or.inl hvTup)).mpr (.refl _ _), ?_⟩
      exact .trans (.matchHit (env := [(x1, va), (x2, vb)]) hvTup (by simp [matchPat, matchPats])) hSub
  · rintro (⟨tr, rfl, htr⟩ | ⟨vt, σ1, hvt, hst, hmt⟩)
    · have htr' := (hwt σ σ' (.trap tr) (Or.inr ⟨tr, rfl⟩)).mp htr
      exact False.elim (isValue_ne_trap hvTup tr (steps_of_isTerminal (Or.inl hvTup) htr').1.symm)
    · have hst' := (hwt σ σ1 vt (Or.inl hvt)).mp hst
      rcases steps_of_isTerminal (Or.inl hvTup) hst' with ⟨hvtEq, hσ1Eq⟩
      subst hvtEq; rw [hσ1Eq] at hmt
      have hSub : Steps Δ Φ (substMany [(x1, va), (x2, vb)] body) σ out σ' := by
        cases hmt with
        | refl =>
          rcases hout with hv | ⟨tr, htr⟩
          · cases hv
          · cases htr
        | trans hs hr =>
          cases hs with
          | matchScrut hs' => exact False.elim (isValue_no_step hvTup hs')
          | matchHit _ hm => simp [matchPat, matchPats] at hm; subst hm; exact hr
          | matchMiss _ hm => simp [matchPat, matchPats] at hm
      refine Or.inr ⟨.makeData adt tag [va, vb], σ, hvAdt, (hwc σ σ (.makeData adt tag [va, vb]) (Or.inl hvAdt)).mpr (.refl _ _), ?_⟩
      exact .trans (.matchHit (env := [(x1, va), (x2, vb)]) hvAdt (by simp [matchPat, matchPats])) hSub

/-- **Negative Counterexample (`cpr_mixed_tags_counterexample`)**:
    When a branch returns mixed constructor tags (`0` vs `1`), eliminating the tag
    dispatch induces `.trap .matchFailure`. -/
theorem cpr_mixed_tags_counterexample :
    let scr := Expr.if_ (.lit (.bool true)) (.makeData "T" 0 []) (.makeData "T" 1 [.lit (.int 42)])
    let full := Expr.match_ scr [(.ctor "T" 0 [], .lit (.int 1)), (.ctor "T" 1 [.var "v"], .var "v")]
    let badElim := Expr.match_ scr [(.ctor "T" 1 [.var "v"], .var "v")]
    Steps (fun _ => none) (fun _ => none) full [] (.lit (.int 1)) [] ∧
    Steps (fun _ => none) (fun _ => none) badElim [] (.trap .matchFailure) [] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) full badElim := by
  let scr := Expr.if_ (.lit (.bool true)) (.makeData "T" 0 []) (.makeData "T" 1 [.lit (.int 42)])
  let full := Expr.match_ scr [(.ctor "T" 0 [], .lit (.int 1)), (.ctor "T" 1 [.var "v"], .var "v")]
  let badElim := Expr.match_ scr [(.ctor "T" 1 [.var "v"], .var "v")]
  have hNilVal : IsValue (.makeData "T" 0 []) := .makeData "T" 0 (fun _ m => by cases m)
  have h1 : Steps (fun _ => none) (fun _ => none) full [] (.lit (.int 1)) [] :=
    .trans (.matchScrut .ifTrue) (.single (.matchHit (env := []) hNilVal (by simp [matchPat, matchPats])))
  have h2 : Steps (fun _ => none) (fun _ => none) badElim [] (.trap .matchFailure) [] :=
    .trans (.matchScrut .ifTrue)
      (.trans (.matchMiss hNilVal (by simp [matchPat])) (.single (.matchEmpty hNilVal)))
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inr ⟨_, rfl⟩)
    (Or.inl (by rintro ⟨⟩))⟩

/-- 64-bit two's-complement associative accumulator operators modeled in `CoreSidra`
    (`add`, `mul`, `bitAnd`, `bitOr`, `bitXor` and their `*64` variants, which share
    64-bit `Int64` semantics in `CoreSidra.Semantics`; native 32-bit `Int32`
    wraparound in `src/core/cpr_accum.sdr` is outside the 64-bit `Lit.int` model). -/
def IsAssocIntOp : BinOp → Bool
  | .add | .mul | .bitAnd | .bitOr | .bitXor => true
  | .add64 | .mul64 | .bitAnd64 | .bitOr64 | .bitXor64 => true
  | _ => false

theorem isAssocIntOp_noAnd {op : BinOp} (hop : IsAssocIntOp op = true) : op ≠ .and := by
  intro h; subst h; simp [IsAssocIntOp] at hop

theorem isAssocIntOp_noOr {op : BinOp} (hop : IsAssocIntOp op = true) : op ≠ .or := by
  intro h; subst h; simp [IsAssocIntOp] at hop

/-- Pure associative 64-bit two's-complement integer operation (`Int64`). -/
def evalIntOpPure : BinOp → Int64 → Int64 → Int64
  | .add, a, b => a + b
  | .add64, a, b => a + b
  | .mul, a, b => a * b
  | .mul64, a, b => a * b
  | .bitAnd, a, b => a &&& b
  | .bitAnd64, a, b => a &&& b
  | .bitOr, a, b => a ||| b
  | .bitOr64, a, b => a ||| b
  | .bitXor, a, b => a ^^^ b
  | .bitXor64, a, b => a ^^^ b
  | _, a, _ => a

theorem evalIntOpPure_assoc {op : BinOp} (hop : IsAssocIntOp op = true) (a b c : Int64) :
    evalIntOpPure op (evalIntOpPure op a b) c = evalIntOpPure op a (evalIntOpPure op b c) := by
  cases op <;> simp [IsAssocIntOp, evalIntOpPure] at hop ⊢
  all_goals first
    | exact Int64.add_assoc a b c
    | exact Int64.mul_assoc a b c
    | exact Int64.and_assoc a b c
    | exact Int64.or_assoc a b c
    | exact Int64.xor_assoc a b c

def mkIntLit (op : BinOp) (n : Int64) : Lit :=
  match op with
  | .add64 | .mul64 | .bitAnd64 | .bitOr64 | .bitXor64 => .int64 n
  | _ => .int n

theorem evalBinOp_mkIntLit {op : BinOp} (hop : IsAssocIntOp op = true) (a b : Int64) :
    evalBinOp op (mkIntLit op a) (mkIntLit op b) = some (.val (mkIntLit op (evalIntOpPure op a b))) := by
  cases op <;> simp [IsAssocIntOp] at hop <;> simp [mkIntLit, evalIntOpPure, evalBinOp]

/-- Non-associative operator counterexample (`sub`). -/
theorem sub_not_assoc_counterexample :
    evalBinOp .sub (.int (10 - 3)) (.int 2) ≠
      evalBinOp .sub (.int 10) (.int (3 - 2)) := by
  intro h; simp [evalBinOp] at h

/-- **Exact Short-Circuit Lowering of `&&` (`cpr_accum.sdr:1606`)**:
    For ALL Core expressions `lhs` and `rhs`, `lhs && rhs` is unconditionally
    `ObsEquiv` to `if lhs then rhs else false`. -/
theorem short_circuit_and_obsEquiv (Δ : AdtEnv) (Φ : FunEnv) (lhs rhs : Expr) :
    ObsEquiv Δ Φ Φ (.bin .and lhs rhs) (.if_ lhs rhs (.lit (.bool false))) := by
  intro σ σ' out hout
  rw [steps_if_terminal_iff hout]
  constructor
  · intro h
    generalize hfull : Expr.bin .and lhs rhs = full at h
    induction h generalizing lhs with
    | refl =>
      subst hfull
      rcases hout with hv | ⟨tr, htr⟩
      · cases hv
      · cases htr
    | trans hs hrest ih =>
      subst hfull
      cases hs with
      | binLeft hs1 =>
        rcases ih _ hout rfl with ⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩
        · exact Or.inl ⟨tr, rfl, .trans hs1 htr⟩
        · exact Or.inr (Or.inl ⟨σ1, .trans hs1 hc, ht⟩)
        · exact Or.inr (Or.inr ⟨σ1, .trans hs1 hc, he⟩)
      | binLeftTrap =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, rfl, .refl _ _⟩
      | binAndFalse => exact Or.inr (Or.inr ⟨_, .refl _ _, hrest⟩)
      | binAndTrue => exact Or.inr (Or.inl ⟨_, .refl _ _, hrest⟩)
      | binRight hno => exact False.elim (hno rfl)
      | binRightTrap hno => exact False.elim (hno rfl)
      | binVal hval =>
        rename_i l1 l2; cases l1 <;> cases l2 <;> simp [evalBinOp] at hval
      | binTrap htrp =>
        rename_i l1 l2; cases l1 <;> cases l2 <;> simp [evalBinOp] at htrp
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .and x rhs) (fun s => .binLeft s) htr)
        (Steps.single .binLeftTrap)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .and x rhs) (fun s => .binLeft s) hc)
        (.trans .binAndTrue ht)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .and x rhs) (fun s => .binLeft s) hc)
        (.trans .binAndFalse he)

/-- **Exact Short-Circuit Lowering of `||` (`cpr_accum.sdr:1613`)**:
    For ALL Core expressions `lhs` and `rhs`, `lhs || rhs` is unconditionally
    `ObsEquiv` to `if lhs then true else rhs`. -/
theorem short_circuit_or_obsEquiv (Δ : AdtEnv) (Φ : FunEnv) (lhs rhs : Expr) :
    ObsEquiv Δ Φ Φ (.bin .or lhs rhs) (.if_ lhs (.lit (.bool true)) rhs) := by
  intro σ σ' out hout
  rw [steps_if_terminal_iff hout]
  constructor
  · intro h
    generalize hfull : Expr.bin .or lhs rhs = full at h
    induction h generalizing lhs with
    | refl =>
      subst hfull
      rcases hout with hv | ⟨tr, htr⟩
      · cases hv
      · cases htr
    | trans hs hrest ih =>
      subst hfull
      cases hs with
      | binLeft hs1 =>
        rcases ih _ hout rfl with ⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩
        · exact Or.inl ⟨tr, rfl, .trans hs1 htr⟩
        · exact Or.inr (Or.inl ⟨σ1, .trans hs1 hc, ht⟩)
        · exact Or.inr (Or.inr ⟨σ1, .trans hs1 hc, he⟩)
      | binLeftTrap =>
        rcases steps_of_isTerminal (Or.inr ⟨_, rfl⟩) hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, rfl, .refl _ _⟩
      | binOrTrue => exact Or.inr (Or.inl ⟨_, .refl _ _, hrest⟩)
      | binOrFalse => exact Or.inr (Or.inr ⟨_, .refl _ _, hrest⟩)
      | binRight _ hno => exact False.elim (hno rfl)
      | binRightTrap _ hno => exact False.elim (hno rfl)
      | binVal hval =>
        rename_i l1 l2; cases l1 <;> cases l2 <;> simp [evalBinOp] at hval
      | binTrap htrp =>
        rename_i l1 l2; cases l1 <;> cases l2 <;> simp [evalBinOp] at htrp
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc, ht⟩ | ⟨σ1, hc, he⟩)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .or x rhs) (fun s => .binLeft s) htr)
        (Steps.single .binLeftTrap)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .or x rhs) (fun s => .binLeft s) hc)
        (.trans .binOrTrue ht)
    · exact Steps.append (Steps.liftCongr (fun x => .bin .or x rhs) (fun s => .binLeft s) hc)
        (.trans .binOrFalse he)

/-- Right-recursive fold over an integer ADT list and its tail-accumulator twin. -/
def mkRightRecFoldBody (adt fn elemFn : Ident) (op : BinOp) (base : Int64) : Expr :=
  .match_ (.var "xs")
    [(.ctor adt 0 [], .lit (mkIntLit op base)),
     (.ctor adt 1 [.var "h", .var "t"],
      .bin op (.applyDir elemFn [.var "h"]) (.applyDir fn [.var "t"]))]

def mkTailAccumFoldBody (adt fnAcc elemFn : Ident) (op : BinOp) (base : Int64) : Expr :=
  .match_ (.var "xs")
    [(.ctor adt 0 [], .bin op (.var "acc") (.lit (mkIntLit op base))),
     (.ctor adt 1 [.var "h", .var "t"],
      .applyDir fnAcc [.var "t", .bin op (.var "acc") (.applyDir elemFn [.var "h"])])]

inductive IsIntAdtListVal (adt : Ident) (op : BinOp) : Expr → List Int64 → Prop where
  | nil : IsIntAdtListVal adt op (.makeData adt 0 []) []
  | cons {n : Int64} {t : Expr} {ns : List Int64} :
      IsIntAdtListVal adt op t ns →
      IsIntAdtListVal adt op (.makeData adt 1 [.lit (mkIntLit op n), t]) (n :: ns)

theorem IsIntAdtListVal.isAdtList {adt : Ident} {op : BinOp} {xs : Expr} {ns : List Int64}
    (h : IsIntAdtListVal adt op xs ns) : IsAdtListVal adt (fun _ => True) xs := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons trivial (.lit _) rfl ih

private theorem rightRecFold_pure_eval {Δ : AdtEnv} {Φ : FunEnv} {adt fn elemFn : Ident}
    {op : BinOp} (hop : IsAssocIntOp op = true) (base : Int64)
    (hRec : Φ fn = some { name := fn, params := [("xs", .adt adt)], retTy := .int,
                          body := mkRightRecFoldBody adt fn elemFn op base })
    (hElem : ∀ n : Int64, ∃ r : Int64,
      ∀ σ : Store, Steps Δ Φ (.applyDir elemFn [.lit (mkIntLit op n)]) σ (.lit (mkIntLit op r)) σ)
    {xs : Expr} {ns : List Int64} (hxs : IsIntAdtListVal adt op xs ns) :
    ∃ v : Int64, ∀ σ : Store, Steps Δ Φ (.applyDir fn [xs]) σ (.lit (mkIntLit op v)) σ := by
  induction hxs with
  | nil =>
    refine ⟨base, fun σ => ?_⟩
    refine .trans (.applyDirBeta hRec (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
    simp [mkRightRecFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
    exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
  | @cons n t ns htail ih =>
    rcases ih with ⟨rt, hsT⟩
    rcases hElem n with ⟨en, hsEn⟩
    refine ⟨evalIntOpPure op en rt, fun σ => ?_⟩
    have hBeta := Step.applyDirBeta (Δ := Δ) (Φ := Φ) (pool := emptyPool) hRec
      (args := [.makeData adt 1 [.lit (mkIntLit op n), t]]) (σ := σ)
      (fun _ m => by simp at m; subst m; exact (IsIntAdtListVal.cons htail).isAdtList.isValue) rfl
    simp [mkRightRecFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames] at hBeta
    refine .trans hBeta ?_
    refine .trans (.matchMiss (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue (by simp [matchPat])) ?_
    have hHit := Step.matchHit (Δ := Δ) (Φ := Φ) (pool := emptyPool)
      (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue
      (p := .ctor adt 1 [.var "h", .var "t"])
      (body := .bin op (.applyDir elemFn [.var "h"]) (.applyDir fn [.var "t"]))
      (rest := []) (env := [("h", .lit (mkIntLit op n)), ("t", t)]) (σ := σ)
      (by simp [matchPat, matchPats])
    dsimp [substMany, subst, substList] at hHit
    refine .trans hHit ?_
    have h1 := Steps.liftCongr (fun e => .bin op e (.applyDir fn [t])) (fun s => .binLeft s) (hsEn σ)
    have h2 := Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op en)) e)
      (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsT σ)
    exact Steps.append h1 (Steps.append h2 (.single (.binVal (evalBinOp_mkIntLit hop en rt))))

private theorem tailAccumFold_eq {Δ : AdtEnv} {Φ : FunEnv} {adt fn fnAcc elemFn : Ident}
    {op : BinOp} (hop : IsAssocIntOp op = true) (base : Int64)
    (hRec : Φ fn = some { name := fn, params := [("xs", .adt adt)], retTy := .int,
                          body := mkRightRecFoldBody adt fn elemFn op base })
    (hAcc : Φ fnAcc = some { name := fnAcc, params := [("xs", .adt adt), ("acc", .int)], retTy := .int,
                             body := mkTailAccumFoldBody adt fnAcc elemFn op base })
    (hElem : ∀ n : Int64, ∃ r : Int64,
      ∀ σ : Store, Steps Δ Φ (.applyDir elemFn [.lit (mkIntLit op n)]) σ (.lit (mkIntLit op r)) σ)
    {xs : Expr} {ns : List Int64} (hxs : IsIntAdtListVal adt op xs ns) :
    ∀ acc : Int64, ∃ res : Int64,
      (∀ σ : Store, Steps Δ Φ (.bin op (.lit (mkIntLit op acc)) (.applyDir fn [xs])) σ
        (.lit (mkIntLit op res)) σ) ∧
      (∀ σ : Store, Steps Δ Φ (.applyDir fnAcc [xs, .lit (mkIntLit op acc)]) σ
        (.lit (mkIntLit op res)) σ) := by
  induction hxs with
  | nil =>
    intro acc
    refine ⟨evalIntOpPure op acc base, ?_, ?_⟩
    · intro σ
      rcases rightRecFold_pure_eval hop base hRec hElem .nil with ⟨rb, hsRb⟩
      have hEqB : rb = base := by
        have hd : Steps Δ Φ (.applyDir fn [.makeData adt 0 []]) [] (.lit (mkIntLit op base)) [] := by
          refine .trans (.applyDirBeta hRec (fun _ m => by simp at m; subst m; exact isAdtNilVal) rfl) ?_
          simp [mkRightRecFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
          exact .single (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats]))
        have hdet := (steps_terminal_det (hsRb []) (Or.inl (.lit _)) hd (Or.inl (.lit _))).1
        cases op <;> simp [IsAssocIntOp] at hop <;> simp [mkIntLit] at hdet <;> exact hdet
      subst hEqB
      exact Steps.append
        (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op acc)) e)
          (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsRb σ))
        (.single (.binVal (evalBinOp_mkIntLit hop acc _)))
    · intro σ
      refine .trans (.applyDirBeta hAcc (fun _ m => by
        simp at m; rcases m with rfl | rfl <;> (first | exact isAdtNilVal | exact .lit _)) rfl) ?_
      simp [mkTailAccumFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames]
      refine .trans (.matchHit (env := []) isAdtNilVal (by simp [matchPat, matchPats])) ?_
      dsimp [substMany, subst]
      exact .single (.binVal (evalBinOp_mkIntLit hop acc base))
  | @cons n t ns htail ih =>
    intro acc
    rcases hElem n with ⟨en, hsEn⟩
    rcases rightRecFold_pure_eval hop base hRec hElem htail with ⟨rt, hsRt⟩
    rcases ih (evalIntOpPure op acc en) with ⟨res, hsRecIh, hsAccIh⟩
    have hResVal : res = evalIntOpPure op (evalIntOpPure op acc en) rt := by
      have hDirect := Steps.append
        (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op (evalIntOpPure op acc en))) e)
          (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsRt []))
        (.single (.binVal (evalBinOp_mkIntLit hop (evalIntOpPure op acc en) rt)))
      have hdet := (steps_terminal_det (hsRecIh []) (Or.inl (.lit _)) hDirect (Or.inl (.lit _))).1
      cases op <;> simp [IsAssocIntOp] at hop <;> simp [mkIntLit] at hdet <;> exact hdet
    rw [hResVal, evalIntOpPure_assoc hop acc en rt] at hsRecIh hsAccIh
    refine ⟨evalIntOpPure op acc (evalIntOpPure op en rt), ?_, ?_⟩
    · intro σ
      have hRecCons : Steps Δ Φ (.applyDir fn [.makeData adt 1 [.lit (mkIntLit op n), t]]) σ
          (.lit (mkIntLit op (evalIntOpPure op en rt))) σ := by
        have hBeta := Step.applyDirBeta (Δ := Δ) (Φ := Φ) (pool := emptyPool) hRec
          (args := [.makeData adt 1 [.lit (mkIntLit op n), t]]) (σ := σ)
          (fun _ m => by simp at m; subst m; exact (IsIntAdtListVal.cons htail).isAdtList.isValue) rfl
        simp [mkRightRecFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames] at hBeta
        refine .trans hBeta (.trans (.matchMiss (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue (by simp [matchPat])) ?_)
        have hHit := Step.matchHit (Δ := Δ) (Φ := Φ) (pool := emptyPool)
          (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue
          (p := .ctor adt 1 [.var "h", .var "t"])
          (body := .bin op (.applyDir elemFn [.var "h"]) (.applyDir fn [.var "t"]))
          (rest := []) (env := [("h", .lit (mkIntLit op n)), ("t", t)]) (σ := σ)
          (by simp [matchPat, matchPats])
        dsimp [substMany, subst, substList] at hHit
        refine .trans hHit ?_
        exact Steps.append
          (Steps.liftCongr (fun e => .bin op e (.applyDir fn [t])) (fun s => .binLeft s) (hsEn σ))
          (Steps.append
            (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op en)) e)
              (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsRt σ))
            (.single (.binVal (evalBinOp_mkIntLit hop en rt))))
      exact Steps.append
        (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op acc)) e)
          (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) hRecCons)
        (.single (.binVal (evalBinOp_mkIntLit hop acc (evalIntOpPure op en rt))))
    · intro σ
      have hBeta := Step.applyDirBeta (Δ := Δ) (Φ := Φ) (pool := emptyPool) hAcc
        (args := [.makeData adt 1 [.lit (mkIntLit op n), t], .lit (mkIntLit op acc)]) (σ := σ)
        (fun _ m => by simp at m; rcases m with rfl | rfl <;> (first | exact (IsIntAdtListVal.cons htail).isAdtList.isValue | exact .lit _)) rfl
      have htCl : subst "acc" (.lit (mkIntLit op acc)) t = t :=
        subst_not_mem_freeVars t (by simp [htail.isAdtList.closed])
      simp [mkTailAccumFoldBody, substMany, zipParams, List.map, List.zip, subst, substArms, substList, patBoundNames, htCl] at hBeta
      refine .trans hBeta ?_
      refine .trans (.matchMiss (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue (by simp [matchPat])) ?_
      have hHit := Step.matchHit (Δ := Δ) (Φ := Φ) (pool := emptyPool)
        (IsIntAdtListVal.cons (n := n) htail).isAdtList.isValue
        (p := .ctor adt 1 [.var "h", .var "t"])
        (body := .applyDir fnAcc [.var "t", .bin op (.lit (mkIntLit op acc)) (.applyDir elemFn [.var "h"])])
        (rest := []) (env := [("h", .lit (mkIntLit op n)), ("t", t)]) (σ := σ)
        (by simp [matchPat, matchPats])
      have hsubst : substMany [("h", .lit (mkIntLit op n)), ("t", t)]
          (.applyDir fnAcc [.var "t", .bin op (.lit (mkIntLit op acc)) (.applyDir elemFn [.var "h"])]) =
          .applyDir fnAcc [t, .bin op (.lit (mkIntLit op acc)) (.applyDir elemFn [.lit (mkIntLit op n)])] := by
        dsimp [substMany, subst, substList]
      rw [hsubst] at hHit
      refine .trans hHit ?_
      have hNewAcc : Steps Δ Φ
          (.bin op (.lit (mkIntLit op acc)) (.applyDir elemFn [.lit (mkIntLit op n)])) σ
          (.lit (mkIntLit op (evalIntOpPure op acc en))) σ :=
        Steps.append
          (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op acc)) e)
            (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsEn σ))
          (.single (.binVal (evalBinOp_mkIntLit hop acc en)))
      exact Steps.append
        (Steps.liftCongr (fun e => .applyDir fnAcc [t, e])
          (fun s => .applyDirArgs (.tail htail.isAdtList.isValue (.head s))) hNewAcc)
        (hsAccIh σ)

/-- **Right-Recursive Associative Tail-Accumulator Equivalence (`accum_right_rec_obsEquiv`, modeled after `src/core/cpr_accum.sdr`)**:
    For every associative 64-bit `Int64` operator (`+`, `*`, `&`, `|`, `^` and
    `*64` variants in `CoreSidra`) with left identity `acc₀`
    (`∀ x, evalIntOpPure op acc₀ x = x`) and pure/total element transform
    `elemFn`, the right-recursive fold `fn(xs)` is `ObsEquiv` to the
    tail-recursive accumulator loop `fnAcc(xs, acc₀)`.
    Note: `CoreSidra` models `Lit.int` and `Lit.int64` with 64-bit `Int64`
    arithmetic; target-level 32-bit `Int32` wrapping (cf. `int32_overflow_counterexample`)
    is not covered by this theorem. -/
theorem accum_right_rec_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {adt fn fnAcc elemFn : Ident}
    {op : BinOp} (hop : IsAssocIntOp op = true) (base acc0 : Int64)
    (hId : ∀ x : Int64, evalIntOpPure op acc0 x = x)
    (hRec : Φ fn = some { name := fn, params := [("xs", .adt adt)], retTy := .int,
                          body := mkRightRecFoldBody adt fn elemFn op base })
    (hAcc : Φ fnAcc = some { name := fnAcc, params := [("xs", .adt adt), ("acc", .int)], retTy := .int,
                             body := mkTailAccumFoldBody adt fnAcc elemFn op base })
    (hElem : ∀ n : Int64, ∃ r : Int64,
      ∀ σ : Store, Steps Δ Φ (.applyDir elemFn [.lit (mkIntLit op n)]) σ (.lit (mkIntLit op r)) σ)
    {xs : Expr} {ns : List Int64} (hxs : IsIntAdtListVal adt op xs ns) :
    ObsEquiv Δ Φ Φ (.applyDir fn [xs]) (.applyDir fnAcc [xs, .lit (mkIntLit op acc0)]) := by
  rcases tailAccumFold_eq hop base hRec hAcc hElem hxs acc0 with ⟨res, hsWrap, hsAcc⟩
  rcases rightRecFold_pure_eval hop base hRec hElem hxs with ⟨rDirect, hsDirect⟩
  have hEq : res = rDirect := by
    have hFromDir := Steps.append
      (Steps.liftCongr (fun e => .bin op (.lit (mkIntLit op acc0)) e)
        (fun s => .binRight (isAssocIntOp_noAnd hop) (isAssocIntOp_noOr hop) (.lit _) s) (hsDirect []))
      (.single (.binVal (evalBinOp_mkIntLit hop acc0 rDirect)))
    rw [hId rDirect] at hFromDir
    have hdet := (steps_terminal_det (hsWrap []) (Or.inl (.lit _)) hFromDir (Or.inl (.lit _))).1
    cases op <;> simp [IsAssocIntOp] at hop <;> simp [mkIntLit] at hdet <;> exact hdet
  subst hEq
  exact ObsEquiv.trans (pureTotal_obsEquiv_val (.lit _) hsDirect)
    (ObsEquiv.symm (pureTotal_obsEquiv_val (.lit _) hsAcc))

/-- **Negative Counterexample (`accum_impure_rhs_order_counterexample`)**:
    Pre-evaluating an impure RHS (`1 / 0`) ahead of a stateful LHS (`cellSet 0 7`)
    drops the store write and changes the trap/heap outcome, showing why left-recursive
    accumulator hoisting requires pure/total RHS arguments (`cpr_accum.sdr:1620`). -/
theorem accum_impure_rhs_order_counterexample :
    let lhs := Expr.block [.cellSet (.loc 0) (.lit (.int 7)), .lit (.int 1)]
    let rhs := Expr.bin .div (.lit (.int 1)) (.lit (.int 0))
    let orig := Expr.bin .add lhs rhs
    let hoisted := Expr.let_ "r" rhs (.bin .add lhs (.var "r"))
    Steps (fun _ => none) (fun _ => none) orig [.lit (.int 0)] (.trap .divByZero) [.lit (.int 7)] ∧
    Steps (fun _ => none) (fun _ => none) hoisted [.lit (.int 0)] (.trap .divByZero) [.lit (.int 0)] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) orig hoisted := by
  let lhs := Expr.block [.cellSet (.loc 0) (.lit (.int 7)), .lit (.int 1)]
  let rhs := Expr.bin .div (.lit (.int 1)) (.lit (.int 0))
  let orig := Expr.bin .add lhs rhs
  let hoisted := Expr.let_ "r" rhs (.bin .add lhs (.var "r"))
  have h1 : Steps (fun _ => none) (fun _ => none) orig [.lit (.int 0)] (.trap .divByZero) [.lit (.int 7)] := by
    have hLhs : Steps (fun _ => none) (fun _ => none) lhs [.lit (.int 0)] (.lit (.int 1)) [.lit (.int 7)] :=
      .trans (.blockConsStep (.cellSetVal (by decide) (.lit _)))
        (.trans (.blockConsVal (.lit .unit)) (.single .blockSingle))
    exact Steps.append (Steps.liftCongr (fun e => .bin .add e rhs) (fun s => .binLeft s) hLhs)
      (.trans (.binRight (by decide) (by decide) (.lit _) (.binTrap (by rfl)))
        (.single (.binRightTrap (by decide) (by decide) (.lit _))))
  have h2 : Steps (fun _ => none) (fun _ => none) hoisted [.lit (.int 0)] (.trap .divByZero) [.lit (.int 0)] :=
    .trans (.letStep (.binTrap (by rfl))) (.single .letTrap)
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inr ⟨_, rfl⟩) h2 (Or.inr ⟨_, rfl⟩)
    (Or.inr (by rintro ⟨⟩))⟩


/-! ## Part 3: PureTotal LICM & Cross-Safepoint CSE (`src/core/pure_licm.sdr`) -/

/-- **PureTotal Loop-Invariant Code Motion (`licm_while_pureTotal_hoist_obsEquiv`, `src/core/pure_licm.sdr`)**:
    Hoisting a loop-invariant `PureTotal` expression `inv` out of
    `while cond { let x = inv; body }` to `let x = inv; while cond body`
    preserves exact `ObsEquiv` across 0, 1, or arbitrarily many trips when `x ∉ freeVars cond`. -/
theorem licm_while_pureTotal_hoist_obsEquiv {Δ : AdtEnv} {Φ : FunEnv}
    {x : Ident} {inv cond body : Expr}
    (hInv : PureTotal Δ Φ inv) (hNoCond : x ∉ freeVars cond) :
    ObsEquiv Δ Φ Φ
      (.while_ cond (.let_ x inv body))
      (.let_ x inv (.while_ cond body)) := by
  rcases hInv with ⟨v, hv, _, hSteps⟩
  have hBodyEq : ObsEquiv Δ Φ Φ (.let_ x inv body) (subst x v body) :=
    pureTotal_let_obsEquiv hv hSteps
  have hLoopBody : ObsEquiv Δ Φ Φ
      (.while_ cond (.let_ x inv body))
      (.while_ cond (subst x v body)) :=
    while_obsEquiv_congr (ObsEquiv.refl _ _ _) hBodyEq
  have hSubstWhile : subst x v (.while_ cond body) = .while_ cond (subst x v body) := by
    simp [subst, subst_not_mem_freeVars cond hNoCond]
  have hHoist : ObsEquiv Δ Φ Φ (.let_ x inv (.while_ cond body)) (.while_ cond (subst x v body)) := by
    simpa [hSubstWhile] using (pureTotal_let_obsEquiv (x := x) (body := .while_ cond body) hv hSteps)
  exact ObsEquiv.trans hLoopBody (ObsEquiv.symm hHoist)

/-- **Negative 0-Trip Counterexample (`licm_impure_zero_trip_counterexample`)**:
    Hoisting a potentially-trapping expression `1 / 0` out of a 0-trip `while false`
    loop changes terminating `()` into `.trap .divByZero`. -/
theorem licm_impure_zero_trip_counterexample :
    let orig := Expr.while_ (.lit (.bool false))
      (.let_ "x" (.bin .div (.lit (.int 1)) (.lit (.int 0))) (.lit .unit))
    let hoisted := Expr.let_ "x" (.bin .div (.lit (.int 1)) (.lit (.int 0)))
      (.while_ (.lit (.bool false)) (.lit .unit))
    Steps (fun _ => none) (fun _ => none) orig [] (.lit .unit) [] ∧
    Steps (fun _ => none) (fun _ => none) hoisted [] (.trap .divByZero) [] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) orig hoisted := by
  let orig := Expr.while_ (.lit (.bool false))
    (.let_ "x" (.bin .div (.lit (.int 1)) (.lit (.int 0))) (.lit .unit))
  let hoisted := Expr.let_ "x" (.bin .div (.lit (.int 1)) (.lit (.int 0)))
    (.while_ (.lit (.bool false)) (.lit .unit))
  have h1 : Steps (fun _ => none) (fun _ => none) orig [] (.lit .unit) [] :=
    .trans .whileUnfold (.single .ifFalse)
  have h2 : Steps (fun _ => none) (fun _ => none) hoisted [] (.trap .divByZero) [] :=
    .trans (.letStep (.binTrap (by rfl))) (.single .letTrap)
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inr ⟨_, rfl⟩)
    (Or.inl (by rintro ⟨⟩))⟩

/-- **Negative Mutable-Cell LICM Counterexample (`licm_mutable_cell_counterexample`)**:
    Hoisting `cellGet (.loc 0)` out of a loop body that subsequently mutates
    `loc 0` produces stale reads (`10` vs `99`). -/
theorem licm_mutable_cell_counterexample :
    let orig := Expr.block
      [.let_ "a" (.cellGet (.loc 0)) (.block [.cellSet (.loc 0) (.lit (.int 99)), .lit .unit]),
       .let_ "b" (.cellGet (.loc 0)) (.block [.cellSet (.loc 0) (.lit (.int 99)), .var "b"])]
    let hoisted := Expr.let_ "h" (.cellGet (.loc 0))
      (.block
        [.let_ "a" (.var "h") (.block [.cellSet (.loc 0) (.lit (.int 99)), .lit .unit]),
         .let_ "b" (.var "h") (.block [.cellSet (.loc 0) (.lit (.int 99)), .var "b"])])
    Steps (fun _ => none) (fun _ => none) orig [.lit (.int 10)] (.lit (.int 99)) [.lit (.int 99)] ∧
    Steps (fun _ => none) (fun _ => none) hoisted [.lit (.int 10)] (.lit (.int 10)) [.lit (.int 99)] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) orig hoisted := by
  let orig := Expr.block
    [.let_ "a" (.cellGet (.loc 0)) (.block [.cellSet (.loc 0) (.lit (.int 99)), .lit .unit]),
     .let_ "b" (.cellGet (.loc 0)) (.block [.cellSet (.loc 0) (.lit (.int 99)), .var "b"])]
  let hoisted := Expr.let_ "h" (.cellGet (.loc 0))
    (.block
      [.let_ "a" (.var "h") (.block [.cellSet (.loc 0) (.lit (.int 99)), .lit .unit]),
       .let_ "b" (.var "h") (.block [.cellSet (.loc 0) (.lit (.int 99)), .var "b"])])
  have h1 : Steps (fun _ => none) (fun _ => none) orig [.lit (.int 10)] (.lit (.int 99)) [.lit (.int 99)] := by
    refine .trans (.blockConsStep (.letStep (.cellGetVal (by rfl)))) ?_
    refine .trans (.blockConsStep (.letVal (.lit _))) ?_
    simp [subst, substList]
    refine .trans (.blockConsStep (.blockConsStep (.cellSetVal (by decide) (.lit _)))) ?_
    refine .trans (.blockConsStep (.blockConsVal (.lit .unit))) ?_
    refine .trans (.blockConsStep .blockSingle) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    refine .trans .blockSingle ?_
    refine .trans (.letStep (.cellGetVal (by rfl))) ?_
    refine .trans (.letVal (.lit _)) ?_
    simp [subst, substList]
    refine .trans (.blockConsStep (.cellSetVal (by decide) (.lit _))) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    exact .single .blockSingle
  have h2 : Steps (fun _ => none) (fun _ => none) hoisted [.lit (.int 10)] (.lit (.int 10)) [.lit (.int 99)] := by
    refine .trans (.letStep (.cellGetVal (by rfl))) ?_
    refine .trans (.letVal (.lit _)) ?_
    simp [subst, substList]
    refine .trans (.blockConsStep (.letVal (.lit _))) ?_
    simp [subst, substList]
    refine .trans (.blockConsStep (.blockConsStep (.cellSetVal (by decide) (.lit _)))) ?_
    refine .trans (.blockConsStep (.blockConsVal (.lit .unit))) ?_
    refine .trans (.blockConsStep .blockSingle) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    refine .trans .blockSingle ?_
    refine .trans (.letVal (.lit _)) ?_
    simp [subst, substList]
    refine .trans (.blockConsStep (.cellSetVal (by decide) (.lit _))) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    exact .single .blockSingle
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inl (.lit _))
    (Or.inl (by rintro ⟨⟩))⟩

/-- **Cross-Safepoint `PureTotal` CSE (`cse_pureTotal_reuse_obsEquiv`, `src/core/pure_licm.sdr`)**:
    A `PureTotal` closed subexpression bound to `x` before an arbitrary intervening
    expression `eff` can be reused as `.var x` after `eff` (`let y = inv` ~ `let y = var x`). -/
theorem cse_pureTotal_reuse_obsEquiv {Δ : AdtEnv} {Φ : FunEnv}
    {x u y : Ident} {inv eff body : Expr}
    (hInv : PureTotal Δ Φ inv) (hInvCl : freeVars inv = [])
    (hxEff : x ∉ freeVars eff) (hxU : x ≠ u) :
    ObsEquiv Δ Φ Φ
      (.let_ x inv (.let_ u eff (.let_ y inv body)))
      (.let_ x inv (.let_ u eff (.let_ y (.var x) body))) := by
  rcases hInv with ⟨v, hv, hvCl, hSteps⟩
  have hLeft := pureTotal_let_obsEquiv (x := x) (body := .let_ u eff (.let_ y inv body)) hv hSteps
  have hRight := pureTotal_let_obsEquiv (x := x) (body := .let_ u eff (.let_ y (.var x) body)) hv hSteps
  refine ObsEquiv.trans hLeft (ObsEquiv.symm (ObsEquiv.trans hRight ?_))
  have hbeq : (u == x) = false := beq_false_of_ne hxU.symm
  simp only [subst, subst_not_mem_freeVars eff hxEff, hbeq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  refine obsEquiv_let_congr (ObsEquiv.refl _ _ _) (fun w _ => ?_)
  have hux : subst x v inv = inv := subst_not_mem_freeVars inv (by simp [hInvCl])
  have huw : subst u w inv = inv := subst_not_mem_freeVars inv (by simp [hInvCl])
  have hvw : subst u w v = v := subst_not_mem_freeVars v (by simp [hvCl])
  by_cases hyx : y = x
  · subst hyx
    have hbyu : (y == u) = false := beq_false_of_ne hxU
    simp only [subst, beq_self_eq_true, ↓reduceIte, hbyu, Bool.false_eq_true, hux, huw, hvw]
    exact ObsEquiv.symm (obsEquiv_let_congr (pureTotal_obsEquiv_val hv hSteps) (fun _ _ => ObsEquiv.refl _ _ _))
  · have hbyx : (y == x) = false := beq_false_of_ne hyx
    by_cases hyu : y = u
    · subst hyu
      simp only [subst, hbyx, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hux, huw, hvw]
      exact ObsEquiv.symm (obsEquiv_let_congr (pureTotal_obsEquiv_val hv hSteps) (fun _ _ => ObsEquiv.refl _ _ _))
    · have hbyu : (y == u) = false := beq_false_of_ne hyu
      simp only [subst, hbyx, hbyu, Bool.false_eq_true, ↓reduceIte, hux, huw, hvw]
      exact ObsEquiv.symm (obsEquiv_let_congr (pureTotal_obsEquiv_val hv hSteps) (fun _ _ => ObsEquiv.refl _ _ _))

/-- **Cross-Write Disjoint Cell CSE (`cse_disjoint_cellGet_sound`, `src/core/pure_licm.sdr`)**:
    Over any well-formed value heap `ValueStore σ` where `l, l' < σ.length`, `l ≠ l'`,
    and `w` is `PureTotal`, reloading `cellGet (.loc l)` after `cellSet (.loc l') w`
    reduces identically to `.var x`. -/
theorem cse_disjoint_cellGet_sound {Δ : AdtEnv} {Φ : FunEnv}
    {x u y : Ident} {l l' : Loc} {w body : Expr}
    (hne : l ≠ l') (hW : PureTotal Δ Φ w) (hwCl : freeVars w = [])
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    {σ σ' : Store} {out : Expr} (hvs : ValueStore σ) (hl : l < σ.length) (hl' : l' < σ.length)
    (hout : IsTerminal out) :
    Steps Δ Φ (.let_ x (.cellGet (.loc l)) (.let_ u (.cellSet (.loc l') w) (.let_ y (.cellGet (.loc l)) body))) σ out σ' ↔
    Steps Δ Φ (.let_ x (.cellGet (.loc l)) (.let_ u (.cellSet (.loc l') w) (.let_ y (.var x) body))) σ out σ' := by
  rcases hW with ⟨vw, hvw, _, hStepsW⟩
  have hgetL : σ[l]? = some σ[l] := List.getElem?_eq_getElem hl
  have hvxPair := valueStore_get? hvs hgetL
  have hvx : IsValue σ[l] := hvxPair.1
  have hvxCl : freeVars σ[l] = [] := hvxPair.2
  have hStepGetL : Steps Δ Φ (.cellGet (.loc l)) σ σ[l] σ := .single (.cellGetVal hgetL)
  have hStepSet : Steps Δ Φ (.cellSet (.loc l') w) σ (.lit .unit) (σ.set l' vw) :=
    Steps.append (Steps.liftCongr (fun e => .cellSet (.loc l') e) (fun s => .cellSetRight (.loc l') s) (hStepsW σ))
      (.single (.cellSetVal hl' hvw))
  have hgetAfter : (σ.set l' vw)[l]? = some σ[l] := by
    rw [List.getElem?_set_ne hne.symm, hgetL]
  have hStepGetL2 : Steps Δ Φ (.cellGet (.loc l)) (σ.set l' vw) σ[l] (σ.set l' vw) :=
    .single (.cellGetVal hgetAfter)
  have hxub : (u == x) = false := beq_false_of_ne hxu.symm
  have hxyb : (y == x) = false := beq_false_of_ne hxy.symm
  have hyub : (y == u) = false := beq_false_of_ne hyu
  rw [steps_let_terminal_iff hout, steps_let_terminal_iff hout]
  have eqX : ∀ rhs, ((∃ tr, out = .trap tr ∧ Steps Δ Φ (.cellGet (.loc l)) σ (.trap tr) σ') ∨
      (∃ v1 σ1, IsValue v1 ∧ Steps Δ Φ (.cellGet (.loc l)) σ v1 σ1 ∧ Steps Δ Φ (subst x v1 rhs) σ1 out σ')) ↔
      Steps Δ Φ (subst x σ[l] rhs) σ out σ' := by
    intro rhs
    constructor
    · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hb1⟩)
      · exact False.elim (isValue_ne_trap hvx tr (steps_terminal_det hStepGetL (Or.inl hvx) htr (Or.inr ⟨tr, rfl⟩)).1)
      · rcases steps_terminal_det hs1 (Or.inl hv1) hStepGetL (Or.inl hvx) with ⟨rfl, rfl⟩
        exact hb1
    · intro h
      exact Or.inr ⟨σ[l], σ, hvx, hStepGetL, h⟩
  rw [eqX, eqX]
  simp only [subst, hxub, hxyb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    subst_not_mem_freeVars w (by simp [hwCl])]
  rw [steps_let_terminal_iff hout, steps_let_terminal_iff hout]
  have eqU : ∀ rest, ((∃ tr, out = .trap tr ∧ Steps Δ Φ (.cellSet (.loc l') w) σ (.trap tr) σ') ∨
      (∃ v1 σ1, IsValue v1 ∧ Steps Δ Φ (.cellSet (.loc l') w) σ v1 σ1 ∧ Steps Δ Φ (subst u v1 rest) σ1 out σ')) ↔
      Steps Δ Φ (subst u (.lit .unit) rest) (σ.set l' vw) out σ' := by
    intro rest
    constructor
    · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hb1⟩)
      · exact False.elim (isValue_ne_trap (.lit .unit) tr
          (steps_terminal_det hStepSet (Or.inl (.lit _)) htr (Or.inr ⟨tr, rfl⟩)).1)
      · rcases steps_terminal_det hs1 (Or.inl hv1) hStepSet (Or.inl (.lit _)) with ⟨rfl, rfl⟩
        exact hb1
    · intro h
      exact Or.inr ⟨.lit .unit, σ.set l' vw, .lit _, hStepSet, h⟩
  rw [eqU, eqU]
  have hSubV : subst u (.lit .unit) σ[l] = σ[l] := subst_not_mem_freeVars σ[l] (by simp [hvxCl])
  simp only [subst, hyub, Bool.false_eq_true, ↓reduceIte, hSubV]
  rw [steps_let_terminal_iff hout, steps_let_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hb1⟩)
    · exact False.elim (isValue_ne_trap hvx tr
        (steps_terminal_det hStepGetL2 (Or.inl hvx) htr (Or.inr ⟨tr, rfl⟩)).1)
    · rcases steps_terminal_det hs1 (Or.inl hv1) hStepGetL2 (Or.inl hvx) with ⟨rfl, rfl⟩
      exact Or.inr ⟨σ[l], σ.set l' vw, hvx, .refl _ _, hb1⟩
  · rintro (⟨tr, rfl, htr⟩ | ⟨v1, σ1, hv1, hs1, hb1⟩)
    · exact False.elim (isValue_ne_trap hvx tr (steps_of_isTerminal (Or.inl hvx) htr).1.symm)
    · rcases steps_of_isTerminal (Or.inl hvx) hs1 with ⟨rfl, rfl⟩
      exact Or.inr ⟨σ[l], σ.set l' vw, hvx, hStepGetL2, hb1⟩

/-- **Negative Aliasing CSE Counterexample (`cse_aliasing_cellSet_counterexample`)**:
    Reusing `cellGet (.loc 0)` across an aliasing write `cellSet (.loc 0) 99`
    returns the stale `10` instead of `99` (`¬ ObsEquiv`). -/
theorem cse_aliasing_cellSet_counterexample :
    let orig := Expr.let_ "x" (.cellGet (.loc 0))
      (.let_ "_" (.cellSet (.loc 0) (.lit (.int 99))) (.cellGet (.loc 0)))
    let badCse := Expr.let_ "x" (.cellGet (.loc 0))
      (.let_ "_" (.cellSet (.loc 0) (.lit (.int 99))) (.var "x"))
    Steps (fun _ => none) (fun _ => none) orig [.lit (.int 10)] (.lit (.int 99)) [.lit (.int 99)] ∧
    Steps (fun _ => none) (fun _ => none) badCse [.lit (.int 10)] (.lit (.int 10)) [.lit (.int 99)] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) orig badCse := by
  let orig := Expr.let_ "x" (.cellGet (.loc 0))
    (.let_ "_" (.cellSet (.loc 0) (.lit (.int 99))) (.cellGet (.loc 0)))
  let badCse := Expr.let_ "x" (.cellGet (.loc 0))
    (.let_ "_" (.cellSet (.loc 0) (.lit (.int 99))) (.var "x"))
  have h1 : Steps (fun _ => none) (fun _ => none) orig [.lit (.int 10)] (.lit (.int 99)) [.lit (.int 99)] :=
    .trans (.letStep (.cellGetVal (by rfl)))
      (.trans (.letVal (.lit _))
        (.trans (.letStep (.cellSetVal (by decide) (.lit _)))
          (.trans (.letVal (.lit .unit)) (.single (.cellGetVal (by rfl))))))
  have h2 : Steps (fun _ => none) (fun _ => none) badCse [.lit (.int 10)] (.lit (.int 10)) [.lit (.int 99)] :=
    .trans (.letStep (.cellGetVal (by rfl)))
      (.trans (.letVal (.lit _))
        (.trans (.letStep (.cellSetVal (by decide) (.lit _)))
          (.single (.letVal (.lit .unit)))))
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inl (.lit _))
    (Or.inl (by rintro ⟨⟩))⟩


/-! ## Part 4: Compile-Time Function Evaluation (`src/core/ctfe.sdr`) -/

mutual
/-- Syntactically pure, store-free, non-concurrent expression fragment evaluated at compile time. -/
def storeFreeExpr : Expr → Bool
  | .lit _ | .var _ | .trap _ => true
  | .loc _ | .taskRef _ | .syncRef _ _ => false
  | .tuple es | .block es | .applyDir _ es | .makeData _ _ es => storeFreeExprList es
  | .lam _ _ _ body | .un _ body | .getTag body => storeFreeExpr body
  | .apply fn args => storeFreeExpr fn && storeFreeExprList args
  | .bin _ e1 e2 => storeFreeExpr e1 && storeFreeExpr e2
  | .let_ _ e1 e2 => storeFreeExpr e1 && storeFreeExpr e2
  | .if_ c t e => storeFreeExpr c && storeFreeExpr t && storeFreeExpr e
  | .while_ c b => storeFreeExpr c && storeFreeExpr b
  | .join _ _ _ jsBody entryBody => storeFreeExpr jsBody && storeFreeExpr entryBody
  | .jump _ args => storeFreeExprList args
  | .match_ s arms => storeFreeExpr s && storeFreeExprArms arms
  | .cellNew _ | .cellGet _ | .cellSet _ _ | .spawn _ | .await _ | .concPrim _ _ => false

def storeFreeExprList : List Expr → Bool
  | [] => true
  | e :: es => storeFreeExpr e && storeFreeExprList es

def storeFreeExprArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, body) :: rest => storeFreeExpr body && storeFreeExprArms rest
end

def StoreFreeFunEnv (Φ : FunEnv) : Prop :=
  ∀ nm fd, Φ nm = some fd → storeFreeExpr fd.body = true

mutual
theorem storeFreeExpr_exprLocs : ∀ e : Expr, storeFreeExpr e = true → exprLocs e = []
  | .lit _, _ | .var _, _ | .trap _, _ => rfl
  | .loc _, h | .taskRef _, h | .syncRef _ _, h
  | .cellNew _, h | .cellGet _, h | .cellSet _ _, h
  | .spawn _, h | .await _, h | .concPrim _ _, h => by simp [storeFreeExpr] at h
  | .tuple es, h | .block es, h | .applyDir _ es, h | .makeData _ _ es, h | .jump _ es, h =>
    storeFreeExprList_exprLocs es h
  | .lam _ _ _ body, h | .un _ body, h | .getTag body, h => storeFreeExpr_exprLocs body h
  | .apply fn args, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    simp [exprLocs, storeFreeExpr_exprLocs fn h.1, storeFreeExprList_exprLocs args h.2]
  | .bin _ e1 e2, h | .let_ _ e1 e2, h | .while_ e1 e2, h | .join _ _ _ e1 e2, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    simp [exprLocs, storeFreeExpr_exprLocs e1 h.1, storeFreeExpr_exprLocs e2 h.2]
  | .if_ c t e, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    simp [exprLocs, storeFreeExpr_exprLocs c h.1.1, storeFreeExpr_exprLocs t h.1.2, storeFreeExpr_exprLocs e h.2]
  | .match_ s arms, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    simp [exprLocs, storeFreeExpr_exprLocs s h.1, storeFreeExprArms_exprLocs arms h.2]

theorem storeFreeExprList_exprLocs : ∀ es : List Expr, storeFreeExprList es = true → exprLocsList es = []
  | [], _ => rfl
  | e :: es, h => by
    simp only [storeFreeExprList, Bool.and_eq_true] at h
    simp [exprLocsList, storeFreeExpr_exprLocs e h.1, storeFreeExprList_exprLocs es h.2]

theorem storeFreeExprArms_exprLocs : ∀ arms : List (Pat × Expr), storeFreeExprArms arms = true → exprLocsArms arms = []
  | [], _ => rfl
  | (_, body) :: rest, h => by
    simp only [storeFreeExprArms, Bool.and_eq_true] at h
    simp [exprLocsArms, storeFreeExpr_exprLocs body h.1, storeFreeExprArms_exprLocs rest h.2]
end

mutual
theorem storeFreeExpr_subst (x : Ident) {v : Expr} (hv : storeFreeExpr v = true) :
    ∀ e : Expr, storeFreeExpr e = true → storeFreeExpr (subst x v e) = true
  | .lit _, _ => rfl
  | .var y, _ => by dsimp only [subst]; split <;> (first | exact hv | rfl)
  | .loc _, h | .taskRef _, h | .syncRef _ _, h
  | .cellNew _, h | .cellGet _, h | .cellSet _ _, h
  | .spawn _, h | .await _, h | .concPrim _ _, h => by simp [storeFreeExpr] at h
  | .trap _, _ => rfl
  | .tuple es, h => storeFreeExprList_subst x hv es h
  | .block es, h => storeFreeExprList_subst x hv es h
  | .applyDir _ es, h => storeFreeExprList_subst x hv es h
  | .makeData _ _ es, h => storeFreeExprList_subst x hv es h
  | .jump _ es, h => storeFreeExprList_subst x hv es h
  | .lam _ ps _ body, h => by
    simp only [subst, storeFreeExpr] at h ⊢
    split <;> (first | exact h | exact storeFreeExpr_subst x hv body h)
  | .un _ body, h => storeFreeExpr_subst x hv body h
  | .getTag body, h => storeFreeExpr_subst x hv body h
  | .apply fn args, h => by
    simp only [subst, storeFreeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨storeFreeExpr_subst x hv fn h.1, storeFreeExprList_subst x hv args h.2⟩
  | .bin _ e1 e2, h => by
    simp only [subst, storeFreeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨storeFreeExpr_subst x hv e1 h.1, storeFreeExpr_subst x hv e2 h.2⟩
  | .let_ y e1 e2, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    dsimp only [subst]
    split
    · simp only [storeFreeExpr, Bool.and_eq_true]
      exact ⟨storeFreeExpr_subst x hv e1 h.1, h.2⟩
    · simp only [storeFreeExpr, Bool.and_eq_true]
      exact ⟨storeFreeExpr_subst x hv e1 h.1, storeFreeExpr_subst x hv e2 h.2⟩
  | .if_ c t e, h => by
    simp only [subst, storeFreeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨storeFreeExpr_subst x hv c h.1.1, storeFreeExpr_subst x hv t h.1.2⟩, storeFreeExpr_subst x hv e h.2⟩
  | .while_ c b, h => by
    simp only [subst, storeFreeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨storeFreeExpr_subst x hv c h.1, storeFreeExpr_subst x hv b h.2⟩
  | .join _ _ ps jsBody entryBody, h => by
    simp only [storeFreeExpr, Bool.and_eq_true] at h
    simp only [subst, storeFreeExpr, Bool.and_eq_true]
    refine ⟨?_, storeFreeExpr_subst x hv entryBody h.2⟩
    split
    · exact h.1
    · exact storeFreeExpr_subst x hv jsBody h.1
  | .match_ s arms, h => by
    simp only [subst, storeFreeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨storeFreeExpr_subst x hv s h.1, storeFreeExprArms_subst x hv arms h.2⟩

theorem storeFreeExprList_subst (x : Ident) {v : Expr} (hv : storeFreeExpr v = true) :
    ∀ es : List Expr, storeFreeExprList es = true → storeFreeExprList (substList x v es) = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [storeFreeExprList, substList, Bool.and_eq_true] at h ⊢
    exact ⟨storeFreeExpr_subst x hv e h.1, storeFreeExprList_subst x hv es h.2⟩

theorem storeFreeExprArms_subst (x : Ident) {v : Expr} (hv : storeFreeExpr v = true) :
    ∀ arms : List (Pat × Expr), storeFreeExprArms arms = true → storeFreeExprArms (substArms x v arms) = true
  | [], _ => rfl
  | (p, body) :: rest, h => by
    simp only [storeFreeExprArms, substArms, Bool.and_eq_true] at h ⊢
    constructor
    · split <;> (first | exact h.1 | exact storeFreeExpr_subst x hv body h.1)
    · exact storeFreeExprArms_subst x hv rest h.2
end

theorem storeFreeExpr_substMany {ρ : List (Ident × Expr)} {e : Expr}
    (hρ : ∀ p ∈ ρ, storeFreeExpr p.2 = true) (he : storeFreeExpr e = true) :
    storeFreeExpr (substMany ρ e) = true := by
  induction ρ generalizing e with
  | nil => exact he
  | cons p r ih =>
    exact ih (fun q hq => hρ q (List.mem_cons_of_mem _ hq))
      (storeFreeExpr_subst p.1 (hρ p (List.mem_cons_self ..)) e he)

theorem storeFreeExpr_all_mem {es : List Expr} (h : storeFreeExprList es = true) :
    ∀ a ∈ es, storeFreeExpr a = true := by
  induction es with
  | nil => intro _ m; cases m
  | cons x xs ih =>
    intro a ha
    simp only [storeFreeExprList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | hr
    · exact h.1
    · exact ih h.2 a hr

mutual
theorem storeFree_matchPat {p : Pat} {v : Expr} {env : List (Ident × Expr)}
    (hv : storeFreeExpr v = true) (hm : matchPat p v = some env) :
    ∀ b ∈ env, storeFreeExpr b.2 = true := by
  cases p with
  | wild => simp [matchPat] at hm; subst hm; intro _ m; cases m
  | var x => simp [matchPat] at hm; subst hm; intro b m; simp at m; subst m; exact hv
  | lit l =>
    cases v <;> simp [matchPat] at hm
    rcases hm with ⟨_, rfl⟩
    intro _ m; cases m
  | tuple ps =>
    cases v with
    | tuple vs => exact storeFree_matchPats hv hm
    | _ => simp [matchPat] at hm
  | ctor adt tag ps =>
    cases v with
    | makeData adt2 tag2 vs =>
      simp [matchPat] at hm
      exact storeFree_matchPats hv hm.2
    | _ => simp [matchPat] at hm

theorem storeFree_matchPats {ps : List Pat} {vs : List Expr} {env : List (Ident × Expr)}
    (hv : storeFreeExprList vs = true) (hm : matchPats ps vs = some env) :
    ∀ b ∈ env, storeFreeExpr b.2 = true := by
  cases ps with
  | nil =>
    cases vs <;> simp [matchPats] at hm
    subst hm; intro _ m; cases m
  | cons p pr =>
    cases vs with
    | nil => simp [matchPats] at hm
    | cons v vr =>
      simp only [matchPats] at hm
      cases h1 : matchPat p v <;> cases h2 : matchPats pr vr <;> simp [h1, h2] at hm
      subst hm
      simp only [storeFreeExprList, Bool.and_eq_true] at hv
      intro b hb
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact storeFree_matchPat hv.1 h1 b hb1
      · exact storeFree_matchPats hv.2 h2 b hb2
end

mutual
/-- **Store-Invariance Single-Step Theorem (`storeFree_step_shift`)**:
    Any transition taken by a `storeFreeExpr` under empty compile-time heap `[]`
    preserves `storeFreeExpr`, leaves the heap unmodified, and replays identically
    under ANY runtime store `σ`. -/
theorem storeFree_step_shift {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ) :
    ∀ {e e' : Expr} {σ0 σ0' : Store}, storeFreeExpr e = true →
      Step Δ Φ emptyPool e σ0 e' σ0' .none →
      storeFreeExpr e' = true ∧ σ0' = σ0 ∧ ∀ σ : Store, Step Δ Φ emptyPool e σ e' σ .none
  | e, e', σ0, σ0', he, hs => by
    cases hs with
    | tupleStep hsl =>
      rcases storeFree_stepList_shift hΦ he hsl with ⟨he', rfl, hsl'⟩
      exact ⟨he', rfl, fun σ => .tupleStep (hsl' σ)⟩
    | tupleTrap htr => exact ⟨rfl, rfl, fun σ => .tupleTrap htr⟩
    | blockEmpty => exact ⟨rfl, rfl, fun σ => .blockEmpty⟩
    | blockSingle => exact ⟨(Bool.and_eq_true _ _).mp he |>.1, rfl, fun σ => .blockSingle⟩
    | blockConsStep hs1 =>
      simp only [storeFreeExpr, storeFreeExprList, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨he1', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, storeFreeExprList, he1', he.2], rfl, fun σ => .blockConsStep (hs1' σ)⟩
    | blockConsVal hv1 =>
      simp only [storeFreeExpr, storeFreeExprList, Bool.and_eq_true] at he
      exact ⟨by simp [storeFreeExpr, storeFreeExprList, he.2], rfl, fun σ => .blockConsVal hv1⟩
    | blockConsTrap => exact ⟨rfl, rfl, fun σ => .blockConsTrap⟩
    | applyFn hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨hfn', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, hfn', he.2], rfl, fun σ => .applyFn (hs1' σ)⟩
    | applyFnTrap => exact ⟨rfl, rfl, fun σ => .applyFnTrap⟩
    | applyArgs hfn hsl =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_stepList_shift hΦ he.2 hsl with ⟨hargs', rfl, hsl'⟩
      exact ⟨by simp [storeFreeExpr, he.1, hargs'], rfl, fun σ => .applyArgs hfn (hsl' σ)⟩
    | applyArgsTrap hfn htr => exact ⟨rfl, rfl, fun σ => .applyArgsTrap hfn htr⟩
    | applyBeta hvals hlen =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨storeFreeExpr_substMany (fun p hp => storeFreeExpr_all_mem he.2 p.2 (List.of_mem_zip hp).2) he.1,
        rfl, fun σ => .applyBeta hvals hlen⟩
    | applyDirArgs hsl =>
      rcases storeFree_stepList_shift hΦ he hsl with ⟨hargs', rfl, hsl'⟩
      exact ⟨hargs', rfl, fun σ => .applyDirArgs (hsl' σ)⟩
    | applyDirTrap htr => exact ⟨rfl, rfl, fun σ => .applyDirTrap htr⟩
    | applyDirBeta hfd hvals hlen =>
      exact ⟨storeFreeExpr_substMany (fun p hp => storeFreeExpr_all_mem he p.2 (List.of_mem_zip hp).2) (hΦ _ _ hfd),
        rfl, fun σ => .applyDirBeta hfd hvals hlen⟩
    | unStep hs1 =>
      simp only [storeFreeExpr] at he
      rcases storeFree_step_shift hΦ he hs1 with ⟨he', rfl, hs1'⟩
      exact ⟨he', rfl, fun σ => .unStep (hs1' σ)⟩
    | unTrap => exact ⟨rfl, rfl, fun σ => .unTrap⟩
    | unVal hv => exact ⟨rfl, rfl, fun σ => .unVal hv⟩
    | binLeft hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨he1', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, he1', he.2], rfl, fun σ => .binLeft (hs1' σ)⟩
    | binLeftTrap => exact ⟨rfl, rfl, fun σ => .binLeftTrap⟩
    | binAndFalse => exact ⟨rfl, rfl, fun σ => .binAndFalse⟩
    | binAndTrue => exact ⟨(Bool.and_eq_true _ _).mp he |>.2, rfl, fun σ => .binAndTrue⟩
    | binOrTrue => exact ⟨rfl, rfl, fun σ => .binOrTrue⟩
    | binOrFalse => exact ⟨(Bool.and_eq_true _ _).mp he |>.2, rfl, fun σ => .binOrFalse⟩
    | binRight hna hno hv1 hs2 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.2 hs2 with ⟨he2', rfl, hs2'⟩
      exact ⟨by simp [storeFreeExpr, he.1, he2'], rfl, fun σ => .binRight hna hno hv1 (hs2' σ)⟩
    | binRightTrap hna hno hv1 => exact ⟨rfl, rfl, fun σ => .binRightTrap hna hno hv1⟩
    | binVal hv => exact ⟨rfl, rfl, fun σ => .binVal hv⟩
    | binTrap htr => exact ⟨rfl, rfl, fun σ => .binTrap htr⟩
    | letStep hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨he1', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, he1', he.2], rfl, fun σ => .letStep (hs1' σ)⟩
    | letTrap => exact ⟨rfl, rfl, fun σ => .letTrap⟩
    | letVal hv1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨storeFreeExpr_subst _ he.1 _ he.2, rfl, fun σ => .letVal hv1⟩
    | ifStep hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1.1 hs1 with ⟨hc', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, hc', he.1.2, he.2], rfl, fun σ => .ifStep (hs1' σ)⟩
    | ifTrap => exact ⟨rfl, rfl, fun σ => .ifTrap⟩
    | ifTrue =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨he.1.2, rfl, fun σ => .ifTrue⟩
    | ifFalse =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨he.2, rfl, fun σ => .ifFalse⟩
    | whileUnfold =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      refine ⟨by simp [storeFreeExpr, storeFreeExprList, he.1, he.2], rfl, fun σ => .whileUnfold⟩
    | jumpArgs hsl =>
      rcases storeFree_stepList_shift hΦ he hsl with ⟨hargs', rfl, hsl'⟩
      exact ⟨hargs', rfl, fun σ => .jumpArgs (hsl' σ)⟩
    | jumpTrap htr => exact ⟨rfl, rfl, fun σ => .jumpTrap htr⟩
    | joinStep hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.2 hs1 with ⟨he2', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, he.1, he2'], rfl, fun σ => .joinStep (hs1' σ)⟩
    | joinVal hv =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨he.2, rfl, fun σ => .joinVal hv⟩
    | joinTrap => exact ⟨rfl, rfl, fun σ => .joinTrap⟩
    | joinJumpHitNonRec hvals hlen =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨storeFreeExpr_substMany (fun p hp => storeFreeExpr_all_mem he.2 p.2 (List.of_mem_zip hp).2) he.1,
        rfl, fun σ => .joinJumpHitNonRec hvals hlen⟩
    | joinJumpHitRec hvals hlen =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨by simp [storeFreeExpr, he.1,
        storeFreeExpr_substMany (fun p hp => storeFreeExpr_all_mem he.2 p.2 (List.of_mem_zip hp).2) he.1],
        rfl, fun σ => .joinJumpHitRec hvals hlen⟩
    | joinJumpMiss hne hvals =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      exact ⟨he.2, rfl, fun σ => .joinJumpMiss hne hvals⟩
    | matchScrut hs1 =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨hs', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExpr, hs', he.2], rfl, fun σ => .matchScrut (hs1' σ)⟩
    | matchScrutTrap => exact ⟨rfl, rfl, fun σ => .matchScrutTrap⟩
    | matchEmpty hv => exact ⟨rfl, rfl, fun σ => .matchEmpty hv⟩
    | matchHit hv hm =>
      simp only [storeFreeExpr, Bool.and_eq_true] at he
      simp only [storeFreeExprArms, Bool.and_eq_true] at he
      exact ⟨storeFreeExpr_substMany (storeFree_matchPat he.1 hm) he.2.1, rfl, fun σ => .matchHit hv hm⟩
    | matchMiss hv hm =>
      simp only [storeFreeExpr, storeFreeExprArms, Bool.and_eq_true] at he
      exact ⟨by simp [storeFreeExpr, he.1, he.2.2], rfl, fun σ => .matchMiss hv hm⟩
    | makeDataStep hsl =>
      rcases storeFree_stepList_shift hΦ he hsl with ⟨he', rfl, hsl'⟩
      exact ⟨he', rfl, fun σ => .makeDataStep (hsl' σ)⟩
    | makeDataTrap htr => exact ⟨rfl, rfl, fun σ => .makeDataTrap htr⟩
    | getTagStep hs1 =>
      simp only [storeFreeExpr] at he
      rcases storeFree_step_shift hΦ he hs1 with ⟨he', rfl, hs1'⟩
      exact ⟨he', rfl, fun σ => .getTagStep (hs1' σ)⟩
    | getTagTrap => exact ⟨rfl, rfl, fun σ => .getTagTrap⟩
    | getTagVal hv => exact ⟨rfl, rfl, fun σ => .getTagVal hv⟩
    | cellNewStep _ | cellNewTrap | cellNewVal _
    | cellGetStep _ | cellGetTrap | cellGetVal _
    | cellSetLeft _ | cellSetLeftTrap | cellSetRight _ _ | cellSetRightTrap _ | cellSetVal _ _
    | spawnStep _ | spawnTrap
    | awaitStep _ | awaitTrap | awaitVal _ _ | awaitTaskTrap _
    | concPrimArgs _ | concPrimTrap _ | concPrimVal _ =>
      simp [storeFreeExpr] at he

theorem storeFree_stepList_shift {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ) :
    ∀ {es es' : List Expr} {σ0 σ0' : Store}, storeFreeExprList es = true →
      StepList Δ Φ emptyPool es σ0 es' σ0' .none →
      storeFreeExprList es' = true ∧ σ0' = σ0 ∧ ∀ σ : Store, StepList Δ Φ emptyPool es σ es' σ .none
  | es, es', σ0, σ0', he, hsl => by
    cases hsl with
    | head hs1 =>
      simp only [storeFreeExprList, Bool.and_eq_true] at he
      rcases storeFree_step_shift hΦ he.1 hs1 with ⟨he', rfl, hs1'⟩
      exact ⟨by simp [storeFreeExprList, he', he.2], rfl, fun σ => .head (hs1' σ)⟩
    | tail hv hsl2 =>
      simp only [storeFreeExprList, Bool.and_eq_true] at he
      rcases storeFree_stepList_shift hΦ he.2 hsl2 with ⟨he', rfl, hsl2'⟩
      exact ⟨by simp [storeFreeExprList, he.1, he'], rfl, fun σ => .tail hv (hsl2' σ)⟩
end

theorem storeFree_steps_shift {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ)
    {e out : Expr} (he : storeFreeExpr e = true) (hctfe : Steps Δ Φ e [] out []) :
    ∀ σ : Store, Steps Δ Φ e σ out σ := by
  have aux : ∀ (s1 s2 : Store) (e0 out0 : Expr),
      s1 = [] → storeFreeExpr e0 = true → Steps Δ Φ e0 s1 out0 s2 →
      ∀ σ : Store, Steps Δ Φ e0 σ out0 σ := by
    intro s1 s2 e0 out0 hs1 he0 hsteps
    induction hsteps with
    | refl => intro σ; exact .refl _ σ
    | @trans _ e2 _ _ _ _ hs hrest ih =>
      subst hs1
      rcases storeFree_step_shift hΦ he0 hs with ⟨he2, rfl, hsShift⟩
      have hrest' := ih rfl he2
      intro σ
      exact .trans (hsShift σ) (hrest' σ)
  exact aux [] [] e out rfl he hctfe

/-- **Soundness of Compile-Time Constant Evaluation (`ctfe.sdr`)**:
    Any closed `storeFreeExpr` evaluated under `StoreFreeFunEnv` on the empty
    compile-time store `[]` to a value `v` reduces identically on every runtime
    store `σ`, justifying replacing `e` by `v` with full `ObsEquiv`. -/
theorem ctfe_pure_eval_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ)
    {e v : Expr} (he : storeFreeExpr e = true) (hv : IsValue v) (hctfe : Steps Δ Φ e [] v []) :
    ObsEquiv Δ Φ Φ e v :=
  pureTotal_obsEquiv_val hv (storeFree_steps_shift hΦ he hctfe)

/-- **Negative Counterexample (`ctfe_stateful_cellNew_counterexample`)**:
    Evaluating `cellNew 1` at compile time on `[]` yields `.loc 0`; substituting
    `.loc 0` into a runtime heap already holding `[42]` reads `42` from `loc 0`
    instead of allocating `loc 1` with `1`. -/
theorem ctfe_stateful_cellNew_counterexample :
    let e := Expr.cellGet (.cellNew (.lit (.int 1)))
    let badFolded := Expr.cellGet (.loc 0)
    Steps (fun _ => none) (fun _ => none) e [.lit (.int 42)] (.lit (.int 1)) [.lit (.int 42), .lit (.int 1)] ∧
    Steps (fun _ => none) (fun _ => none) badFolded [.lit (.int 42)] (.lit (.int 42)) [.lit (.int 42)] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) e badFolded := by
  let e := Expr.cellGet (.cellNew (.lit (.int 1)))
  let badFolded := Expr.cellGet (.loc 0)
  have h1 : Steps (fun _ => none) (fun _ => none) e [.lit (.int 42)] (.lit (.int 1))
      [.lit (.int 42), .lit (.int 1)] :=
    .trans (.cellGetStep (.cellNewVal (.lit _))) (.single (.cellGetVal (by rfl)))
  have h2 : Steps (fun _ => none) (fun _ => none) badFolded [.lit (.int 42)] (.lit (.int 42)) [.lit (.int 42)] :=
    .single (.cellGetVal (by rfl))
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inl (.lit _))
    (Or.inl (by rintro ⟨⟩))⟩


/-! ## Part 5: Interval Refinement, Branch Folding & BCE (`src/core/refinement.sdr`, `src/core/bce.sdr`) -/

/-- Closed 64-bit interval predicate `[lo, hi]`. -/
def IntervalContains (lo hi x : Int64) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- A 64-bit interval strictly excluding zero (`0 < lo ∨ hi < 0`). -/
def IntervalNonZero (lo hi : Int64) : Prop :=
  0 < lo ∨ hi < 0

theorem intervalNonZero_ne_zero {lo hi b : Int64}
    (hMem : IntervalContains lo hi b) (hNZ : IntervalNonZero lo hi) : b ≠ 0 := by
  rcases hMem with ⟨hle, hge⟩
  intro hb
  subst hb
  rcases hNZ with hpos | hneg
  · have hbot : (0 : Int64) < 0 := Int64.lt_of_lt_of_le hpos hle
    exact absurd hbot (by decide)
  · have hbot : (0 : Int64) < 0 := Int64.lt_of_le_of_lt hge hneg
    exact absurd hbot (by decide)

/-- **Interval Divisor Safety & `StepUnchecked` Equivalence (`refinement_interval_div_rem_agree`)**:
    When divisor `b` lies in a zero-excluding interval `[lo, hi]` (`IntervalNonZero`),
    both checked `evalBinOp` and unchecked `evalBinOpUnchecked` agree identically on
    `.div`/`.rem` (`Int`) and `.div64`/`.rem64` (`Int64`), never producing `.trap .divByZero`. -/
theorem refinement_interval_div_rem_agree {lo hi a b : Int64}
    (hMem : IntervalContains lo hi b) (hNZ : IntervalNonZero lo hi) :
    evalBinOp .div (.int a) (.int b) = some (.val (.int (a / b))) ∧
    evalBinOpUnchecked .div (.int a) (.int b) = some (.int (a / b)) ∧
    evalBinOp .rem (.int a) (.int b) = some (.val (.int (a % b))) ∧
    evalBinOpUnchecked .rem (.int a) (.int b) = some (.int (a % b)) ∧
    evalBinOp .div64 (.int64 a) (.int64 b) = some (.val (.int64 (a / b))) ∧
    evalBinOpUnchecked .div64 (.int64 a) (.int64 b) = some (.int64 (a / b)) ∧
    evalBinOp .rem64 (.int64 a) (.int64 b) = some (.val (.int64 (a % b))) ∧
    evalBinOpUnchecked .rem64 (.int64 a) (.int64 b) = some (.int64 (a % b)) := by
  have hb : (b == 0) = false := beq_false_of_ne (intervalNonZero_ne_zero hMem hNZ)
  simp [evalBinOp, evalBinOpUnchecked, hb]

/-- **Refinement Constant-Condition Branch Folding (`refinement_const_branch_true_obsEquiv`, `false`)**:
    When branch condition `c` is statically refined to `PureTotal` `true` (resp. `false`),
    `if c then t else e` collapses to `t` (resp. `e`) with full `ObsEquiv`. -/
theorem refinement_const_branch_true_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {c t e : Expr}
    (hc : ∀ σ : Store, Steps Δ Φ c σ (.lit (.bool true)) σ) :
    ObsEquiv Δ Φ Φ (.if_ c t e) t := by
  intro σ σ' out hout
  rw [steps_if_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc1, ht1⟩ | ⟨σ1, hc1, he1⟩)
    · exact False.elim (isValue_ne_trap (.lit (.bool true)) tr
        (steps_terminal_det (hc σ) (Or.inl (.lit _)) htr (Or.inr ⟨tr, rfl⟩)).1)
    · rcases steps_terminal_det hc1 (Or.inl (.lit _)) (hc σ) (Or.inl (.lit _)) with ⟨_, rfl⟩
      exact ht1
    · have h := (steps_terminal_det (hc σ) (Or.inl (.lit _)) hc1 (Or.inl (.lit _))).1
      injection h with hl; cases hl
  · intro ht
    exact Or.inr (Or.inl ⟨σ, hc σ, ht⟩)

theorem refinement_const_branch_false_obsEquiv {Δ : AdtEnv} {Φ : FunEnv} {c t e : Expr}
    (hc : ∀ σ : Store, Steps Δ Φ c σ (.lit (.bool false)) σ) :
    ObsEquiv Δ Φ Φ (.if_ c t e) e := by
  intro σ σ' out hout
  rw [steps_if_terminal_iff hout]
  constructor
  · rintro (⟨tr, rfl, htr⟩ | ⟨σ1, hc1, ht1⟩ | ⟨σ1, hc1, he1⟩)
    · exact False.elim (isValue_ne_trap (.lit (.bool false)) tr
        (steps_terminal_det (hc σ) (Or.inl (.lit _)) htr (Or.inr ⟨tr, rfl⟩)).1)
    · have h := (steps_terminal_det (hc σ) (Or.inl (.lit _)) hc1 (Or.inl (.lit _))).1
      injection h with hl; cases hl
    · rcases steps_terminal_det hc1 (Or.inl (.lit _)) (hc σ) (Or.inl (.lit _)) with ⟨_, rfl⟩
      exact he1
  · intro he
    exact Or.inr (Or.inr ⟨σ, hc σ, he⟩)

/-- **Model-Level Interval Bounds-Check Folding (`bce_interval_guard_obsEquiv`, modeled after `src/core/bce.sdr`)**:
    Given explicit proved bounds `0 ≤ i` and `i < len`, folding the guard
    `if (0 <= i && i < len) then body else fallback` directly to `body`
    preserves `ObsEquiv`. Note: this models the branch collapse given valid
    bounds, without verifying `bceIsSafeContainerIndex` dataflow inference. -/
theorem bce_interval_guard_obsEquiv (Δ : AdtEnv) (Φ : FunEnv) {i len : Int64}
    (hLo : (0 : Int64) ≤ i) (hHi : i < len) (body fallback : Expr) :
    ObsEquiv Δ Φ Φ
      (.if_ (.bin .and (.bin .leInt (.lit (.int 0)) (.lit (.int i)))
                       (.bin .ltInt (.lit (.int i)) (.lit (.int len)))) body fallback)
      body := by
  apply refinement_const_branch_true_obsEquiv
  intro σ
  have h1 : evalBinOp .leInt (.int 0) (.int i) = some (.val (.bool true)) := by
    simp [evalBinOp, decide_eq_true hLo]
  have h2 : evalBinOp .ltInt (.int i) (.int len) = some (.val (.bool true)) := by
    simp [evalBinOp, decide_eq_true hHi]
  exact .trans (.binLeft (.binVal h1)) (.trans .binAndTrue (.single (.binVal h2)))

/-- **Per-Semantics Guarded Division Reduction (`guarded_div_fallback_reduction`)**:
    For `e = if (b != 0) then (a / b) else fallback`, when `b ≠ 0` both checked
    `Steps` and `--verified-opt` `StepsUnchecked` evaluate `e` to `a / b`, and
    when `b = 0` each semantics reduces terminal derivations of `e` to those of
    `fallback` under that same semantics. (When `fallback` itself does not share
    cross-semantics parity—for example `1 / 0`—checked vs. unchecked outcomes
    still differ via `fallback`; see `guarded_div_checked_eq_unchecked`.) -/
theorem guarded_div_fallback_reduction (Δ : AdtEnv) (Φ : FunEnv) (a b : Int64) (fallback : Expr)
    (σ : Store) :
    let e := Expr.if_ (.bin .neInt (.lit (.int b)) (.lit (.int 0)))
               (.bin .div (.lit (.int a)) (.lit (.int b))) fallback
    (b ≠ 0 →
      Steps Δ Φ e σ (.lit (.int (a / b))) σ ∧
      StepsUnchecked Δ Φ e σ (.lit (.int (a / b))) σ) ∧
    (b = 0 → ∀ out σ', IsTerminal out →
      (Steps Δ Φ fallback σ out σ' ↔ Steps Δ Φ e σ out σ') ∧
      (StepsUnchecked Δ Φ fallback σ out σ' ↔ StepsUnchecked Δ Φ e σ out σ')) := by
  constructor
  · intro hnz
    have hNe : evalBinOp .neInt (.int b) (.int 0) = some (.val (.bool true)) := by
      simp [evalBinOp]; exact hnz
    have hDiv : evalBinOp .div (.int a) (.int b) = some (.val (.int (a / b))) := by
      simp [evalBinOp, beq_false_of_ne hnz]
    refine ⟨?_, ?_⟩
    · exact .trans (.ifStep (.binVal hNe)) (.trans .ifTrue (.single (.binVal hDiv)))
    · exact .trans (.ifStep (.binVal (by simp [evalBinOpUnchecked, hNe])))
        (.trans .ifTrue (.trans (.binVal (by simp [evalBinOpUnchecked, hDiv])) (.refl _ _)))
  · intro hz out σ' hout
    subst hz
    have hEq : evalBinOp .neInt (.int 0) (.int 0) = some (.val (.bool false)) := by simp [evalBinOp]
    constructor
    · constructor
      · intro h
        exact .trans (.ifStep (.binVal hEq)) (.trans .ifFalse h)
      · intro h
        cases h with
        | refl => rcases hout with hv | ⟨tr, htr⟩ <;> (first | cases hv | cases htr)
        | trans hs hr =>
          cases hs with
          | ifStep hsc =>
            cases hsc with
            | binLeft hsl => exact False.elim (isValue_no_step (.lit _) hsl)
            | binRight _ _ hv hsl => exact False.elim (isValue_no_step (.lit _) hsl)
            | binVal hval =>
              simp [evalBinOp] at hval; subst hval
              cases hr with
              | refl => rcases hout with hv | ⟨tr, htr⟩ <;> (first | cases hv | cases htr)
              | trans hs2 hr2 =>
                cases hs2 with
                | ifStep hc => exact False.elim (isValue_no_step (.lit _) hc)
                | ifFalse => exact hr2
            | binTrap htr => simp [evalBinOp] at htr
    · constructor
      · intro h
        exact .trans (.ifStep (.binVal (by simp [evalBinOpUnchecked, hEq]))) (.trans .ifFalse h)
      · intro h
        cases h with
        | refl => rcases hout with hv | ⟨tr, htr⟩ <;> (first | cases hv | cases htr)
        | trans hs hr =>
          cases hs with
          | ifStep hsc =>
            cases hsc with
            | binLeft hsl => cases hsl
            | binRight _ _ _ hsl => cases hsl
            | binVal hval =>
              simp [evalBinOpUnchecked, hEq] at hval; subst hval
              cases hr with
              | refl => rcases hout with hv | ⟨tr, htr⟩ <;> (first | cases hv | cases htr)
              | trans hs2 hr2 =>
                cases hs2 with
                | ifStep hc => cases hc
                | ifFalse => exact hr2
            | binTrap htr => simp [evalBinOp] at htr

/-- **Guarded Division `Steps` vs `StepsUnchecked` Parity (`guarded_div_checked_eq_unchecked`)**:
    When `fallback` satisfies cross-semantics parity `hFb` (for instance a
    constant or division-safe fallback), guarding `a / b` with
    `if (b != 0) then (a / b) else fallback` equates checked `Steps` and
    `--verified-opt` `StepsUnchecked` for ALL `a b : Int64`. -/
theorem guarded_div_checked_eq_unchecked (Δ : AdtEnv) (Φ : FunEnv) (a b : Int64) (fallback : Expr)
    (σ : Store)
    (hFb : ∀ out σ', IsTerminal out →
      (Steps Δ Φ fallback σ out σ' ↔ StepsUnchecked Δ Φ fallback σ out σ')) :
    let e := Expr.if_ (.bin .neInt (.lit (.int b)) (.lit (.int 0)))
               (.bin .div (.lit (.int a)) (.lit (.int b))) fallback
    ∀ out σ', IsTerminal out →
      (Steps Δ Φ e σ out σ' ↔ StepsUnchecked Δ Φ e σ out σ') := by
  intro e out σ' hout
  have hRed := guarded_div_fallback_reduction Δ Φ a b fallback σ
  by_cases hnz : b = 0
  · obtain ⟨hCh, hUn⟩ := hRed.2 hnz out σ' hout
    exact (hCh.symm).trans ((hFb out σ' hout).trans hUn)
  · obtain ⟨hChecked, hUnch⟩ := hRed.1 hnz
    have hNe : evalBinOpUnchecked .neInt (.int b) (.int 0) = some (.bool true) := by
      simp [evalBinOpUnchecked, evalBinOp, hnz]
    have hDiv : evalBinOpUnchecked .div (.int a) (.int b) = some (.int (a / b)) := by
      simp [evalBinOpUnchecked, evalBinOp, beq_false_of_ne hnz]
    constructor
    · intro h
      rcases steps_terminal_det h hout hChecked (Or.inl (.lit _)) with ⟨rfl, rfl⟩
      exact hUnch
    · intro h
      dsimp only [e] at h hChecked
      cases h with
      | refl => rcases hout with hv | ⟨_, htr⟩; cases hv; cases htr
      | trans hs hr =>
        cases hs with
        | ifStep hsc =>
          cases hsc with
          | binLeft hsl => cases hsl
          | binRight _ _ _ hsl => cases hsl
          | binVal hval =>
            rw [hNe] at hval; injection hval with hEq; subst hEq
            cases hr with
            | refl => rcases hout with hv | ⟨_, htr⟩; cases hv; cases htr
            | trans hs2 hr2 =>
              cases hs2 with
              | ifStep hc => cases hc
              | ifTrue =>
                cases hr2 with
                | refl => rcases hout with hv | ⟨_, htr⟩; cases hv; cases htr
                | trans hs3 hr3 =>
                  cases hs3 with
                  | binLeft hsl => cases hsl
                  | binRight _ _ _ hsl => cases hsl
                  | binVal hval2 =>
                    rw [hDiv] at hval2; injection hval2 with hEq2; subst hEq2
                    cases hr3 with
                    | refl => exact hChecked
                    | trans hs4 _ => cases hs4
                  | binTrap htr => simp [evalBinOp, beq_false_of_ne hnz] at htr
          | binTrap htr => simp [evalBinOp] at htr

/-- **Negative Counterexamples (`refinement_zero_in_interval_counterexample`, `bce_oob_index_counterexample`)**:
    If interval `[-1, 1]` includes `0`, `1 / 0` traps under `Steps` vs returning `0`
    under `StepsUnchecked`; similarly if `i = len`, skipping bounds check diverges. -/
theorem refinement_zero_in_interval_counterexample (Δ : AdtEnv) (Φ : FunEnv) (σ : Store) :
    IntervalContains (-1) 1 0 ∧
    Steps Δ Φ (.bin .div (.lit (.int 1)) (.lit (.int 0))) σ (.trap .divByZero) σ ∧
    StepsUnchecked Δ Φ (.bin .div (.lit (.int 1)) (.lit (.int 0))) σ (.lit (.int 0)) σ := by
  exact ⟨⟨by decide, by decide⟩, unchecked_div_zero_diverges σ⟩

theorem bce_oob_index_counterexample :
    let checked := Expr.if_ (.bin .and (.bin .leInt (.lit (.int 0)) (.lit (.int 4)))
                                      (.bin .ltInt (.lit (.int 4)) (.lit (.int 4))))
                     (.lit (.int 1)) (.lit (.int (-1)))
    Steps (fun _ => none) (fun _ => none) checked [] (.lit (.int (-1))) [] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) checked (.lit (.int 1)) := by
  let checked := Expr.if_ (.bin .and (.bin .leInt (.lit (.int 0)) (.lit (.int 4)))
                                    (.bin .ltInt (.lit (.int 4)) (.lit (.int 4))))
                   (.lit (.int 1)) (.lit (.int (-1)))
  have h1 : Steps (fun _ => none) (fun _ => none) checked [] (.lit (.int (-1))) [] :=
    .trans (.ifStep (.binLeft (.binVal (by rfl))))
      (.trans (.ifStep .binAndTrue)
        (.trans (.ifStep (.binVal (by rfl))) (.single .ifFalse)))
  exact ⟨h1, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) (.refl _ _) (Or.inl (.lit _))
    (Or.inl (by rintro h; injection h with h; cases h))⟩


/-! ## Part 6: Exclusive Local ADT In-Place Reuse / FBIP (`src/core/reuse.sdr`) -/

/-- Partial bijection between heap locations in an in-place reuse store `σ1`
    and a fresh-allocation store `σ2`. -/
def LocMapBijective (rm : List (Loc × Loc)) : Prop :=
  ∀ a1 b1 a2 b2, (a1, b1) ∈ rm → (a2, b2) ∈ rm → (a1 = a2 ↔ b1 = b2)

theorem locMapBijective_cons {rm : List (Loc × Loc)} {σ1 σ2 : Store}
    (hBij : LocMapBijective rm)
    (hDom : ∀ p ∈ rm, p.1 < σ1.length ∧ p.2 < σ2.length) :
    LocMapBijective ((σ1.length, σ2.length) :: rm) := by
  intro a1 b1 a2 b2 h1 h2
  rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
  · cases h1'; cases h2'; simp
  · rcases h1' with ⟨rfl, rfl⟩
    have hd := hDom _ h2'
    exact ⟨fun hEq => False.elim (Nat.lt_irrefl σ1.length (hEq ▸ hd.1)),
           fun hEq => False.elim (Nat.lt_irrefl σ2.length (hEq ▸ hd.2))⟩
  · rcases h2' with ⟨rfl, rfl⟩
    have hd := hDom _ h1'
    exact ⟨fun hEq => False.elim (Nat.lt_irrefl σ1.length (hEq.symm ▸ hd.1)),
           fun hEq => False.elim (Nat.lt_irrefl σ2.length (hEq.symm ▸ hd.2))⟩
  · exact hBij a1 b1 a2 b2 h1' h2'

theorem locMapBijective_swap {rm : List (Loc × Loc)} (hBij : LocMapBijective rm) :
    LocMapBijective (rm.map Prod.swap) := by
  intro a1 b1 a2 b2 h1 h2
  simp only [List.mem_map, Prod.exists, Prod.swap] at h1 h2
  rcases h1 with ⟨y1, x1, hm1, hEq1⟩
  rcases h2 with ⟨y2, x2, hm2, hEq2⟩
  cases hEq1; cases hEq2
  exact (hBij b1 a1 b2 a2 hm1 hm2).symm

mutual
/-- Structural expression equivalence modulo heap location renaming `rm`. -/
inductive ExprLocRel (rm : List (Loc × Loc)) : Expr → Expr → Prop where
  | lit (l : Lit) : ExprLocRel rm (.lit l) (.lit l)
  | var (x : Ident) : ExprLocRel rm (.var x) (.var x)
  | loc {l1 l2 : Loc} : (l1, l2) ∈ rm → ExprLocRel rm (.loc l1) (.loc l2)
  | taskRef (tid : TaskId) : ExprLocRel rm (.taskRef tid) (.taskRef tid)
  | syncRef (k : SyncKind) (n : Nat) : ExprLocRel rm (.syncRef k n) (.syncRef k n)
  | trap (t : Trap) : ExprLocRel rm (.trap t) (.trap t)
  | tuple {es1 es2 : List Expr} : ExprLocRelList rm es1 es2 → ExprLocRel rm (.tuple es1) (.tuple es2)
  | block {es1 es2 : List Expr} : ExprLocRelList rm es1 es2 → ExprLocRel rm (.block es1) (.block es2)
  | lam (m : Mode) (ps : List (Ident × Ty)) (ret : Ty) {b1 b2 : Expr} :
      ExprLocRel rm b1 b2 → ExprLocRel rm (.lam m ps ret b1) (.lam m ps ret b2)
  | apply {f1 f2 : Expr} {as1 as2 : List Expr} :
      ExprLocRel rm f1 f2 → ExprLocRelList rm as1 as2 → ExprLocRel rm (.apply f1 as1) (.apply f2 as2)
  | applyDir (fn : Ident) {as1 as2 : List Expr} :
      ExprLocRelList rm as1 as2 → ExprLocRel rm (.applyDir fn as1) (.applyDir fn as2)
  | bin (op : BinOp) {a1 a2 b1 b2 : Expr} :
      ExprLocRel rm a1 a2 → ExprLocRel rm b1 b2 → ExprLocRel rm (.bin op a1 b1) (.bin op a2 b2)
  | un (op : UnOp) {a1 a2 : Expr} :
      ExprLocRel rm a1 a2 → ExprLocRel rm (.un op a1) (.un op a2)
  | let_ (x : Ident) {a1 a2 b1 b2 : Expr} :
      ExprLocRel rm a1 a2 → ExprLocRel rm b1 b2 → ExprLocRel rm (.let_ x a1 b1) (.let_ x a2 b2)
  | if_ {c1 c2 t1 t2 e1 e2 : Expr} :
      ExprLocRel rm c1 c2 → ExprLocRel rm t1 t2 → ExprLocRel rm e1 e2 →
      ExprLocRel rm (.if_ c1 t1 e1) (.if_ c2 t2 e2)
  | while_ {c1 c2 b1 b2 : Expr} :
      ExprLocRel rm c1 c2 → ExprLocRel rm b1 b2 → ExprLocRel rm (.while_ c1 b1) (.while_ c2 b2)
  | join (isRec : Bool) (lbl : Ident) (ps : List Ident) {j1 j2 e1 e2 : Expr} :
      ExprLocRel rm j1 j2 → ExprLocRel rm e1 e2 →
      ExprLocRel rm (.join isRec lbl ps j1 e1) (.join isRec lbl ps j2 e2)
  | jump (lbl : Ident) {as1 as2 : List Expr} :
      ExprLocRelList rm as1 as2 → ExprLocRel rm (.jump lbl as1) (.jump lbl as2)
  | match_ {s1 s2 : Expr} {arms1 arms2 : List (Pat × Expr)} :
      ExprLocRel rm s1 s2 → ExprLocRelArms rm arms1 arms2 →
      ExprLocRel rm (.match_ s1 arms1) (.match_ s2 arms2)
  | makeData (adt : Ident) (tag : Nat) {es1 es2 : List Expr} :
      ExprLocRelList rm es1 es2 → ExprLocRel rm (.makeData adt tag es1) (.makeData adt tag es2)
  | getTag {e1 e2 : Expr} : ExprLocRel rm e1 e2 → ExprLocRel rm (.getTag e1) (.getTag e2)
  | cellNew {e1 e2 : Expr} : ExprLocRel rm e1 e2 → ExprLocRel rm (.cellNew e1) (.cellNew e2)
  | cellGet {e1 e2 : Expr} : ExprLocRel rm e1 e2 → ExprLocRel rm (.cellGet e1) (.cellGet e2)
  | cellSet {a1 a2 b1 b2 : Expr} :
      ExprLocRel rm a1 a2 → ExprLocRel rm b1 b2 → ExprLocRel rm (.cellSet a1 b1) (.cellSet a2 b2)
  | spawn {e1 e2 : Expr} : ExprLocRel rm e1 e2 → ExprLocRel rm (.spawn e1) (.spawn e2)
  | await {e1 e2 : Expr} : ExprLocRel rm e1 e2 → ExprLocRel rm (.await e1) (.await e2)
  | concPrim (op : ConcPrim) {as1 as2 : List Expr} :
      ExprLocRelList rm as1 as2 → ExprLocRel rm (.concPrim op as1) (.concPrim op as2)

inductive ExprLocRelList (rm : List (Loc × Loc)) : List Expr → List Expr → Prop where
  | nil : ExprLocRelList rm [] []
  | cons {a1 a2 : Expr} {r1 r2 : List Expr} :
      ExprLocRel rm a1 a2 → ExprLocRelList rm r1 r2 → ExprLocRelList rm (a1 :: r1) (a2 :: r2)

inductive ExprLocRelArms (rm : List (Loc × Loc)) : List (Pat × Expr) → List (Pat × Expr) → Prop where
  | nil : ExprLocRelArms rm [] []
  | cons (p : Pat) {b1 b2 : Expr} {r1 r2 : List (Pat × Expr)} :
      ExprLocRel rm b1 b2 → ExprLocRelArms rm r1 r2 →
      ExprLocRelArms rm ((p, b1) :: r1) ((p, b2) :: r2)
end

mutual
theorem exprLocRel_mono {rm1 rm2 : List (Loc × Loc)} (hsub : ∀ p ∈ rm1, p ∈ rm2) :
    ∀ {e1 e2 : Expr}, ExprLocRel rm1 e1 e2 → ExprLocRel rm2 e1 e2
  | _, _, .lit l => .lit l
  | _, _, .var x => .var x
  | _, _, .loc h => .loc (hsub _ h)
  | _, _, .taskRef tid => .taskRef tid
  | _, _, .syncRef k n => .syncRef k n
  | _, _, .trap t => .trap t
  | _, _, .tuple h => .tuple (exprLocRelList_mono hsub h)
  | _, _, .block h => .block (exprLocRelList_mono hsub h)
  | _, _, .lam m ps ret hb => .lam m ps ret (exprLocRel_mono hsub hb)
  | _, _, .apply hf ha => .apply (exprLocRel_mono hsub hf) (exprLocRelList_mono hsub ha)
  | _, _, .applyDir fn ha => .applyDir fn (exprLocRelList_mono hsub ha)
  | _, _, .bin op ha hb => .bin op (exprLocRel_mono hsub ha) (exprLocRel_mono hsub hb)
  | _, _, .un op ha => .un op (exprLocRel_mono hsub ha)
  | _, _, .let_ x ha hb => .let_ x (exprLocRel_mono hsub ha) (exprLocRel_mono hsub hb)
  | _, _, .if_ hc ht he => .if_ (exprLocRel_mono hsub hc) (exprLocRel_mono hsub ht) (exprLocRel_mono hsub he)
  | _, _, .while_ hc hb => .while_ (exprLocRel_mono hsub hc) (exprLocRel_mono hsub hb)
  | _, _, .join isRec lbl ps hj he => .join isRec lbl ps (exprLocRel_mono hsub hj) (exprLocRel_mono hsub he)
  | _, _, .jump lbl ha => .jump lbl (exprLocRelList_mono hsub ha)
  | _, _, .match_ hs ha => .match_ (exprLocRel_mono hsub hs) (exprLocRelArms_mono hsub ha)
  | _, _, .makeData adt tag h => .makeData adt tag (exprLocRelList_mono hsub h)
  | _, _, .getTag h => .getTag (exprLocRel_mono hsub h)
  | _, _, .cellNew h => .cellNew (exprLocRel_mono hsub h)
  | _, _, .cellGet h => .cellGet (exprLocRel_mono hsub h)
  | _, _, .cellSet ha hb => .cellSet (exprLocRel_mono hsub ha) (exprLocRel_mono hsub hb)
  | _, _, .spawn h => .spawn (exprLocRel_mono hsub h)
  | _, _, .await h => .await (exprLocRel_mono hsub h)
  | _, _, .concPrim op ha => .concPrim op (exprLocRelList_mono hsub ha)

theorem exprLocRelList_mono {rm1 rm2 : List (Loc × Loc)} (hsub : ∀ p ∈ rm1, p ∈ rm2) :
    ∀ {es1 es2 : List Expr}, ExprLocRelList rm1 es1 es2 → ExprLocRelList rm2 es1 es2
  | _, _, .nil => .nil
  | _, _, .cons ha hr => .cons (exprLocRel_mono hsub ha) (exprLocRelList_mono hsub hr)

theorem exprLocRelArms_mono {rm1 rm2 : List (Loc × Loc)} (hsub : ∀ p ∈ rm1, p ∈ rm2) :
    ∀ {as1 as2 : List (Pat × Expr)}, ExprLocRelArms rm1 as1 as2 → ExprLocRelArms rm2 as1 as2
  | _, _, .nil => .nil
  | _, _, .cons p hb hr => .cons p (exprLocRel_mono hsub hb) (exprLocRelArms_mono hsub hr)
end

mutual
theorem exprLocRel_swap {rm : List (Loc × Loc)} :
    ∀ {e1 e2 : Expr}, ExprLocRel rm e1 e2 → ExprLocRel (rm.map Prod.swap) e2 e1
  | _, _, .lit l => .lit l
  | _, _, .var x => .var x
  | _, _, .loc h => .loc (List.mem_map_of_mem (f := Prod.swap) h)
  | _, _, .taskRef tid => .taskRef tid
  | _, _, .syncRef k n => .syncRef k n
  | _, _, .trap t => .trap t
  | _, _, .tuple h => .tuple (exprLocRelList_swap h)
  | _, _, .block h => .block (exprLocRelList_swap h)
  | _, _, .lam m ps ret hb => .lam m ps ret (exprLocRel_swap hb)
  | _, _, .apply hf ha => .apply (exprLocRel_swap hf) (exprLocRelList_swap ha)
  | _, _, .applyDir fn ha => .applyDir fn (exprLocRelList_swap ha)
  | _, _, .bin op ha hb => .bin op (exprLocRel_swap ha) (exprLocRel_swap hb)
  | _, _, .un op ha => .un op (exprLocRel_swap ha)
  | _, _, .let_ x ha hb => .let_ x (exprLocRel_swap ha) (exprLocRel_swap hb)
  | _, _, .if_ hc ht he => .if_ (exprLocRel_swap hc) (exprLocRel_swap ht) (exprLocRel_swap he)
  | _, _, .while_ hc hb => .while_ (exprLocRel_swap hc) (exprLocRel_swap hb)
  | _, _, .join isRec lbl ps hj he => .join isRec lbl ps (exprLocRel_swap hj) (exprLocRel_swap he)
  | _, _, .jump lbl ha => .jump lbl (exprLocRelList_swap ha)
  | _, _, .match_ hs ha => .match_ (exprLocRel_swap hs) (exprLocRelArms_swap ha)
  | _, _, .makeData adt tag h => .makeData adt tag (exprLocRelList_swap h)
  | _, _, .getTag h => .getTag (exprLocRel_swap h)
  | _, _, .cellNew h => .cellNew (exprLocRel_swap h)
  | _, _, .cellGet h => .cellGet (exprLocRel_swap h)
  | _, _, .cellSet ha hb => .cellSet (exprLocRel_swap ha) (exprLocRel_swap hb)
  | _, _, .spawn h => .spawn (exprLocRel_swap h)
  | _, _, .await h => .await (exprLocRel_swap h)
  | _, _, .concPrim op ha => .concPrim op (exprLocRelList_swap ha)

theorem exprLocRelList_swap {rm : List (Loc × Loc)} :
    ∀ {es1 es2 : List Expr}, ExprLocRelList rm es1 es2 → ExprLocRelList (rm.map Prod.swap) es2 es1
  | _, _, .nil => .nil
  | _, _, .cons ha hr => .cons (exprLocRel_swap ha) (exprLocRelList_swap hr)

theorem exprLocRelArms_swap {rm : List (Loc × Loc)} :
    ∀ {as1 as2 : List (Pat × Expr)}, ExprLocRelArms rm as1 as2 → ExprLocRelArms (rm.map Prod.swap) as2 as1
  | _, _, .nil => .nil
  | _, _, .cons p hb hr => .cons p (exprLocRel_swap hb) (exprLocRelArms_swap hr)
end

mutual
theorem exprLocRel_self_of_locs {rm : List (Loc × Loc)} :
    ∀ e : Expr, (∀ l ∈ exprLocs e, (l, l) ∈ rm) → ExprLocRel rm e e
  | .lit l, _ => .lit l
  | .var x, _ => .var x
  | .loc l, hl => .loc (hl l (by simp [exprLocs]))
  | .taskRef tid, _ => .taskRef tid
  | .syncRef k n, _ => .syncRef k n
  | .trap t, _ => .trap t
  | .tuple es, hl => .tuple (exprLocRelList_self_of_locs es hl)
  | .block es, hl => .block (exprLocRelList_self_of_locs es hl)
  | .lam m ps ret b, hl => .lam m ps ret (exprLocRel_self_of_locs b hl)
  | .apply fn args, hl => by
    simp only [exprLocs] at hl
    exact .apply
      (exprLocRel_self_of_locs fn (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRelList_self_of_locs args (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .applyDir fn args, hl => .applyDir fn (exprLocRelList_self_of_locs args hl)
  | .bin op a b, hl => by
    simp only [exprLocs] at hl
    exact .bin op
      (exprLocRel_self_of_locs a (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRel_self_of_locs b (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .un op a, hl => .un op (exprLocRel_self_of_locs a hl)
  | .let_ x a b, hl => by
    simp only [exprLocs] at hl
    exact .let_ x
      (exprLocRel_self_of_locs a (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRel_self_of_locs b (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .if_ c t el, hl => by
    simp only [exprLocs] at hl
    exact .if_
      (exprLocRel_self_of_locs c (fun l h => hl l (by simp [List.mem_append, h])))
      (exprLocRel_self_of_locs t (fun l h => hl l (by simp [List.mem_append, h])))
      (exprLocRel_self_of_locs el (fun l h => hl l (by simp [List.mem_append, h])))
  | .while_ c b, hl => by
    simp only [exprLocs] at hl
    exact .while_
      (exprLocRel_self_of_locs c (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRel_self_of_locs b (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .join isRec lbl ps j e, hl => by
    simp only [exprLocs] at hl
    exact .join isRec lbl ps
      (exprLocRel_self_of_locs j (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRel_self_of_locs e (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .jump lbl args, hl => .jump lbl (exprLocRelList_self_of_locs args hl)
  | .match_ s arms, hl => by
    simp only [exprLocs] at hl
    exact .match_
      (exprLocRel_self_of_locs s (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRelArms_self_of_locs arms (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .makeData adt tag es, hl => .makeData adt tag (exprLocRelList_self_of_locs es hl)
  | .getTag a, hl => .getTag (exprLocRel_self_of_locs a hl)
  | .cellNew a, hl => .cellNew (exprLocRel_self_of_locs a hl)
  | .cellGet a, hl => .cellGet (exprLocRel_self_of_locs a hl)
  | .cellSet a b, hl => by
    simp only [exprLocs] at hl
    exact .cellSet
      (exprLocRel_self_of_locs a (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRel_self_of_locs b (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
  | .spawn a, hl => .spawn (exprLocRel_self_of_locs a hl)
  | .await a, hl => .await (exprLocRel_self_of_locs a hl)
  | .concPrim op args, hl => .concPrim op (exprLocRelList_self_of_locs args hl)

theorem exprLocRelList_self_of_locs {rm : List (Loc × Loc)} :
    ∀ es : List Expr, (∀ l ∈ exprLocsList es, (l, l) ∈ rm) → ExprLocRelList rm es es
  | [], _ => .nil
  | a :: r, hl => by
    simp only [exprLocsList] at hl
    exact .cons
      (exprLocRel_self_of_locs a (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRelList_self_of_locs r (fun l h => hl l (List.mem_append.mpr (Or.inr h))))

theorem exprLocRelArms_self_of_locs {rm : List (Loc × Loc)} :
    ∀ arms : List (Pat × Expr), (∀ l ∈ exprLocsArms arms, (l, l) ∈ rm) → ExprLocRelArms rm arms arms
  | [], _ => .nil
  | (pat, body) :: r, hl => by
    simp only [exprLocsArms] at hl
    exact .cons pat
      (exprLocRel_self_of_locs body (fun l h => hl l (List.mem_append.mpr (Or.inl h))))
      (exprLocRelArms_self_of_locs r (fun l h => hl l (List.mem_append.mpr (Or.inr h))))
end

mutual
theorem exprLocRel_isValue_iff {rm : List (Loc × Loc)} :
    ∀ {e1 e2 : Expr}, ExprLocRel rm e1 e2 → (IsValue e1 ↔ IsValue e2)
  | _, _, .lit l => Iff.rfl
  | _, _, .var x => by constructor <;> (intro h; cases h)
  | _, _, .loc _ => ⟨fun _ => .loc _, fun _ => .loc _⟩
  | _, _, .taskRef tid => ⟨fun _ => .taskRef tid, fun _ => .taskRef tid⟩
  | _, _, .syncRef k n => ⟨fun _ => .syncRef k n, fun _ => .syncRef k n⟩
  | _, _, .lam m ps ret _ => ⟨fun _ => .lam _ _ _ _, fun _ => .lam _ _ _ _⟩
  | _, _, .tuple h => by
    constructor
    · intro hv; cases hv with | tuple hvs => exact .tuple (exprLocRelList_isValue_mp h hvs)
    · intro hv; cases hv with | tuple hvs => exact .tuple (exprLocRelList_isValue_mpr h hvs)
  | _, _, .makeData adt tag h => by
    constructor
    · intro hv; cases hv with | makeData _ _ hvs => exact .makeData adt tag (exprLocRelList_isValue_mp h hvs)
    · intro hv; cases hv with | makeData _ _ hvs => exact .makeData adt tag (exprLocRelList_isValue_mpr h hvs)
  | _, _, .trap _ | _, _, .block _ | _, _, .apply _ _ | _, _, .applyDir _ _
  | _, _, .bin _ _ _ | _, _, .un _ _ | _, _, .let_ _ _ _ | _, _, .if_ _ _ _
  | _, _, .while_ _ _ | _, _, .join _ _ _ _ _ | _, _, .jump _ _ | _, _, .match_ _ _ | _, _, .getTag _
  | _, _, .cellNew _ | _, _, .cellGet _ | _, _, .cellSet _ _
  | _, _, .spawn _ | _, _, .await _ | _, _, .concPrim _ _ =>
    by constructor <;> (intro h; cases h)

theorem exprLocRelList_isValue_mp {rm : List (Loc × Loc)} :
    ∀ {es1 es2 : List Expr}, ExprLocRelList rm es1 es2 →
      (∀ e ∈ es1, IsValue e) → ∀ e ∈ es2, IsValue e
  | _, _, .nil, _ => fun _ m => by cases m
  | a1 :: r1, a2 :: r2, .cons ha hr, hvs => fun e he => by
    rcases List.mem_cons.mp he with hEq | he'
    · rw [hEq]
      exact (exprLocRel_isValue_iff ha).mp (hvs a1 (List.mem_cons_self ..))
    · exact exprLocRelList_isValue_mp hr (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) e he'

theorem exprLocRelList_isValue_mpr {rm : List (Loc × Loc)} :
    ∀ {es1 es2 : List Expr}, ExprLocRelList rm es1 es2 →
      (∀ e ∈ es2, IsValue e) → ∀ e ∈ es1, IsValue e
  | _, _, .nil, _ => fun _ m => by cases m
  | a1 :: r1, a2 :: r2, .cons ha hr, hvs => fun e he => by
    rcases List.mem_cons.mp he with hEq | he'
    · rw [hEq]
      exact (exprLocRel_isValue_iff ha).mpr (hvs a2 (List.mem_cons_self ..))
    · exact exprLocRelList_isValue_mpr hr (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) e he'
end

mutual
theorem exprLocRel_subst {rm : List (Loc × Loc)} (x : Ident) {v1 v2 : Expr}
    (hv : ExprLocRel rm v1 v2) :
    ∀ {e1 e2 : Expr}, ExprLocRel rm e1 e2 → ExprLocRel rm (subst x v1 e1) (subst x v2 e2)
  | _, _, .lit l => .lit l
  | _, _, .var y => by simp only [subst]; split <;> (first | exact hv | exact .var y)
  | _, _, .loc h => .loc h
  | _, _, .taskRef tid => .taskRef tid
  | _, _, .syncRef k n => .syncRef k n
  | _, _, .trap t => .trap t
  | _, _, .tuple h => .tuple (exprLocRelList_subst x hv h)
  | _, _, .block h => .block (exprLocRelList_subst x hv h)
  | _, _, .lam m ps ret hb => by
    simp only [subst]
    split <;> (first | exact .lam m ps ret hb | exact .lam m ps ret (exprLocRel_subst x hv hb))
  | _, _, .apply hf ha => .apply (exprLocRel_subst x hv hf) (exprLocRelList_subst x hv ha)
  | _, _, .applyDir fn ha => .applyDir fn (exprLocRelList_subst x hv ha)
  | _, _, .bin op ha hb => .bin op (exprLocRel_subst x hv ha) (exprLocRel_subst x hv hb)
  | _, _, .un op ha => .un op (exprLocRel_subst x hv ha)
  | _, _, .let_ y ha hb => by
    simp only [subst]
    split
    · exact .let_ y (exprLocRel_subst x hv ha) hb
    · exact .let_ y (exprLocRel_subst x hv ha) (exprLocRel_subst x hv hb)
  | _, _, .if_ hc ht he => .if_ (exprLocRel_subst x hv hc) (exprLocRel_subst x hv ht) (exprLocRel_subst x hv he)
  | _, _, .while_ hc hb => .while_ (exprLocRel_subst x hv hc) (exprLocRel_subst x hv hb)
  | _, _, .join isRec lbl ps hj he => by
    simp only [subst]
    split
    · exact .join isRec lbl ps hj (exprLocRel_subst x hv he)
    · exact .join isRec lbl ps (exprLocRel_subst x hv hj) (exprLocRel_subst x hv he)
  | _, _, .jump lbl ha => .jump lbl (exprLocRelList_subst x hv ha)
  | _, _, .match_ hs ha => .match_ (exprLocRel_subst x hv hs) (exprLocRelArms_subst x hv ha)
  | _, _, .makeData adt tag h => .makeData adt tag (exprLocRelList_subst x hv h)
  | _, _, .getTag h => .getTag (exprLocRel_subst x hv h)
  | _, _, .cellNew h => .cellNew (exprLocRel_subst x hv h)
  | _, _, .cellGet h => .cellGet (exprLocRel_subst x hv h)
  | _, _, .cellSet ha hb => .cellSet (exprLocRel_subst x hv ha) (exprLocRel_subst x hv hb)
  | _, _, .spawn h => .spawn (exprLocRel_subst x hv h)
  | _, _, .await h => .await (exprLocRel_subst x hv h)
  | _, _, .concPrim op ha => .concPrim op (exprLocRelList_subst x hv ha)

theorem exprLocRelList_subst {rm : List (Loc × Loc)} (x : Ident) {v1 v2 : Expr}
    (hv : ExprLocRel rm v1 v2) :
    ∀ {es1 es2 : List Expr}, ExprLocRelList rm es1 es2 →
      ExprLocRelList rm (substList x v1 es1) (substList x v2 es2)
  | _, _, .nil => .nil
  | _, _, .cons ha hr => .cons (exprLocRel_subst x hv ha) (exprLocRelList_subst x hv hr)

theorem exprLocRelArms_subst {rm : List (Loc × Loc)} (x : Ident) {v1 v2 : Expr}
    (hv : ExprLocRel rm v1 v2) :
    ∀ {as1 as2 : List (Pat × Expr)}, ExprLocRelArms rm as1 as2 →
      ExprLocRelArms rm (substArms x v1 as1) (substArms x v2 as2)
  | _, _, .nil => .nil
  | _, _, .cons p hb hr => by
    simp only [substArms]
    split
    · exact .cons p hb (exprLocRelArms_subst x hv hr)
    · exact .cons p (exprLocRel_subst x hv hb) (exprLocRelArms_subst x hv hr)
end

inductive EnvLocRel (rm : List (Loc × Loc)) : List (Ident × Expr) → List (Ident × Expr) → Prop where
  | nil : EnvLocRel rm [] []
  | cons {x : Ident} {v1 v2 : Expr} {r1 r2 : List (Ident × Expr)} :
      ExprLocRel rm v1 v2 → EnvLocRel rm r1 r2 → EnvLocRel rm ((x, v1) :: r1) ((x, v2) :: r2)

theorem envLocRel_append {rm : List (Loc × Loc)} :
    ∀ {a1 a2 b1 b2 : List (Ident × Expr)},
      EnvLocRel rm a1 a2 → EnvLocRel rm b1 b2 → EnvLocRel rm (a1 ++ b1) (a2 ++ b2)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons ha hr, hb => .cons ha (envLocRel_append hr hb)

theorem exprLocRel_substMany {rm : List (Loc × Loc)} :
    ∀ {ρ1 ρ2 : List (Ident × Expr)} {e1 e2 : Expr},
      EnvLocRel rm ρ1 ρ2 →
      ExprLocRel rm e1 e2 →
      ExprLocRel rm (substMany ρ1 e1) (substMany ρ2 e2)
  | _, _, e1, e2, .nil, he => he
  | _, _, e1, e2, .cons hv hr, he => by
    simp only [substMany]
    exact exprLocRel_substMany hr (exprLocRel_subst _ hv he)

mutual
theorem exprLocRel_matchPat {rm : List (Loc × Loc)} :
    ∀ (p : Pat) {v1 v2 : Expr}, ExprLocRel rm v1 v2 →
      (matchPat p v1 = none ∧ matchPat p v2 = none) ∨
      (∃ env1 env2, matchPat p v1 = some env1 ∧ matchPat p v2 = some env2 ∧
        EnvLocRel rm env1 env2)
  | .wild, _, _, _ => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | .var x, v1, v2, hr => Or.inr ⟨[(x, v1)], [(x, v2)], rfl, rfl, .cons hr .nil⟩
  | .lit l1, v1, v2, hr => by
    cases hr with
    | lit l2 =>
      by_cases heq : (l1 == l2) = true
      · exact Or.inr ⟨[], [], by simp [matchPat, heq], by simp [matchPat, heq], .nil⟩
      · exact Or.inl ⟨by simp [matchPat, heq], by simp [matchPat, heq]⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | .tuple ps, v1, v2, hr => by
    cases hr with
    | tuple hlist => exact exprLocRel_matchPats ps hlist
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | .ctor adt1 tag1 ps, v1, v2, hr => by
    cases hr with
    | makeData adt2 tag2 hlist =>
      by_cases heq : adt1 = adt2 ∧ tag1 = tag2
      · rcases heq with ⟨rfl, rfl⟩
        rcases exprLocRel_matchPats ps hlist with ⟨hn1, hn2⟩ | ⟨e1, e2, hs1, hs2, henv⟩
        · exact Or.inl ⟨by simp [matchPat, hn1], by simp [matchPat, hn2]⟩
        · exact Or.inr ⟨e1, e2, by simp [matchPat, hs1], by simp [matchPat, hs2], henv⟩
      · exact Or.inl ⟨by simp [matchPat, heq], by simp [matchPat, heq]⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩

theorem exprLocRel_matchPats {rm : List (Loc × Loc)} :
    ∀ (ps : List Pat) {vs1 vs2 : List Expr}, ExprLocRelList rm vs1 vs2 →
      (matchPats ps vs1 = none ∧ matchPats ps vs2 = none) ∨
      (∃ env1 env2, matchPats ps vs1 = some env1 ∧ matchPats ps vs2 = some env2 ∧
        EnvLocRel rm env1 env2)
  | [], [], _, .nil => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | _ :: _, [], _, .nil => Or.inl ⟨rfl, rfl⟩
  | [], _ :: _, _, .cons _ _ => Or.inl ⟨rfl, rfl⟩
  | p :: pr, v1 :: vr1, v2 :: vr2, .cons hv hr => by
    simp only [matchPats]
    rcases exprLocRel_matchPat p hv with ⟨hn1, hn2⟩ | ⟨e1, e2, hs1, hs2, henv⟩
    · simp [hn1, hn2]
    · rcases exprLocRel_matchPats pr hr with ⟨rn1, rn2⟩ | ⟨r1, r2, rs1, rs2, hrenv⟩
      · simp [hs1, hs2, rn1, rn2]
      · refine Or.inr ⟨e1 ++ r1, e2 ++ r2, by simp [hs1, rs1], by simp [hs2, rs2], ?_⟩
        exact envLocRel_append henv hrenv
end

theorem exprLocRel_firstTrap {rm : List (Loc × Loc)} :
    ∀ {es1 es2 : List Expr} {t : Trap},
      ExprLocRelList rm es1 es2 → ListFirstTrap es1 t → ListFirstTrap es2 t
  | _, _, _, .nil, htr => by cases htr
  | _, _, _, .cons ha hr, htr => by
    cases htr with
    | head _ _ => cases ha; exact .head _ _
    | tail hv htr' => exact .tail ((exprLocRel_isValue_iff ha).mp hv) (exprLocRel_firstTrap hr htr')

theorem exprLocRel_zipIdents {rm : List (Loc × Loc)} (ps : List Ident)
    {as1 as2 : List Expr} (ha : ExprLocRelList rm as1 as2) :
    EnvLocRel rm (ps.zip as1) (ps.zip as2) := by
  induction ps generalizing as1 as2 with
  | nil => cases ha <;> exact .nil
  | cons p pr ih =>
    cases ha with
    | nil => exact .nil
    | cons ha1 har => exact .cons ha1 (ih har)

theorem exprLocRel_zipParams {rm : List (Loc × Loc)} (ps : List (Ident × Ty))
    {as1 as2 : List Expr} (ha : ExprLocRelList rm as1 as2) :
    EnvLocRel rm (zipParams ps as1) (zipParams ps as2) := by
  induction ps generalizing as1 as2 with
  | nil => cases ha <;> simp [zipParams]; exact .nil; exact .nil
  | cons p pr ih =>
    cases ha with
    | nil => simp [zipParams]; exact .nil
    | cons ha1 har =>
      simp [zipParams]
      exact .cons ha1 (ih har)

theorem exprLocRelList_len {rm : List (Loc × Loc)} :
    ∀ {as1 as2 : List Expr}, ExprLocRelList rm as1 as2 → as1.length = as2.length
  | _, _, .nil => rfl
  | _, _, .cons _ hr => by simp [exprLocRelList_len hr]

/-- Heap relation between `σ1` and `σ2` indexed by partial bijection `rm`. -/
structure StoreLocRel (rm : List (Loc × Loc)) (σ1 σ2 : Store) : Prop where
  bij : LocMapBijective rm
  dom : ∀ p ∈ rm, p.1 < σ1.length ∧ p.2 < σ2.length
  vals : ∀ p ∈ rm, ∃ v1 v2, σ1[p.1]? = some v1 ∧ σ2[p.2]? = some v2 ∧ ExprLocRel rm v1 v2

theorem storeLocRel_swap {rm : List (Loc × Loc)} {σ1 σ2 : Store}
    (hsr : StoreLocRel rm σ1 σ2) : StoreLocRel (rm.map Prod.swap) σ2 σ1 := by
  refine ⟨locMapBijective_swap hsr.bij, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map, Prod.exists, Prod.swap] at hp
    rcases hp with ⟨a, b, hm, rfl⟩
    exact ⟨(hsr.dom _ hm).2, (hsr.dom _ hm).1⟩
  · intro p hp
    simp only [List.mem_map, Prod.exists, Prod.swap] at hp
    rcases hp with ⟨a, b, hm, rfl⟩
    rcases hsr.vals (a, b) hm with ⟨v1, v2, hg1, hg2, hrel⟩
    exact ⟨v2, v1, hg2, hg1, exprLocRel_swap hrel⟩

theorem storeLocRel_cellNew {rm : List (Loc × Loc)} {σ1 σ2 : Store} {v1 v2 : Expr}
    (hsr : StoreLocRel rm σ1 σ2) (hv : ExprLocRel rm v1 v2) :
    StoreLocRel ((σ1.length, σ2.length) :: rm) (σ1 ++ [v1]) (σ2 ++ [v2]) := by
  let rm' := (σ1.length, σ2.length) :: rm
  have hSub : ∀ p ∈ rm, p ∈ rm' := fun _ hp => List.mem_cons_of_mem _ hp
  refine ⟨locMapBijective_cons hsr.bij hsr.dom, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · have hd := hsr.dom p hp'
      exact ⟨by simp [Nat.lt_succ_of_lt hd.1], by simp [Nat.lt_succ_of_lt hd.2]⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨v1, v2, by simp, by simp, exprLocRel_mono hSub hv⟩
    · rcases hsr.vals p hp' with ⟨w1, w2, hg1, hg2, hrel⟩
      have hd := hsr.dom p hp'
      refine ⟨w1, w2, ?_, ?_, exprLocRel_mono hSub hrel⟩
      · rwa [List.getElem?_append_left hd.1]
      · rwa [List.getElem?_append_left hd.2]

theorem storeLocRel_cellSet {rm : List (Loc × Loc)} {σ1 σ2 : Store}
    {l1 l2 : Loc} {v1 v2 : Expr}
    (hsr : StoreLocRel rm σ1 σ2) (hl : (l1, l2) ∈ rm) (hv : ExprLocRel rm v1 v2) :
    StoreLocRel rm (σ1.set l1 v1) (σ2.set l2 v2) := by
  refine ⟨hsr.bij, ?_, ?_⟩
  · intro p hp; simpa using hsr.dom p hp
  · intro p hp
    rcases p with ⟨k1, k2⟩
    have hdl := hsr.dom (l1, l2) hl
    by_cases hk1 : k1 = l1
    · have hk2 : k2 = l2 := (hsr.bij k1 k2 l1 l2 hp hl).mp hk1
      subst hk1; subst hk2
      exact ⟨v1, v2, by simp [hdl.1], by simp [hdl.2], hv⟩
    · have hk2 : k2 ≠ l2 := fun hEq => hk1 ((hsr.bij k1 k2 l1 l2 hp hl).mpr hEq)
      rcases hsr.vals (k1, k2) hp with ⟨w1, w2, hg1, hg2, hrel⟩
      exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hk1), hg1],
        by rw [List.getElem?_set_ne (Ne.symm hk2), hg2], hrel⟩

mutual
theorem step_locRel_forward {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ) :
    ∀ {rm : List (Loc × Loc)} {σ1 σ2 : Store} {e1 e2 e1' : Expr} {σ1' : Store},
      StoreLocRel rm σ1 σ2 → ExprLocRel rm e1 e2 →
      Step Δ Φ emptyPool e1 σ1 e1' σ1' .none →
      ∃ rm' σ2' e2', (∀ p ∈ rm, p ∈ rm') ∧ StoreLocRel rm' σ1' σ2' ∧ ExprLocRel rm' e1' e2' ∧
        Step Δ Φ emptyPool e2 σ2 e2' σ2' .none
  | rm, σ1, σ2, _, _, e1', σ1', hsr, her, hs => by
    cases hs with
    | tupleStep hsl =>
      cases her with | tuple hr =>
        rcases stepList_locRel_forward hΦ hsr hr hsl with ⟨rm', σ2', es2', hsub, hsr', hr', hsl2⟩
        exact ⟨rm', σ2', .tuple es2', hsub, hsr', .tuple hr', .tupleStep hsl2⟩
    | tupleTrap htr =>
      cases her with | tuple hr =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .tupleTrap (exprLocRel_firstTrap hr htr)⟩
    | blockEmpty =>
      cases her with | block hr => cases hr; exact ⟨rm, σ2, .lit .unit, fun _ h => h, hsr, .lit _, .blockEmpty⟩
    | blockSingle =>
      cases her with | block hr =>
        cases hr with | cons ha hr' => cases hr'; exact ⟨rm, σ2, _, fun _ h => h, hsr, ha, .blockSingle⟩
    | blockConsStep hs1 =>
      cases her with | block hr =>
        cases hr with | cons ha hr' => cases hr' with | cons hb hc =>
          rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
          exact ⟨rm', σ2', .block (ea' :: _ :: _), hsub, hsr',
            .block (.cons ha' (.cons (exprLocRel_mono hsub hb) (exprLocRelList_mono hsub hc))),
            .blockConsStep hs2⟩
    | blockConsVal hv1 =>
      cases her with | block hr =>
        cases hr with | cons ha hr' => cases hr' with | cons hb hc =>
          exact ⟨rm, σ2, .block (_ :: _), fun _ h => h, hsr, .block (.cons hb hc),
            .blockConsVal ((exprLocRel_isValue_iff ha).mp hv1)⟩
    | blockConsTrap =>
      cases her with | block hr =>
        cases hr with | cons ha hr' => cases hr' with | cons _ _ =>
          cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .blockConsTrap⟩
    | applyFn hs1 =>
      cases her with | apply hf ha =>
        rcases step_locRel_forward hΦ hsr hf hs1 with ⟨rm', σ2', f2', hsub, hsr', hf', hs2⟩
        exact ⟨rm', σ2', .apply f2' _, hsub, hsr', .apply hf' (exprLocRelList_mono hsub ha), .applyFn hs2⟩
    | applyFnTrap =>
      cases her with | apply hf ha =>
        cases hf; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .applyFnTrap⟩
    | applyArgs hfn hsl =>
      cases her with | apply hf ha =>
        rcases stepList_locRel_forward hΦ hsr ha hsl with ⟨rm', σ2', as2', hsub, hsr', ha', hsl2⟩
        exact ⟨rm', σ2', .apply _ as2', hsub, hsr', .apply (exprLocRel_mono hsub hf) ha',
          .applyArgs ((exprLocRel_isValue_iff hf).mp hfn) hsl2⟩
    | applyArgsTrap hfn htr =>
      cases her with | apply hf ha =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _,
          .applyArgsTrap ((exprLocRel_isValue_iff hf).mp hfn) (exprLocRel_firstTrap ha htr)⟩
    | applyBeta hvals hlen =>
      cases her with | apply hf ha =>
        cases hf with | lam _ _ _ hb =>
          exact ⟨rm, σ2, _, fun _ h => h, hsr,
            exprLocRel_substMany (exprLocRel_zipParams _ ha) hb,
            .applyBeta (exprLocRelList_isValue_mp ha hvals) (by rw [← exprLocRelList_len ha, hlen])⟩
    | applyDirArgs hsl =>
      cases her with | applyDir _ ha =>
        rcases stepList_locRel_forward hΦ hsr ha hsl with ⟨rm', σ2', as2', hsub, hsr', ha', hsl2⟩
        exact ⟨rm', σ2', .applyDir _ as2', hsub, hsr', .applyDir _ ha', .applyDirArgs hsl2⟩
    | applyDirTrap htr =>
      cases her with | applyDir _ ha =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .applyDirTrap (exprLocRel_firstTrap ha htr)⟩
    | applyDirBeta hfd hvals hlen =>
      cases her with | applyDir _ ha =>
        have hBodyRel : ExprLocRel rm _ _ := exprLocRel_self_of_locs _ (fun l hl => by
          have h0 := storeFreeExpr_exprLocs _ (hΦ _ _ hfd)
          rw [h0] at hl; cases hl)
        exact ⟨rm, σ2, _, fun _ h => h, hsr,
          exprLocRel_substMany (exprLocRel_zipParams _ ha) hBodyRel,
          .applyDirBeta hfd (exprLocRelList_isValue_mp ha hvals) (by rw [← exprLocRelList_len ha, hlen])⟩
    | unStep hs1 =>
      cases her with | un _ ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .un _ ea', hsub, hsr', .un _ ha', .unStep hs2⟩
    | unTrap =>
      cases her with | un _ ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .unTrap⟩
    | unVal hv =>
      cases her with | un _ ha => cases ha; exact ⟨rm, σ2, _, fun _ h => h, hsr, .lit _, .unVal hv⟩
    | binLeft hs1 =>
      cases her with | bin _ ha hb =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .bin _ ea' _, hsub, hsr', .bin _ ha' (exprLocRel_mono hsub hb), .binLeft hs2⟩
    | binLeftTrap =>
      cases her with | bin _ ha hb => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .binLeftTrap⟩
    | binAndFalse =>
      cases her with | bin _ ha hb => cases ha; exact ⟨rm, σ2, .lit (.bool false), fun _ h => h, hsr, .lit _, .binAndFalse⟩
    | binAndTrue =>
      cases her with | bin _ ha hb => cases ha; exact ⟨rm, σ2, _, fun _ h => h, hsr, hb, .binAndTrue⟩
    | binOrTrue =>
      cases her with | bin _ ha hb => cases ha; exact ⟨rm, σ2, .lit (.bool true), fun _ h => h, hsr, .lit _, .binOrTrue⟩
    | binOrFalse =>
      cases her with | bin _ ha hb => cases ha; exact ⟨rm, σ2, _, fun _ h => h, hsr, hb, .binOrFalse⟩
    | binRight hna hno hv1 hs2 =>
      cases her with | bin _ ha hb =>
        rcases step_locRel_forward hΦ hsr hb hs2 with ⟨rm', σ2', eb', hsub, hsr', hb', hs2'⟩
        exact ⟨rm', σ2', .bin _ _ eb', hsub, hsr', .bin _ (exprLocRel_mono hsub ha) hb',
          .binRight hna hno ((exprLocRel_isValue_iff ha).mp hv1) hs2'⟩
    | binRightTrap hna hno hv1 =>
      cases her with | bin _ ha hb =>
        cases hb; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _,
          .binRightTrap hna hno ((exprLocRel_isValue_iff ha).mp hv1)⟩
    | binVal hv =>
      cases her with | bin _ ha hb => cases ha; cases hb; exact ⟨rm, σ2, _, fun _ h => h, hsr, .lit _, .binVal hv⟩
    | binTrap htr =>
      cases her with | bin _ ha hb => cases ha; cases hb; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .binTrap htr⟩
    | letStep hs1 =>
      cases her with | let_ _ ha hb =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .let_ _ ea' _, hsub, hsr', .let_ _ ha' (exprLocRel_mono hsub hb), .letStep hs2⟩
    | letTrap =>
      cases her with | let_ _ ha hb => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .letTrap⟩
    | letVal hv1 =>
      cases her with | let_ _ ha hb =>
        exact ⟨rm, σ2, _, fun _ h => h, hsr, exprLocRel_subst _ ha hb, .letVal ((exprLocRel_isValue_iff ha).mp hv1)⟩
    | ifStep hs1 =>
      cases her with | if_ hc ht he =>
        rcases step_locRel_forward hΦ hsr hc hs1 with ⟨rm', σ2', c2', hsub, hsr', hc', hs2⟩
        exact ⟨rm', σ2', .if_ c2' _ _, hsub, hsr',
          .if_ hc' (exprLocRel_mono hsub ht) (exprLocRel_mono hsub he), .ifStep hs2⟩
    | ifTrap => cases her with | if_ hc _ _ => cases hc; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .ifTrap⟩
    | ifTrue => cases her with | if_ hc ht _ => cases hc; exact ⟨rm, σ2, _, fun _ h => h, hsr, ht, .ifTrue⟩
    | ifFalse => cases her with | if_ hc _ he => cases hc; exact ⟨rm, σ2, _, fun _ h => h, hsr, he, .ifFalse⟩
    | whileUnfold =>
      cases her with | while_ hc hb =>
        exact ⟨rm, σ2, _, fun _ h => h, hsr,
          .if_ hc (.block (.cons hb (.cons (.while_ hc hb) .nil))) (.lit .unit), .whileUnfold⟩
    | jumpArgs hsl =>
      cases her with | jump _ ha =>
        rcases stepList_locRel_forward hΦ hsr ha hsl with ⟨rm', σ2', as2', hsub, hsr', ha', hsl2⟩
        exact ⟨rm', σ2', .jump _ as2', hsub, hsr', .jump _ ha', .jumpArgs hsl2⟩
    | jumpTrap htr =>
      cases her with | jump _ ha =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .jumpTrap (exprLocRel_firstTrap ha htr)⟩
    | joinStep hs1 =>
      cases her with | join _ _ _ hj he =>
        rcases step_locRel_forward hΦ hsr he hs1 with ⟨rm', σ2', e2', hsub, hsr', he', hs2⟩
        exact ⟨rm', σ2', .join _ _ _ _ e2', hsub, hsr',
          .join _ _ _ (exprLocRel_mono hsub hj) he', .joinStep hs2⟩
    | joinVal hv =>
      cases her with | join _ _ _ _ he =>
        exact ⟨rm, σ2, _, fun _ h => h, hsr, he, .joinVal ((exprLocRel_isValue_iff he).mp hv)⟩
    | joinTrap =>
      cases her with | join _ _ _ _ he =>
        cases he; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .joinTrap⟩
    | joinJumpHitNonRec hvals hlen =>
      cases her with | join _ _ _ hj he =>
        cases he with | jump _ ha =>
          exact ⟨rm, σ2, _, fun _ h => h, hsr,
            exprLocRel_substMany (exprLocRel_zipIdents _ ha) hj,
            .joinJumpHitNonRec (exprLocRelList_isValue_mp ha hvals) (by rw [← exprLocRelList_len ha, hlen])⟩
    | joinJumpHitRec hvals hlen =>
      cases her with | join _ _ _ hj he =>
        cases he with | jump _ ha =>
          exact ⟨rm, σ2, _, fun _ h => h, hsr,
            .join true _ _ hj (exprLocRel_substMany (exprLocRel_zipIdents _ ha) hj),
            .joinJumpHitRec (exprLocRelList_isValue_mp ha hvals) (by rw [← exprLocRelList_len ha, hlen])⟩
    | joinJumpMiss hne hvals =>
      cases her with | join _ _ _ _ he =>
        cases he with | jump _ ha =>
          exact ⟨rm, σ2, .jump _ _, fun _ h => h, hsr, .jump _ ha,
            .joinJumpMiss hne (exprLocRelList_isValue_mp ha hvals)⟩
    | matchScrut hs1 =>
      cases her with | match_ hs ha =>
        rcases step_locRel_forward hΦ hsr hs hs1 with ⟨rm', σ2', s2', hsub, hsr', hs', hs2⟩
        exact ⟨rm', σ2', .match_ s2' _, hsub, hsr', .match_ hs' (exprLocRelArms_mono hsub ha), .matchScrut hs2⟩
    | matchScrutTrap => cases her with | match_ hs _ => cases hs; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .matchScrutTrap⟩
    | matchEmpty hv =>
      cases her with | match_ hs ha => cases ha; exact ⟨rm, σ2, .trap .matchFailure, fun _ h => h, hsr, .trap _,
        .matchEmpty ((exprLocRel_isValue_iff hs).mp hv)⟩
    | matchHit hv hm =>
      cases her with | match_ hs ha =>
        cases ha with | cons _ hb hr =>
          rcases exprLocRel_matchPat _ hs with ⟨hnone, _⟩ | ⟨env1, env2, he1, he2, henv⟩
          · rw [hnone] at hm; cases hm
          · rw [hm] at he1; injection he1 with hEq; subst hEq
            exact ⟨rm, σ2, _, fun _ h => h, hsr, exprLocRel_substMany henv hb,
              .matchHit ((exprLocRel_isValue_iff hs).mp hv) he2⟩
    | matchMiss hv hm =>
      cases her with | match_ hs ha =>
        cases ha with | cons _ hb hr =>
          rcases exprLocRel_matchPat _ hs with ⟨_, hnone2⟩ | ⟨env1, env2, he1, _, _⟩
          · exact ⟨rm, σ2, .match_ _ _, fun _ h => h, hsr, .match_ hs hr,
              .matchMiss ((exprLocRel_isValue_iff hs).mp hv) hnone2⟩
          · rw [hm] at he1; cases he1
    | makeDataStep hsl =>
      cases her with | makeData _ _ hr =>
        rcases stepList_locRel_forward hΦ hsr hr hsl with ⟨rm', σ2', es2', hsub, hsr', hr', hsl2⟩
        exact ⟨rm', σ2', .makeData _ _ es2', hsub, hsr', .makeData _ _ hr', .makeDataStep hsl2⟩
    | makeDataTrap htr =>
      cases her with | makeData _ _ hr =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .makeDataTrap (exprLocRel_firstTrap hr htr)⟩
    | getTagStep hs1 =>
      cases her with | getTag ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .getTag ea', hsub, hsr', .getTag ha', .getTagStep hs2⟩
    | getTagTrap => cases her with | getTag ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .getTagTrap⟩
    | getTagVal hvs =>
      cases her with | getTag ha =>
        cases ha with | makeData _ _ hr =>
          exact ⟨rm, σ2, _, fun _ h => h, hsr, .lit _, .getTagVal (exprLocRelList_isValue_mp hr hvs)⟩
    | cellNewStep hs1 =>
      cases her with | cellNew ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .cellNew ea', hsub, hsr', .cellNew ha', .cellNewStep hs2⟩
    | cellNewTrap => cases her with | cellNew ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .cellNewTrap⟩
    | cellNewVal hv =>
      cases her with | cellNew ha =>
        let rm' := (σ1.length, σ2.length) :: rm
        exact ⟨rm', σ2 ++ [_], .loc σ2.length, fun _ h => List.mem_cons_of_mem _ h,
          storeLocRel_cellNew hsr ha, .loc (List.mem_cons_self ..),
          .cellNewVal ((exprLocRel_isValue_iff ha).mp hv)⟩
    | cellGetStep hs1 =>
      cases her with | cellGet ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .cellGet ea', hsub, hsr', .cellGet ha', .cellGetStep hs2⟩
    | cellGetTrap => cases her with | cellGet ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .cellGetTrap⟩
    | cellGetVal hget =>
      cases her with | cellGet ha =>
        cases ha with | loc hloc =>
          rcases hsr.vals _ hloc with ⟨w1, w2, hg1, hg2, hrel⟩
          rw [hget] at hg1; injection hg1 with hEq; subst hEq
          exact ⟨rm, σ2, w2, fun _ h => h, hsr, hrel, .cellGetVal hg2⟩
    | cellSetLeft hs1 =>
      cases her with | cellSet ha hb =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .cellSet ea' _, hsub, hsr', .cellSet ha' (exprLocRel_mono hsub hb), .cellSetLeft hs2⟩
    | cellSetLeftTrap => cases her with | cellSet ha _ => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .cellSetLeftTrap⟩
    | cellSetRight hv1 hs2 =>
      cases her with | cellSet ha hb =>
        rcases step_locRel_forward hΦ hsr hb hs2 with ⟨rm', σ2', eb', hsub, hsr', hb', hs2'⟩
        exact ⟨rm', σ2', .cellSet _ eb', hsub, hsr', .cellSet (exprLocRel_mono hsub ha) hb',
          .cellSetRight ((exprLocRel_isValue_iff ha).mp hv1) hs2'⟩
    | cellSetRightTrap hv1 =>
      cases her with | cellSet ha hb =>
        cases hb; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .cellSetRightTrap ((exprLocRel_isValue_iff ha).mp hv1)⟩
    | cellSetVal hl hv =>
      cases her with | cellSet ha hb =>
        cases ha with | loc hloc =>
          have hdom := hsr.dom _ hloc
          exact ⟨rm, σ2.set _ _, .lit .unit, fun _ h => h, storeLocRel_cellSet hsr hloc hb, .lit _,
            .cellSetVal hdom.2 ((exprLocRel_isValue_iff hb).mp hv)⟩
    | spawnStep hs1 =>
      cases her with | spawn ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .spawn ea', hsub, hsr', .spawn ha', .spawnStep hs2⟩
    | spawnTrap => cases her with | spawn ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .spawnTrap⟩
    | awaitStep hs1 =>
      cases her with | await ha =>
        rcases step_locRel_forward hΦ hsr ha hs1 with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', .await ea', hsub, hsr', .await ha', .awaitStep hs2⟩
    | awaitTrap => cases her with | await ha => cases ha; exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .awaitTrap⟩
    | awaitVal h _ | awaitTaskTrap h => simp [emptyPool] at h
    | concPrimArgs hsl =>
      cases her with | concPrim _ ha =>
        rcases stepList_locRel_forward hΦ hsr ha hsl with ⟨rm', σ2', as2', hsub, hsr', ha', hsl2⟩
        exact ⟨rm', σ2', .concPrim _ as2', hsub, hsr', .concPrim _ ha', .concPrimArgs hsl2⟩
    | concPrimTrap htr =>
      cases her with | concPrim _ ha =>
        exact ⟨rm, σ2, .trap _, fun _ h => h, hsr, .trap _, .concPrimTrap (exprLocRel_firstTrap ha htr)⟩
    | concPrimVal hcp => exact False.elim (stepConcPrim_emptyPool_none_false hcp)

theorem stepList_locRel_forward {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ) :
    ∀ {rm : List (Loc × Loc)} {σ1 σ2 : Store} {es1 es2 es1' : List Expr} {σ1' : Store},
      StoreLocRel rm σ1 σ2 → ExprLocRelList rm es1 es2 →
      StepList Δ Φ emptyPool es1 σ1 es1' σ1' .none →
      ∃ rm' σ2' es2', (∀ p ∈ rm, p ∈ rm') ∧ StoreLocRel rm' σ1' σ2' ∧ ExprLocRelList rm' es1' es2' ∧
        StepList Δ Φ emptyPool es2 σ2 es2' σ2' .none
  | rm, σ1, σ2, _, _, es1', σ1', hsr, her, hsl => by
    cases hsl with
    | head hs =>
      cases her with | cons ha hr =>
        rcases step_locRel_forward hΦ hsr ha hs with ⟨rm', σ2', ea', hsub, hsr', ha', hs2⟩
        exact ⟨rm', σ2', ea' :: _, hsub, hsr', .cons ha' (exprLocRelList_mono hsub hr), .head hs2⟩
    | tail hv hsl' =>
      cases her with | cons ha hr =>
        rcases stepList_locRel_forward hΦ hsr hr hsl' with ⟨rm', σ2', er', hsub, hsr', hr', hsl2⟩
        exact ⟨rm', σ2', _ :: er', hsub, hsr', .cons (exprLocRel_mono hsub ha) hr',
          .tail ((exprLocRel_isValue_iff ha).mp hv) hsl2⟩
end

theorem steps_locRel_forward {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ)
    {rm : List (Loc × Loc)} {σ1 σ2 σ1' : Store} {e1 e2 out : Expr}
    (hsr : StoreLocRel rm σ1 σ2) (her : ExprLocRel rm e1 e2)
    (hsteps : Steps Δ Φ e1 σ1 out σ1') :
    ∃ rm' σ2' out2, StoreLocRel rm' σ1' σ2' ∧ ExprLocRel rm' out out2 ∧ Steps Δ Φ e2 σ2 out2 σ2' := by
  induction hsteps generalizing rm σ2 e2 with
  | refl => exact ⟨rm, σ2, e2, hsr, her, .refl _ _⟩
  | trans hs hrest ih =>
    rcases step_locRel_forward hΦ hsr her hs with ⟨rm1, σ2_1, e2_1, _, hsr1, her1, hs2⟩
    rcases ih hsr1 her1 with ⟨rm', σ2', out2, hsr', her', hrest2⟩
    exact ⟨rm', σ2', out2, hsr', her', .trans hs2 hrest2⟩

/-- **Model-Level Exclusive Local ADT In-Place Reuse / FBIP Soundness (`fbip_exclusive_reuse_sound`, modeled after `src/core/reuse.sdr`)**:
    Given explicit semantic non-aliasing hypotheses (`deadLoc < σ.length`,
    `hStoreWf`, `hNewLocs`, `hContLocs`, and `"_" ∉ freeVars kBody`),
    overwriting `deadLoc` in place via `cellSet (.loc deadLoc) newVal` is
    bisimilar modulo `rm` to allocating fresh `cellNew newVal`, reaching the
    exact same primitive literal `.lit c` or runtime trap `.trap t`.
    Note: this models the semantic reuse equivalence given non-aliasing; it
    does not prove that `analyzeFnReuse` in `src/core/reuse.sdr` establishes
    these ownership, escape, and layout preconditions on compiler IR. -/
theorem fbip_exclusive_reuse_sound {Δ : AdtEnv} {Φ : FunEnv} (hΦ : StoreFreeFunEnv Φ)
    {σ : Store} {deadLoc : Loc} {newVal kBody : Expr}
    (hdl : deadLoc < σ.length)
    (hNewVal : IsValue newVal)
    (hStoreWf : ∀ i (hi : i < σ.length), i ≠ deadLoc → ∀ l ∈ exprLocs σ[i], l < σ.length ∧ l ≠ deadLoc)
    (hNewLocs : ∀ l ∈ exprLocs newVal, l < σ.length ∧ l ≠ deadLoc)
    (hContLocs : ∀ l ∈ exprLocs kBody, l < σ.length ∧ l ≠ deadLoc)
    (hWild : "_" ∉ freeVars kBody)
    {out : Expr} (hPrim : (∃ l, out = .lit l) ∨ (∃ t, out = .trap t)) :
    (∃ σ1', Steps Δ Φ (.let_ "_" (.cellSet (.loc deadLoc) newVal) (.let_ "x" (.loc deadLoc) kBody)) σ out σ1') ↔
    (∃ σ2', Steps Δ Φ (.let_ "x" (.cellNew newVal) kBody) σ out σ2') := by
  let rm0 : List (Loc × Loc) :=
    (deadLoc, σ.length) :: ((List.range σ.length).filter (fun i => decide (i ≠ deadLoc))).map (fun i => (i, i))
  have hMemId : ∀ l, l < σ.length → l ≠ deadLoc → (l, l) ∈ rm0 := by
    intro l hlt hne
    refine List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun i => (i, i)) ?_)
    simp [List.mem_filter, List.mem_range, hlt, hne]
  have hBij0 : LocMapBijective rm0 := by
    intro a1 b1 a2 b2 h1 h2
    simp only [rm0, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨k1, ⟨hk1lt, hk1ne⟩, rfl, rfl⟩ <;>
    rcases h2 with ⟨hEqA, hEqB⟩ | ⟨k2, ⟨hk2lt, hk2ne⟩, hEqA, hEqB⟩
    · simp [hEqA, hEqB]
    · subst hEqA; subst hEqB
      exact ⟨fun h => False.elim (hk2ne h.symm), fun h => False.elim (Nat.lt_irrefl σ.length (h ▸ hk2lt))⟩
    · subst hEqA; subst hEqB
      exact ⟨fun h => False.elim (hk1ne h), fun h => False.elim (Nat.lt_irrefl σ.length (h.symm ▸ hk1lt))⟩
    · subst hEqA; subst hEqB; exact Iff.rfl
  let σ1 := σ.set deadLoc newVal
  let σ2 := σ ++ [newVal]
  have hDom0 : ∀ p ∈ rm0, p.1 < σ1.length ∧ p.2 < σ2.length := by
    intro p hp
    simp only [rm0, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    rcases hp with rfl | ⟨k, ⟨hklt, _⟩, rfl⟩
    · exact ⟨by simpa [σ1] using hdl, by simp [σ2]⟩
    · exact ⟨by simpa [σ1] using hklt, by simp [σ2, Nat.lt_succ_of_lt hklt]⟩
  have hNewRel0 : ExprLocRel rm0 newVal newVal :=
    exprLocRel_self_of_locs newVal (fun l hl => hMemId l (hNewLocs l hl).1 (hNewLocs l hl).2)
  have hStore0 : StoreLocRel rm0 σ1 σ2 := by
    refine ⟨hBij0, hDom0, ?_⟩
    intro p hp
    simp only [rm0, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    rcases hp with rfl | ⟨k, ⟨hklt, hkne⟩, rfl⟩
    · exact ⟨newVal, newVal, by simp [σ1, hdl], by simp [σ2], hNewRel0⟩
    · refine ⟨σ[k], σ[k], ?_, ?_, ?_⟩
      · have hGet : (σ.set deadLoc newVal)[k]? = σ[k]? := List.getElem?_set_ne (Ne.symm hkne)
        rw [show σ1[k]? = (σ.set deadLoc newVal)[k]? from rfl, hGet, List.getElem?_eq_getElem hklt]
      · simp [σ2, List.getElem?_append_left hklt]
      · exact exprLocRel_self_of_locs σ[k] (fun l hl =>
          hMemId l (hStoreWf k hklt hkne l hl).1 (hStoreWf k hklt hkne l hl).2)
  have hkBodyRel0 : ExprLocRel rm0 kBody kBody :=
    exprLocRel_self_of_locs kBody (fun l hl => hMemId l (hContLocs l hl).1 (hContLocs l hl).2)
  have hExprRel : ExprLocRel rm0 (subst "x" (.loc deadLoc) kBody) (subst "x" (.loc σ.length) kBody) :=
    exprLocRel_subst "x" (.loc (List.mem_cons_self ..)) hkBodyRel0
  have houtTerm : IsTerminal out := by rcases hPrim with ⟨l, rfl⟩ | ⟨t, rfl⟩ <;> (first | exact Or.inl (.lit _) | exact Or.inr ⟨_, rfl⟩)
  have hkSub : subst "_" (.lit .unit) kBody = kBody := subst_not_mem_freeVars kBody hWild
  have hPref1 : Steps Δ Φ (.let_ "_" (.cellSet (.loc deadLoc) newVal) (.let_ "x" (.loc deadLoc) kBody)) σ
      (subst "x" (.loc deadLoc) kBody) σ1 := by
    refine .trans (.letStep (.cellSetVal hdl hNewVal)) ?_
    refine .trans (.letVal (.lit .unit)) ?_
    simp [subst, hkSub]
    exact .single (.letVal (.loc _))
  have hPref2 : Steps Δ Φ (.let_ "x" (.cellNew newVal) kBody) σ (subst "x" (.loc σ.length) kBody) σ2 :=
    .trans (.letStep (.cellNewVal hNewVal)) (.single (.letVal (.loc _)))
  constructor
  · rintro ⟨σ1', hs1⟩
    have hBody1 : Steps Δ Φ (subst "x" (.loc deadLoc) kBody) σ1 out σ1' := by
      rw [steps_let_terminal_iff houtTerm] at hs1
      rcases hs1 with ⟨tr, htr, hbad⟩ | ⟨v1, σa, hv1, hsSet, hrest⟩
      · cases hbad with
        | trans hsa hrb =>
          cases hsa with
          | cellSetLeft hl => cases hl
          | cellSetRight _ hr => exact False.elim (isValue_no_step hNewVal hr)
          | cellSetRightTrap _ => exact False.elim (isValue_ne_trap hNewVal _ rfl)
          | cellSetVal _ _ =>
            rcases steps_of_isTerminal (Or.inl (.lit .unit)) hrb with ⟨hEq, _⟩
            cases hEq
      · rcases steps_terminal_det hsSet (Or.inl hv1) (.single (.cellSetVal hdl hNewVal)) (Or.inl (.lit .unit)) with ⟨hEqV, hEqS⟩
        subst hEqV; subst hEqS
        simp [subst, hkSub] at hrest
        rw [steps_let_terminal_iff houtTerm] at hrest
        rcases hrest with ⟨tr, _, hbad⟩ | ⟨v2, σb, hv2, hloc, hk⟩
        · exact False.elim (isValue_ne_trap (.loc deadLoc) tr (steps_of_isTerminal (Or.inl (.loc _)) hbad).1.symm)
        · rcases steps_of_isTerminal (Or.inl (.loc _)) hloc with ⟨hEqV2, hEqS2⟩
          subst hEqV2; subst hEqS2
          exact hk
    rcases steps_locRel_forward hΦ hStore0 hExprRel hBody1 with ⟨_, σ2', out2, _, hOutRel, hBody2⟩
    have hOutEq : out2 = out := by
      rcases hPrim with ⟨l, rfl⟩ | ⟨t, rfl⟩ <;> cases hOutRel <;> rfl
    subst hOutEq
    exact ⟨σ2', Steps.append hPref2 hBody2⟩
  · rintro ⟨σ2', hs2⟩
    have hBody2 : Steps Δ Φ (subst "x" (.loc σ.length) kBody) σ2 out σ2' := by
      rw [steps_let_terminal_iff houtTerm] at hs2
      rcases hs2 with ⟨tr, _, hbad⟩ | ⟨v1, σa, hv1, hsNew, hk⟩
      · cases hbad with
        | trans hna hrb =>
          cases hna with
          | cellNewStep hs => exact False.elim (isValue_no_step hNewVal hs)
          | cellNewTrap => exact False.elim (isValue_ne_trap hNewVal _ rfl)
          | cellNewVal _ =>
            rcases steps_of_isTerminal (Or.inl (.loc _)) hrb with ⟨hEq, _⟩
            cases hEq
      · rcases steps_terminal_det hsNew (Or.inl hv1) (.single (.cellNewVal hNewVal)) (Or.inl (.loc _)) with ⟨hEqV, hEqS⟩
        subst hEqV; subst hEqS
        exact hk
    rcases steps_locRel_forward hΦ (storeLocRel_swap hStore0) (exprLocRel_swap hExprRel) hBody2 with
      ⟨_, σ1', out1, _, hOutRel, hBody1⟩
    have hOutEq : out1 = out := by
      rcases hPrim with ⟨l, rfl⟩ | ⟨t, rfl⟩ <;> cases hOutRel <;> rfl
    subst hOutEq
    exact ⟨σ1', Steps.append hPref1 hBody1⟩

/-- **Negative Counterexample (`fbip_aliased_snapshot_unsound`)**:
    Reusing `loc 0` in place when a live alias `snap = loc 0` (`makeData "Box" 0 [10]`)
    still exists corrupts the snapshot read to `99` instead of `10`, proving why
    `src/core/reuse.sdr` enforces exclusive non-escaping ownership. -/
theorem fbip_aliased_snapshot_unsound :
    let readBox : Expr := .match_ (.cellGet (.var "snap")) [(.ctor "Box" 0 [.var "v"], .var "v")]
    let eReuse := Expr.let_ "snap" (.loc 0)
      (.let_ "_" (.cellSet (.loc 0) (.makeData "Box" 0 [.lit (.int 99)])) readBox)
    let eFresh := Expr.let_ "snap" (.loc 0)
      (.let_ "_" (.cellNew (.makeData "Box" 0 [.lit (.int 99)])) readBox)
    let initBox := Expr.makeData "Box" 0 [.lit (.int 10)]
    Steps (fun _ => none) (fun _ => none) eReuse [initBox] (.lit (.int 99))
      [.makeData "Box" 0 [.lit (.int 99)]] ∧
    Steps (fun _ => none) (fun _ => none) eFresh [initBox] (.lit (.int 10))
      [initBox, .makeData "Box" 0 [.lit (.int 99)]] ∧
    ¬ ObsEquiv (fun _ => none) (fun _ => none) (fun _ => none) eReuse eFresh := by
  let readBox : Expr := .match_ (.cellGet (.var "snap")) [(.ctor "Box" 0 [.var "v"], .var "v")]
  let eReuse := Expr.let_ "snap" (.loc 0)
    (.let_ "_" (.cellSet (.loc 0) (.makeData "Box" 0 [.lit (.int 99)])) readBox)
  let eFresh := Expr.let_ "snap" (.loc 0)
    (.let_ "_" (.cellNew (.makeData "Box" 0 [.lit (.int 99)])) readBox)
  let initBox := Expr.makeData "Box" 0 [.lit (.int 10)]
  let newBox := Expr.makeData "Box" 0 [.lit (.int 99)]
  have hvNew : IsValue newBox := .makeData "Box" 0 (fun _ m => by simp at m; subst m; exact .lit _)
  have h1 : Steps (fun _ => none) (fun _ => none) eReuse [initBox] (.lit (.int 99)) [newBox] := by
    refine .trans (.letVal (.loc _)) ?_
    simp [subst, readBox, substArms, patBoundNames]
    refine .trans (.letStep (.cellSetVal (by decide) hvNew)) ?_
    refine .trans (.letVal (.lit .unit)) ?_
    simp [subst, substArms, patBoundNames]
    exact .trans (.matchScrut (.cellGetVal (by rfl)))
      (.single (.matchHit (env := [("v", .lit (.int 99))]) hvNew (by simp [matchPat, matchPats, newBox])))
  have h2 : Steps (fun _ => none) (fun _ => none) eFresh [initBox] (.lit (.int 10)) [initBox, newBox] := by
    refine .trans (.letVal (.loc _)) ?_
    simp [subst, readBox, substArms, patBoundNames]
    refine .trans (.letStep (.cellNewVal hvNew)) ?_
    refine .trans (.letVal (.loc _)) ?_
    simp [subst, substArms, patBoundNames]
    have hvInit : IsValue initBox := .makeData "Box" 0 (fun _ m => by simp at m; subst m; exact .lit _)
    exact .trans (.matchScrut (.cellGetVal (by rfl)))
      (.single (.matchHit (env := [("v", .lit (.int 10))]) hvInit (by simp [matchPat, matchPats, initBox])))
  exact ⟨h1, h2, not_obsEquiv_of_distinct_terminals h1 (Or.inl (.lit _)) h2 (Or.inl (.lit _))
    (Or.inl (by rintro ⟨⟩))⟩

end CoreSidra
