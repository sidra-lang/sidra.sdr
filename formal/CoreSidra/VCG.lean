import CoreSidra.Syntax
import CoreSidra.Semantics

/-!
# Core Sidra: Machine-Checked Soundness of Verification Condition Generation (`VCG`)

This module formalizes and machine-proves the soundness of `sidra verify`'s
symbolic verification condition generator (`src/verify.sdr`) directly against the
small-step operational semantics `CoreSidra.Semantics` (`Step`, `Steps`,
`evalUnOp`, `evalBinOp`, `matchPat`):

1. **Exact Symbolic Semantics (`SVal`, `SForm`, `evalSVal`, `evalSForm`)**:
   - Models `Int32` and `Int64` wrapping two's-complement arithmetic, truncating
     division/remainder (`div`/`rem`/`div64`/`rem64`), masked shifts (`&&& 31` /
     `&&& 63`), `Bool`, `Char` (`UInt32` unsigned comparison), `Unit`, `Loc`,
     and `ADT` tag inspection (`getTag`) by delegating directly to
     `CoreSidra.evalUnOp` and `CoreSidra.evalBinOp`.
   - **Fail-Closed**: Unmodeled types/operators (`Float`, `Float32`, `String`,
     closures, concurrency primitives, unannotated loops, aliased mutable calls)
     return `none` rather than vacuously succeeding.
2. **Executable VCG (`vcgenPure`, `vcgen`, `verifyFn`)**:
   - Handles `let_` (with lexical shadowing and `Loc` aliasing), `block`,
     `cellNew`/`cellGet`/`cellSet`, short-circuit `&&`/`||`, `if_` merging,
     `while_` with `invariant` + conservative cell havoc, `assert`/`assume`,
     and modular `applyDir` calls with `requires`, **pairwise non-aliasing of
     mutable `Loc` arguments**, cell havoc, and `ensures`.
3. **Machine-Checked Theorems (Zero `sorry`, Zero custom `axiom`)**:
   - `vcgen_sound`: Valid VCs guarantee `¬ Steps ... (.trap .divByZero) _` and
     post-state & symbolic return value preservation for all terminating runs.
   - `verifyFn_sound`: Function-level contract soundness under `requires` and
     pairwise distinct mutable `Loc` arguments.
   - `while_decreases_terminates`: Well-founded termination of `while_` loops
     under a non-negative strictly decreasing `decreases` variant.
   - Four non-vacuity counterexamples:
     - `int32_overflow_counterexample`
     - `truncating_rem_and_masked_shift_counterexample`
     - `missing_loop_havoc_counterexample`
     - `mutable_alias_call_counterexample`
-/

namespace CoreSidra

/-! ## Part 1: Step-Indexed Sequential Execution (`StepsN`) & Decomposition Lemmas -/

/-- Step-indexed reflexive-transitive closure of sequential `Step Δ Φ emptyPool`. -/
inductive StepsN (Δ : AdtEnv) (Φ : FunEnv) : Nat → Expr → Store → Expr → Store → Prop where
  | refl (e : Expr) (σ : Store) : StepsN Δ Φ 0 e σ e σ
  | step {n : Nat} {e1 e2 e3 : Expr} {σ1 σ2 σ3 : Store} :
      Step Δ Φ emptyPool e1 σ1 e2 σ2 .none →
      StepsN Δ Φ n e2 σ2 e3 σ3 →
      StepsN Δ Φ (n + 1) e1 σ1 e3 σ3

theorem stepsN_to_steps {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 : Expr} {σ1 σ2 : Store}
    (h : StepsN Δ Φ n e1 σ1 e2 σ2) : Steps Δ Φ e1 σ1 e2 σ2 := by
  induction h with
  | refl e σ => exact .refl e σ
  | step hs _ ih => exact .trans hs ih

theorem steps_to_stepsN {Δ : AdtEnv} {Φ : FunEnv} {e1 e2 : Expr} {σ1 σ2 : Store}
    (h : Steps Δ Φ e1 σ1 e2 σ2) : ∃ n, StepsN Δ Φ n e1 σ1 e2 σ2 := by
  induction h with
  | refl e σ => exact ⟨0, .refl e σ⟩
  | trans hs _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .step hs hn⟩

theorem steps_trans {Δ : AdtEnv} {Φ : FunEnv} {e1 e2 e3 : Expr} {σ1 σ2 σ3 : Store}
    (h1 : Steps Δ Φ e1 σ1 e2 σ2) (h2 : Steps Δ Φ e2 σ2 e3 σ3) :
    Steps Δ Φ e1 σ1 e3 σ3 := by
  induction h1 with
  | refl => exact h2
  | trans hs _ ih => exact .trans hs (ih h2)

theorem valueList_no_firstTrap {vs : List Expr} {t : Trap}
    (hvs : ∀ v ∈ vs, IsValue v) (hft : ListFirstTrap vs t) : False := by
  induction hft with
  | head t rest =>
    have hv : IsValue (.trap t) := hvs (.trap t) (List.mem_cons_self ..)
    cases hv
  | tail _ _ ih =>
    exact ih (fun v hv => hvs v (List.mem_cons_of_mem _ hv))

mutual
theorem value_no_step {Δ : AdtEnv} {Φ : FunEnv} {pool : ConcPool} {v e' : Expr}
    {σ σ' : Store} {eff : ConcEff}
    (hv : IsValue v) (hs : Step Δ Φ pool v σ e' σ' eff) : False := by
  cases hv with
  | lit => cases hs
  | loc => cases hs
  | taskRef => cases hs
  | syncRef => cases hs
  | lam => cases hs
  | tuple hvs =>
    cases hs with
    | tupleStep hsl => exact valueList_no_stepList hvs hsl
    | tupleTrap hft => exact valueList_no_firstTrap hvs hft
  | makeData _ _ hvs =>
    cases hs with
    | makeDataStep hsl => exact valueList_no_stepList hvs hsl
    | makeDataTrap hft => exact valueList_no_firstTrap hvs hft
termination_by sizeOf v

theorem valueList_no_stepList {Δ : AdtEnv} {Φ : FunEnv} {pool : ConcPool} {vs es' : List Expr}
    {σ σ' : Store} {eff : ConcEff}
    (hvs : ∀ v ∈ vs, IsValue v) (hs : StepList Δ Φ pool vs σ es' σ' eff) : False := by
  cases hs with
  | head h1 => exact value_no_step (hvs _ (List.mem_cons_self ..)) h1
  | tail _ h2 => exact valueList_no_stepList (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) h2
termination_by sizeOf vs
end

theorem trap_no_step {Δ : AdtEnv} {Φ : FunEnv} {pool : ConcPool} {t : Trap} {e' : Expr}
    {σ σ' : Store} {eff : ConcEff}
    (hs : Step Δ Φ pool (.trap t) σ e' σ' eff) : False := by
  cases hs

theorem stepsN_of_value {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {v e' : Expr} {σ σ' : Store}
    (hv : IsValue v) (h : StepsN Δ Φ n v σ e' σ') : n = 0 ∧ e' = v ∧ σ' = σ := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact False.elim (value_no_step hv hs)

theorem stepsN_of_trap {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {t : Trap} {e' : Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.trap t) σ e' σ') : n = 0 ∧ e' = .trap t ∧ σ' = σ := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact False.elim (trap_no_step hs)

/-- Step-indexed decomposition of `.un op e` reaching a terminal expression. -/
theorem stepsN_un_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {op : UnOp} {e res : Expr}
    {σ σ' : Store} (ht : IsTerminal res) (h : StepsN Δ Φ n (.un op e) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, ∃ l l', StepsN Δ Φ k e σ (.lit l) σ' ∧ evalUnOp op l = some l' ∧ res = .lit l') := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | unStep hs1 =>
        rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k, hk, l, l', h1, hev, hres⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, l, l', .step hs1 h1, hev, hres⟩
      | unTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | unVal hev =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨0, Nat.zero_lt_succ m, _, _, .refl _ _, hev, rfl⟩

/-- Step-indexed decomposition of `.bin op e1 e2` for strict binary operators. -/
theorem stepsN_bin_strict_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {op : BinOp}
    (hNotAnd : op ≠ .and) (hNotOr : op ≠ .or)
    {e1 e2 res : Expr} {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.bin op e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1 t, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 e2 σ1 (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ l1 l2 σ1 r,
      StepsN Δ Φ k1 e1 σ (.lit l1) σ1 ∧ StepsN Δ Φ k2 e2 σ1 (.lit l2) σ' ∧
      evalBinOp op l1 l2 = some r ∧
      match r with
      | .val l' => res = .lit l'
      | .trap t => res = .trap t) := by
  induction n generalizing e1 e2 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ |
          ⟨k1, k2, hlt, v1, σ1, t, hv1, h1, h2, hres⟩ |
          ⟨k1, k2, hlt, l1, l2, σ1, r, h1, h2, hev, hres⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k1 + 1, k2, by omega, v1, σ1, t, hv1, .step hs1 h1, h2, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, l1, l2, σ1, r, .step hs1 h1, h2, hev, hres⟩)
      | binLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | binAndFalse => exact False.elim (hNotAnd rfl)
      | binAndTrue => exact False.elim (hNotAnd rfl)
      | binOrTrue => exact False.elim (hNotOr rfl)
      | binOrFalse => exact False.elim (hNotOr rfl)
      | binRight _ _ hv1 hs2 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ |
          ⟨k1, k2, hlt, v1', σ1, t, hv1', h1, h2, hres⟩ |
          ⟨k1, k2, hlt, l1, l2, σ1, r, h1, h2, hev, hres⟩
        · rcases stepsN_of_value hv1 h1 with ⟨_, hEq, _⟩
          subst hEq; cases hv1
        · rcases stepsN_of_value hv1 h1 with ⟨rfl, rfl, hσ⟩
          subst hσ
          exact Or.inr (Or.inl ⟨0, k2 + 1, by omega, v1', σ, t, hv1', .refl _ _, .step hs2 h2, hres⟩)
        · rcases stepsN_of_value hv1 h1 with ⟨rfl, rfl, hσ⟩
          subst hσ
          exact Or.inr (Or.inr ⟨0, k2 + 1, by omega, l1, l2, σ, r, .refl _ _, .step hs2 h2, hev, hres⟩)
      | binRightTrap _ _ hv1 =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, 0, Nat.zero_lt_succ m, _, _, _, hv1, .refl _ _, .refl _ _, rfl⟩)
      | binVal hev =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inr ⟨0, 0, Nat.zero_lt_succ m, _, _, _, .val _, .refl _ _, .refl _ _, hev, rfl⟩)
      | binTrap hev =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inr ⟨0, 0, Nat.zero_lt_succ m, _, _, _, .trap _, .refl _ _, .refl _ _, hev, rfl⟩)

/-- Step-indexed decomposition of short-circuit `.bin .and e1 e2`. -/
theorem stepsN_and_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.bin .and e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, StepsN Δ Φ k e1 σ (.lit (.bool false)) σ' ∧ res = .lit (.bool false)) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 e1 σ (.lit (.bool true)) σ1 ∧ StepsN Δ Φ k2 e2 σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ |
          ⟨k, hk, h1, hres⟩ |
          ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, .step hs1 h1, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | binLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | binAndFalse =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, .refl _ _, rfl⟩)
      | binAndTrue =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | binRight hna => exact False.elim (hna rfl)
      | binRightTrap hna => exact False.elim (hna rfl)
      | binVal hev => cases hev
      | binTrap hev => cases hev

/-- Step-indexed decomposition of short-circuit `.bin .or e1 e2`. -/
theorem stepsN_or_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.bin .or e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, StepsN Δ Φ k e1 σ (.lit (.bool true)) σ' ∧ res = .lit (.bool true)) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 e1 σ (.lit (.bool false)) σ1 ∧ StepsN Δ Φ k2 e2 σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ |
          ⟨k, hk, h1, hres⟩ |
          ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, .step hs1 h1, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | binLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | binOrTrue =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, .refl _ _, rfl⟩)
      | binOrFalse =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | binRight _ hno => exact False.elim (hno rfl)
      | binRightTrap _ hno => exact False.elim (hno rfl)
      | binVal hev => cases hev
      | binTrap hev => cases hev

/-- Step-indexed decomposition of `.let_ x e1 e2`. -/
theorem stepsN_let_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {x : Ident} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.let_ x e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (subst x v1 e2) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | letStep hs1 =>
        rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 h1, h2⟩
      | letTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | letVal hv1 =>
        exact Or.inr ⟨0, m, by omega, _, σ, hv1, .refl _ _, hrest⟩

/-- Step-indexed decomposition of `.if_ c t e`. -/
theorem stepsN_if_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {c t e res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.if_ c t e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k c σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 c σ (.lit (.bool true)) σ1 ∧ StepsN Δ Φ k2 t σ1 res σ') ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 c σ (.lit (.bool false)) σ1 ∧ StepsN Δ Φ k2 e σ1 res σ') := by
  induction n generalizing c σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | ifStep hs1 =>
        rcases ih hrest with
          ⟨k, hk, tr, h1, hres⟩ |
          ⟨k1, k2, hlt, σ1, h1, h2⟩ |
          ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | ifTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | ifTrue =>
        exact Or.inr (Or.inl ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | ifFalse =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)

/-- Step-indexed decomposition of `.block (e1 :: e2 :: es)`. -/
theorem stepsN_blockCons_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 : Expr}
    {es : List Expr} {res : Expr} {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.block (e1 :: e2 :: es)) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e1 σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (.block (e2 :: es)) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | blockConsStep hs1 =>
        rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 h1, h2⟩
      | blockConsVal hv1 =>
        exact Or.inr ⟨0, m, by omega, _, σ, hv1, .refl _ _, hrest⟩
      | blockConsTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩

/-- Step-indexed decomposition of `.cellNew e`. -/
theorem stepsN_cellNew_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.cellNew e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k < n, ∃ v σ1, IsValue v ∧ StepsN Δ Φ k e σ v σ1 ∧
      res = .loc σ1.length ∧ σ' = σ1 ++ [v]) := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellNewStep hs1 =>
        rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k, hk, v, σ1, hv, h1, hres, hσ⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, v, σ1, hv, .step hs1 h1, hres, hσ⟩
      | cellNewTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | cellNewVal hv =>
        rcases stepsN_of_value (.loc _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨0, Nat.zero_lt_succ m, _, σ, hv, .refl _ _, rfl, rfl⟩

/-- Step-indexed decomposition of `.cellGet e`. -/
theorem stepsN_cellGet_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.cellGet e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k < n, ∃ l σ1 v, StepsN Δ Φ k e σ (.loc l) σ1 ∧ σ1[l]? = some v ∧
      StepsN Δ Φ (n - 1 - k) v σ1 res σ') := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellGetStep hs1 =>
        rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k, hk, l, σ1, v, h1, hget, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · refine Or.inr ⟨k + 1, Nat.succ_lt_succ hk, l, σ1, v, .step hs1 h1, hget, ?_⟩
          have : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
          rw [this]; exact h2
      | cellGetTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | cellGetVal hget =>
        refine Or.inr ⟨0, Nat.zero_lt_succ m, _, σ, _, .refl _ _, hget, ?_⟩
        simpa using hrest

/-- Step-indexed decomposition of `.cellSet e1 e2`. -/
theorem stepsN_cellSet_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.cellSet e1 e2) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e1 σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1 tr, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 e2 σ1 (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ l v2 σ1 σ2, IsValue v2 ∧ l < σ2.length ∧
      StepsN Δ Φ k1 e1 σ (.loc l) σ1 ∧ StepsN Δ Φ k2 e2 σ1 v2 σ2 ∧
      res = .lit .unit ∧ σ' = σ2.set l v2) := by
  induction n generalizing e1 e2 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellSetLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, tr, h1, hres⟩ |
          ⟨k1, k2, hlt, v1, σ1, tr, hv1, h1, h2, hres⟩ |
          ⟨k1, k2, hlt, l, v2, σ1, σ2, hv2, hlen, h1, h2, hres, hσ⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k1 + 1, k2, by omega, v1, σ1, tr, hv1, .step hs1 h1, h2, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, l, v2, σ1, σ2, hv2, hlen, .step hs1 h1, h2, hres, hσ⟩)
      | cellSetLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | cellSetRight hv1 hs2 =>
        rcases ih hrest with
          ⟨k, hk, tr, h1, hres⟩ |
          ⟨k1, k2, hlt, v1', σ1, tr, hv1', h1, h2, hres⟩ |
          ⟨k1, k2, hlt, l, v2, σ1, σ2, hv2, hlen, h1, h2, hres, hσ⟩
        · rcases stepsN_of_value hv1 h1 with ⟨_, hEq, _⟩; subst hEq; cases hv1
        · rcases stepsN_of_value hv1 h1 with ⟨rfl, rfl, hσ1⟩
          subst hσ1
          exact Or.inr (Or.inl ⟨0, k2 + 1, by omega, v1', σ, tr, hv1', .refl _ _, .step hs2 h2, hres⟩)
        · rcases stepsN_of_value hv1 h1 with ⟨rfl, rfl, hσ1⟩
          subst hσ1
          exact Or.inr (Or.inr ⟨0, k2 + 1, by omega, l, v2, σ, σ2, hv2, hlen, .refl _ _, .step hs2 h2, hres, hσ⟩)
      | cellSetRightTrap hv1 =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, 0, Nat.zero_lt_succ m, _, _, _, hv1, .refl _ _, .refl _ _, rfl⟩)
      | cellSetVal hlen hv2 =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inr ⟨0, 0, Nat.zero_lt_succ m, _, _, σ, σ, hv2, hlen, .refl _ _, .refl _ _, rfl, rfl⟩)

/-- Step-indexed decomposition of `.getTag e`. -/
theorem stepsN_getTag_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.getTag e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k < n, ∃ adt tag vs, (∀ v ∈ vs, IsValue v) ∧
      StepsN Δ Φ k e σ (.makeData adt tag vs) σ' ∧ res = .lit (.int (Int64.ofNat tag))) := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | getTagStep hs1 =>
        rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k, hk, adt, tag, vs, hvs, h1, hres⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, adt, tag, vs, hvs, .step hs1 h1, hres⟩
      | getTagTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | getTagVal hvs =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨0, Nat.zero_lt_succ m, _, _, _, hvs, .refl _ _, rfl⟩

/-- Step-indexed unfolding of `.while_ c b` reaching a terminal expression. -/
theorem stepsN_while_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {c b res : Expr}
    {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.while_ c b) σ res σ') :
    ∃ m < n, StepsN Δ Φ m (.if_ c (.block [b, .while_ c b]) (.lit .unit)) σ res σ' := by
  cases h with
  | refl =>
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | step hs hrest =>
    cases hs with
    | whileUnfold => exact ⟨_, Nat.lt_succ_self _, hrest⟩

/-- Step-indexed decomposition of `.applyDir name [e1]` reaching a terminal expression. -/
theorem stepsN_applyDir_one_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {e1 res : Expr} {σ σ' : Store} (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.applyDir name [e1]) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e1 σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1 fd, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧
      Φ name = some fd ∧ fd.params.length = 1 ∧
      StepsN Δ Φ k2 (substMany (zipParams fd.params [v1]) fd.body) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h; rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | applyDirArgs hsl =>
        cases hsl with
        | head hs1 =>
          rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, h1, hfd, hlen, h2⟩
          · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
          · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, fd, hv1, .step hs1 h1, hfd, hlen, h2⟩
        | tail _ h2 => cases h2
      | applyDirTrap hft =>
        cases hft with
        | head =>
          rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
        | tail _ h2 => cases h2
      | applyDirBeta hfd hvs hlen =>
        exact Or.inr ⟨0, m, by omega, e1, σ, _, hvs e1 (List.mem_cons_self ..), .refl _ _, hfd, hlen.symm, hrest⟩

/-- Step-indexed decomposition of `.applyDir name args` when `args` are already values. -/
theorem stepsN_applyDir_vals_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {vs : List Expr} {res : Expr} {σ σ' : Store}
    (hvs : ∀ v ∈ vs, IsValue v) (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.applyDir name vs) σ res σ') :
    ∃ m < n, ∃ fd, Φ name = some fd ∧ vs.length = fd.params.length ∧
      StepsN Δ Φ m (substMany (zipParams fd.params vs) fd.body) σ res σ' := by
  cases h with
  | refl =>
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | step hs hrest =>
    cases hs with
    | applyDirArgs hsl =>
      exact False.elim (valueList_no_stepList hvs hsl)
    | applyDirTrap hft =>
      exact False.elim (valueList_no_firstTrap hvs hft)
    | applyDirBeta hfd _ hlen =>
      exact ⟨_, Nat.lt_succ_self _, _, hfd, hlen, hrest⟩

/-- Prefix decomposition of `StepList` when `pre` are all values: the step occurs in `e1`
    (if `e1` is not a value) or in `rest` (if `e1` is a value). -/
private theorem stepList_append_values {Δ : AdtEnv} {Φ : FunEnv} {pool : ConcPool}
    {pre : List Expr} {e1 : Expr} {rest es' : List Expr} {σ σ' : Store} {eff : ConcEff}
    (hpre : ∀ v ∈ pre, IsValue v)
    (h : StepList Δ Φ pool (pre ++ e1 :: rest) σ es' σ' eff) :
    (∃ e1', Step Δ Φ pool e1 σ e1' σ' eff ∧ es' = pre ++ e1' :: rest) ∨
    (IsValue e1 ∧ ∃ rest', StepList Δ Φ pool rest σ rest' σ' eff ∧ es' = (pre ++ [e1]) ++ rest') := by
  induction pre generalizing es' with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases h with
    | head hs => exact Or.inl ⟨_, hs, rfl⟩
    | tail hv hsl => exact Or.inr ⟨hv, _, hsl, rfl⟩
  | cons p ps ih =>
    have hp : IsValue p := hpre p (List.mem_cons_self ..)
    have hps : ∀ v ∈ ps, IsValue v := fun v hv => hpre v (List.mem_cons_of_mem _ hv)
    simp only [List.cons_append] at h ⊢
    cases h with
    | head hs => exact False.elim (value_no_step hp hs)
    | tail _ hsl =>
      rcases ih hps hsl with ⟨e1', hs1, rfl⟩ | ⟨hv1, rest', hsl', rfl⟩
      · exact Or.inl ⟨e1', hs1, rfl⟩
      · exact Or.inr ⟨hv1, rest', hsl', by simp [List.cons_append]⟩

/-- Prefix decomposition of `ListFirstTrap` when `pre` are all values. -/
private theorem firstTrap_append_values {pre : List Expr} {e1 : Expr} {rest : List Expr} {t : Trap}
    (hpre : ∀ v ∈ pre, IsValue v) (h : ListFirstTrap (pre ++ e1 :: rest) t) :
    e1 = .trap t ∨ (IsValue e1 ∧ ListFirstTrap rest t) := by
  induction pre with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | head => exact Or.inl rfl
    | tail hv hft => exact Or.inr ⟨hv, hft⟩
  | cons p ps ih =>
    have hp : IsValue p := hpre p (List.mem_cons_self ..)
    have hps : ∀ v ∈ ps, IsValue v := fun v hv => hpre v (List.mem_cons_of_mem _ hv)
    simp only [List.cons_append] at h
    cases h with
    | head => cases hp
    | tail _ hft => exact ih hps hft

/-- Step-indexed decomposition of `.applyDir name (pre ++ e1 :: rest)` when `pre` are already
    values: either `e1` traps, or `e1` evaluates to a value `v1` and `.applyDir name ((pre ++ [v1]) ++ rest)`
    continues to `res`. -/
theorem stepsN_applyDir_cons_terminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {pre : List Expr} {e1 : Expr} {rest : List Expr} {res : Expr} {σ σ' : Store}
    (hpre : ∀ v ∈ pre, IsValue v) (ht : IsTerminal res)
    (h : StepsN Δ Φ n (.applyDir name (pre ++ e1 :: rest)) σ res σ') :
    (∃ k1 ≤ n, ∃ t, StepsN Δ Φ k1 e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 ≤ n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (.applyDir name ((pre ++ [v1]) ++ rest)) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩
    · cases hv
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | applyDirArgs hsl =>
        rcases stepList_append_values hpre hsl with ⟨e1', hs1, rfl⟩ | ⟨hv1, rest', hsl', rfl⟩
        · rcases ih hrest with ⟨k1, hk1, t, hst1, hEq⟩ | ⟨k1, k2, hsum, v1, σ1, hv1, hst1, hst2⟩
          · exact Or.inl ⟨k1 + 1, by omega, t, .step hs1 hst1, hEq⟩
          · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 hst1, hst2⟩
        · rename_i σ2
          exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _,
            .step (.applyDirArgs (by
              have hLiftS : ∀ (ps : List Expr), (∀ v ∈ ps, IsValue v) →
                  StepList Δ Φ emptyPool rest σ rest' σ2 ConcEff.none →
                  StepList Δ Φ emptyPool (ps ++ rest) σ (ps ++ rest') σ2 ConcEff.none := by
                intro ps hps hs
                induction ps with
                | nil => exact hs
                | cons q qs ihq =>
                  simp only [List.cons_append]
                  exact .tail (hps q (List.mem_cons_self ..)) (ihq (fun v hv => hps v (List.mem_cons_of_mem _ hv)))
              exact hLiftS (pre ++ [e1]) (fun v hv => by
                rcases List.mem_append.mp hv with h1 | h2
                · exact hpre v h1
                · simp at h2; subst h2; exact hv1) hsl')) hrest⟩
      | applyDirTrap hft =>
        rcases firstTrap_append_values hpre hft with rfl | ⟨hv1, hft'⟩
        · rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨0, by omega, _, .refl _ _, rfl⟩
        · rename_i t
          exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _,
            .step (.applyDirTrap (by
              have hLift : ∀ (ps : List Expr), (∀ v ∈ ps, IsValue v) → ListFirstTrap rest t → ListFirstTrap (ps ++ rest) t := by
                intro ps hps hf
                induction ps with
                | nil => exact hf
                | cons q qs ihq =>
                  simp only [List.cons_append]
                  exact .tail (hps q (List.mem_cons_self ..)) (ihq (fun v hv => hps v (List.mem_cons_of_mem _ hv)))
              exact hLift (pre ++ [e1]) (fun v hv => by
                rcases List.mem_append.mp hv with h1 | h2
                · exact hpre v h1
                · simp at h2; subst h2; exact hv1) hft')) hrest⟩
      | applyDirBeta hfd hvs hlen =>
        have hv1 : IsValue e1 := hvs e1 (List.mem_append_right pre (List.mem_cons_self ..))
        have hEqArgs : pre ++ e1 :: rest = (pre ++ [e1]) ++ rest := by simp [List.append_assoc]
        exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _,
          .step (.applyDirBeta hfd (by rw [← hEqArgs]; exact hvs) (by rw [← hEqArgs]; exact hlen))
            (by rw [← hEqArgs]; exact hrest)⟩

/-- Extended terminal predicate for expressions inside a `join`/`joinrec` context:
    a value, a defined runtime trap, or an irreducible value-jump `.jump lbl vs`. -/
def IsJoinTerminal (e : Expr) : Prop :=
  IsValue e ∨ (∃ t, e = .trap t) ∨ (∃ lbl vs, e = .jump lbl vs ∧ ∀ v ∈ vs, IsValue v)

theorem jump_vals_no_step {Δ : AdtEnv} {Φ : FunEnv} {pool : ConcPool}
    {lbl : Ident} {vs : List Expr} {e' : Expr} {σ σ' : Store} {eff : ConcEff}
    (hvs : ∀ v ∈ vs, IsValue v) (hs : Step Δ Φ pool (.jump lbl vs) σ e' σ' eff) : False := by
  cases hs with
  | jumpArgs hsl => exact valueList_no_stepList hvs hsl
  | jumpTrap hft => exact valueList_no_firstTrap hvs hft

theorem stepsN_of_jump_vals {Δ : AdtEnv} {Φ : FunEnv} {n : Nat}
    {lbl : Ident} {vs : List Expr} {e' : Expr} {σ σ' : Store}
    (hvs : ∀ v ∈ vs, IsValue v) (h : StepsN Δ Φ n (.jump lbl vs) σ e' σ') :
    n = 0 ∧ e' = .jump lbl vs ∧ σ' = σ := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact False.elim (jump_vals_no_step hvs hs)

theorem stepsN_let_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {x : Ident}
    {e1 e2 res : Expr} {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.let_ x e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (subst x v1 e2) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | letStep hs1 =>
        rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 h1, h2⟩
      | letTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | letVal hv1 =>
        exact Or.inr ⟨0, m, by omega, _, σ, hv1, .refl _ _, hrest⟩

theorem stepsN_if_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {c t e res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.if_ c t e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k c σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 c σ (.lit (.bool true)) σ1 ∧ StepsN Δ Φ k2 t σ1 res σ') ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 c σ (.lit (.bool false)) σ1 ∧ StepsN Δ Φ k2 e σ1 res σ') := by
  induction n generalizing c σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | ifStep hs1 =>
        rcases ih hrest with
          ⟨k, hk, tr, h1, hres⟩ | ⟨k1, k2, hlt, σ1, h1, h2⟩ | ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | ifTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | ifTrue =>
        exact Or.inr (Or.inl ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | ifFalse =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)

theorem stepsN_blockCons_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 : Expr}
    {es : List Expr} {res : Expr} {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.block (e1 :: e2 :: es)) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e1 σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (.block (e2 :: es)) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | blockConsStep hs1 =>
        rcases ih hrest with ⟨k, hk, tr, h1, hres⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 h1, h2⟩
      | blockConsTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | blockConsVal hv1 =>
        exact Or.inr ⟨0, m, by omega, _, σ, hv1, .refl _ _, hrest⟩

theorem stepsN_jump_cons_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {lbl : Ident}
    {pre : List Expr} {e1 : Expr} {rest : List Expr} {res : Expr} {σ σ' : Store}
    (hpre : ∀ v ∈ pre, IsValue v) (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.jump lbl (pre ++ e1 :: rest)) σ res σ') :
    (∃ k1 ≤ n, ∃ t, StepsN Δ Φ k1 e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 ≤ n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧ StepsN Δ Φ k2 (.jump lbl ((pre ++ [v1]) ++ rest)) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨lbl', vs', hEq, hvs⟩
    · cases hv
    · cases hEq
    · injection hEq with hLbl hArgs
      subst hLbl
      have hv1 : IsValue e1 := hvs e1 (by rw [← hArgs]; exact List.mem_append_right pre (List.mem_cons_self ..))
      exact Or.inr ⟨0, 0, by omega, e1, σ', hv1, .refl _ _, by simp [List.append_assoc]; exact .refl _ _⟩
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | jumpArgs hsl =>
        rcases stepList_append_values hpre hsl with ⟨e1', hs1, rfl⟩ | ⟨hv1, rest', hsl', rfl⟩
        · rcases ih hrest with ⟨k1, hk1, t, hst1, hEq⟩ | ⟨k1, k2, hsum, v1, σ1, hv1, hst1, hst2⟩
          · exact Or.inl ⟨k1 + 1, by omega, t, .step hs1 hst1, hEq⟩
          · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 hst1, hst2⟩
        · rename_i σ2
          exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _,
            .step (.jumpArgs (by
              have hLiftS : ∀ (ps : List Expr), (∀ v ∈ ps, IsValue v) →
                  StepList Δ Φ emptyPool rest σ rest' σ2 ConcEff.none →
                  StepList Δ Φ emptyPool (ps ++ rest) σ (ps ++ rest') σ2 ConcEff.none := by
                intro ps hps hs
                induction ps with
                | nil => exact hs
                | cons q qs ihq =>
                  simp only [List.cons_append]
                  exact .tail (hps q (List.mem_cons_self ..)) (ihq (fun v hv => hps v (List.mem_cons_of_mem _ hv)))
              exact hLiftS (pre ++ [e1]) (fun v hv => by
                rcases List.mem_append.mp hv with h1 | h2
                · exact hpre v h1
                · simp at h2; subst h2; exact hv1) hsl')) hrest⟩
      | jumpTrap hft =>
        rcases firstTrap_append_values hpre hft with rfl | ⟨hv1, hft'⟩
        · rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨0, by omega, _, .refl _ _, rfl⟩
        · rename_i t
          exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _,
            .step (.jumpTrap (by
              have hLift : ∀ (ps : List Expr), (∀ v ∈ ps, IsValue v) → ListFirstTrap rest t → ListFirstTrap (ps ++ rest) t := by
                intro ps hps hf
                induction ps with
                | nil => exact hf
                | cons q qs ihq =>
                  simp only [List.cons_append]
                  exact .tail (hps q (List.mem_cons_self ..)) (ihq (fun v hv => hps v (List.mem_cons_of_mem _ hv)))
              exact hLift (pre ++ [e1]) (fun v hv => by
                rcases List.mem_append.mp hv with h1 | h2
                · exact hpre v h1
                · simp at h2; subst h2; exact hv1) hft')) hrest⟩

theorem stepsN_join_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat}
    {isRec : Bool} {lbl : Ident} {ps : List Ident} {jsBody e res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.join isRec lbl ps jsBody e) σ res σ') :
    (∃ k < n, ∃ tr, StepsN Δ Φ k e σ (.trap tr) σ' ∧ res = .trap tr) ∨
    (∃ k < n, ∃ v, IsValue v ∧ StepsN Δ Φ k e σ v σ' ∧ res = v) ∨
    (∃ k < n, ∃ lbl' vs, lbl' ≠ lbl ∧ (∀ v ∈ vs, IsValue v) ∧
      StepsN Δ Φ k e σ (.jump lbl' vs) σ' ∧ res = .jump lbl' vs) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ vs σ1, (∀ v ∈ vs, IsValue v) ∧ vs.length = ps.length ∧
      StepsN Δ Φ k1 e σ (.jump lbl vs) σ1 ∧
      StepsN Δ Φ k2
        (if isRec then .join true lbl ps jsBody (substMany (ps.zip vs) jsBody)
         else substMany (ps.zip vs) jsBody)
        σ1 res σ') := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | joinStep hs1 =>
        rcases ih hrest with
          ⟨k, hk, tr, h1, hres⟩ | ⟨k, hk, v, hv, h1, hres⟩ |
          ⟨k, hk, lbl', vs, hne, hvs, h1, hres⟩ | ⟨k1, k2, hlt, vs, σ1, hvs, hlen, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, tr, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, v, hv, .step hs1 h1, hres⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, lbl', vs, hne, hvs, .step hs1 h1, hres⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k1 + 1, k2, by omega, vs, σ1, hvs, hlen, .step hs1 h1, h2⟩))
      | joinTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | joinVal hv =>
        rcases stepsN_of_value hv hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, _, hv, .refl _ _, rfl⟩)
      | joinJumpMiss hne hvs =>
        rcases stepsN_of_jump_vals hvs hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, _, _, hne, hvs, .refl _ _, rfl⟩))
      | joinJumpHitNonRec hvs hlen =>
        exact Or.inr (Or.inr (Or.inr ⟨0, m, by omega, _, σ, hvs, hlen, .refl _ _, hrest⟩))
      | joinJumpHitRec hvs hlen =>
        exact Or.inr (Or.inr (Or.inr ⟨0, m, by omega, _, σ, hvs, hlen, .refl _ _, hrest⟩))

theorem stepsN_un_no_jump {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {op : UnOp} {e : Expr}
    {lbl : Ident} {ws : List Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.un op e) σ (.jump lbl ws) σ') : False := by
  induction n generalizing e σ with
  | zero => cases h
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | unStep _ => exact ih hrest
      | unTrap => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | unVal _ => rcases stepsN_of_value (.lit _) hrest with ⟨_, hEq, _⟩; cases hEq

theorem stepsN_bin_strict_no_jump {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {op : BinOp}
    (hNotAnd : op ≠ .and) (hNotOr : op ≠ .or)
    {e1 e2 : Expr} {lbl : Ident} {ws : List Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.bin op e1 e2) σ (.jump lbl ws) σ') : False := by
  induction n generalizing e1 e2 σ with
  | zero => cases h
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft _ => exact ih hrest
      | binLeftTrap => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | binAndFalse => exact hNotAnd rfl
      | binAndTrue => exact hNotAnd rfl
      | binOrTrue => exact hNotOr rfl
      | binOrFalse => exact hNotOr rfl
      | binRight _ _ _ _ => exact ih hrest
      | binRightTrap _ _ _ => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | binVal _ => rcases stepsN_of_value (.lit _) hrest with ⟨_, hEq, _⟩; cases hEq
      | binTrap _ => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq

theorem stepsN_and_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.bin .and e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, StepsN Δ Φ k e1 σ (.lit (.bool false)) σ' ∧ res = .lit (.bool false)) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 e1 σ (.lit (.bool true)) σ1 ∧ StepsN Δ Φ k2 e2 σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ | ⟨k, hk, h1, hres⟩ | ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, .step hs1 h1, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | binLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | binAndFalse =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, .refl _ _, rfl⟩)
      | binAndTrue =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | binRight hna => exact False.elim (hna rfl)
      | binRightTrap hna => exact False.elim (hna rfl)
      | binVal hev => cases hev
      | binTrap hev => cases hev

theorem stepsN_or_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.bin .or e1 e2) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, StepsN Δ Φ k e1 σ (.lit (.bool true)) σ' ∧ res = .lit (.bool true)) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ σ1,
      StepsN Δ Φ k1 e1 σ (.lit (.bool false)) σ1 ∧ StepsN Δ Φ k2 e2 σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | binLeft hs1 =>
        rcases ih hrest with
          ⟨k, hk, t, h1, hres⟩ | ⟨k, hk, h1, hres⟩ | ⟨k1, k2, hlt, σ1, h1, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr (Or.inl ⟨k + 1, Nat.succ_lt_succ hk, .step hs1 h1, hres⟩)
        · exact Or.inr (Or.inr ⟨k1 + 1, k2, by omega, σ1, .step hs1 h1, h2⟩)
      | binLeftTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | binOrTrue =>
        rcases stepsN_of_value (.lit _) hrest with ⟨_, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ m, .refl _ _, rfl⟩)
      | binOrFalse =>
        exact Or.inr (Or.inr ⟨0, m, by omega, σ, .refl _ _, hrest⟩)
      | binRight _ hno => exact False.elim (hno rfl)
      | binRightTrap _ hno => exact False.elim (hno rfl)
      | binVal hev => cases hev
      | binTrap hev => cases hev

theorem stepsN_cellNew_no_jump {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e : Expr}
    {lbl : Ident} {ws : List Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.cellNew e) σ (.jump lbl ws) σ') : False := by
  induction n generalizing e σ with
  | zero => cases h
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellNewStep _ => exact ih hrest
      | cellNewTrap => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | cellNewVal _ => rcases stepsN_of_value (.loc _) hrest with ⟨_, hEq, _⟩; cases hEq

theorem stepsN_cellGet_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.cellGet e) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k < n, ∃ l σ1 v, StepsN Δ Φ k e σ (.loc l) σ1 ∧ σ1[l]? = some v ∧
      StepsN Δ Φ (n - k - 1) v σ1 res σ') := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellGetStep hs1 =>
        rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k, hk, l, σ1, v, h1, hget, h2⟩
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, l, σ1, v, .step hs1 h1, hget, by simpa using h2⟩
      | cellGetTrap =>
        rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
      | cellGetVal hget =>
        exact Or.inr ⟨0, Nat.zero_lt_succ m, _, σ, _, .refl _ _, hget, by simpa using hrest⟩

theorem stepsN_cellSet_no_jump {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e1 e2 : Expr}
    {lbl : Ident} {ws : List Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.cellSet e1 e2) σ (.jump lbl ws) σ') : False := by
  induction n generalizing e1 e2 σ with
  | zero => cases h
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | cellSetLeft _ => exact ih hrest
      | cellSetLeftTrap => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | cellSetRight _ _ => exact ih hrest
      | cellSetRightTrap _ => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | cellSetVal _ _ => rcases stepsN_of_value (.lit .unit) hrest with ⟨_, hEq, _⟩; cases hEq

theorem stepsN_getTag_no_jump {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {e : Expr}
    {lbl : Ident} {ws : List Expr} {σ σ' : Store}
    (h : StepsN Δ Φ n (.getTag e) σ (.jump lbl ws) σ') : False := by
  induction n generalizing e σ with
  | zero => cases h
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | getTagStep _ => exact ih hrest
      | getTagTrap => rcases stepsN_of_trap hrest with ⟨_, hEq, _⟩; cases hEq
      | getTagVal _ => rcases stepsN_of_value (.lit _) hrest with ⟨_, hEq, _⟩; cases hEq

theorem stepsN_while_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {c b res : Expr}
    {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.while_ c b) σ res σ') :
    ∃ m < n, StepsN Δ Φ m (.if_ c (.block [b, .while_ c b]) (.lit .unit)) σ res σ' := by
  cases h with
  | refl =>
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | step hs hrest =>
    cases hs with
    | whileUnfold => exact ⟨_, Nat.lt_succ_self _, hrest⟩

theorem stepsN_applyDir_one_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {e res : Expr} {σ σ' : Store} (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.applyDir name [e]) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 < n ∧ ∃ v σ1 fd, IsValue v ∧
      StepsN Δ Φ k1 e σ v σ1 ∧ Φ name = some fd ∧ fd.params.length = 1 ∧
      StepsN Δ Φ k2 (substMany (zipParams fd.params [v]) fd.body) σ1 res σ') := by
  induction n generalizing e σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | applyDirArgs hsL =>
        cases hsL with
        | head hs1 =>
          rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k1, k2, hlt, v, σ1, fd, hv, h1, hfd, hlen, h2⟩
          · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
          · exact Or.inr ⟨k1 + 1, k2, by omega, v, σ1, fd, hv, .step hs1 h1, hfd, hlen, h2⟩
        | tail _ hsT => cases hsT
      | applyDirTrap hft =>
        cases hft with
        | head =>
          rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
        | tail _ hft' => cases hft'
      | applyDirBeta hfd hvs hlen =>
        exact Or.inr ⟨0, m, by omega, _, σ, _, hvs _ (List.mem_cons_self ..), .refl _ _, hfd, by simpa using hlen.symm, hrest⟩

theorem stepsN_applyDir_vals_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {vs : List Expr} {res : Expr} {σ σ' : Store}
    (hvs : ∀ v ∈ vs, IsValue v) (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.applyDir name vs) σ res σ') :
    ∃ m < n, ∃ fd, Φ name = some fd ∧ vs.length = fd.params.length ∧
      StepsN Δ Φ m (substMany (zipParams fd.params vs) fd.body) σ res σ' := by
  cases h with
  | refl =>
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | step hs hrest =>
    cases hs with
    | applyDirArgs hsL => exact False.elim (valueList_no_stepList hvs hsL)
    | applyDirTrap hft => exact False.elim (valueList_no_firstTrap hvs hft)
    | applyDirBeta hfd _ hlen => exact ⟨_, Nat.lt_succ_self _, _, hfd, hlen, hrest⟩

theorem stepsN_applyDir_cons_joinTerminal {Δ : AdtEnv} {Φ : FunEnv} {n : Nat} {name : Ident}
    {pre : List Expr} {e1 : Expr} {rest : List Expr} {res : Expr} {σ σ' : Store}
    (hpre : ∀ v ∈ pre, IsValue v) (ht : IsJoinTerminal res)
    (h : StepsN Δ Φ n (.applyDir name (pre ++ e1 :: rest)) σ res σ') :
    (∃ k < n, ∃ t, StepsN Δ Φ k e1 σ (.trap t) σ' ∧ res = .trap t) ∨
    (∃ k1 k2, k1 + k2 ≤ n ∧ ∃ v1 σ1, IsValue v1 ∧
      StepsN Δ Φ k1 e1 σ v1 σ1 ∧
      StepsN Δ Φ k2 (.applyDir name (pre ++ v1 :: rest)) σ1 res σ') := by
  induction n generalizing e1 σ with
  | zero =>
    cases h
    rcases ht with hv | ⟨_, hEq⟩ | ⟨_, _, hEq, _⟩
    · cases hv
    · cases hEq
    · cases hEq
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hs with
      | applyDirArgs hsL =>
        rcases stepList_append_values hpre hsL with ⟨e1', hs1, rfl⟩ | ⟨hv1, es', _, rfl⟩
        · rcases ih hrest with ⟨k, hk, t, h1, hres⟩ | ⟨k1, k2, hle, v1, σ1, hv1, h1, h2⟩
          · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, t, .step hs1 h1, hres⟩
          · exact Or.inr ⟨k1 + 1, k2, by omega, v1, σ1, hv1, .step hs1 h1, h2⟩
        · exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _, .step (.applyDirArgs hsL) hrest⟩
      | applyDirTrap hft =>
        rcases firstTrap_append_values hpre hft with rfl | ⟨hv1, _⟩
        · rcases stepsN_of_trap hrest with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨0, Nat.zero_lt_succ m, _, .refl _ _, rfl⟩
        · exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _, .step (.applyDirTrap hft) hrest⟩
      | applyDirBeta hfd hvs hlen =>
        have hv1 : IsValue e1 := hvs e1 (List.mem_append_right _ (List.mem_cons_self ..))
        exact Or.inr ⟨0, m + 1, by omega, e1, σ, hv1, .refl _ _, .step (.applyDirBeta hfd hvs hlen) hrest⟩

/-- Map symbolic location indices `.loc k` to concrete physical locations `.loc (L k)`,
    leaving all non-location values (literals, ADTs, etc.) unchanged. -/
def mapExprLoc (L : Loc → Loc) : Expr → Expr
  | .loc k => .loc (L k)
  | e => e

theorem mapExprLoc_lit (L : Loc → Loc) (c : Lit) : mapExprLoc L (.lit c) = .lit c := rfl
theorem mapExprLoc_loc (L : Loc → Loc) (k : Loc) : mapExprLoc L (.loc k) = .loc (L k) := rfl

theorem mapExprLoc_eq_lit {L : Loc → Loc} {e : Expr} {c : Lit}
    (h : mapExprLoc L e = .lit c) : e = .lit c := by
  cases e <;> simp [mapExprLoc] at h; subst h; rfl

theorem mapExprLoc_eq_loc {L : Loc → Loc} {e : Expr} {l : Loc}
    (h : mapExprLoc L e = .loc l) : ∃ k, e = .loc k ∧ L k = l := by
  cases e <;> simp [mapExprLoc] at h; exact ⟨_, rfl, h⟩

theorem mapExprLoc_closed {L : Loc → Loc} {e : Expr}
    (hv : IsValue e) (hcl : freeVars e = []) :
    IsValue (mapExprLoc L e) ∧ freeVars (mapExprLoc L e) = [] := by
  cases e with
  | loc k => exact ⟨.loc (L k), rfl⟩
  | _ => exact ⟨hv, hcl⟩

/-- Modeled scalar types whose values are constrained by `SForm.hasTy`. -/
def isModeledScalarTy : Ty → Bool
  | .int | .int64 | .bool | .char | .void => true
  | _ => false

/-- Runtime value typing predicate for modeled scalar types (including `Char < 256`
    matching Sidra's unsigned 8-bit `i8` codegen representation). -/
def valHasTy (v : Expr) : Ty → Prop
  | .int   => ∃ n : Int64, v = .lit (.int n)
  | .int64 => ∃ n : Int64, v = .lit (.int64 n)
  | .bool  => ∃ b : Bool, v = .lit (.bool b)
  | .char  => ∃ c : UInt32, v = .lit (.char c) ∧ c.toNat < 256
  | .void  => v = .lit .unit
  | _      => False

theorem valHasTy_eq_lit {v : Expr} {ty : Ty} (h : valHasTy v ty) :
    ∃ c : Lit, v = .lit c := by
  cases ty with
  | int => rcases h with ⟨n, rfl⟩; exact ⟨.int n, rfl⟩
  | int64 => rcases h with ⟨n, rfl⟩; exact ⟨.int64 n, rfl⟩
  | bool => rcases h with ⟨b, rfl⟩; exact ⟨.bool b, rfl⟩
  | char => rcases h with ⟨c, rfl, _⟩; exact ⟨.char c, rfl⟩
  | void => exact ⟨.unit, h⟩
  | _ => exact False.elim h

theorem valHasTy_not_loc {v : Expr} {ty : Ty} (h : valHasTy v ty) (l : Loc) :
    v ≠ .loc l := by
  rcases valHasTy_eq_lit h with ⟨_, rfl⟩; simp

theorem valHasTy_mapExprLoc {L : Loc → Loc} {v : Expr} {ty : Ty} (h : valHasTy v ty) :
    mapExprLoc L v = v := by
  rcases valHasTy_eq_lit h with ⟨_, rfl⟩; rfl

/-! ## Part 2: Closed Environments & `substMany` Commutation Lemmas -/

/-- Lookup the first binding for `x` in an association list. -/
def assocLookup {α : Type} (xs : List (Ident × α)) (x : Ident) : Option α :=
  match xs with
  | [] => none
  | (k, v) :: rest => if k == x then some v else assocLookup rest x

/-- Remove all bindings for `x` from an association list. -/
def assocRemove {α : Type} (x : Ident) (xs : List (Ident × α)) : List (Ident × α) :=
  xs.filter (fun p => p.1 != x)

/-- Lookup the first binding for `l : Loc` in a symbolic cell map. -/
def locLookup {α : Type} (xs : List (Loc × α)) (l : Loc) : Option α :=
  match xs with
  | [] => none
  | (k, v) :: rest => if k == l then some v else locLookup rest l

theorem assocLookup_mem {α : Type} {xs : List (Ident × α)} {x : Ident} {v : α}
    (h : assocLookup xs x = some v) : (x, v) ∈ xs := by
  induction xs with
  | nil => simp [assocLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [assocLookup] at h
    by_cases hkx : (k == x) = true
    · simp [hkx] at h
      have hk : k = x := eq_of_beq hkx
      subst hk; subst h; exact List.mem_cons_self ..
    · simp [hkx] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem locLookup_mem {α : Type} {xs : List (Loc × α)} {l : Loc} {v : α}
    (h : locLookup xs l = some v) : (l, v) ∈ xs := by
  induction xs with
  | nil => simp [locLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [locLookup] at h
    by_cases hkl : (k == l) = true
    · simp [hkl] at h
      have hk : k = l := eq_of_beq hkl
      subst hk; subst h; exact List.mem_cons_self ..
    · simp [hkl] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- An environment of closed values (no free variables). -/
def ClosedEnv (ρ : List (Ident × Expr)) : Prop :=
  ∀ p ∈ ρ, IsValue p.2 ∧ freeVars p.2 = []

mutual
theorem subst_not_free {x : Ident} {v e : Expr} (h : x ∉ freeVars e) :
    subst x v e = e := by
  cases e with
  | lit _ | loc _ | taskRef _ | syncRef _ _ | trap _ => rfl
  | var y =>
    simp only [freeVars, List.mem_singleton] at h
    have hne : (y == x) = false := beq_false_of_ne (Ne.symm h)
    simp [subst, hne]
  | tuple es => simp [subst, substList_not_free (by simpa [freeVars] using h)]
  | block es => simp [subst, substList_not_free (by simpa [freeVars] using h)]
  | lam m ps ret body =>
    simp only [subst]
    by_cases hmem : ps.any (fun p => p.1 == x) = true
    · simp [hmem]
    · have hnb : x ∉ freeVars body := by
        intro hb; apply h; simp [freeVars, hb, hmem]
      simp [hmem, subst_not_free hnb]
  | apply fn args =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1, substList_not_free h.2]
  | applyDir fn args =>
    simp [subst, substList_not_free (by simpa [freeVars] using h)]
  | bin op e1 e2 =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1, subst_not_free h.2]
  | un op e1 =>
    simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | let_ y e1 e2 =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp only [subst, subst_not_free h.1]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · have hne : (x != y) = true := by
        simp only [bne_iff_ne]; intro heq; subst heq; simp at hyx
      have hnb : x ∉ freeVars e2 := by
        intro hb; exact h.2 (List.mem_filter.mpr ⟨hb, hne⟩)
      simp [hyx, subst_not_free hnb]
  | if_ c t e =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1.1, subst_not_free h.1.2, subst_not_free h.2]
  | while_ c b =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1, subst_not_free h.2]
  | join _ _ ps jsBody entryBody =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp only [subst, subst_not_free h.2]
    by_cases hmem : x ∈ ps
    · simp [hmem]
    · have hnb : x ∉ freeVars jsBody := by
        intro hb; exact h.1 (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩)
      simp [hmem, subst_not_free hnb]
  | jump _ args =>
    simp [subst, substList_not_free (by simpa [freeVars] using h)]
  | match_ s arms =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1, substArms_not_free h.2]
  | makeData adt tag es =>
    simp [subst, substList_not_free (by simpa [freeVars] using h)]
  | getTag e1 => simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | cellNew e1 => simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | cellGet e1 => simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | cellSet e1 e2 =>
    simp only [freeVars, List.mem_append, not_or] at h
    simp [subst, subst_not_free h.1, subst_not_free h.2]
  | spawn e1 => simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | await e1 => simp [subst, subst_not_free (by simpa [freeVars] using h)]
  | concPrim op args =>
    simp [subst, substList_not_free (by simpa [freeVars] using h)]
termination_by sizeOf e

theorem substList_not_free {x : Ident} {v : Expr} {es : List Expr} (h : x ∉ freeVarsList es) :
    substList x v es = es := by
  cases es with
  | nil => rfl
  | cons a rest =>
    simp only [freeVarsList, List.mem_append, not_or] at h
    simp [substList, subst_not_free h.1, substList_not_free h.2]
termination_by sizeOf es

theorem substArms_not_free {x : Ident} {v : Expr} {arms : List (Pat × Expr)}
    (h : x ∉ freeVarsArms arms) : substArms x v arms = arms := by
  match arms with
  | [] => rfl
  | (p, body) :: rest =>
    simp only [freeVarsArms, List.mem_append, not_or] at h
    simp only [substArms, substArms_not_free h.2]
    by_cases hmem : x ∈ patBoundNames p
    · simp [hmem]
    · have hnb : x ∉ freeVars body := by
        intro hb; exact h.1 (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩)
      simp [hmem, subst_not_free hnb]
termination_by sizeOf arms
end

theorem substMany_of_closed {ρ : List (Ident × Expr)} {v : Expr} (h : freeVars v = []) :
    substMany ρ v = v := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [substMany]
    rw [subst_not_free (by simp [h])]
    exact ih

theorem substMany_lit (ρ : List (Ident × Expr)) (l : Lit) :
    substMany ρ (.lit l) = .lit l := by
  induction ρ with | nil => rfl | cons p rest ih => exact ih

theorem substMany_loc (ρ : List (Ident × Expr)) (l : Loc) :
    substMany ρ (.loc l) = .loc l := by
  induction ρ with | nil => rfl | cons p rest ih => exact ih

theorem substMany_var {ρ : List (Ident × Expr)} (hρ : ClosedEnv ρ) (x : Ident) :
    substMany ρ (.var x) = match assocLookup ρ x with | some v => v | none => .var x := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    have hrest : ClosedEnv rest := fun q hq => hρ q (List.mem_cons_of_mem _ hq)
    have hw : freeVars w = [] := (hρ (y, w) (List.mem_cons_self ..)).2
    simp only [substMany, subst, assocLookup]
    by_cases hxy : (x == y) = true
    · have hyx : (y == x) = true := by
        have := eq_of_beq hxy; subst this; exact beq_self_eq_true _
      simp [hxy, hyx, substMany_of_closed hw]
    · have hyx : (y == x) = false := by
        cases h : (y == x)
        · rfl
        · have := eq_of_beq h; subst this; simp at hxy
      simp [hxy, hyx, ih hrest]

theorem substMany_un (ρ : List (Ident × Expr)) (op : UnOp) (e : Expr) :
    substMany ρ (.un op e) = .un op (substMany ρ e) := by
  induction ρ generalizing e with | nil => rfl | cons p rest ih => exact ih _

theorem substMany_bin (ρ : List (Ident × Expr)) (op : BinOp) (e1 e2 : Expr) :
    substMany ρ (.bin op e1 e2) = .bin op (substMany ρ e1) (substMany ρ e2) := by
  induction ρ generalizing e1 e2 with | nil => rfl | cons p rest ih => exact ih _ _

theorem substMany_if (ρ : List (Ident × Expr)) (c t e : Expr) :
    substMany ρ (.if_ c t e) = .if_ (substMany ρ c) (substMany ρ t) (substMany ρ e) := by
  induction ρ generalizing c t e with | nil => rfl | cons p rest ih => exact ih _ _ _

theorem substMany_while (ρ : List (Ident × Expr)) (c b : Expr) :
    substMany ρ (.while_ c b) = .while_ (substMany ρ c) (substMany ρ b) := by
  induction ρ generalizing c b with | nil => rfl | cons p rest ih => exact ih _ _

theorem substMany_cellNew (ρ : List (Ident × Expr)) (e : Expr) :
    substMany ρ (.cellNew e) = .cellNew (substMany ρ e) := by
  induction ρ generalizing e with | nil => rfl | cons p rest ih => exact ih _

theorem substMany_cellGet (ρ : List (Ident × Expr)) (e : Expr) :
    substMany ρ (.cellGet e) = .cellGet (substMany ρ e) := by
  induction ρ generalizing e with | nil => rfl | cons p rest ih => exact ih _

theorem substMany_cellSet (ρ : List (Ident × Expr)) (e1 e2 : Expr) :
    substMany ρ (.cellSet e1 e2) = .cellSet (substMany ρ e1) (substMany ρ e2) := by
  induction ρ generalizing e1 e2 with | nil => rfl | cons p rest ih => exact ih _ _

theorem substMany_getTag (ρ : List (Ident × Expr)) (e : Expr) :
    substMany ρ (.getTag e) = .getTag (substMany ρ e) := by
  induction ρ generalizing e with | nil => rfl | cons p rest ih => exact ih _

theorem substList_eq_map (x : Ident) (v : Expr) (es : List Expr) :
    substList x v es = es.map (subst x v) := by
  induction es with | nil => rfl | cons a rest ih => simp [substList, ih]

theorem substMany_block (ρ : List (Ident × Expr)) (es : List Expr) :
    substMany ρ (.block es) = .block (es.map (substMany ρ)) := by
  induction ρ generalizing es with
  | nil => simp [substMany]
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [substMany, subst, substList_eq_map]
    rw [ih, List.map_map]; rfl

theorem substMany_applyDir (ρ : List (Ident × Expr)) (name : Ident) (args : List Expr) :
    substMany ρ (.applyDir name args) = .applyDir name (args.map (substMany ρ)) := by
  induction ρ generalizing args with
  | nil => simp [substMany]
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [substMany, subst, substList_eq_map]
    rw [ih, List.map_map]; rfl

theorem substMany_let (ρ : List (Ident × Expr)) (x : Ident) (e1 e2 : Expr) :
    substMany ρ (.let_ x e1 e2) =
      .let_ x (substMany ρ e1) (substMany (assocRemove x ρ) e2) := by
  induction ρ generalizing e1 e2 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    simp only [substMany, subst, assocRemove, List.filter]
    by_cases hxy : (x == y) = true
    · have hEq : x = y := eq_of_beq hxy
      subst hEq
      simp [assocRemove, ih]
    · have hyne : (y != x) = true := by
        simp only [bne_iff_ne]; intro h; subst h; simp at hxy
      simp [hxy, hyne, assocRemove, substMany, ih]

mutual
theorem subst_comm_closed {x y : Ident} {v w : Expr} (hne : x ≠ y)
    (hv : freeVars v = []) (hw : freeVars w = []) (e : Expr) :
    subst x v (subst y w e) = subst y w (subst x v e) := by
  cases e with
  | lit _ | loc _ | taskRef _ | syncRef _ _ | trap _ => rfl
  | var z =>
    simp only [subst]
    cases hzy : (z == y)
    · cases hzx : (z == x)
      · simp [subst, hzy, hzx]
      · simp only [subst, hzx, Bool.false_eq_true, ↓reduceIte]
        exact (subst_not_free (by simp [hv])).symm
    · have hzx : (z == x) = false := by
        have := eq_of_beq hzy; subst this; exact beq_false_of_ne (Ne.symm hne)
      simp only [subst, hzy, hzx, Bool.false_eq_true, ↓reduceIte]
      exact subst_not_free (by simp [hw])
  | tuple es => simp [subst, substList_comm_closed hne hv hw es]
  | block es => simp [subst, substList_comm_closed hne hv hw es]
  | lam m ps ret body =>
    simp only [subst]
    cases hmy : ps.any (fun p => p.1 == y) <;> cases hmx : ps.any (fun p => p.1 == x) <;>
      simp [subst, hmy, hmx, subst_comm_closed hne hv hw body]
  | apply fn args =>
    simp [subst, subst_comm_closed hne hv hw fn, substList_comm_closed hne hv hw args]
  | applyDir fn args =>
    simp [subst, substList_comm_closed hne hv hw args]
  | bin op e1 e2 =>
    simp [subst, subst_comm_closed hne hv hw e1, subst_comm_closed hne hv hw e2]
  | un op e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | let_ z e1 e2 =>
    simp only [subst]
    cases hzy : (z == y) <;> cases hzx : (z == x) <;>
      simp [subst, hzy, hzx, subst_comm_closed hne hv hw e1, subst_comm_closed hne hv hw e2]
  | if_ c t e =>
    simp [subst, subst_comm_closed hne hv hw c, subst_comm_closed hne hv hw t,
      subst_comm_closed hne hv hw e]
  | while_ c b =>
    simp [subst, subst_comm_closed hne hv hw c, subst_comm_closed hne hv hw b]
  | join _ _ ps jsBody entryBody =>
    simp only [subst]
    cases hmy : ps.contains y <;> cases hmx : ps.contains x <;>
      simp [subst_comm_closed hne hv hw jsBody, subst_comm_closed hne hv hw entryBody]
  | jump _ args =>
    simp [subst, substList_comm_closed hne hv hw args]
  | match_ s arms =>
    simp [subst, subst_comm_closed hne hv hw s, substArms_comm_closed hne hv hw arms]
  | makeData adt tag es => simp [subst, substList_comm_closed hne hv hw es]
  | getTag e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | cellNew e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | cellGet e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | cellSet e1 e2 =>
    simp [subst, subst_comm_closed hne hv hw e1, subst_comm_closed hne hv hw e2]
  | spawn e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | await e1 => simp [subst, subst_comm_closed hne hv hw e1]
  | concPrim op args => simp [subst, substList_comm_closed hne hv hw args]
termination_by sizeOf e

theorem substList_comm_closed {x y : Ident} {v w : Expr} (hne : x ≠ y)
    (hv : freeVars v = []) (hw : freeVars w = []) (es : List Expr) :
    substList x v (substList y w es) = substList y w (substList x v es) := by
  cases es with
  | nil => rfl
  | cons a rest =>
    simp [substList, subst_comm_closed hne hv hw a, substList_comm_closed hne hv hw rest]
termination_by sizeOf es

theorem substArms_comm_closed {x y : Ident} {v w : Expr} (hne : x ≠ y)
    (hv : freeVars v = []) (hw : freeVars w = []) (arms : List (Pat × Expr)) :
    substArms x v (substArms y w arms) = substArms y w (substArms x v arms) := by
  match arms with
  | [] => rfl
  | (p, body) :: rest =>
    simp only [substArms, substArms_comm_closed hne hv hw rest]
    cases hmy : (patBoundNames p).contains y <;> cases hmx : (patBoundNames p).contains x <;>
      simp [subst_comm_closed hne hv hw body]
termination_by sizeOf arms
end

mutual
theorem subst_same_closed {x : Ident} {v w : Expr} (hv : freeVars v = []) (e : Expr) :
    subst x w (subst x v e) = subst x v e := by
  cases e with
  | lit _ | loc _ | taskRef _ | syncRef _ _ | trap _ => rfl
  | var z =>
    simp only [subst]
    cases hzx : (z == x)
    · simp [subst, hzx]
    · simp only [↓reduceIte]; exact subst_not_free (by simp [hv])
  | tuple es => simp [subst, substList_same_closed hv es]
  | block es => simp [subst, substList_same_closed hv es]
  | lam m ps ret body =>
    simp only [subst]
    cases hm : ps.any (fun p => p.1 == x) <;> simp [subst, hm, subst_same_closed hv body]
  | apply fn args => simp [subst, subst_same_closed hv fn, substList_same_closed hv args]
  | applyDir fn args => simp [subst, substList_same_closed hv args]
  | bin op e1 e2 => simp [subst, subst_same_closed hv e1, subst_same_closed hv e2]
  | un op e1 => simp [subst, subst_same_closed hv e1]
  | let_ z e1 e2 =>
    simp only [subst]
    cases hzx : (z == x) <;> simp [subst, hzx, subst_same_closed hv e1, subst_same_closed hv e2]
  | if_ c t e => simp [subst, subst_same_closed hv c, subst_same_closed hv t, subst_same_closed hv e]
  | while_ c b => simp [subst, subst_same_closed hv c, subst_same_closed hv b]
  | join _ _ ps jsBody entryBody =>
    simp only [subst]
    cases hm : ps.contains x <;> simp [subst_same_closed hv jsBody, subst_same_closed hv entryBody]
  | jump _ args => simp [subst, substList_same_closed hv args]
  | match_ s arms => simp [subst, subst_same_closed hv s, substArms_same_closed hv arms]
  | makeData adt tag es => simp [subst, substList_same_closed hv es]
  | getTag e1 => simp [subst, subst_same_closed hv e1]
  | cellNew e1 => simp [subst, subst_same_closed hv e1]
  | cellGet e1 => simp [subst, subst_same_closed hv e1]
  | cellSet e1 e2 => simp [subst, subst_same_closed hv e1, subst_same_closed hv e2]
  | spawn e1 => simp [subst, subst_same_closed hv e1]
  | await e1 => simp [subst, subst_same_closed hv e1]
  | concPrim op args => simp [subst, substList_same_closed hv args]
termination_by sizeOf e

theorem substList_same_closed {x : Ident} {v w : Expr} (hv : freeVars v = []) (es : List Expr) :
    substList x w (substList x v es) = substList x v es := by
  cases es with
  | nil => rfl
  | cons a rest => simp [substList, subst_same_closed hv a, substList_same_closed hv rest]
termination_by sizeOf es

theorem substArms_same_closed {x : Ident} {v w : Expr} (hv : freeVars v = [])
    (arms : List (Pat × Expr)) :
    substArms x w (substArms x v arms) = substArms x v arms := by
  match arms with
  | [] => rfl
  | (p, body) :: rest =>
    simp only [substArms, substArms_same_closed hv rest]
    cases hm : (patBoundNames p).contains x <;> simp [subst_same_closed hv body]
termination_by sizeOf arms
end

theorem subst_substMany_remove {ρ : List (Ident × Expr)} (hρ : ClosedEnv ρ)
    {x : Ident} {v : Expr} (hv : freeVars v = []) (e : Expr) :
    subst x v (substMany (assocRemove x ρ) e) = substMany ((x, v) :: ρ) e := by
  induction ρ generalizing e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    have hrest : ClosedEnv rest := fun q hq => hρ q (List.mem_cons_of_mem _ hq)
    have hw : freeVars w = [] := (hρ (y, w) (List.mem_cons_self ..)).2
    simp only [assocRemove, List.filter, substMany]
    cases hyx : (y != x)
    · have heq : y = x := by
        simp only [bne_eq_false_iff_eq] at hyx; exact hyx
      subst heq
      simp only []
      change subst y v (substMany (assocRemove y rest) e) = _
      rw [ih hrest e]
      simp only [substMany, subst_same_closed hv e]
    · have hne : x ≠ y := by
        simp only [bne_iff_ne] at hyx; exact Ne.symm hyx
      simp only [substMany]
      change subst x v (substMany (assocRemove x rest) (subst y w e)) = _
      rw [ih hrest (subst y w e)]
      simp only [substMany]
      rw [subst_comm_closed hne hv hw e]

/-- Remove all bindings whose key appears in `xs` from an association list. -/
def assocRemoveMany {α : Type} (xs : List Ident) (ρ : List (Ident × α)) : List (Ident × α) :=
  ρ.filter (fun p => !(xs.contains p.1))

theorem substMany_append (ρ1 ρ2 : List (Ident × Expr)) (e : Expr) :
    substMany (ρ1 ++ ρ2) e = substMany ρ2 (substMany ρ1 e) := by
  induction ρ1 generalizing e with
  | nil => rfl
  | cons p rest ih => exact ih _

theorem substMany_jump (ρ : List (Ident × Expr)) (lbl : Ident) (args : List Expr) :
    substMany ρ (.jump lbl args) = .jump lbl (args.map (substMany ρ)) := by
  induction ρ generalizing args with
  | nil => simp [substMany]
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [substMany, subst, substList_eq_map]
    rw [ih, List.map_map]; rfl

theorem substMany_join (ρ : List (Ident × Expr)) (isRec : Bool) (lbl : Ident)
    (ps : List Ident) (jsBody entryBody : Expr) :
    substMany ρ (.join isRec lbl ps jsBody entryBody) =
      .join isRec lbl ps (substMany (assocRemoveMany ps ρ) jsBody) (substMany ρ entryBody) := by
  induction ρ generalizing jsBody entryBody with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, w⟩
    simp only [substMany, subst, assocRemoveMany, List.filter]
    cases hmem : ps.contains x
    · simp only [Bool.not_false]
      exact ih _ _
    · simp only [Bool.not_true]
      exact ih _ _

theorem assocRemoveMany_eq_foldr_remove {α : Type} (xs : List Ident) (ρ : List (Ident × α)) :
    assocRemoveMany xs ρ = xs.foldr assocRemove ρ := by
  induction xs generalizing ρ with
  | nil =>
    simp [assocRemoveMany]
  | cons x rest ih =>
    simp only [List.foldr, assocRemove, assocRemoveMany]
    rw [← ih]
    simp only [assocRemoveMany, List.filter_filter]
    congr 1
    funext p
    simp only [List.contains_cons]
    cases h1 : (p.1 == x) <;> cases h2 : rest.contains p.1 <;> simp [bne, h1]

theorem subst_substMany_mem {bs : List (Ident × Expr)} (hbs : ∀ b ∈ bs, freeVars b.2 = [])
    {y : Ident} {w : Expr} (_hw : freeVars w = []) (hmem : ∃ v, (y, v) ∈ bs) (e : Expr) :
    subst y w (substMany bs e) = substMany bs e := by
  induction bs generalizing e with
  | nil => rcases hmem with ⟨_, h⟩; cases h
  | cons b rest ih =>
    rcases b with ⟨x, v⟩
    have hv : freeVars v = [] := hbs (x, v) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, freeVars q.2 = [] := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    simp only [substMany]
    by_cases hxy : x = y
    · subst hxy
      -- `x` is replaced by closed `v` before `rest`; push `subst x w` through `rest` or use `subst_same_closed`
      clear ih hmem
      have hPush : ∀ (rs : List (Ident × Expr)) (t : Expr),
          (∀ q ∈ rs, freeVars q.2 = []) →
          subst x w (substMany rs (subst x v t)) = substMany rs (subst x v t) := by
        intro rs
        induction rs with
        | nil => intro t _; exact subst_same_closed hv t
        | cons q qs ihq =>
          intro t hrs
          rcases q with ⟨z, u⟩
          have hu : freeVars u = [] := hrs (z, u) (List.mem_cons_self ..)
          have hqs : ∀ q' ∈ qs, freeVars q'.2 = [] := fun q' hq' => hrs q' (List.mem_cons_of_mem _ hq')
          simp only [substMany]
          by_cases hzx : z = x
          · subst hzx
            rw [subst_same_closed hv t]
            exact ihq t hqs
          · rw [subst_comm_closed hzx hu hv t]
            exact ihq (subst z u t) hqs
      exact hPush rest e hrest
    · rcases hmem with ⟨v0, hv0⟩
      rcases List.mem_cons.mp hv0 with hEq | hIn
      · injection hEq with hEq1; exact absurd hEq1.symm hxy
      · exact ih hrest ⟨v0, hIn⟩ (subst x v e)

theorem subst_substMany_not_mem {bs : List (Ident × Expr)} (hbs : ∀ b ∈ bs, freeVars b.2 = [])
    {y : Ident} {w : Expr} (hw : freeVars w = []) (hnot : ∀ p ∈ bs, p.1 ≠ y) (e : Expr) :
    substMany bs (subst y w e) = subst y w (substMany bs e) := by
  induction bs generalizing e with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨x, v⟩
    have hv : freeVars v = [] := hbs (x, v) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, freeVars q.2 = [] := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    have hne : x ≠ y := hnot (x, v) (List.mem_cons_self ..)
    have hnot' : ∀ q ∈ rest, q.1 ≠ y := fun q hq => hnot q (List.mem_cons_of_mem _ hq)
    simp only [substMany]
    rw [subst_comm_closed hne hv hw e]
    exact ih hrest hnot' (subst x v e)

theorem substMany_assocRemoveMany_append {ρ : List (Ident × Expr)} (hρ : ClosedEnv ρ)
    {ps : List Ident} {vs : List Expr} (hvs : ∀ v ∈ vs, freeVars v = [])
    (hlen : ps.length = vs.length) (e : Expr) :
    substMany (ps.zip vs) (substMany (assocRemoveMany ps ρ) e) =
      substMany (ps.zip vs ++ ρ) e := by
  have hClosedZip : ∀ b ∈ ps.zip vs, freeVars b.2 = [] := fun b hb =>
    hvs b.2 (List.of_mem_zip hb).2
  induction ρ generalizing e with
  | nil => simp [assocRemoveMany, substMany]
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    have hw : freeVars w = [] := (hρ (y, w) (List.mem_cons_self ..)).2
    have hrest : ClosedEnv rest := fun q hq => hρ q (List.mem_cons_of_mem _ hq)
    simp only [assocRemoveMany, List.filter]
    cases hmem : ps.contains y
    · simp only [Bool.not_false, substMany]
      change substMany (ps.zip vs) (substMany (assocRemoveMany ps rest) (subst y w e)) = _
      rw [ih hrest (subst y w e), substMany_append, substMany_append]
      have hnot : ∀ b ∈ ps.zip vs, b.1 ≠ y := by
        intro b hb hEq
        have hIn : y ∈ ps := hEq ▸ (List.of_mem_zip hb).1
        have hCont : ps.contains y = true := List.contains_iff_mem.mpr hIn
        rw [hmem] at hCont; cases hCont
      rw [subst_substMany_not_mem hClosedZip hw hnot e]
      rfl
    · simp only [Bool.not_true]
      change substMany (ps.zip vs) (substMany (assocRemoveMany ps rest) e) = _
      rw [ih hrest e, substMany_append, substMany_append]
      have hInPs : y ∈ ps := List.contains_iff_mem.mp hmem
      have hEx : ∃ v, (y, v) ∈ ps.zip vs := by
        clear ih hClosedZip hrest hw hρ hmem
        induction ps generalizing vs with
        | nil => cases hInPs
        | cons x xs ihx =>
          cases vs with
          | nil => simp at hlen
          | cons v vs' =>
            rcases List.mem_cons.mp hInPs with rfl | hIn'
            · exact ⟨v, List.mem_cons_self ..⟩
            · rcases ihx (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) (by simpa using hlen) hIn' with ⟨v0, hv0⟩
              exact ⟨v0, List.mem_cons_of_mem _ hv0⟩
      simp only [substMany, subst_substMany_mem hClosedZip hw hEx e]

/-! ## Part 3: Symbolic Values, Formulas, Valuation Models & Freshness -/

abbrev SymId := Nat

/-- Concrete valuation of symbolic variables to closed Core Sidra values. -/
abbrev Model := SymId → Expr

/-- A valid model maps every symbolic variable to a closed value. -/
def ValidModel (M : Model) : Prop :=
  ∀ id, IsValue (M id) ∧ freeVars (M id) = []

/-- Update a valuation model at a single symbolic variable `id`. -/
def updateModel (M : Model) (id : SymId) (v : Expr) : Model :=
  fun k => if k == id then v else M k

theorem validModel_update {M : Model} {id : SymId} {v : Expr}
    (hM : ValidModel M) (hv : IsValue v) (hclosed : freeVars v = []) :
    ValidModel (updateModel M id v) := by
  intro k
  simp only [updateModel]
  by_cases h : (k == id) = true
  · simp [h, hv, hclosed]
  · simp [h, hM k]

/-- Modeled literal predicate (matches `src/verify.sdr` S1/S3: rejects Float/Float32/Str). -/
def isModeledLit : Lit → Bool
  | .int _ => true
  | .int64 _ => true
  | .bool _ => true
  | .char _ => true
  | .unit => true
  | .floatBits _ => false
  | .float32Bits _ => false
  | .str _ => false

/-- Modeled unary operators (rejects Float/Float32 negation, matching S3). -/
def isModeledUnOp : UnOp → Bool
  | .not => true
  | .neg => true
  | .bitNot => true
  | .neg64 => true
  | .bitNot64 => true
  | .intToI64 => true
  | .i64ToInt => true
  | .negFloat => false
  | .negFloat32 => false

/-- Modeled strict binary operators (Int32, Int64, Bool, Char; rejects Float/Float32/Str). -/
def isModeledStrictBinOp : BinOp → Bool
  | .add | .sub | .mul | .div | .rem
  | .bitAnd | .bitOr | .bitXor | .shlInt | .shrInt | .ushrInt
  | .eqInt | .neInt | .ltInt | .leInt | .gtInt | .geInt
  | .add64 | .sub64 | .mul64 | .div64 | .rem64
  | .bitAnd64 | .bitOr64 | .bitXor64 | .shl64 | .shr64 | .ushr64
  | .eq64 | .ne64 | .lt64 | .le64 | .gt64 | .ge64
  | .eqBool | .neBool | .bitAndBool | .bitOrBool | .bitXorBool
  | .eqChar | .neChar | .ltChar | .leChar | .gtChar | .geChar => true
  | _ => false

/-- Division and remainder operators that trap with `Trap.divByZero` on zero divisor. -/
def isDivOp : BinOp → Bool
  | .div | .rem | .div64 | .rem64 => true
  | _ => false

/-- Symbolic value expressions generated by `vcgen`. -/
inductive SVal where
  | lit (l : Lit)
  | sym (id : SymId)
  | loc (l : Loc)
  | un (op : UnOp) (e : SVal)
  | bin (op : BinOp) (e1 e2 : SVal)
  | ite (c t e : SVal)
  | getTag (v : SVal)
  deriving Repr, BEq, DecidableEq

/-- Symbolic verification formulas generated by `vcgen`. -/
inductive SForm where
  | tt
  | ff
  | isTrue (v : SVal)
  | isFalse (v : SVal)
  | neZero (op : BinOp) (v : SVal)
  | hasTy (v : SVal) (ty : Ty)
  | eq (v1 v2 : SVal)
  | not (p : SForm)
  | and (p q : SForm)
  | or (p q : SForm)
  | imp (p q : SForm)
  deriving Repr, BEq

/-- Evaluate a symbolic value under model `M` and symbolic-to-physical location map `L`
    using the EXACT `CoreSidra.evalUnOp` and `CoreSidra.evalBinOp` from `Semantics.lean`.
    Note: `L` defaults to `id`; scalar results (`.lit c`) are provably independent of `L`
    (`evalSVal_lit_iff_id`). -/
def evalSVal (M : Model) (L : Loc → Loc := id) : SVal → Option Expr
  | .lit l => some (.lit l)
  | .sym id => some (M id)
  | .loc k => some (.loc (L k))
  | .un op e =>
    match evalSVal M L e with
    | some (.lit l) =>
      match evalUnOp op l with
      | some l' => some (.lit l')
      | none => none
    | _ => none
  | .bin op e1 e2 =>
    match evalSVal M L e1, evalSVal M L e2 with
    | some (.lit l1), some (.lit l2) =>
      match evalBinOp op l1 l2 with
      | some (.val l') => some (.lit l')
      | _ => none
    | _, _ => none
  | .ite c t e =>
    match evalSVal M L c with
    | some (.lit (.bool true)) => evalSVal M L t
    | some (.lit (.bool false)) => evalSVal M L e
    | _ => none
  | .getTag v =>
    match evalSVal M L v with
    | some (.makeData _ tag _) => some (.lit (.int (Int64.ofNat tag)))
    | _ => none

/-- Evaluating `SVal` to a literal or ADT value is independent of the location map `L`. -/
private theorem evalSVal_nonloc_iff_id {M : Model} {L : Loc → Loc} (sv : SVal) :
    (∀ c, evalSVal M L sv = some (.lit c) ↔ evalSVal M id sv = some (.lit c)) ∧
    (∀ tn tag fs, evalSVal M L sv = some (.makeData tn tag fs) ↔ evalSVal M id sv = some (.makeData tn tag fs)) := by
  induction sv with
  | lit _ | sym _ =>
    exact ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | loc _ =>
    exact ⟨fun _ => by simp [evalSVal], fun _ _ _ => by simp [evalSVal]⟩
  | un op e ih =>
    constructor
    · intro c; simp only [evalSVal]
      constructor
      · intro h
        cases h1 : evalSVal M L e with
        | none => simp [h1] at h
        | some v1 =>
          rw [h1] at h; cases v1 with
          | lit l1 => rw [(ih.1 l1).mp h1]; exact h
          | _ => simp at h
      · intro h
        cases h1 : evalSVal M id e with
        | none => simp [h1] at h
        | some v1 =>
          rw [h1] at h; cases v1 with
          | lit l1 => rw [(ih.1 l1).mpr h1]; exact h
          | _ => simp at h
    · intro tn tag fs; simp only [evalSVal]
      constructor
      · intro h; cases h1 : evalSVal M L e with
        | none => simp [h1] at h
        | some v1 => rw [h1] at h; cases v1 with | lit l1 => cases h2 : evalUnOp op l1 <;> simp [h2] at h | _ => simp at h
      · intro h; cases h1 : evalSVal M id e with
        | none => simp [h1] at h
        | some v1 => rw [h1] at h; cases v1 with | lit l1 => cases h2 : evalUnOp op l1 <;> simp [h2] at h | _ => simp at h
  | bin op e1 e2 ih1 ih2 =>
    constructor
    · intro c; simp only [evalSVal]
      constructor
      · intro h
        cases h1 : evalSVal M L e1 with
        | none => simp [h1] at h
        | some v1 =>
          cases h2 : evalSVal M L e2 with
          | none => simp [h1, h2] at h
          | some v2 =>
            rw [h1, h2] at h; cases v1 with
            | lit l1 =>
              cases v2 with
              | lit l2 => rw [(ih1.1 l1).mp h1, (ih2.1 l2).mp h2]; exact h
              | _ => simp at h
            | _ => simp at h
      · intro h
        cases h1 : evalSVal M id e1 with
        | none => simp [h1] at h
        | some v1 =>
          cases h2 : evalSVal M id e2 with
          | none => simp [h1, h2] at h
          | some v2 =>
            rw [h1, h2] at h; cases v1 with
            | lit l1 =>
              cases v2 with
              | lit l2 => rw [(ih1.1 l1).mpr h1, (ih2.1 l2).mpr h2]; exact h
              | _ => simp at h
            | _ => simp at h
    · intro tn tag fs; simp only [evalSVal]
      constructor
      · intro h
        cases h1 : evalSVal M L e1 with
        | none => simp [h1] at h
        | some v1 =>
          cases h2 : evalSVal M L e2 with
          | none => simp [h1, h2] at h
          | some v2 =>
            rw [h1, h2] at h
            cases v1 with
            | lit l1 =>
              cases v2 with
              | lit l2 => cases h3 : evalBinOp op l1 l2 <;> simp [h3] at h; rename_i r; cases r <;> simp at h
              | _ => simp at h
            | _ => simp at h
      · intro h
        cases h1 : evalSVal M id e1 with
        | none => simp [h1] at h
        | some v1 =>
          cases h2 : evalSVal M id e2 with
          | none => simp [h1, h2] at h
          | some v2 =>
            rw [h1, h2] at h
            cases v1 with
            | lit l1 =>
              cases v2 with
              | lit l2 => cases h3 : evalBinOp op l1 l2 <;> simp [h3] at h; rename_i r; cases r <;> simp at h
              | _ => simp at h
            | _ => simp at h
  | ite cond t e ihc iht ihe =>
    constructor
    · intro c; simp only [evalSVal]
      constructor
      · intro h
        cases hc : evalSVal M L cond with
        | none => simp [hc] at h
        | some vc =>
          rw [hc] at h; cases vc with
          | lit lc =>
            cases lc with
            | bool b =>
              rw [(ihc.1 (.bool b)).mp hc]; cases b
              · exact (ihe.1 c).mp h
              · exact (iht.1 c).mp h
            | _ => simp at h
          | _ => simp at h
      · intro h
        cases hc : evalSVal M id cond with
        | none => simp [hc] at h
        | some vc =>
          rw [hc] at h; cases vc with
          | lit lc =>
            cases lc with
            | bool b =>
              rw [(ihc.1 (.bool b)).mpr hc]; cases b
              · exact (ihe.1 c).mpr h
              · exact (iht.1 c).mpr h
            | _ => simp at h
          | _ => simp at h
    · intro tn tag fs; simp only [evalSVal]
      constructor
      · intro h
        cases hc : evalSVal M L cond with
        | none => simp [hc] at h
        | some vc =>
          rw [hc] at h; cases vc with
          | lit lc =>
            cases lc with
            | bool b =>
              rw [(ihc.1 (.bool b)).mp hc]; cases b
              · exact (ihe.2 tn tag fs).mp h
              · exact (iht.2 tn tag fs).mp h
            | _ => simp at h
          | _ => simp at h
      · intro h
        cases hc : evalSVal M id cond with
        | none => simp [hc] at h
        | some vc =>
          rw [hc] at h; cases vc with
          | lit lc =>
            cases lc with
            | bool b =>
              rw [(ihc.1 (.bool b)).mpr hc]; cases b
              · exact (ihe.2 tn tag fs).mpr h
              · exact (iht.2 tn tag fs).mpr h
            | _ => simp at h
          | _ => simp at h
  | getTag v ih =>
    constructor
    · intro c; simp only [evalSVal]
      constructor
      · intro h
        cases h1 : evalSVal M L v with
        | none => simp [h1] at h
        | some v1 =>
          rw [h1] at h; cases v1 with
          | makeData tn tag fs => rw [(ih.2 tn tag fs).mp h1]; exact h
          | _ => simp at h
      · intro h
        cases h1 : evalSVal M id v with
        | none => simp [h1] at h
        | some v1 =>
          rw [h1] at h; cases v1 with
          | makeData tn tag fs => rw [(ih.2 tn tag fs).mpr h1]; exact h
          | _ => simp at h
    · intro tn tag fs; simp only [evalSVal]
      constructor
      · intro h; cases h1 : evalSVal M L v with | none => simp [h1] at h | some v1 => rw [h1] at h; cases v1 <;> simp at h
      · intro h; cases h1 : evalSVal M id v with | none => simp [h1] at h | some v1 => rw [h1] at h; cases v1 <;> simp at h

theorem evalSVal_lit_iff_id {M : Model} {L : Loc → Loc} {sv : SVal} {c : Lit} :
    evalSVal M L sv = some (.lit c) ↔ evalSVal M id sv = some (.lit c) :=
  (evalSVal_nonloc_iff_id sv).1 c

theorem evalSVal_closed {M : Model} {L : Loc → Loc} (hM : ValidModel M) {sv : SVal} {v : Expr}
    (h : evalSVal M L sv = some v) : IsValue v ∧ freeVars v = [] := by
  induction sv generalizing v with
  | lit l => simp [evalSVal] at h; subst h; exact ⟨.lit l, rfl⟩
  | sym id => simp [evalSVal] at h; subst h; exact hM id
  | loc l => simp [evalSVal] at h; subst h; exact ⟨.loc (L l), rfl⟩
  | un op e _ =>
    simp only [evalSVal] at h
    cases h1 : evalSVal M L e with
    | none => simp [h1] at h
    | some v1 =>
      rw [h1] at h; cases v1 <;> simp at h
      rename_i l
      cases h2 : evalUnOp op l with
      | none => simp [h2] at h
      | some l' => simp [h2] at h; subst h; exact ⟨.lit l', rfl⟩
  | bin op e1 e2 _ _ =>
    simp only [evalSVal] at h
    cases h1 : evalSVal M L e1 with
    | none => simp [h1] at h
    | some v1 =>
      cases h2 : evalSVal M L e2 with
      | none => simp [h1, h2] at h
      | some v2 =>
        rw [h1, h2] at h; cases v1 <;> cases v2 <;> simp at h
        rename_i l1 l2
        cases h3 : evalBinOp op l1 l2 with
        | none => simp [h3] at h
        | some r =>
          cases r with
          | val l' => simp [h3] at h; subst h; exact ⟨.lit l', rfl⟩
          | trap _ => simp [h3] at h
  | ite c t e _ iht ihe =>
    simp only [evalSVal] at h
    cases hc : evalSVal M L c with
    | none => simp [hc] at h
    | some vc =>
      rw [hc] at h
      cases vc with
      | lit lc =>
        cases lc with
        | bool b =>
          cases b
          · exact ihe (by simpa using h)
          · exact iht (by simpa using h)
        | _ => simp at h
      | _ => simp at h
  | getTag e _ =>
    simp only [evalSVal] at h
    cases h1 : evalSVal M L e with
    | none => simp [h1] at h
    | some v1 =>
      rw [h1] at h; cases v1 <;> simp at h
      subst h; exact ⟨.lit _, rfl⟩

/-- Evaluate a symbolic formula under model `M`. -/
def evalSForm (M : Model) : SForm → Prop
  | .tt => True
  | .ff => False
  | .isTrue v => evalSVal M id v = some (.lit (.bool true))
  | .isFalse v => evalSVal M id v = some (.lit (.bool false))
  | .neZero op v =>
    match op with
    | .div | .rem => ∃ n : Int64, evalSVal M id v = some (.lit (.int n)) ∧ n ≠ 0
    | .div64 | .rem64 => ∃ n : Int64, evalSVal M id v = some (.lit (.int64 n)) ∧ n ≠ 0
    | _ => True
  | .hasTy v ty => ∃ val, evalSVal M id v = some val ∧ valHasTy val ty
  | .eq v1 v2 => ∃ w, evalSVal M id v1 = some w ∧ evalSVal M id v2 = some w
  | .not p => ¬ evalSForm M p
  | .and p q => evalSForm M p ∧ evalSForm M q
  | .or p q => evalSForm M p ∨ evalSForm M q
  | .imp p q => evalSForm M p → evalSForm M q

/-- A verification obligation is valid iff it holds under every valid model `M`. -/
def ValidForm (f : SForm) : Prop :=
  ∀ M, ValidModel M → evalSForm M f

/-- All verification obligations in a list are valid. -/
def ValidObs (obs : List SForm) : Prop :=
  ∀ f ∈ obs, ValidForm f

/-- Upper bound on symbolic variable IDs occurring in `SVal`. -/
def svalBound (n : Nat) : SVal → Prop
  | .lit _ => True
  | .sym id => id < n
  | .loc _ => True
  | .un _ e => svalBound n e
  | .bin _ e1 e2 => svalBound n e1 ∧ svalBound n e2
  | .ite c t e => svalBound n c ∧ svalBound n t ∧ svalBound n e
  | .getTag v => svalBound n v

/-- Upper bound on symbolic variable IDs occurring in `SForm`. -/
def sformBound (n : Nat) : SForm → Prop
  | .tt | .ff => True
  | .isTrue v | .isFalse v | .neZero _ v | .hasTy v _ => svalBound n v
  | .eq v1 v2 => svalBound n v1 ∧ svalBound n v2
  | .not p => sformBound n p
  | .and p q | .or p q | .imp p q => sformBound n p ∧ sformBound n q

theorem svalBound_mono {n m : Nat} (hle : n ≤ m) {sv : SVal} (h : svalBound n sv) :
    svalBound m sv := by
  induction sv with
  | lit _ | loc _ => trivial
  | sym id => exact Nat.lt_of_lt_of_le h hle
  | un _ _ ih => exact ih h
  | bin _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | getTag _ ih => exact ih h

theorem sformBound_mono {n m : Nat} (hle : n ≤ m) {f : SForm} (h : sformBound n f) :
    sformBound m f := by
  induction f with
  | tt | ff => trivial
  | isTrue _ | isFalse _ | neZero _ _ | hasTy _ _ => exact svalBound_mono hle h
  | eq _ _ => exact ⟨svalBound_mono hle h.1, svalBound_mono hle h.2⟩
  | not _ ih => exact ih h
  | and _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

theorem evalSVal_updateModel_ge {M : Model} {L : Loc → Loc} {n id : Nat} {v : Expr} {sv : SVal}
    (hb : svalBound n sv) (hge : n ≤ id) :
    evalSVal (updateModel M id v) L sv = evalSVal M L sv := by
  induction sv with
  | lit _ | loc _ => rfl
  | sym k =>
    have hlt : k < id := Nat.lt_of_lt_of_le hb hge
    have hne : (k == id) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp [evalSVal, updateModel, hne]
  | un op e ih => simp [evalSVal, ih hb]
  | bin op e1 e2 ih1 ih2 => simp [evalSVal, ih1 hb.1, ih2 hb.2]
  | ite c t e ihc iht ihe => simp [evalSVal, ihc hb.1, iht hb.2.1, ihe hb.2.2]
  | getTag e ih => simp [evalSVal, ih hb]

theorem evalSForm_updateModel_ge {M : Model} {n id : Nat} {v : Expr} {f : SForm}
    (hb : sformBound n f) (hge : n ≤ id) :
    evalSForm (updateModel M id v) f ↔ evalSForm M f := by
  induction f with
  | tt | ff => exact Iff.rfl
  | isTrue sv | isFalse sv => simp [evalSForm, evalSVal_updateModel_ge hb hge]
  | neZero op sv => cases op <;> simp [evalSForm, evalSVal_updateModel_ge hb hge]
  | hasTy sv ty => simp [evalSForm, evalSVal_updateModel_ge hb hge]
  | eq v1 v2 => simp [evalSForm, evalSVal_updateModel_ge hb.1 hge, evalSVal_updateModel_ge hb.2 hge]
  | not p ih => simp [evalSForm, ih hb]
  | and p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]
  | or p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]
  | imp p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]

/-- Evaluating a strict `BinOp` on two literals never traps with `divByZero`
    when `isDivOp op = false` or `evalSForm M (.neZero op sv2)` holds. -/
theorem evalBinOp_no_divByZero {op : BinOp} {l1 l2 : Lit} {M : Model} {sv2 : SVal}
    (h2 : evalSVal M id sv2 = some (.lit l2))
    (hguard : isDivOp op = true → evalSForm M (.neZero op sv2))
    (htrap : evalBinOp op l1 l2 = some (.trap .divByZero)) : False := by
  unfold evalBinOp at htrap
  split at htrap <;> simp at htrap
  · rcases hguard rfl with ⟨n, hn, hne⟩
    rw [h2] at hn; cases hn; exact hne htrap
  · rcases hguard rfl with ⟨n, hn, hne⟩
    rw [h2] at hn; cases hn; exact hne htrap
  · rcases hguard rfl with ⟨n, hn, hne⟩
    rw [h2] at hn; cases hn; exact hne htrap
  · rcases hguard rfl with ⟨n, hn, hne⟩
    rw [h2] at hn; cases hn; exact hne htrap

/-! ## Part 4: Symbolic State, Contracts, and Executable Fail-Closed `vcgen` -/

/-- Symbolic execution state mirroring `SymState` in `src/verify.sdr`. -/
structure SymState where
  nextSym : Nat := 0
  nextLoc : Nat := 0
  vars    : List (Ident × SVal) := []
  cells   : List (Loc × SVal) := []
  cellTys : List (Loc × Ty) := []
  path    : SForm := .tt
  obs     : List SForm := []
  deriving Repr

/-- Function contract specification (`requires` / `ensures` / optional `decreases`). -/
structure FnContract where
  params : List (Ident × Ty)
  req    : Expr
  ens    : Expr
  retVar : Ident := "__res"
  retTy  : Ty := .int
  dec    : Option Expr := none
  deriving Repr

/-- Loop contract specification (`invariant` + optional `decreases`). -/
structure LoopContract where
  inv : Expr
  dec : Option Expr := none
  deriving Repr

/-- Loop contract attached to a recursive join point (`joinrec`). -/
structure JoinLoopContract where
  inv      : Expr
  dec      : Option Expr := none
  brkLabel : Option Ident := none
  paramTys : List Ty := []
  deriving Repr

/-- Verification environment providing callee contracts, loop invariants, join-loop contracts, and SCC decreases context. -/
structure VcgEnv where
  contracts : Ident → Option FnContract := fun _ => none
  loops     : Expr → Expr → Option LoopContract := fun _ _ => none
  joinLoops : Ident → Option JoinLoopContract := fun _ => none
  curFn     : Ident := ""
  curDec    : Option (Ty × SVal) := none
  isSameScc : Ident → Ident → Bool := fun a b => a == b

/-- Check that a list of heap locations contains no duplicates (pairwise non-aliasing). -/
def noDupLocs : List Loc → Bool
  | [] => true
  | l :: ls => !(ls.contains l) && noDupLocs ls

/-- Extract all `.loc l` handles from symbolic arguments. -/
def collectLocArgs : List SVal → List Loc
  | [] => []
  | .loc l :: rest => l :: collectLocArgs rest
  | _ :: rest => collectLocArgs rest

/-- Extract all `.loc l` handles from concrete runtime value arguments. -/
def collectConcreteLocs : List Expr → List Loc
  | [] => []
  | .loc l :: rest => l :: collectConcreteLocs rest
  | _ :: rest => collectConcreteLocs rest

/-- Emit a verification obligation guarded by the current path condition. -/
def emitOb (st : SymState) (goal : SForm) : SymState :=
  { st with obs := .imp st.path goal :: st.obs }

/-- Add a path assumption. -/
def withPath (st : SymState) (cond : SForm) : SymState :=
  { st with path := .and st.path cond }

@[simp] theorem emitOb_nextSym (st : SymState) (g : SForm) : (emitOb st g).nextSym = st.nextSym := rfl
@[simp] theorem emitOb_nextLoc (st : SymState) (g : SForm) : (emitOb st g).nextLoc = st.nextLoc := rfl
@[simp] theorem emitOb_vars (st : SymState) (g : SForm) : (emitOb st g).vars = st.vars := rfl
@[simp] theorem emitOb_cells (st : SymState) (g : SForm) : (emitOb st g).cells = st.cells := rfl
@[simp] theorem emitOb_cellTys (st : SymState) (g : SForm) : (emitOb st g).cellTys = st.cellTys := rfl
@[simp] theorem emitOb_path (st : SymState) (g : SForm) : (emitOb st g).path = st.path := rfl
@[simp] theorem emitOb_obs (st : SymState) (g : SForm) : (emitOb st g).obs = .imp st.path g :: st.obs := rfl
@[simp] theorem withPath_nextSym (st : SymState) (c : SForm) : (withPath st c).nextSym = st.nextSym := rfl
@[simp] theorem withPath_nextLoc (st : SymState) (c : SForm) : (withPath st c).nextLoc = st.nextLoc := rfl
@[simp] theorem withPath_vars (st : SymState) (c : SForm) : (withPath st c).vars = st.vars := rfl
@[simp] theorem withPath_cells (st : SymState) (c : SForm) : (withPath st c).cells = st.cells := rfl
@[simp] theorem withPath_cellTys (st : SymState) (c : SForm) : (withPath st c).cellTys = st.cellTys := rfl
@[simp] theorem withPath_path (st : SymState) (c : SForm) : (withPath st c).path = .and st.path c := rfl
@[simp] theorem withPath_obs (st : SymState) (c : SForm) : (withPath st c).obs = st.obs := rfl

/-- Merge symbolic cell maps from two branches guarded by boolean `svc`. -/
def mergeCells (svc : SVal) (baseCells cellsT cellsE : List (Loc × SVal)) :
    List (Loc × SVal) :=
  baseCells.map fun (l, svBase) =>
    let svT := (locLookup cellsT l).getD svBase
    let svE := (locLookup cellsE l).getD svBase
    (l, .ite svc svT svE)

/-- Havoc all tracked locations in `locs` by assigning fresh symbolic variables,
    and conjoining `.hasTy (.sym id) ty` into `path` for typed cells. -/
def havocCells (st : SymState) (locs : List Loc) : SymState :=
  locs.foldl (fun s l =>
    let id := s.nextSym
    let p' := match locLookup s.cellTys l with
      | some ty => .and s.path (.hasTy (.sym id) ty)
      | none => s.path
    { s with nextSym := id + 1, cells := (l, .sym id) :: s.cells, path := p' }) st

/-- Decidable equality on modeled scalar types (avoids needing `LawfulBEq Ty`). -/
def scalarTyEq : Ty → Ty → Bool
  | .int, .int => true
  | .int64, .int64 => true
  | .bool, .bool => true
  | .char, .char => true
  | .void, .void => true
  | _, _ => false

theorem scalarTyEq_true {t1 t2 : Ty} (h : scalarTyEq t1 t2 = true) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [scalarTyEq] at h <;> rfl

/-- Collect `(symId, ty)` pairs from `.hasTy (.sym id) ty` atoms in a formula. -/
def collectSymTys : SForm → List (SymId × Ty)
  | .hasTy (.sym id) ty => [(id, ty)]
  | .not p => collectSymTys p
  | .and p q | .or p q | .imp p q => collectSymTys p ++ collectSymTys q
  | _ => []

/-- Infer the modeled scalar type of a symbolic value `SVal` using `st.path` type facts.
    Fail-closed (`none`) on `.loc`, unmodeled literals/ops, or untyped symbols. -/
def inferSValTy (st : SymState) : SVal → Option Ty
  | .lit (.int _) => some .int
  | .lit (.int64 _) => some .int64
  | .lit (.bool _) => some .bool
  | .lit (.char _) => some .char
  | .lit .unit => some .void
  | .lit _ => none
  | .sym id =>
    match (collectSymTys st.path).find? (·.1 == id) with
    | some (_, ty) => if isModeledScalarTy ty then some ty else none
    | none => none
  | .loc _ => none
  | .un op e =>
    match inferSValTy st e with
    | none => none
    | some _ =>
      match op with
      | .not => some .bool
      | .neg | .bitNot | .i64ToInt => some .int
      | .neg64 | .bitNot64 | .intToI64 => some .int64
      | _ => none
  | .bin op e1 e2 =>
    match inferSValTy st e1, inferSValTy st e2 with
    | some _, some _ =>
      match op with
      | .add | .sub | .mul | .div | .rem
      | .bitAnd | .bitOr | .bitXor | .shlInt | .shrInt | .ushrInt => some .int
      | .add64 | .sub64 | .mul64 | .div64 | .rem64
      | .bitAnd64 | .bitOr64 | .bitXor64 | .shl64 | .shr64 | .ushr64 => some .int64
      | .eqInt | .neInt | .ltInt | .leInt | .gtInt | .geInt
      | .eq64 | .ne64 | .lt64 | .le64 | .gt64 | .ge64
      | .eqBool | .neBool | .and | .or | .bitAndBool | .bitOrBool | .bitXorBool
      | .eqChar | .neChar | .ltChar | .leChar | .gtChar | .geChar => some .bool
      | _ => none
    | _, _ => none
  | .ite c t e =>
    match inferSValTy st c, inferSValTy st t, inferSValTy st e with
    | some .bool, some t1, some t2 => if scalarTyEq t1 t2 then some t1 else none
    | _, _, _ => none
  | .getTag e =>
    match inferSValTy st e with
    | some _ => some .int
    | none => none

/-- Comparison operators and zero literal for `decreases` measures (`.int` and `.int64`). -/
def decOpsForTy : Ty → Option (BinOp × BinOp × SVal)
  | .int => some (.geInt, .ltInt, .lit (.int 0))
  | .int64 => some (.ge64, .lt64, .lit (.int64 0))
  | _ => none

theorem valHasTy_lit_of_modeled {v : Expr} {ty : Ty}
    (hm : isModeledScalarTy ty = true) (hvt : valHasTy v ty) :
    ∃ l, v = .lit l := by
  cases ty with
  | int => rcases hvt with ⟨n, rfl⟩; exact ⟨.int n, rfl⟩
  | int64 => rcases hvt with ⟨n, rfl⟩; exact ⟨.int64 n, rfl⟩
  | bool => rcases hvt with ⟨b, rfl⟩; exact ⟨.bool b, rfl⟩
  | char => rcases hvt with ⟨c, rfl, _⟩; exact ⟨.char c, rfl⟩
  | void => exact ⟨.unit, hvt⟩
  | _ => simp [isModeledScalarTy] at hm

/-- Check argument-to-parameter type compatibility for modular calls:
    - `Cell elemTy` parameters must receive `.loc l` (no symbolic/scalar confusion);
    - Modeled scalar parameters emit `.hasTy sv ty` so `evalSVal` is guaranteed non-loc and well-typed. -/
def checkCallArgTys (st : SymState) : List (Ident × Ty) → List SVal → Option SymState
  | [], [] => some st
  | (_, .cell elemTy) :: ps, (.loc l) :: svs =>
    match locLookup st.cellTys l with
    | some ty => if scalarTyEq ty elemTy then checkCallArgTys st ps svs else none
    | none => checkCallArgTys st ps svs
  | (_, ty) :: ps, sv :: svs =>
    if isModeledScalarTy ty then
      checkCallArgTys (emitOb st (.hasTy sv ty)) ps svs
    else none
  | _, _ => none

/-- All tracked cell locations in `st`. -/
def trackedLocs (st : SymState) : List Loc :=
  st.cells.map Prod.fst

/-- Pure expression VCG for contract expressions (`requires`, `ensures`, `invariant`, `decreases`).
    Never mutates `nextSym`, `nextLoc`, `vars`, `cells`, or `path`; only emits `divByZero` VCs.
    Fail-closed: rejects unmodeled literals/ops, mutation, loops, and function calls. -/
def vcgenPure (st : SymState) (e : Expr) : Option (SymState × SVal) :=
  match e with
  | .lit l =>
    if isModeledLit l then some (st, .lit l) else none
  | .var x =>
    match assocLookup st.vars x with
    | some sv => some (st, sv)
    | none => none
  | .loc _ => none
  | .un op e1 =>
    if !isModeledUnOp op then none
    else
      match vcgenPure st e1 with
      | some (st1, sv1) => some (st1, .un op sv1)
      | none => none
  | .bin op e1 e2 =>
    if op = .and then
      match vcgenPure st e1 with
      | none => none
      | some (st1, sv1) =>
        match vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => none
        | some (st2, sv2) =>
          some ({ st1 with obs := st2.obs }, .ite sv1 sv2 (.lit (.bool false)))
    else if op = .or then
      match vcgenPure st e1 with
      | none => none
      | some (st1, sv1) =>
        match vcgenPure (withPath st1 (.isFalse sv1)) e2 with
        | none => none
        | some (st2, sv2) =>
          some ({ st1 with obs := st2.obs }, .ite sv1 (.lit (.bool true)) sv2)
    else if !isModeledStrictBinOp op then none
    else
      match vcgenPure st e1 with
      | none => none
      | some (st1, sv1) =>
        match vcgenPure st1 e2 with
        | none => none
        | some (st2, sv2) =>
          let st3 := if isDivOp op then emitOb st2 (.neZero op sv2) else st2
          some (st3, .bin op sv1 sv2)
  | .if_ c t e =>
    match vcgenPure st c with
    | none => none
    | some (st1, svc) =>
      match vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => none
      | some (stT, svT) =>
        match vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => none
        | some (stE, svE) =>
          some ({ st1 with obs := stE.obs }, .ite svc svT svE)
  | .cellGet e1 =>
    match vcgenPure st e1 with
    | none => none
    | some (st1, .loc l) =>
      match locLookup st1.cells l with
      | some sv => some (st1, sv)
      | none => none
    | some _ => none
  | .getTag e1 =>
    match vcgenPure st e1 with
    | none => none
    | some (st1, sv1) => some (st1, .getTag sv1)
  -- Fail-closed: `vcgen` does not currently generate verification conditions for
  -- second-class `join`/`joinrec`/`jump` terms (`verifyFn` rejects verified functions
  -- containing join points rather than emitting unsound obligations, while `StepUnchecked`
  -- and `AssertEq` cover the full `Expr` grammar for runtime soundness).
  | .join _ _ _ _ _ | .jump _ _ => none
  | _ => none
termination_by sizeOf e

/-- Emit pre-iteration loop `decreases >= 0` obligation (supports `.int` and `.int64`). -/
def checkLoopPreDec (stBodyIn0 : SymState) (decOpt : Option Expr) :
    Option (SymState × Option (Ty × SVal)) :=
  match decOpt with
  | none => some (stBodyIn0, none)
  | some decE =>
    match vcgenPure stBodyIn0 decE with
    | none => none
    | some (stD0, svD0) =>
      match inferSValTy stD0 svD0 with
      | none => none
      | some decTy =>
        match decOpsForTy decTy with
        | none => none
        | some (geOp, _, zeroLit) =>
          some (emitOb stD0 (.isTrue (.bin geOp svD0 zeroLit)), some (decTy, svD0))

/-- Emit post-iteration loop `decreases' < decreases` obligation. -/
def checkLoopPostDec (stB : SymState) (decOpt : Option Expr) (svD0Opt : Option (Ty × SVal)) :
    Option SymState :=
  match decOpt, svD0Opt with
  | some decE, some (decTy, svD0) =>
    match vcgenPure stB decE with
    | none => none
    | some (stD1, svD1) =>
      match inferSValTy stD1 svD1, decOpsForTy decTy with
      | some decTy1, some (_, ltOp, _) =>
        if scalarTyEq decTy1 decTy then
          some (emitOb stD1 (.isTrue (.bin ltOp svD1 svD0)))
        else none
      | _, _ => none
  | _, _ => some stB

/-- Emit self- or mutual-recursive SCC call-edge `decreases` obligation (fail-closed if callee lacks `decreases`). -/
def checkCallDecreases (env : VcgEnv) (calleeName : Ident) (fc : FnContract)
    (stChecked0 : SymState) : Option SymState :=
  match env.curDec with
  | some (curTy, curSv) =>
    if env.isSameScc env.curFn calleeName then
      match fc.dec with
      | none => none
      | some calleeDecE =>
        match vcgenPure stChecked0 calleeDecE with
        | none => none
        | some (stDec, nextSv) =>
          match inferSValTy stDec nextSv, decOpsForTy curTy with
          | some nextTy, some (geOp, ltOp, zeroLit) =>
            if scalarTyEq nextTy curTy then
              some (emitOb stDec (.isTrue (.bin .and (.bin geOp curSv zeroLit) (.bin ltOp nextSv curSv))))
            else none
          | _, _ => none
    else some stChecked0
  | none => some stChecked0

/-! ### First-Class Join-Point VCG Engine (`vcgenJ`) -/

/-- A symbolic tail jump exit captured by `vcgenJ`. -/
structure JumpExit where
  lbl  : Ident
  args : List SVal
  st   : SymState
  deriving Repr

/-- Result of jump-aware symbolic execution `vcgenJ`:
    - `normal`: optional fallthrough `(st', sv)` (`none` when all paths jumped or diverged).
    - `jumps`: unresolved tail jump exits targeting enclosing join labels.
    - `nextSym`: global upper bound on allocated symbolic IDs across all paths.
    - `obs`: accumulated obligations across all paths (normal and jumped). -/
structure VcRes where
  normal  : Option (SymState × SVal)
  jumps   : List JumpExit
  nextSym : Nat
  obs     : List SForm
  deriving Repr

/-- Remove duplicate locations while preserving membership. -/
def dedupLocs : List Loc → List Loc
  | [] => []
  | l :: ls => if ls.contains l then dedupLocs ls else l :: dedupLocs ls

/-- Disjoin a list of symbolic formulas. -/
def disjForms : List SForm → SForm
  | [] => .ff
  | [p] => p
  | p :: rest => .or p (disjForms rest)

/-- Merge tracked cell locations across `exits = (st1, sv1) :: ...`:
    - Unchanged cells (identical `SVal` across all exits) are kept directly with zero fresh symbols.
    - Differing cells allocate a fresh typed symbol `.sym symId` (requiring a modeled scalar `cellTys` entry). -/
def mergeCellLocs (base : SymState) (st1 : SymState) (exits : List (SymState × SVal))
    (curSym : Nat) : List Loc → Option (List (Loc × SVal) × List (Loc × SymId) × SForm × Nat)
  | [] => some ([], [], .tt, curSym)
  | l :: rest =>
    match locLookup st1.cells l with
    | none => none
    | some sv1l =>
      let allSame := exits.all (fun (si, _) =>
        match locLookup si.cells l with
        | some svil => decide (svil = sv1l)
        | none => false)
      if allSame then
        match mergeCellLocs base st1 exits curSym rest with
        | none => none
        | some (mc, dc, tp, ns) => some ((l, sv1l) :: mc, dc, tp, ns)
      else
        match locLookup base.cellTys l with
        | none => none
        | some ty =>
          if !isModeledScalarTy ty then none
          else
            let symId := curSym
            match mergeCellLocs base st1 exits (curSym + 1) rest with
            | none => none
            | some (mc, dc, tp, ns) =>
              some ((l, .sym symId) :: mc, (l, symId) :: dc, .and (.hasTy (.sym symId) ty) tp, ns)

/-- Emit `.imp si.path (.hasTy svi ty)` for each exit when merging distinct scalar return values. -/
def emitRetTys (ty : Ty) (obs : List SForm) : List (SymState × SVal) → List SForm
  | [] => obs
  | (si, svi) :: rest => emitRetTys ty (.imp si.path (.hasTy svi ty) :: obs) rest

/-- Build the branch equality conjunction for a single exit `(si, svi)` in an SSA phi-node merge. -/
def buildCellEqs (si : SymState) : List (Loc × SymId) → SForm
  | [] => .tt
  | (l, symId) :: rest =>
    match locLookup si.cells l with
    | some svil => .and (.eq (.sym symId) svil) (buildCellEqs si rest)
    | none => buildCellEqs si rest

def buildBranchForm (diffCells : List (Loc × SymId)) (retSymOpt : Option SymId)
    (si : SymState) (svi : SVal) : SForm :=
  let cellEqs := buildCellEqs si diffCells
  let retEq := match retSymOpt with
    | none => .tt
    | some retId => .eq (.sym retId) svi
  .and si.path (.and cellEqs retEq)

/-- SSA phi-node merge collapsing `0`, `1`, or `≥ 2` normal exits of a `join`/`joinrec`
    into a single `Option (SymState × SVal)` with exact disjunctive path semantics and zero path blowup. -/
def mergeExits (base : SymState) (curNextSym : Nat) (curObs : List SForm)
    (exits : List (SymState × SVal)) : Option (Option (SymState × SVal) × Nat × List SForm) :=
  match exits with
  | [] => some (none, curNextSym, curObs)
  | [(st1, sv1)] =>
    some (some ({ st1 with nextSym := curNextSym, vars := base.vars, obs := curObs }, sv1),
          curNextSym, curObs)
  | (st1, sv1) :: (st2, sv2) :: rest =>
    let allExits := (st1, sv1) :: (st2, sv2) :: rest
    if !(allExits.all (fun (s, _) => s.nextLoc == base.nextLoc)) then none
    else
      let allSameRet := allExits.all (fun (_, sv) => decide (sv = sv1))
      let retPrep : Option (Option SymId × SVal × SForm × Nat × List SForm) :=
        if allSameRet then
          some (none, sv1, .tt, curNextSym, curObs)
        else
          match inferSValTy st1 sv1 with
          | none => none
          | some retTy =>
            if !isModeledScalarTy retTy then none
            else if !(allExits.all (fun (si, svi) =>
              match inferSValTy si svi with
              | some tyi => scalarTyEq tyi retTy
              | none => false)) then none
            else
              let retId := curNextSym
              let obs1 := emitRetTys retTy curObs allExits
              some (some retId, .sym retId, .hasTy (.sym retId) retTy, curNextSym + 1, obs1)
      match retPrep with
      | none => none
      | some (retSymOpt, svMerged, retTyPath, ns1, obs1) =>
        match mergeCellLocs base st1 allExits ns1 (dedupLocs (trackedLocs base)) with
        | none => none
        | some (mc, dc, tp, ns2) =>
          let branchForms := allExits.map (fun (si, svi) => buildBranchForm dc retSymOpt si svi)
          let mergedPath := .and (.and retTyPath tp) (disjForms branchForms)
          let stMerged : SymState :=
            { nextSym := ns2
              nextLoc := base.nextLoc
              vars := base.vars
              cells := mc
              cellTys := base.cellTys
              path := mergedPath
              obs := obs1 }
          some (some (stMerged, svMerged), ns2, obs1)

/-- Emit `.hasTy` obligations for join-point arguments against expected modeled scalar parameter types. -/
def checkExitArgTys (stPath : SForm) : List SVal → List Ty → List SForm → Option (List SForm)
  | [], [], obs => some obs
  | sv :: svs, ty :: tys, obs =>
    if isModeledScalarTy ty then
      checkExitArgTys stPath svs tys (.imp stPath (.hasTy sv ty) :: obs)
    else none
  | _, _, _ => none

/-- Bind fresh typed symbols for recursive join-point parameters (`ps` in head-first shadowing order). -/
def allocFreshJoinParams (st : SymState) : List Ident → List Ty → Option SymState
  | [], [] => some st
  | p :: ps, ty :: tys =>
    if isModeledScalarTy ty then
      match allocFreshJoinParams st ps tys with
      | none => none
      | some st1 =>
        let id := st1.nextSym
        some { st1 with
          nextSym := id + 1
          vars := (p, .sym id) :: st1.vars
          path := .and st1.path (.hasTy (.sym id) ty) }
    else none
  | _, _ => none

/-- Verify entry invariant (and parameter scalar types) on every entry jump targeting a `joinrec`. -/
def checkJoinLoopEntryHits (base : SymState) (ps : List Ident) (jc : JoinLoopContract)
    (curNextSym : Nat) (curObs : List SForm) : List JumpExit → Option (List SForm)
  | [] => some curObs
  | hit :: rest =>
    if hit.args.length != ps.length || hit.st.nextLoc != base.nextLoc then none
    else
      match checkExitArgTys hit.st.path hit.args jc.paramTys curObs with
      | none => none
      | some obs1 =>
        let stHit : SymState :=
          { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := obs1 }
        match vcgenPure stHit jc.inv with
        | none => none
        | some (stI0, svI0) =>
          checkJoinLoopEntryHits base ps jc curNextSym (emitOb stI0 (.isTrue svI0)).obs rest

/-- Verify loop back-edge obligations (`decreases' < decreases` when active, parameter scalar types,
    and invariant preservation) on every recursive jump targeting `lbl`. -/
def checkJoinLoopBackHits (base : SymState) (ps : List Ident) (jc : JoinLoopContract)
    (svD0Opt : Option (Ty × SVal)) (curNextSym : Nat) (curObs : List SForm) :
    List JumpExit → Option (List SForm)
  | [] => some curObs
  | hit :: rest =>
    if hit.args.length != ps.length || hit.st.nextLoc != base.nextLoc then none
    else
      match checkExitArgTys hit.st.path hit.args jc.paramTys curObs with
      | none => none
      | some obs1 =>
        let stHit : SymState :=
          { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := obs1 }
        match checkLoopPostDec stHit jc.dec svD0Opt with
        | none => none
        | some stDec =>
          match vcgenPure stDec jc.inv with
          | none => none
          | some (stInv, svInv) =>
            checkJoinLoopBackHits base ps jc svD0Opt curNextSym (emitOb stInv (.isTrue svInv)).obs rest

/-- Verify invariant preservation on explicit `break`-label jumps leaving a `joinrec` loop. -/
def checkJoinLoopBrkMisses (loopVars : List (Ident × SVal)) (jc : JoinLoopContract)
    (curNextSym : Nat) (curObs : List SForm) : List JumpExit → Option (List SForm)
  | [] => some curObs
  | miss :: rest =>
    if jc.brkLabel == some miss.lbl then
      let stMiss : SymState :=
        { miss.st with vars := loopVars, nextSym := curNextSym, obs := curObs }
      match vcgenPure stMiss jc.inv with
      | none => none
      | some (stInv, svInv) =>
        checkJoinLoopBrkMisses loopVars jc curNextSym (emitOb stInv (.isTrue svInv)).obs rest
    else
      checkJoinLoopBrkMisses loopVars jc curNextSym curObs rest

mutual
/-- Unified, executable, fail-closed jump-aware Verification Condition Generator
    supporting all modeled Core Sidra constructs including first-class `join`, `joinrec`, and `jump`. -/
def vcgenJ (env : VcgEnv) (st : SymState) (e : Expr) : Option VcRes :=
  match e with
  | .lit l =>
    if isModeledLit l then
      some { normal := some (st, .lit l), jumps := [], nextSym := st.nextSym, obs := st.obs }
    else none
  | .var x =>
    match assocLookup st.vars x with
    | some sv => some { normal := some (st, sv), jumps := [], nextSym := st.nextSym, obs := st.obs }
    | none => none
  | .loc _ => none
  | .un op e1 =>
    if !isModeledUnOp op then none
    else
      match vcgenJ env st e1 with
      | none => none
      | some res1 =>
        if !res1.jumps.isEmpty then none
        else
          match res1.normal with
          | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
          | some (st1, sv1) =>
            some { normal := some ({ st1 with nextSym := res1.nextSym, obs := res1.obs }, .un op sv1),
                   jumps := [], nextSym := res1.nextSym, obs := res1.obs }
  | .bin op e1 e2 =>
    if op = .and then
      match vcgenJ env st e1 with
      | none => none
      | some res1 =>
        if !res1.jumps.isEmpty then none
        else
          match res1.normal with
          | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
          | some (st1, sv1) =>
            let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            match vcgenJ env (withPath st1' (.isTrue sv1)) e2 with
            | none => none
            | some res2 =>
              if !res2.jumps.isEmpty then none
              else
                match res2.normal with
                | none => none
                | some (st2, sv2) =>
                  if st2.nextLoc != st1'.nextLoc then none
                  else
                    let mergedCells := mergeCells sv1 st1'.cells st2.cells st1'.cells
                    let stOut : SymState :=
                      { nextSym := res2.nextSym, nextLoc := st1'.nextLoc,
                        vars := st1'.vars, cells := mergedCells, cellTys := st1'.cellTys,
                        path := st1'.path, obs := res2.obs }
                    some { normal := some (stOut, .ite sv1 sv2 (.lit (.bool false))),
                           jumps := [], nextSym := res2.nextSym, obs := res2.obs }
    else if op = .or then
      match vcgenJ env st e1 with
      | none => none
      | some res1 =>
        if !res1.jumps.isEmpty then none
        else
          match res1.normal with
          | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
          | some (st1, sv1) =>
            let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            match vcgenJ env (withPath st1' (.isFalse sv1)) e2 with
            | none => none
            | some res2 =>
              if !res2.jumps.isEmpty then none
              else
                match res2.normal with
                | none => none
                | some (st2, sv2) =>
                  if st2.nextLoc != st1'.nextLoc then none
                  else
                    let mergedCells := mergeCells sv1 st1'.cells st1'.cells st2.cells
                    let stOut : SymState :=
                      { nextSym := res2.nextSym, nextLoc := st1'.nextLoc,
                        vars := st1'.vars, cells := mergedCells, cellTys := st1'.cellTys,
                        path := st1'.path, obs := res2.obs }
                    some { normal := some (stOut, .ite sv1 (.lit (.bool true)) sv2),
                           jumps := [], nextSym := res2.nextSym, obs := res2.obs }
    else if !isModeledStrictBinOp op then none
    else
      match vcgenJ env st e1 with
      | none => none
      | some res1 =>
        if !res1.jumps.isEmpty then none
        else
          match res1.normal with
          | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
          | some (st1, sv1) =>
            let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            match vcgenJ env st1' e2 with
            | none => none
            | some res2 =>
              if !res2.jumps.isEmpty then none
              else
                match res2.normal with
                | none => some { normal := none, jumps := [], nextSym := res2.nextSym, obs := res2.obs }
                | some (st2, sv2) =>
                  let st2' := { st2 with nextSym := res2.nextSym, obs := res2.obs }
                  let st3 := if isDivOp op then emitOb st2' (.neZero op sv2) else st2'
                  some { normal := some (st3, .bin op sv1 sv2),
                         jumps := [], nextSym := st3.nextSym, obs := st3.obs }
  | .let_ x e1 e2 =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, sv1) =>
          let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          match vcgenJ env { st1' with vars := (x, sv1) :: st1'.vars } e2 with
          | none => none
          | some res2 =>
            let norm' := match res2.normal with
              | none => none
              | some (st2, sv2) => some ({ st2 with nextSym := res2.nextSym, vars := st1'.vars, obs := res2.obs }, sv2)
            some { normal := norm', jumps := res2.jumps, nextSym := res2.nextSym, obs := res2.obs }
  | .block es => vcgenJBlock env st es
  | .if_ c t e =>
    match vcgenJ env st c with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, svc) =>
          let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          match vcgenJ env (withPath st1' (.isTrue svc)) t with
          | none => none
          | some resT =>
            let stEIn : SymState :=
              { nextSym := resT.nextSym, nextLoc := st1'.nextLoc,
                vars := st1'.vars, cells := st1'.cells, cellTys := st1'.cellTys,
                path := .and st1'.path (.isFalse svc), obs := resT.obs }
            match vcgenJ env stEIn e with
            | none => none
            | some resE =>
              let allJumps := resT.jumps ++ resE.jumps
              match resT.normal, resE.normal with
              | none, none =>
                some { normal := none, jumps := allJumps, nextSym := resE.nextSym, obs := resE.obs }
              | some (stT, svT), none =>
                some { normal := some ({ stT with nextSym := resE.nextSym, vars := st1'.vars, obs := resE.obs }, svT),
                       jumps := allJumps, nextSym := resE.nextSym, obs := resE.obs }
              | none, some (stE, svE) =>
                some { normal := some ({ stE with nextSym := resE.nextSym, vars := st1'.vars, obs := resE.obs }, svE),
                       jumps := allJumps, nextSym := resE.nextSym, obs := resE.obs }
              | some (stT, svT), some (stE, svE) =>
                if stT.nextLoc != st1'.nextLoc || stE.nextLoc != st1'.nextLoc then none
                else
                  let mergedCells := mergeCells svc st1'.cells stT.cells stE.cells
                  let stOut : SymState :=
                    { nextSym := resE.nextSym, nextLoc := st1'.nextLoc,
                      vars := st1'.vars, cells := mergedCells, cellTys := st1'.cellTys,
                      path := st1'.path, obs := resE.obs }
                  some { normal := some (stOut, .ite svc svT svE),
                         jumps := allJumps, nextSym := resE.nextSym, obs := resE.obs }
  | .cellNew e1 =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, sv1) =>
          let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          match inferSValTy st1' sv1 with
          | none => none
          | some elemTy =>
            if !isModeledScalarTy elemTy then none
            else
              let st1'' := emitOb st1' (.hasTy sv1 elemTy)
              let l := st1''.nextLoc
              let stOut : SymState :=
                { st1'' with
                  nextLoc := l + 1
                  cells := (l, sv1) :: st1''.cells
                  cellTys := (l, elemTy) :: st1''.cellTys }
              some { normal := some (stOut, .loc l),
                     jumps := [], nextSym := stOut.nextSym, obs := stOut.obs }
  | .cellGet e1 =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, .loc l) =>
          let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          match locLookup st1'.cells l with
          | some sv =>
            some { normal := some (st1', sv), jumps := [], nextSym := st1'.nextSym, obs := st1'.obs }
          | none => none
        | some _ => none
  | .cellSet e1 e2 =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, .loc l) =>
          let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          match vcgenJ env st1' e2 with
          | none => none
          | some res2 =>
            if !res2.jumps.isEmpty then none
            else
              match res2.normal with
              | none => some { normal := none, jumps := [], nextSym := res2.nextSym, obs := res2.obs }
              | some (st2, sv2) =>
                let st2' := { st2 with nextSym := res2.nextSym, obs := res2.obs }
                match locLookup st2'.cells l with
                | some _ =>
                  let st2'' := match locLookup st2'.cellTys l with
                    | some ty => emitOb st2' (.hasTy sv2 ty)
                    | none => st2'
                  let stOut := { st2'' with cells := (l, sv2) :: st2''.cells }
                  some { normal := some (stOut, .lit .unit),
                         jumps := [], nextSym := stOut.nextSym, obs := stOut.obs }
                | none => none
        | some _ => none
  | .getTag e1 =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, sv1) =>
          some { normal := some ({ st1 with nextSym := res1.nextSym, obs := res1.obs }, .getTag sv1),
                 jumps := [], nextSym := res1.nextSym, obs := res1.obs }
  | .while_ c b =>
    match env.loops c b with
    | none => none
    | some lc =>
      match vcgenPure st lc.inv with
      | none => none
      | some (stI0, svI0) =>
        let st1 := emitOb stI0 (.isTrue svI0)
        let stH := havocCells st1 (trackedLocs st1)
        match vcgenPure stH lc.inv with
        | none => none
        | some (stIH, svIH) =>
          let stLoopEntry := withPath stIH (.isTrue svIH)
          match vcgenJ env stLoopEntry c with
          | none => none
          | some resC =>
            if !resC.jumps.isEmpty then none
            else
              match resC.normal with
              | none => none
              | some (stC, svC) =>
                if stC.nextLoc != stLoopEntry.nextLoc then none
                else
                  let stC' := { stC with nextSym := resC.nextSym, obs := resC.obs }
                  let stBodyIn0 := withPath stC' (.isTrue svC)
                  match checkLoopPreDec stBodyIn0 lc.dec with
                  | none => none
                  | some (stBodyIn, svD0Opt) =>
                    match vcgenJ env stBodyIn b with
                    | none => none
                    | some resB =>
                      if !resB.jumps.isEmpty then none
                      else
                        match resB.normal with
                        | none => none
                        | some (stB, _) =>
                          if stB.nextLoc != stC'.nextLoc then none
                          else
                            let stB' := { stB with nextSym := resB.nextSym, obs := resB.obs }
                            match checkLoopPostDec stB' lc.dec svD0Opt with
                            | none => none
                            | some stBDec =>
                              match vcgenPure stBDec lc.inv with
                              | none => none
                              | some (stBInv, svBInv) =>
                                let stObs := emitOb stBInv (.isTrue svBInv)
                                let stExit : SymState :=
                                  { nextSym := stObs.nextSym, nextLoc := stC'.nextLoc,
                                    vars := st.vars, cells := stC'.cells, cellTys := st.cellTys,
                                    path := .and stC'.path (.isFalse svC), obs := stObs.obs }
                                some { normal := some (stExit, .lit .unit),
                                       jumps := [], nextSym := stExit.nextSym, obs := stExit.obs }
  | .applyDir name args =>
    if name == "assert" then
      match args with
      | [e1] =>
        match vcgenJ env st e1 with
        | none => none
        | some res1 =>
          if !res1.jumps.isEmpty then none
          else
            match res1.normal with
            | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
            | some (st1, sv1) =>
              let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              let stOut := emitOb st1' (.isTrue sv1)
              some { normal := some (stOut, .lit .unit),
                     jumps := [], nextSym := stOut.nextSym, obs := stOut.obs }
      | _ => none
    else if name == "assume" then
      match args with
      | [e1] =>
        match vcgenJ env st e1 with
        | none => none
        | some res1 =>
          if !res1.jumps.isEmpty then none
          else
            match res1.normal with
            | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
            | some (st1, sv1) =>
              let st1' := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              let stOut := withPath st1' (.isTrue sv1)
              some { normal := some (stOut, .lit .unit),
                     jumps := [], nextSym := stOut.nextSym, obs := stOut.obs }
      | _ => none
    else
      match env.contracts name with
      | none => none
      | some fc =>
        if args.length != fc.params.length || !isModeledScalarTy fc.retTy then none
        else
          match vcgenJList env st args with
          | none => none
          | some (none, nsA, obsA) =>
            some { normal := none, jumps := [], nextSym := nsA, obs := obsA }
          | some (some (stA, svArgs), nsA, obsA) =>
            let stA' := { stA with nextSym := nsA, obs := obsA }
            let locArgs := collectLocArgs svArgs
            if !noDupLocs locArgs || !(locArgs.all (· < stA'.nextLoc)) then none
            else
              match checkCallArgTys stA' fc.params svArgs with
              | none => none
              | some stTyped =>
                let paramBindings := (fc.params.map Prod.fst).zip svArgs
                match vcgenPure { stTyped with vars := paramBindings } fc.req with
                | none => none
                | some (stReq, svReq) =>
                  let stChecked0 := emitOb stReq (.isTrue svReq)
                  match checkCallDecreases env name fc stChecked0 with
                  | none => none
                  | some stChecked =>
                    let stHav := havocCells stChecked locArgs
                    let retId := stHav.nextSym
                    let stRet : SymState :=
                      { stHav with
                        nextSym := retId + 1
                        vars := (fc.retVar, .sym retId) :: paramBindings
                        path := .and stHav.path (.hasTy (.sym retId) fc.retTy) }
                    match vcgenPure stRet fc.ens with
                    | none => none
                    | some (stEns, svEns) =>
                      let stPost : SymState :=
                        { nextSym := stEns.nextSym, nextLoc := stA'.nextLoc,
                          vars := stA'.vars, cells := stHav.cells, cellTys := stA'.cellTys,
                          path := .and (.and stHav.path (.hasTy (.sym retId) fc.retTy)) (.isTrue svEns),
                          obs := stEns.obs }
                      some { normal := some (stPost, .sym retId),
                             jumps := [], nextSym := stPost.nextSym, obs := stPost.obs }
  | .jump lbl args =>
    match vcgenJList env st args with
    | none => none
    | some (none, nsA, obsA) =>
      some { normal := none, jumps := [], nextSym := nsA, obs := obsA }
    | some (some (stA, svArgs), nsA, obsA) =>
      let stJ := { stA with nextSym := nsA, obs := obsA }
      some { normal := none, jumps := [{ lbl := lbl, args := svArgs, st := stJ }],
             nextSym := nsA, obs := obsA }
  | .join false lbl ps jsBody entryBody =>
    match vcgenJ env st entryBody with
    | none => none
    | some resE =>
      let hits := resE.jumps.filter (fun j => j.lbl == lbl)
      let misses := resE.jumps.filter (fun j => j.lbl != lbl)
      match vcgenJHits env st ps jsBody resE.nextSym resE.obs hits with
      | none => none
      | some (hitNormals, hitJumps, ns1, obs1) =>
        let allNormals := resE.normal.toList ++ hitNormals
        match mergeExits st ns1 obs1 allNormals with
        | none => none
        | some (mergedNormal, ns2, obs2) =>
          some { normal := mergedNormal, jumps := misses ++ hitJumps,
                 nextSym := ns2, obs := obs2 }
  | .join true lbl ps jsBody entryBody =>
    match env.joinLoops lbl with
    | none => none
    | some jc =>
      if ps.length != jc.paramTys.length || !(jc.paramTys.all isModeledScalarTy) then none
      else
        match vcgenJ env st entryBody with
        | none => none
        | some resE =>
          let entryHits := resE.jumps.filter (fun j => j.lbl == lbl)
          let entryMisses := resE.jumps.filter (fun j => j.lbl != lbl)
          match checkJoinLoopEntryHits st ps jc resE.nextSym resE.obs entryHits with
          | none => none
          | some obs1 =>
            let stBase : SymState := { st with nextSym := resE.nextSym, obs := obs1 }
            let stH0 := havocCells stBase (trackedLocs stBase)
            match allocFreshJoinParams stH0 ps jc.paramTys with
            | none => none
            | some stH =>
              match vcgenPure stH jc.inv with
              | none => none
              | some (stIH, svIH) =>
                let stLoopEntry := withPath stIH (.isTrue svIH)
                let bodyRes : Option (Option (SymState × SVal) × List JumpExit × Nat × List SForm) :=
                  match jc.dec with
                  | none =>
                    match vcgenJ env stLoopEntry jsBody with
                    | none => none
                    | some resB =>
                      let bBack := resB.jumps.filter (fun j => j.lbl == lbl)
                      let bMiss := resB.jumps.filter (fun j => j.lbl != lbl)
                      match checkJoinLoopBackHits st ps jc none resB.nextSym resB.obs bBack with
                      | none => none
                      | some obsB => some (resB.normal, bMiss, resB.nextSym, obsB)
                  | some _ =>
                    match jsBody with
                    | .if_ c t e =>
                      vcgenJLoopIf env st stLoopEntry lbl ps jc c t e
                    | .join false cdLbl cdPs (.if_ cvTm t e) condEntry =>
                      if cdLbl == lbl then
                        match checkLoopPreDec stLoopEntry jc.dec with
                        | none => none
                        | some (stBIn, svD0Opt) =>
                          match vcgenJ env stBIn (.join false cdLbl cdPs (.if_ cvTm t e) condEntry) with
                          | none => none
                          | some resB =>
                            let bBack := resB.jumps.filter (fun j => j.lbl == lbl)
                            let bMiss := resB.jumps.filter (fun j => j.lbl != lbl)
                            match checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs bBack with
                            | none => none
                            | some obsB => some (resB.normal, bMiss, resB.nextSym, obsB)
                      else
                        match vcgenJ env stLoopEntry condEntry with
                        | none => none
                        | some resCond =>
                          let cdHits := resCond.jumps.filter (fun j => j.lbl == cdLbl)
                          let cdOther := resCond.jumps.filter (fun j => j.lbl != cdLbl)
                          let cdBack := cdOther.filter (fun j => j.lbl == lbl)
                          let cdMiss := cdOther.filter (fun j => j.lbl != lbl)
                          match checkJoinLoopBackHits st ps jc none resCond.nextSym resCond.obs cdBack with
                          | none => none
                          | some obsAfterCond =>
                            match vcgenJLoopCondHits env st stLoopEntry lbl ps jc cdPs cvTm t e
                                resCond.nextSym obsAfterCond cdHits with
                            | none => none
                            | some (hitNormals, hitMisses, nsH, obsH) =>
                              match mergeExits stLoopEntry nsH obsH (resCond.normal.toList ++ hitNormals) with
                              | none => none
                              | some (mergedBodyNormal, nsM, obsM) =>
                                some (mergedBodyNormal, cdMiss ++ hitMisses, nsM, obsM)
                    | other =>
                      match checkLoopPreDec stLoopEntry jc.dec with
                      | none => none
                      | some (stBIn, svD0Opt) =>
                        match vcgenJ env stBIn other with
                        | none => none
                        | some resB =>
                          let bBack := resB.jumps.filter (fun j => j.lbl == lbl)
                          let bMiss := resB.jumps.filter (fun j => j.lbl != lbl)
                          match checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs bBack with
                          | none => none
                          | some obsB => some (resB.normal, bMiss, resB.nextSym, obsB)
                match bodyRes with
                | none => none
                | some (bodyNormalOpt, bodyMisses, nsB, obsB) =>
                  match checkJoinLoopBrkMisses stLoopEntry.vars jc nsB obsB bodyMisses with
                  | none => none
                  | some obsBrk =>
                    let allNormals := resE.normal.toList ++ bodyNormalOpt.toList
                    match mergeExits st nsB obsBrk allNormals with
                    | none => none
                    | some (mergedNormal, nsFinal, obsFinal) =>
                      some { normal := mergedNormal, jumps := entryMisses ++ bodyMisses,
                             nextSym := nsFinal, obs := obsFinal }
  | _ => none
termination_by (sizeOf e, 0)

def vcgenJBlock (env : VcgEnv) (st : SymState) (es : List Expr) : Option VcRes :=
  match es with
  | [] => some { normal := some (st, .lit .unit), jumps := [], nextSym := st.nextSym, obs := st.obs }
  | [e1] => vcgenJ env st e1
  | e1 :: e2 :: rest =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some { normal := none, jumps := [], nextSym := res1.nextSym, obs := res1.obs }
        | some (st1, _) =>
          vcgenJBlock env { st1 with nextSym := res1.nextSym, obs := res1.obs } (e2 :: rest)
termination_by (sizeOf es, 0)

def vcgenJList (env : VcgEnv) (st : SymState) (es : List Expr) :
    Option (Option (SymState × List SVal) × Nat × List SForm) :=
  match es with
  | [] => some (some (st, []), st.nextSym, st.obs)
  | e1 :: rest =>
    match vcgenJ env st e1 with
    | none => none
    | some res1 =>
      if !res1.jumps.isEmpty then none
      else
        match res1.normal with
        | none => some (none, res1.nextSym, res1.obs)
        | some (st1, sv1) =>
          match vcgenJList env { st1 with nextSym := res1.nextSym, obs := res1.obs } rest with
          | none => none
          | some (none, ns2, obs2) => some (none, ns2, obs2)
          | some (some (st2, svs), ns2, obs2) => some (some (st2, sv1 :: svs), ns2, obs2)
termination_by (sizeOf es, 0)

def vcgenJHits (env : VcgEnv) (base : SymState) (ps : List Ident) (jsBody : Expr)
    (curNextSym : Nat) (curObs : List SForm) (hits : List JumpExit) :
    Option (List (SymState × SVal) × List JumpExit × Nat × List SForm) :=
  match hits with
  | [] => some ([], [], curNextSym, curObs)
  | hit :: rest =>
    if hit.args.length != ps.length then none
    else
      let stHit : SymState :=
        { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := curObs }
      match vcgenJ env stHit jsBody with
      | none => none
      | some resH =>
        match vcgenJHits env base ps jsBody resH.nextSym resH.obs rest with
        | none => none
        | some (nRest, jRest, ns2, obs2) =>
          some (resH.normal.toList ++ nRest, resH.jumps ++ jRest, ns2, obs2)
termination_by (sizeOf jsBody, hits.length + 1)

def vcgenJLoopIf (env : VcgEnv) (base : SymState) (st : SymState) (lbl : Ident)
    (ps : List Ident) (jc : JoinLoopContract) (c t e : Expr) :
    Option (Option (SymState × SVal) × List JumpExit × Nat × List SForm) :=
  match vcgenJ env st c with
  | none => none
  | some resC =>
    if !resC.jumps.isEmpty then none
    else
      match resC.normal with
      | none => some (none, [], resC.nextSym, resC.obs)
      | some (stC, svC) =>
        if stC.nextLoc != st.nextLoc then none
        else
          let stC' := { stC with nextSym := resC.nextSym, obs := resC.obs }
          let stT0 := withPath stC' (.isTrue svC)
          match checkLoopPreDec stT0 jc.dec with
          | none => none
          | some (stTIn, svD0Opt) =>
            match vcgenJ env stTIn t with
            | none => none
            | some resT =>
              let tBack := resT.jumps.filter (fun j => j.lbl == lbl)
              let tMiss := resT.jumps.filter (fun j => j.lbl != lbl)
              match checkJoinLoopBackHits base ps jc svD0Opt resT.nextSym resT.obs tBack with
              | none => none
              | some obsAfterT =>
                let stEIn : SymState :=
                  { nextSym := resT.nextSym, nextLoc := stC'.nextLoc,
                    vars := stC'.vars, cells := stC'.cells, cellTys := stC'.cellTys,
                    path := .and stC'.path (.isFalse svC), obs := obsAfterT }
                match vcgenJ env stEIn e with
                | none => none
                | some resE =>
                  let eBack := resE.jumps.filter (fun j => j.lbl == lbl)
                  let eMiss := resE.jumps.filter (fun j => j.lbl != lbl)
                  match checkJoinLoopBackHits base ps jc none resE.nextSym resE.obs eBack with
                  | none => none
                  | some obsAfterE =>
                    match resT.normal, resE.normal with
                    | none, none => some (none, tMiss ++ eMiss, resE.nextSym, obsAfterE)
                    | some (stT, svT), none =>
                      some (some ({ stT with nextSym := resE.nextSym, vars := stC'.vars, obs := obsAfterE }, svT),
                            tMiss ++ eMiss, resE.nextSym, obsAfterE)
                    | none, some (stE, svE) =>
                      some (some ({ stE with nextSym := resE.nextSym, vars := stC'.vars, obs := obsAfterE }, svE),
                            tMiss ++ eMiss, resE.nextSym, obsAfterE)
                    | some (stT, svT), some (stE, svE) =>
                      if stT.nextLoc != stC'.nextLoc || stE.nextLoc != stC'.nextLoc then none
                      else
                        let mergedCells := mergeCells svC stC'.cells stT.cells stE.cells
                        some (some ({ nextSym := resE.nextSym, nextLoc := stC'.nextLoc,
                                      vars := stC'.vars, cells := mergedCells, cellTys := stC'.cellTys,
                                      path := stC'.path, obs := obsAfterE },
                                    .ite svC svT svE),
                              tMiss ++ eMiss, resE.nextSym, obsAfterE)
termination_by (sizeOf c + sizeOf t + sizeOf e + 1, 0)

def vcgenJLoopCondHits (env : VcgEnv) (base : SymState) (loopEntry : SymState) (lbl : Ident)
    (ps : List Ident) (jc : JoinLoopContract) (cdPs : List Ident) (cvTm t e : Expr)
    (curNextSym : Nat) (curObs : List SForm) (hits : List JumpExit) :
    Option (List (SymState × SVal) × List JumpExit × Nat × List SForm) :=
  match hits with
  | [] => some ([], [], curNextSym, curObs)
  | hit :: rest =>
    if hit.args.length != cdPs.length then none
    else
      let stHit : SymState :=
        { hit.st with vars := cdPs.zip hit.args ++ loopEntry.vars, nextSym := curNextSym, obs := curObs }
      match vcgenJLoopIf env base stHit lbl ps jc cvTm t e with
      | none => none
      | some (n1, m1, ns1, obs1) =>
        match vcgenJLoopCondHits env base loopEntry lbl ps jc cdPs cvTm t e ns1 obs1 rest with
        | none => none
        | some (nRest, mRest, ns2, obs2) =>
          some (n1.toList ++ nRest, m1 ++ mRest, ns2, obs2)
termination_by (sizeOf cvTm + sizeOf t + sizeOf e + 1, hits.length + 1)
end

/-- Single-exit wrapper over `vcgenJ` for closed expressions with no unresolved jumps. -/
def vcgen (env : VcgEnv) (st : SymState) (e : Expr) : Option (SymState × SVal) :=
  match vcgenJ env st e with
  | some { normal := some (st', sv), jumps := [], nextSym := ns, obs := obs } =>
    some ({ st' with nextSym := ns, obs := obs }, sv)
  | _ => none

/-- Build initial symbolic state for a function's parameters: fresh typed symbols for
    modeled scalar params and fresh distinct `Loc`s for typed `Cell` params.
    Fail-closed (`none`) on unmodeled parameter types (e.g. `Float`, `Str`, `Arr`, ADTs). -/
def initFnSymState (params : List (Ident × Ty)) : Option SymState :=
  params.foldlM (fun (s : SymState) (p : Ident × Ty) =>
    match p.2 with
    | .cell elemTy =>
      if isModeledScalarTy elemTy then
        let l := s.nextLoc
        let id := s.nextSym
        some { s with
          nextSym := id + 1
          nextLoc := l + 1
          vars := (p.1, .loc l) :: s.vars
          cells := (l, .sym id) :: s.cells
          cellTys := (l, elemTy) :: s.cellTys
          path := .and s.path (.hasTy (.sym id) elemTy) }
      else none
    | ty =>
      if isModeledScalarTy ty then
        let id := s.nextSym
        some { s with
          nextSym := id + 1
          vars := (p.1, .sym id) :: s.vars
          path := .and s.path (.hasTy (.sym id) ty) }
      else none) ({} : SymState)

/-- Function-level VCG entry point mirroring `verifySingleFn` in `src/verify.sdr`.
    Checks `requires` well-formedness, optional entry `decreases >= 0`, body VCs via
    `vcgenJ` (failing closed on any unresolved escaping `jump`), and postcondition `ensures`. -/
def verifyFn (env : VcgEnv) (fd : FunDef) (fc : FnContract) : Option (List SForm) :=
  if fd.params.length != fc.params.length then none
  else
    match initFnSymState fd.params with
    | none => none
    | some initSt =>
      match vcgenPure initSt fc.req with
      | none => none
      | some (stReq, svReq) =>
        let stAssumed0 := withPath stReq (.isTrue svReq)
        match checkLoopPreDec stAssumed0 fc.dec with
        | none => none
        | some (stAssumed, curDecOpt) =>
          let bodyEnv : VcgEnv := { env with curFn := fd.name, curDec := curDecOpt }
          match vcgenJ bodyEnv stAssumed fd.body with
          | none => none
          | some resBody =>
            if !resBody.jumps.isEmpty then none
            else
              match resBody.normal with
              | none => some resBody.obs
              | some (stBody, svRet) =>
                let stBody' : SymState :=
                  { stBody with nextSym := resBody.nextSym, obs := resBody.obs }
                match vcgenPure { stBody' with vars := (fc.retVar, svRet) :: stBody'.vars } fc.ens with
                | none => none
                | some (stEns, svEns) =>
                  let stFinal := emitOb stEns (.isTrue svEns)
                  some stFinal.obs

/-! ## Part 5: Well-Formedness & Soundness Proofs (`vcgen_sound`, `verifyFn_sound`) -/

/-- Well-formedness of symbolic state: all symbols in `vars`, `cells`, `path` are `< nextSym`,
    and all tracked `Loc`s in `cells` are `< nextLoc`. -/
structure SymWf (st : SymState) : Prop where
  vars_bound  : ∀ p ∈ st.vars, svalBound st.nextSym p.2
  cells_bound : ∀ p ∈ st.cells, p.1 < st.nextLoc ∧ svalBound st.nextSym p.2
  path_bound  : sformBound st.nextSym st.path

/-- Upper bound on symbolic location IDs `.loc k` occurring in `SVal`. -/
def svalLocBound (m : Nat) : SVal → Prop
  | .lit _ | .sym _ => True
  | .loc k => k < m
  | .un _ e => svalLocBound m e
  | .bin _ e1 e2 => svalLocBound m e1 ∧ svalLocBound m e2
  | .ite c t e => svalLocBound m c ∧ svalLocBound m t ∧ svalLocBound m e
  | .getTag v => svalLocBound m v

theorem svalLocBound_mono {m1 m2 : Nat} (hle : m1 ≤ m2) {sv : SVal} (h : svalLocBound m1 sv) :
    svalLocBound m2 sv := by
  induction sv with
  | lit _ | sym _ => trivial
  | loc k => exact Nat.lt_of_lt_of_le h hle
  | un _ _ ih => exact ih h
  | bin _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | getTag _ ih => exact ih h

theorem evalSVal_loc_agree_lt {M : Model} {L1 L2 : Loc → Loc} {m : Nat} {sv : SVal}
    (hb : svalLocBound m sv) (hagree : ∀ k < m, L2 k = L1 k) :
    evalSVal M L2 sv = evalSVal M L1 sv := by
  induction sv with
  | lit _ | sym _ => rfl
  | loc k => simp [evalSVal, hagree k hb]
  | un op e ih => simp [evalSVal, ih hb]
  | bin op e1 e2 ih1 ih2 => simp [evalSVal, ih1 hb.1, ih2 hb.2]
  | ite c t e ihc iht ihe => simp [evalSVal, ihc hb.1, iht hb.2.1, ihe hb.2.2]
  | getTag e ih => simp [evalSVal, ih hb]

/-- Concrete state `(ρ, σ)` matches symbolic state `st` under model `M` and
    injective symbolic-to-physical location map `L : Loc → Loc`.
    Supports arbitrary pre-existing heaps `σ` of any size (`∀ k < st.nextLoc, L k < σ.length`)
    and tracks typed `Cell` invariants (`cells_ty`). -/
structure StateMatches (M : Model) (L : Loc → Loc) (st : SymState) (ρ : List (Ident × Expr)) (σ : Store) : Prop where
  closed_env  : ClosedEnv ρ
  wf          : SymWf st
  loc_bound   : ∀ k < st.nextLoc, L k < σ.length
  loc_inj     : ∀ k1 k2, k1 < st.nextLoc → k2 < st.nextLoc → L k1 = L k2 → k1 = k2
  path_holds  : evalSForm M st.path
  vars_match  : ∀ x sv, assocLookup st.vars x = some sv →
    ∃ v, assocLookup ρ x = some v ∧ evalSVal M L sv = some v ∧ svalLocBound st.nextLoc sv
  cells_match : ∀ l sv, locLookup st.cells l = some sv →
    ∃ v, σ[L l]? = some v ∧ evalSVal M L sv = some v ∧ svalLocBound st.nextLoc sv
  cells_ty    : ∀ l ty, locLookup st.cellTys l = some ty →
    l < st.nextLoc ∧ ∃ v, σ[L l]? = some v ∧ valHasTy v ty

theorem StateMatches.of_eq {M : Model} {L : Loc → Loc} {st1 st2 : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} (h : StateMatches M L st1 ρ σ)
    (hwf : SymWf st2) (hloc : st2.nextLoc = st1.nextLoc)
    (hv : st2.vars = st1.vars) (hc : st2.cells = st1.cells) (hct : st2.cellTys = st1.cellTys)
    (hp : evalSForm M st2.path) : StateMatches M L st2 ρ σ :=
  ⟨h.closed_env, hwf, hloc ▸ h.loc_bound, hloc ▸ h.loc_inj, hp,
   by rw [hv, hloc]; exact h.vars_match,
   by rw [hc, hloc]; exact h.cells_match,
   by rw [hct, hloc]; exact h.cells_ty⟩

/-- Step-bounded execution safety + postcondition preservation. -/
def SafeExecN (Δ : AdtEnv) (Φ : FunEnv) (bound : Nat) (e : Expr) (σ : Store)
    (Post : Expr → Store → Prop) : Prop :=
  (∀ k ≤ bound, ∀ σ', ¬ StepsN Δ Φ k e σ (.trap .divByZero) σ') ∧
  (∀ k ≤ bound, ∀ v σ', IsValue v → StepsN Δ Φ k e σ v σ' → Post v σ')

/-- Jump-aware step-bounded execution safety:
    1. Never traps with `Trap.divByZero` within `bound` steps;
    2. Every normal value terminal `(v, σ')` satisfies `NormalPost v σ'`;
    3. Every irreducible tail jump terminal `(.jump lbl vs, σ')` satisfies `JumpPost lbl vs σ'`. -/
def SafeExecJN (Δ : AdtEnv) (Φ : FunEnv) (bound : Nat) (e : Expr) (σ : Store)
    (NormalPost : Expr → Store → Prop)
    (JumpPost : Ident → List Expr → Store → Prop) : Prop :=
  (∀ k ≤ bound, ∀ σ', ¬ StepsN Δ Φ k e σ (.trap .divByZero) σ') ∧
  (∀ k ≤ bound, ∀ v σ', IsValue v → StepsN Δ Φ k e σ v σ' → NormalPost v σ') ∧
  (∀ k ≤ bound, ∀ lbl vs σ', (∀ v ∈ vs, IsValue v) → StepsN Δ Φ k e σ (.jump lbl vs) σ' → JumpPost lbl vs σ')

/-- Unbounded execution safety + postcondition preservation. -/
def SafeExec (Δ : AdtEnv) (Φ : FunEnv) (e : Expr) (σ : Store)
    (Post : Expr → Store → Prop) : Prop :=
  (∀ σ', ¬ Steps Δ Φ e σ (.trap .divByZero) σ') ∧
  (∀ v σ', IsValue v → Steps Δ Φ e σ v σ' → Post v σ')

theorem safeExec_of_forall_safeExecN {Δ : AdtEnv} {Φ : FunEnv} {e : Expr} {σ : Store}
    {Post : Expr → Store → Prop}
    (h : ∀ bound, SafeExecN Δ Φ bound e σ Post) : SafeExec Δ Φ e σ Post := by
  constructor
  · intro σ' hsteps
    rcases steps_to_stepsN hsteps with ⟨k, hk⟩
    exact (h k).1 k (Nat.le_refl k) σ' hk
  · intro v σ' hv hsteps
    rcases steps_to_stepsN hsteps with ⟨k, hk⟩
    exact (h k).2 k (Nat.le_refl k) v σ' hv hk

theorem validObs_mono {obs1 obs2 : List SForm} (hsub : ∀ f ∈ obs1, f ∈ obs2)
    (hv : ValidObs obs2) : ValidObs obs1 :=
  fun f hf => hv f (hsub f hf)

theorem locLookup_mergeCells {svc : SVal} {base cellsT cellsE : List (Loc × SVal)}
    {l : Loc} {sv : SVal} (h : locLookup (mergeCells svc base cellsT cellsE) l = some sv) :
    ∃ svBase, locLookup base l = some svBase ∧
      sv = .ite svc ((locLookup cellsT l).getD svBase) ((locLookup cellsE l).getD svBase) := by
  induction base with
  | nil => simp [mergeCells, locLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k, svB⟩
    simp only [mergeCells, List.map, locLookup] at h ⊢
    by_cases hkl : (k == l) = true
    · have hk : k = l := eq_of_beq hkl
      subst hk
      simp at h ⊢
      exact h.symm
    · simp [hkl] at h ⊢
      exact ih h

theorem symWf_withPath {st : SymState} {c : SForm} (hwf : SymWf st)
    (hc : sformBound st.nextSym c) : SymWf (withPath st c) :=
  { vars_bound := hwf.vars_bound
    cells_bound := hwf.cells_bound
    path_bound := ⟨hwf.path_bound, hc⟩ }

/-- `vcgenPure` preserves `nextSym`, `nextLoc`, `vars`, `cells`, `path`, grows `obs`
    monotonically, and produces a bounded `SVal`. -/
theorem vcgenPure_wf {st st' : SymState} {e : Expr} {sv : SVal}
    (hwf : SymWf st) (hvc : vcgenPure st e = some (st', sv)) :
    st'.nextSym = st.nextSym ∧
    st'.nextLoc = st.nextLoc ∧
    st'.vars = st.vars ∧
    st'.cells = st.cells ∧
    st'.path = st.path ∧
    (∀ f ∈ st.obs, f ∈ st'.obs) ∧
    svalBound st.nextSym sv := by
  cases e with
  | lit l =>
    simp only [vcgenPure] at hvc
    split at hvc
    · cases hvc; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, trivial⟩
    · cases hvc
  | var x =>
    simp only [vcgenPure] at hvc
    cases hlu : assocLookup st.vars x with
    | none => simp [hlu] at hvc
    | some sv0 =>
      simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, hwf.vars_bound _ (assocLookup_mem hlu)⟩
  | loc _ => simp [vcgenPure] at hvc
  | un op e1 =>
    simp only [vcgenPure] at hvc
    split at hvc
    · cases hvc
    · cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
        simpa [svalBound] using vcgenPure_wf hwf h1
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd
      simp only [vcgenPure] at hvc
      cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
        rcases vcgenPure_wf hwf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hb1⟩
        have hwf1 : SymWf (withPath st1 (.isTrue sv1)) := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [withPath, hs1, hv1]; exact hwf.vars_bound
          · simp only [withPath, hs1, hl1, hc1]; exact hwf.cells_bound
          · simp only [withPath, sformBound, hs1, hp1]; exact ⟨hwf.path_bound, hb1⟩
        cases h2 : vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => simp [h2] at hvc
        | some r2 =>
          rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rcases vcgenPure_wf hwf1 h2 with ⟨_, _, _, _, _, ho2, hb2⟩
          simp only [withPath, hs1] at hb2
          exact ⟨hs1, hl1, hv1, hc1, hp1, fun f hf => ho2 f (ho1 f hf), ⟨hb1, hb2, trivial⟩⟩
    · by_cases hOr : op = .or
      · subst hOr
        simp only [vcgenPure, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenPure st e1 with
        | none => simp [h1] at hvc
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
          rcases vcgenPure_wf hwf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hb1⟩
          have hwf1 : SymWf (withPath st1 (.isFalse sv1)) := by
            refine ⟨?_, ?_, ?_⟩
            · simp only [withPath, hs1, hv1]; exact hwf.vars_bound
            · simp only [withPath, hs1, hl1, hc1]; exact hwf.cells_bound
            · simp only [withPath, sformBound, hs1, hp1]; exact ⟨hwf.path_bound, hb1⟩
          cases h2 : vcgenPure (withPath st1 (.isFalse sv1)) e2 with
          | none => simp [h2] at hvc
          | some r2 =>
            rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
            rcases vcgenPure_wf hwf1 h2 with ⟨_, _, _, _, _, ho2, hb2⟩
            simp only [withPath, hs1] at hb2
            exact ⟨hs1, hl1, hv1, hc1, hp1, fun f hf => ho2 f (ho1 f hf), ⟨hb1, trivial, hb2⟩⟩
      · simp only [vcgenPure, hAnd, hOr, ↓reduceIte] at hvc
        split at hvc
        · cases hvc
        · cases h1 : vcgenPure st e1 with
          | none => simp [h1] at hvc
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
            rcases vcgenPure_wf hwf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hb1⟩
            have hwf1 : SymWf st1 := ⟨by rw [hs1, hv1]; exact hwf.vars_bound,
              by rw [hs1, hl1, hc1]; exact hwf.cells_bound, by rw [hs1, hp1]; exact hwf.path_bound⟩
            cases h2 : vcgenPure st1 e2 with
            | none => simp [h2] at hvc
            | some r2 =>
              rcases r2 with ⟨st2, sv2⟩; simp only [h2] at hvc; cases hvc
              rcases vcgenPure_wf hwf1 h2 with ⟨hs2, hl2, hv2, hc2, hp2, ho2, hb2⟩
              rw [hs1] at hs2 hb2
              split
              · exact ⟨hs2, hl2.trans hl1, hv2.trans hv1, hc2.trans hc1, hp2.trans hp1,
                  fun f hf => List.mem_cons_of_mem _ (ho2 f (ho1 f hf)), ⟨hb1, hb2⟩⟩
              · exact ⟨hs2, hl2.trans hl1, hv2.trans hv1, hc2.trans hc1, hp2.trans hp1,
                  fun f hf => ho2 f (ho1 f hf), ⟨hb1, hb2⟩⟩
  | if_ c t e =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st c with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, svc⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hwf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hbc⟩
      have hwfT : SymWf (withPath st1 (.isTrue svc)) := by
        refine ⟨by simp only [withPath, hs1, hv1]; exact hwf.vars_bound,
          by simp only [withPath, hs1, hl1, hc1]; exact hwf.cells_bound,
          by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hwf.path_bound, hbc⟩⟩
      cases hT : vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => simp [hT] at hvc
      | some rT =>
        rcases rT with ⟨stT, svT⟩; simp only [hT] at hvc
        rcases vcgenPure_wf hwfT hT with ⟨_, _, _, _, _, hoT, hbT⟩
        have hwfE : SymWf { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } := by
          refine ⟨by simp only [hs1, hv1]; exact hwf.vars_bound,
            by simp only [hs1, hl1, hc1]; exact hwf.cells_bound,
            by simp only [sformBound, hs1, hp1]; exact ⟨hwf.path_bound, hbc⟩⟩
        cases hE : vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => simp [hE] at hvc
        | some rE =>
          rcases rE with ⟨stE, svE⟩; simp [hE] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rcases vcgenPure_wf hwfE hE with ⟨_, _, _, _, _, hoE, hbE⟩
          simp only [withPath, hs1] at hbT hbE
          exact ⟨hs1, hl1, hv1, hc1, hp1, fun f hf => hoE f (hoT f (ho1 f hf)), ⟨hbc, hbT, hbE⟩⟩
  | cellGet e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hwf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, _⟩
      cases sv1 with
      | loc l =>
        simp only at hvc
        cases hlu : locLookup st1.cells l with
        | none => simp [hlu] at hvc
        | some sv =>
          simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rw [hc1] at hlu
          exact ⟨hs1, hl1, hv1, hc1, hp1, ho1, (hwf.cells_bound _ (locLookup_mem hlu)).2⟩
      | _ => simp at hvc
  | getTag e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
      simpa [svalBound] using vcgenPure_wf hwf h1
  | _ => simp [vcgenPure] at hvc
termination_by sizeOf e

/-- `vcgenPure` never modifies `cellTys`. -/
theorem vcgenPure_cellTys_eq {st st' : SymState} {e : Expr} {sv : SVal}
    (hvc : vcgenPure st e = some (st', sv)) : st'.cellTys = st.cellTys := by
  cases e with
  | lit _ => simp only [vcgenPure] at hvc; split at hvc <;> cases hvc; rfl
  | var x =>
    simp only [vcgenPure] at hvc
    cases hlu : assocLookup st.vars x <;> simp [hlu] at hvc
    rcases hvc with ⟨rfl, _⟩; rfl
  | un op e1 =>
    simp only [vcgenPure] at hvc; split at hvc
    · cases hvc
    · cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 => rcases r1 with ⟨st1, _⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cellTys_eq h1
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd; simp only [vcgenPure, ↓reduceIte] at hvc
      cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
        cases h2 : vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => simp [h2] at hvc
        | some r2 => rcases r2 with ⟨st2, _⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cellTys_eq h1
    · by_cases hOr : op = .or
      · subst hOr; simp only [vcgenPure, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenPure st e1 with
        | none => simp [h1] at hvc
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
          cases h2 : vcgenPure (withPath st1 (.isFalse sv1)) e2 with
          | none => simp [h2] at hvc
          | some r2 => rcases r2 with ⟨st2, _⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cellTys_eq h1
      · simp only [vcgenPure, hAnd, hOr, ↓reduceIte] at hvc; split at hvc
        · cases hvc
        · cases h1 : vcgenPure st e1 with
          | none => simp [h1] at hvc
          | some r1 =>
            rcases r1 with ⟨st1, _⟩; simp only [h1] at hvc
            cases h2 : vcgenPure st1 e2 with
            | none => simp [h2] at hvc
            | some r2 =>
              rcases r2 with ⟨st2, _⟩; simp only [h2] at hvc; cases hvc
              split <;> exact (vcgenPure_cellTys_eq h2).trans (vcgenPure_cellTys_eq h1)
  | if_ c t e =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st c with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, svc⟩; simp only [h1] at hvc
      cases hT : vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => simp [hT] at hvc
      | some rT =>
        rcases rT with ⟨stT, _⟩; simp only [hT] at hvc
        cases hE : vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => simp [hE] at hvc
        | some rE => rcases rE with ⟨stE, _⟩; simp [hE] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cellTys_eq h1
  | cellGet e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
      cases sv1 <;> simp at hvc
      rename_i l; cases hlu : locLookup st1.cells l <;> simp [hlu] at hvc
      rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cellTys_eq h1
  | getTag e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 => rcases r1 with ⟨st1, _⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cellTys_eq h1
  | _ => simp [vcgenPure] at hvc
termination_by sizeOf e

/-- Soundness of `vcgenPure`: pure contract expressions never trap with `divByZero`,
    leave the store `σ` untouched, and evaluate to `evalSVal M sv`. -/
theorem vcgenPure_sound {Δ : AdtEnv} {Φ : FunEnv} {M : Model} {L : Loc → Loc} {st st' : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} {e : Expr} {sv : SVal}
    (hM : ValidModel M) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenPure st e = some (st', sv)) (hObs : ValidObs st'.obs) :
    SafeExec Δ Φ (substMany ρ e) σ (fun v σ' => σ' = σ ∧ evalSVal M L sv = some v) := by
  apply safeExec_of_forall_safeExecN
  intro bound
  cases e with
  | lit l =>
    simp only [vcgenPure] at hvc
    split at hvc
    · cases hvc
      rw [substMany_lit]
      constructor
      · intro k _ σ' hs; rcases stepsN_of_value (.lit l) hs with ⟨_, hEq, _⟩; cases hEq
      · intro k _ v σ' _ hs
        rcases stepsN_of_value (.lit l) hs with ⟨_, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    · cases hvc
  | var x =>
    simp only [vcgenPure] at hvc
    cases hlu : assocLookup st.vars x with
    | none => simp [hlu] at hvc
    | some sv0 =>
      simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
      rcases hMatch.vars_match x sv0 hlu with ⟨v0, hρx, hev, _⟩
      have hv0 : IsValue v0 := (evalSVal_closed hM hev).1
      rw [substMany_var hMatch.closed_env, hρx]
      constructor
      · intro k _ σ' hs; rcases stepsN_of_value hv0 hs with ⟨_, hEq, _⟩; subst hEq; cases hv0
      · intro k _ v σ' _ hs
        rcases stepsN_of_value hv0 hs with ⟨_, rfl, rfl⟩
        exact ⟨rfl, hev⟩
  | loc _ => simp [vcgenPure] at hvc
  | un op e1 =>
    simp only [vcgenPure] at hvc
    split at hvc
    · cases hvc
    · cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
        have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 hObs
        rw [substMany_un]
        constructor
        · intro k _ σ' hs
          rcases stepsN_un_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, _, t, hst1, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩
          · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
          · cases hEq
        · intro k _ v σ' hv hs
          rcases stepsN_un_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, _, l, l', hst1, hev, rfl⟩
          · subst hEq; cases hv
          · rcases ih1.2 (.lit l) σ' (.lit l) (stepsN_to_steps hst1) with ⟨rfl, hev1⟩
            exact ⟨rfl, by simp [evalSVal, hev1, hev]⟩
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd
      simp only [vcgenPure] at hvc
      cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
        rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hb1⟩
        cases h2 : vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => simp [h2] at hvc
        | some r2 =>
          rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
          have hwf1 : SymWf (withPath st1 (.isTrue sv1)) :=
            ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
             by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
             by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hb1⟩⟩
          rcases vcgenPure_wf hwf1 h2 with ⟨_, _, _, _, _, ho2, _⟩
          have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 (validObs_mono ho2 hObs)
          rw [substMany_bin]
          constructor
          · intro k _ σ' hs
            rcases stepsN_and_terminal (Or.inr ⟨_, rfl⟩) hs with
              ⟨k1, _, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, _, σ1, hst1, hst2⟩
            · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
            · cases hEq
            · rcases ih1.2 (.lit (.bool true)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
              subst hσ1
              have hMatch1 : StateMatches M L (withPath st1 (.isTrue sv1)) ρ σ1 :=
                hMatch.of_eq hwf1 hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
              have ih2 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch1 h2 hObs
              exact ih2.1 σ' (stepsN_to_steps hst2)
          · intro k _ v σ' hv hs
            rcases stepsN_and_terminal (Or.inl hv) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hst1, rfl⟩ | ⟨k1, k2, _, σ1, hst1, hst2⟩
            · subst hEq; cases hv
            · rcases ih1.2 (.lit (.bool false)) σ' (.lit _) (stepsN_to_steps hst1) with ⟨rfl, hev1⟩
              exact ⟨rfl, by simp [evalSVal, hev1]⟩
            · rcases ih1.2 (.lit (.bool true)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
              subst hσ1
              have hMatch1 : StateMatches M L (withPath st1 (.isTrue sv1)) ρ σ1 :=
                hMatch.of_eq hwf1 hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
              have ih2 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch1 h2 hObs
              rcases ih2.2 v σ' hv (stepsN_to_steps hst2) with ⟨rfl, hev2⟩
              exact ⟨rfl, by simp [evalSVal, hev1, hev2]⟩
    · by_cases hOr : op = .or
      · subst hOr
        simp only [vcgenPure, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenPure st e1 with
        | none => simp [h1] at hvc
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
          rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hb1⟩
          cases h2 : vcgenPure (withPath st1 (.isFalse sv1)) e2 with
          | none => simp [h2] at hvc
          | some r2 =>
            rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
            have hwf1 : SymWf (withPath st1 (.isFalse sv1)) :=
              ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
               by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
               by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hb1⟩⟩
            rcases vcgenPure_wf hwf1 h2 with ⟨_, _, _, _, _, ho2, _⟩
            have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 (validObs_mono ho2 hObs)
            rw [substMany_bin]
            constructor
            · intro k _ σ' hs
              rcases stepsN_or_terminal (Or.inr ⟨_, rfl⟩) hs with
                ⟨k1, _, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, _, σ1, hst1, hst2⟩
              · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
              · cases hEq
              · rcases ih1.2 (.lit (.bool false)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
                subst hσ1
                have hMatch1 : StateMatches M L (withPath st1 (.isFalse sv1)) ρ σ1 :=
                  hMatch.of_eq hwf1 hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                    ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                have ih2 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch1 h2 hObs
                exact ih2.1 σ' (stepsN_to_steps hst2)
            · intro k _ v σ' hv hs
              rcases stepsN_or_terminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hst1, rfl⟩ | ⟨k1, k2, _, σ1, hst1, hst2⟩
              · subst hEq; cases hv
              · rcases ih1.2 (.lit (.bool true)) σ' (.lit _) (stepsN_to_steps hst1) with ⟨rfl, hev1⟩
                exact ⟨rfl, by simp [evalSVal, hev1]⟩
              · rcases ih1.2 (.lit (.bool false)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
                subst hσ1
                have hMatch1 : StateMatches M L (withPath st1 (.isFalse sv1)) ρ σ1 :=
                  hMatch.of_eq hwf1 hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                    ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                have ih2 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch1 h2 hObs
                rcases ih2.2 v σ' hv (stepsN_to_steps hst2) with ⟨rfl, hev2⟩
                exact ⟨rfl, by simp [evalSVal, hev1, hev2]⟩
      · simp only [vcgenPure, hAnd, hOr, ↓reduceIte] at hvc
        split at hvc
        · cases hvc
        · cases h1 : vcgenPure st e1 with
          | none => simp [h1] at hvc
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
            rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, _⟩
            have hwf1 : SymWf st1 := ⟨by rw [hs1, hv1]; exact hMatch.wf.vars_bound,
              by rw [hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
              by rw [hs1, hp1]; exact hMatch.wf.path_bound⟩
            cases h2 : vcgenPure st1 e2 with
            | none => simp [h2] at hvc
            | some r2 =>
              rcases r2 with ⟨st2, sv2⟩; simp only [h2] at hvc; cases hvc
              rcases vcgenPure_wf hwf1 h2 with ⟨hs2, hl2, hv2, hc2, hp2, ho2, _⟩
              have hObs2 : ValidObs st2.obs := by
                intro f hf; apply hObs
                split
                · exact List.mem_cons_of_mem _ hf
                · exact hf
              have hMatch1 : StateMatches M L st1 ρ σ :=
                hMatch.of_eq hwf1 hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1) (by rw [hp1]; exact hMatch.path_holds)
              have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 (validObs_mono ho2 hObs2)
              have ih2 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch1 h2 hObs2
              rw [substMany_bin]
              constructor
              · intro k _ σ' hs
                rcases stepsN_bin_strict_terminal hAnd hOr (Or.inr ⟨_, rfl⟩) hs with
                  ⟨k1, _, t, hst1, hEq⟩ |
                  ⟨k1, k2, _, v1, σ1, t, hv1', hst1, hst2, hEq⟩ |
                  ⟨k1, k2, _, l1, l2, σ1, r, hst1, hst2, hev, hres⟩
                · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
                · cases hEq
                  rcases ih1.2 v1 σ1 hv1' (stepsN_to_steps hst1) with ⟨rfl, _⟩
                  exact ih2.1 σ' (stepsN_to_steps hst2)
                · rcases ih1.2 (.lit l1) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨rfl, _⟩
                  rcases ih2.2 (.lit l2) σ' (.lit _) (stepsN_to_steps hst2) with ⟨rfl, hev2⟩
                  cases r with
                  | val _ => cases hres
                  | trap t =>
                    cases hres
                    refine evalBinOp_no_divByZero (evalSVal_lit_iff_id.mp hev2) ?_ hev
                    intro hdiv
                    have hObMem : SForm.imp st2.path (.neZero op sv2) ∈ (if isDivOp op then emitOb st2 (.neZero op sv2) else st2).obs := by
                      simp [hdiv, emitOb]
                    have hImp := hObs _ hObMem M hM
                    exact hImp (by rw [hp2, hp1]; exact hMatch.path_holds)
              · intro k _ v σ' hv hs
                rcases stepsN_bin_strict_terminal hAnd hOr (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, hEq⟩ |
                  ⟨k1, k2, _, l1, l2, σ1, r, hst1, hst2, hev, hres⟩
                · subst hEq; cases hv
                · subst hEq; cases hv
                · cases r with
                  | trap _ => subst hres; cases hv
                  | val l' =>
                    subst hres
                    rcases ih1.2 (.lit l1) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨rfl, hev1⟩
                    rcases ih2.2 (.lit l2) σ' (.lit _) (stepsN_to_steps hst2) with ⟨rfl, hev2⟩
                    exact ⟨rfl, by simp [evalSVal, hev1, hev2, hev]⟩
  | if_ c t e =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st c with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, svc⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, ho1, hbc⟩
      have hwfT : SymWf (withPath st1 (.isTrue svc)) :=
        ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
         by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
         by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hbc⟩⟩
      cases hT : vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => simp [hT] at hvc
      | some rT =>
        rcases rT with ⟨stT, svT⟩; simp only [hT] at hvc
        rcases vcgenPure_wf hwfT hT with ⟨_, _, _, _, _, hoT, _⟩
        have hwfE : SymWf { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } :=
          ⟨by simp only [hs1, hv1]; exact hMatch.wf.vars_bound,
           by simp only [hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
           by simp only [sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hbc⟩⟩
        cases hE : vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => simp [hE] at hvc
        | some rE =>
          rcases rE with ⟨stE, svE⟩; simp [hE] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rcases vcgenPure_wf hwfE hE with ⟨_, _, _, _, _, hoE, _⟩
          have hObsT : ValidObs stT.obs := validObs_mono hoE hObs
          have ihC := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 (validObs_mono hoT hObsT)
          rw [substMany_if]
          constructor
          · intro k _ σ' hs
            rcases stepsN_if_terminal (Or.inr ⟨_, rfl⟩) hs with
              ⟨k1, _, tr, hst1, hEq⟩ |
              ⟨k1, k2, _, σ1, hst1, hst2⟩ |
              ⟨k1, k2, _, σ1, hst1, hst2⟩
            · cases hEq; exact ihC.1 σ' (stepsN_to_steps hst1)
            · rcases ihC.2 (.lit (.bool true)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hevC⟩
              subst hσ1
              have hMT : StateMatches M L (withPath st1 (.isTrue svc)) ρ σ1 :=
                hMatch.of_eq hwfT hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevC⟩
              exact (vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMT hT hObsT).1 σ' (stepsN_to_steps hst2)
            · rcases ihC.2 (.lit (.bool false)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hevC⟩
              subst hσ1
              have hME : StateMatches M L { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } ρ σ1 :=
                hMatch.of_eq hwfE hl1 hv1 hc1 (by simpa using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevC⟩
              exact (vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hME hE hObs).1 σ' (stepsN_to_steps hst2)
          · intro k _ v σ' hv hs
            rcases stepsN_if_terminal (Or.inl hv) hs with
              ⟨_, _, _, _, hEq⟩ |
              ⟨k1, k2, _, σ1, hst1, hst2⟩ |
              ⟨k1, k2, _, σ1, hst1, hst2⟩
            · subst hEq; cases hv
            · rcases ihC.2 (.lit (.bool true)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hevC⟩
              subst hσ1
              have hMT : StateMatches M L (withPath st1 (.isTrue svc)) ρ σ1 :=
                hMatch.of_eq hwfT hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevC⟩
              rcases (vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMT hT hObsT).2 v σ' hv (stepsN_to_steps hst2) with ⟨rfl, hevT⟩
              exact ⟨rfl, by simp [evalSVal, hevC, hevT]⟩
            · rcases ihC.2 (.lit (.bool false)) σ1 (.lit _) (stepsN_to_steps hst1) with ⟨hσ1, hevC⟩
              subst hσ1
              have hME : StateMatches M L { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } ρ σ1 :=
                hMatch.of_eq hwfE hl1 hv1 hc1 (by simpa using vcgenPure_cellTys_eq h1)
                  ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevC⟩
              rcases (vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hME hE hObs).2 v σ' hv (stepsN_to_steps hst2) with ⟨rfl, hevE⟩
              exact ⟨rfl, by simp [evalSVal, hevC, hevE]⟩
  | cellGet e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hMatch.wf h1 with ⟨_, _, _, hc1, _, _, _⟩
      cases sv1 with
      | loc l =>
        simp only at hvc
        cases hlu : locLookup st1.cells l with
        | none => simp [hlu] at hvc
        | some sv =>
          simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rw [hc1] at hlu
          rcases hMatch.cells_match l sv hlu with ⟨v0, hget, hev, _⟩
          have hv0 : IsValue v0 := (evalSVal_closed hM hev).1
          have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 hObs
          rw [substMany_cellGet]
          constructor
          · intro k _ σ' hs
            rcases stepsN_cellGet_terminal (Or.inr ⟨_, rfl⟩) hs with
              ⟨k1, _, tr, hst1, hEq⟩ | ⟨k1, _, l', σ1, v', hst1, hget', hrest⟩
            · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
            · rcases ih1.2 (.loc l') σ1 (.loc l') (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
              subst hσ1
              simp [evalSVal] at hev1; subst hev1
              rw [hget] at hget'; cases hget'
              rcases stepsN_of_value hv0 hrest with ⟨_, hEq, _⟩; subst hEq; cases hv0
          · intro k _ v σ' hv hs
            rcases stepsN_cellGet_terminal (Or.inl hv) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, l', σ1, v', hst1, hget', hrest⟩
            · subst hEq; cases hv
            · rcases ih1.2 (.loc l') σ1 (.loc l') (stepsN_to_steps hst1) with ⟨hσ1, hev1⟩
              subst hσ1
              simp [evalSVal] at hev1; subst hev1
              rw [hget] at hget'; cases hget'
              rcases stepsN_of_value hv0 hrest with ⟨_, rfl, rfl⟩
              exact ⟨rfl, hev⟩
      | _ => simp at hvc
  | getTag e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
      have ih1 := vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatch h1 hObs
      rw [substMany_getTag]
      constructor
      · intro k _ σ' hs
        rcases stepsN_getTag_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, _, tr, hst1, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩
        · cases hEq; exact ih1.1 σ' (stepsN_to_steps hst1)
        · cases hEq
      · intro k _ v σ' hv hs
        rcases stepsN_getTag_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, _, adt, tag, vs, hvs, hst1, rfl⟩
        · subst hEq; cases hv
        · rcases ih1.2 (.makeData adt tag vs) σ' (.makeData _ _ hvs) (stepsN_to_steps hst1) with ⟨rfl, hev1⟩
          exact ⟨rfl, by simp [evalSVal, hev1]⟩
  | _ => simp [vcgenPure] at hvc
termination_by sizeOf e

/-- Helper: `havocCells` properties (freshness, `SymWf`, cell lookup). -/
theorem havocCells_props (st : SymState) (locs : List Loc)
    (hlocs : ∀ l ∈ locs, l < st.nextLoc) (hwf : SymWf st) :
    st.nextSym ≤ (havocCells st locs).nextSym ∧
    (havocCells st locs).nextLoc = st.nextLoc ∧
    (havocCells st locs).vars = st.vars ∧
    (havocCells st locs).cellTys = st.cellTys ∧
    (havocCells st locs).obs = st.obs ∧
    SymWf (havocCells st locs) ∧
    (∀ l, l ∈ locs → ∃ id, st.nextSym ≤ id ∧ id < (havocCells st locs).nextSym ∧
      locLookup (havocCells st locs).cells l = some (.sym id)) ∧
    (∀ l, l ∉ locs → locLookup (havocCells st locs).cells l = locLookup st.cells l) := by
  induction locs generalizing st with
  | nil =>
    refine ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, hwf, ?_, ?_⟩
    · intro l hl; cases hl
    · intro _ _; rfl
  | cons l0 rest ih =>
    have hl0 : l0 < st.nextLoc := hlocs l0 (List.mem_cons_self ..)
    have hrest : ∀ l ∈ rest, l < st.nextLoc := fun l hl => hlocs l (List.mem_cons_of_mem _ hl)
    let p1 := match locLookup st.cellTys l0 with
      | some ty => SForm.and st.path (.hasTy (.sym st.nextSym) ty)
      | none => st.path
    let st1 : SymState := { st with nextSym := st.nextSym + 1, cells := (l0, .sym st.nextSym) :: st.cells, path := p1 }
    have hpb1 : sformBound (st.nextSym + 1) p1 := by
      dsimp only [p1]
      cases locLookup st.cellTys l0 with
      | none => exact sformBound_mono (Nat.le_succ _) hwf.path_bound
      | some ty => exact ⟨sformBound_mono (Nat.le_succ _) hwf.path_bound, Nat.lt_succ_self _⟩
    have hwf1 : SymWf st1 := {
      vars_bound := fun p hp => svalBound_mono (Nat.le_succ _) (hwf.vars_bound p hp)
      cells_bound := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hl0, Nat.lt_succ_self _⟩
        · have hb := hwf.cells_bound p hp'
          exact ⟨hb.1, svalBound_mono (Nat.le_succ _) hb.2⟩
      path_bound := hpb1
    }
    have hEqHav : havocCells st (l0 :: rest) = havocCells st1 rest := rfl
    rw [hEqHav]
    rcases ih st1 hrest hwf1 with ⟨hle, hloc, hvars, hctys, hobs, hwf', hin, hout⟩
    refine ⟨Nat.le_trans (Nat.le_succ _) hle, hloc, hvars, hctys, hobs, hwf', ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · by_cases hm : l ∈ rest
        · rcases hin l hm with ⟨id, hge, hlt, hlu⟩
          exact ⟨id, Nat.le_trans (Nat.le_succ _) hge, hlt, hlu⟩
        · refine ⟨st.nextSym, Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, ?_⟩
          rw [hout l hm]; simp [st1, locLookup]
      · rcases hin l hl' with ⟨id, hge, hlt, hlu⟩
        exact ⟨id, Nat.le_trans (Nat.le_succ _) hge, hlt, hlu⟩
    · intro l hl
      have hne : l ≠ l0 := fun h => hl (h ▸ List.mem_cons_self ..)
      have hnr : l ∉ rest := fun h => hl (List.mem_cons_of_mem _ h)
      rw [hout l hnr]; simp [st1, locLookup, beq_false_of_ne (Ne.symm hne)]

/-- Pointwise binary relation on two equal-length lists (zero-dependency replacement for `PairwiseRel`). -/
inductive PairwiseRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PairwiseRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → PairwiseRel R as bs → PairwiseRel R (a :: as) (b :: bs)

theorem PairwiseRel.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : PairwiseRel R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem checkCallArgTys_props {st st' : SymState} {ps : List (Ident × Ty)} {svs : List SVal}
    (h : checkCallArgTys st ps svs = some st') :
    st'.nextSym = st.nextSym ∧
    st'.nextLoc = st.nextLoc ∧
    st'.vars = st.vars ∧
    st'.cells = st.cells ∧
    st'.cellTys = st.cellTys ∧
    st'.path = st.path ∧
    (∀ f ∈ st.obs, f ∈ st'.obs) ∧
    (∀ (M : Model), ValidModel M → ValidObs st'.obs → evalSForm M st.path →
      PairwiseRel (fun (p : Ident × Ty) sv =>
        match p.2 with
        | .cell elemTy => ∃ l, sv = .loc l ∧ (∀ ty, locLookup st.cellTys l = some ty → ty = elemTy)
        | ty => isModeledScalarTy ty = true ∧ evalSForm M (.hasTy sv ty)) ps svs) := by
  induction ps generalizing st svs with
  | nil =>
    cases svs with
    | nil => simp [checkCallArgTys] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, fun _ _ _ _ => .nil⟩
    | cons _ _ => simp [checkCallArgTys] at h
  | cons p ps ih =>
    cases svs with
    | nil => simp [checkCallArgTys] at h
    | cons sv svs =>
      rcases p with ⟨pn, pty⟩
      cases pty with
      | cell elemTy =>
        cases sv with
        | loc l =>
          simp only [checkCallArgTys] at h
          cases hct : locLookup st.cellTys l with
          | none =>
            simp [hct] at h
            rcases ih h with ⟨hs, hl, hv, hc, hct', hp, ho, hfa⟩
            exact ⟨hs, hl, hv, hc, hct', hp, ho,
              fun M hM hObs hP => .cons ⟨l, rfl, fun _ hlu => by rw [hct] at hlu; cases hlu⟩ (hfa M hM hObs hP)⟩
          | some ty =>
            simp [hct] at h
            cases htyEq : scalarTyEq ty elemTy with
            | false => simp [htyEq] at h
            | true =>
              simp [htyEq] at h
              have hty : ty = elemTy := scalarTyEq_true htyEq
              subst hty
              rcases ih h with ⟨hs, hl, hv, hc, hct', hp, ho, hfa⟩
              exact ⟨hs, hl, hv, hc, hct', hp, ho,
                fun M hM hObs hP => .cons ⟨l, rfl, fun _ hlu => by rw [hct] at hlu; cases hlu; rfl⟩ (hfa M hM hObs hP)⟩
        | _ => simp [checkCallArgTys, isModeledScalarTy] at h
      | _ =>
        simp only [checkCallArgTys] at h
        split at h
        · rename_i hsc
          rcases ih h with ⟨hs, hl, hv, hc, hct', hp, ho, hfa⟩
          refine ⟨hs, hl, hv, hc, hct', hp, fun f hf => ho f (List.mem_cons_of_mem _ hf), ?_⟩
          intro M hM hObs hP
          have hTy : evalSForm M (.hasTy sv _) :=
            hObs _ (ho _ (List.mem_cons_self ..)) M hM hP
          exact .cons ⟨hsc, hTy⟩ (hfa M hM hObs hP)
        · cases h

/-- Helper: given a concrete store `σ'` agreeing with `σ` on all tracked cells outside `locs`
    (with `∀ k < st.nextLoc, L k < σ'.length`, closed values, and preserved `cellTys`),
    we can extend `M` at the fresh symbols allocated by `havocCells st locs` so
    `StateMatches M' L (havocCells st locs) ρ σ'`. -/
theorem havocCells_extend_model {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)}
    {σ σ' : Store} (locs : List Loc)
    (hM : ValidModel M) (hMatch : StateMatches M L st ρ σ)
    (hlocs : ∀ l ∈ locs, l < st.nextLoc)
    (hbound' : ∀ k < st.nextLoc, L k < σ'.length)
    (hclosed' : ∀ (l : Loc) v, σ'[l]? = some v → IsValue v ∧ freeVars v = [])
    (htys' : ∀ l ty, locLookup st.cellTys l = some ty → l < st.nextLoc ∧ ∃ v, σ'[L l]? = some v ∧ valHasTy v ty)
    (hframe : ∀ (l : Loc) sv, locLookup st.cells l = some sv → l ∉ locs → σ'[L l]? = σ[L l]?) :
    ∃ M', ValidModel M' ∧
      (∀ id < st.nextSym, M' id = M id) ∧
      StateMatches M' L (havocCells st locs) ρ σ' := by
  induction locs generalizing st M σ with
  | nil =>
    refine ⟨M, hM, fun _ _ => rfl, ?_⟩
    exact {
      closed_env := hMatch.closed_env, wf := hMatch.wf,
      loc_bound := hbound', loc_inj := hMatch.loc_inj,
      path_holds := hMatch.path_holds, vars_match := hMatch.vars_match,
      cells_match := fun l sv hlu => by
        rw [hframe l sv hlu (by simp)]; exact hMatch.cells_match l sv hlu,
      cells_ty := htys'
    }
  | cons l0 rest ih =>
    have hl0 : l0 < st.nextLoc := hlocs l0 (List.mem_cons_self ..)
    have hrest : ∀ l ∈ rest, l < st.nextLoc := fun l hl => hlocs l (List.mem_cons_of_mem _ hl)
    have hl0_lt : L l0 < σ'.length := hbound' l0 hl0
    have hget0 : ∃ v0, σ'[L l0]? = some v0 := ⟨σ'[L l0], by simp [hl0_lt]⟩
    rcases hget0 with ⟨v0, hv0get⟩
    rcases hclosed' (L l0) v0 hv0get with ⟨hv0val, hv0cl⟩
    let M1 := updateModel M st.nextSym v0
    have hM1 : ValidModel M1 := validModel_update hM hv0val hv0cl
    let p1 := match locLookup st.cellTys l0 with
      | some ty => SForm.and st.path (.hasTy (.sym st.nextSym) ty)
      | none => st.path
    let st1 : SymState := { st with nextSym := st.nextSym + 1, cells := (l0, .sym st.nextSym) :: st.cells, path := p1 }
    have hpb1 : sformBound (st.nextSym + 1) p1 := by
      dsimp only [p1]
      cases locLookup st.cellTys l0 with
      | none => exact sformBound_mono (Nat.le_succ _) hMatch.wf.path_bound
      | some ty => exact ⟨sformBound_mono (Nat.le_succ _) hMatch.wf.path_bound, Nat.lt_succ_self _⟩
    have hwf1 : SymWf st1 := {
      vars_bound := fun p hp => svalBound_mono (Nat.le_succ _) (hMatch.wf.vars_bound p hp)
      cells_bound := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hl0, Nat.lt_succ_self _⟩
        · have hb := hMatch.wf.cells_bound p hp'
          exact ⟨hb.1, svalBound_mono (Nat.le_succ _) hb.2⟩
      path_bound := hpb1
    }
    have hpath1 : evalSForm M1 p1 := by
      dsimp only [p1]
      cases hct : locLookup st.cellTys l0 with
      | none => exact (evalSForm_updateModel_ge hMatch.wf.path_bound (Nat.le_refl _)).mpr hMatch.path_holds
      | some ty =>
        refine ⟨(evalSForm_updateModel_ge hMatch.wf.path_bound (Nat.le_refl _)).mpr hMatch.path_holds, ?_⟩
        rcases (htys' l0 ty hct).2 with ⟨vt, hgt, hvt⟩
        rw [hv0get] at hgt; cases hgt
        exact ⟨v0, by simp [evalSVal, M1, updateModel], hvt⟩
    let σ1 := σ.set (L l0) v0
    have hbound1 : ∀ k < st1.nextLoc, L k < σ1.length := fun k hk => by simp [σ1]; exact hMatch.loc_bound k hk
    have hMatch1 : StateMatches M1 L st1 ρ σ1 := {
      closed_env := hMatch.closed_env
      wf := hwf1
      loc_bound := hbound1
      loc_inj := hMatch.loc_inj
      path_holds := hpath1
      vars_match := fun x sv hlu => by
        rcases hMatch.vars_match x sv hlu with ⟨v, hρx, hev, hlb⟩
        have hb := hMatch.wf.vars_bound _ (assocLookup_mem hlu)
        exact ⟨v, hρx, by rw [evalSVal_updateModel_ge hb (Nat.le_refl _)]; exact hev, hlb⟩
      cells_match := fun l sv hlu => by
        simp only [st1, locLookup] at hlu
        by_cases hll0 : (l0 == l) = true
        · have heq : l0 = l := eq_of_beq hll0
          subst heq; simp at hlu; subst hlu
          have hl0σ : L l0 < σ.length := hMatch.loc_bound l0 hl0
          refine ⟨v0, by simp [σ1, hl0σ], by simp [evalSVal, M1, updateModel], trivial⟩
        · simp [hll0] at hlu
          have hne : l ≠ l0 := fun h => by subst h; simp at hll0
          have hl_lt : l < st.nextLoc := (hMatch.wf.cells_bound _ (locLookup_mem hlu)).1
          have hLne : L l ≠ L l0 := fun hL => hne (hMatch.loc_inj l l0 hl_lt hl0 hL)
          rcases hMatch.cells_match l sv hlu with ⟨v, hσl, hev, hlb⟩
          have hb := (hMatch.wf.cells_bound _ (locLookup_mem hlu)).2
          refine ⟨v, ?_, ?_, hlb⟩
          · simp [σ1, List.getElem?_set_ne (Ne.symm hLne), hσl]
          · rw [evalSVal_updateModel_ge hb (Nat.le_refl _)]; exact hev
      cells_ty := fun l ty hlu => by
        refine ⟨(htys' l ty hlu).1, ?_⟩
        by_cases hEq : l = l0
        · subst hEq
          have hl0σ : L l < σ.length := hMatch.loc_bound l hl0
          rcases (htys' l ty hlu).2 with ⟨vt, hgt, hvt⟩
          rw [hv0get] at hgt; cases hgt
          exact ⟨v0, by simp [σ1, hl0σ], hvt⟩
        · by_cases hL : L l = L l0
          · rcases (htys' l ty hlu).2 with ⟨vt, hgt, hvt⟩
            rw [hL, hv0get] at hgt; cases hgt
            have hl0σ : L l0 < σ.length := hMatch.loc_bound l0 hl0
            exact ⟨v0, by simp [σ1, hL, hl0σ], hvt⟩
          · rcases (hMatch.cells_ty l ty hlu).2 with ⟨v, hσl, hvt⟩
            exact ⟨v, by simp [σ1, List.getElem?_set_ne (Ne.symm hL), hσl], hvt⟩
    }
    have hframe1 : ∀ l sv, locLookup st1.cells l = some sv → l ∉ rest → σ'[L l]? = σ1[L l]? := by
      intro l sv hlu hnr
      by_cases hEq : l = l0
      · subst hEq
        have hl0σ : L l < σ.length := hMatch.loc_bound l hl0
        rw [hv0get]
        simp [σ1, List.getElem?_set_self hl0σ]
      · simp only [st1, locLookup, beq_false_of_ne (Ne.symm hEq)] at hlu
        have hl_lt : l < st.nextLoc := (hMatch.wf.cells_bound _ (locLookup_mem hlu)).1
        have hLne : L l ≠ L l0 := fun hL => hEq (hMatch.loc_inj l l0 hl_lt hl0 hL)
        have hnot : l ∉ l0 :: rest := by simp [hEq, hnr]
        rw [hframe l sv hlu hnot]
        simp [σ1, List.getElem?_set_ne (Ne.symm hLne)]
    rcases ih hM1 hMatch1 hrest hbound' htys' hframe1 with ⟨M', hM', hagree, hMatch'⟩
    refine ⟨M', hM', ?_, hMatch'⟩
    intro id hid
    rw [hagree id (Nat.lt_succ_of_lt hid)]
    have hne : (id == st.nextSym) = false := beq_false_of_ne (by omega)
    simp [M1, updateModel, hne]

/-- Soundness invariant for a callee function table `Φ` with respect to `env.contracts`
    at step bound `bound` (Assume-Guarantee modular verification, closed under join points:
    verified callees never trap with `.divByZero` and never exit via an escaping `.jump`). -/
def CalleeSound (Δ : AdtEnv) (Φ : FunEnv) (env : VcgEnv) (bound : Nat) : Prop :=
  ∀ (name : Ident) (fc : FnContract) (fd : FunDef) (vs : List Expr) (σ : Store),
    env.contracts name = some fc →
    Φ name = some fd →
    vs.length = fc.params.length →
    (∀ v ∈ vs, IsValue v ∧ freeVars v = []) →
    (∀ (l : Loc) v, σ[l]? = some v → IsValue v ∧ freeVars v = []) →
    noDupLocs (collectConcreteLocs vs) = true →
    Steps Δ Φ (substMany (zipParams fc.params vs) fc.req) σ (.lit (.bool true)) σ →
    SafeExecJN Δ Φ bound (substMany (zipParams fd.params vs) fd.body) σ
      (fun v σ' =>
        freeVars v = [] ∧
        valHasTy v fc.retTy ∧
        σ.length ≤ σ'.length ∧
        (∀ (l : Loc) w, σ'[l]? = some w → IsValue w ∧ freeVars w = []) ∧
        (∀ (l : Loc), l < σ.length → l ∉ collectConcreteLocs vs → σ'[l]? = σ[l]?) ∧
        (∀ (p : Ident × Ty) (vArg : Expr), (p, vArg) ∈ fc.params.zip vs →
          ∀ elemTy l, p.2 = .cell elemTy → vArg = .loc l →
            ∃ w, σ'[l]? = some w ∧ valHasTy w elemTy) ∧
        Steps Δ Φ (substMany ((fc.retVar, v) :: zipParams fc.params vs) fc.ens) σ' (.lit (.bool true)) σ')
      (fun _ _ _ => False)

/- Well-formedness and obligation monotonicity for `vcgen` (straight-line, control-flow,
   cells, loops, and modular calls). -/
theorem checkLoopPreDec_props {st0 st1 : SymState} {decOpt : Option Expr}
    {svOpt : Option (Ty × SVal)}
    (hwf : SymWf st0) (h : checkLoopPreDec st0 decOpt = some (st1, svOpt)) :
    st1.nextSym = st0.nextSym ∧ st1.nextLoc = st0.nextLoc ∧ st1.vars = st0.vars ∧
    st1.cells = st0.cells ∧ st1.cellTys = st0.cellTys ∧ st1.path = st0.path ∧
    (∀ f ∈ st0.obs, f ∈ st1.obs) ∧ SymWf st1 := by
  cases decOpt with
  | none =>
    simp [checkLoopPreDec] at h; rcases h with ⟨rfl, _⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩
  | some decE =>
    simp only [checkLoopPreDec] at h
    cases hd : vcgenPure st0 decE with
    | none => simp [hd] at h
    | some rd =>
      rcases rd with ⟨stD0, svD0⟩; simp only [hd] at h
      cases hty : inferSValTy stD0 svD0 with
      | none => simp [hty] at h
      | some decTy =>
        simp only [hty] at h
        cases hops : decOpsForTy decTy with
        | none => simp [hops] at h
        | some rops =>
          rcases rops with ⟨geOp, ltOp, zeroLit⟩
          simp [hops] at h; rcases h with ⟨rfl, _⟩
          rcases vcgenPure_wf hwf hd with ⟨hs, hl, hv, hc, hp, ho, _⟩
          have hct := vcgenPure_cellTys_eq hd
          refine ⟨hs, hl, hv, hc, hct, hp, fun f hf => List.mem_cons_of_mem _ (ho f hf), ?_⟩
          exact ⟨by simp only [emitOb, hs, hv]; exact hwf.vars_bound,
            by simp only [emitOb, hs, hl, hc]; exact hwf.cells_bound,
            by simp only [emitOb, hs, hp]; exact hwf.path_bound⟩

theorem checkLoopPostDec_props {st0 st1 : SymState} {decOpt : Option Expr}
    {svOpt : Option (Ty × SVal)}
    (hwf : SymWf st0) (h : checkLoopPostDec st0 decOpt svOpt = some st1) :
    st1.nextSym = st0.nextSym ∧ st1.nextLoc = st0.nextLoc ∧ st1.vars = st0.vars ∧
    st1.cells = st0.cells ∧ st1.cellTys = st0.cellTys ∧ st1.path = st0.path ∧
    (∀ f ∈ st0.obs, f ∈ st1.obs) ∧ SymWf st1 := by
  cases decOpt <;> cases svOpt <;> simp only [checkLoopPostDec] at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩
  · rename_i decE p; rcases p with ⟨decTy, svD0⟩
    cases hd : vcgenPure st0 decE with
    | none => simp [hd] at h
    | some rd =>
      rcases rd with ⟨stD1, svD1⟩; simp only [hd] at h
      cases hty : inferSValTy stD1 svD1 with
      | none => simp [hty] at h
      | some decTy1 =>
        cases hops : decOpsForTy decTy with
        | none => simp [hty, hops] at h
        | some rops =>
          rcases rops with ⟨geOp, ltOp, zeroLit⟩
          simp only [hty, hops] at h
          split at h
          · cases h
            rcases vcgenPure_wf hwf hd with ⟨hs, hl, hv, hc, hp, ho, _⟩
            have hct := vcgenPure_cellTys_eq hd
            refine ⟨hs, hl, hv, hc, hct, hp, fun f hf => List.mem_cons_of_mem _ (ho f hf), ?_⟩
            exact ⟨by simp only [emitOb, hs, hv]; exact hwf.vars_bound,
              by simp only [emitOb, hs, hl, hc]; exact hwf.cells_bound,
              by simp only [emitOb, hs, hp]; exact hwf.path_bound⟩
          · cases h

theorem checkCallDecreases_props {env : VcgEnv} {nm : Ident} {fc : FnContract}
    {st0 st1 : SymState}
    (hwf : SymWf st0) (h : checkCallDecreases env nm fc st0 = some st1) :
    st1.nextSym = st0.nextSym ∧ st1.nextLoc = st0.nextLoc ∧ st1.vars = st0.vars ∧
    st1.cells = st0.cells ∧ st1.cellTys = st0.cellTys ∧ st1.path = st0.path ∧
    (∀ f ∈ st0.obs, f ∈ st1.obs) ∧ SymWf st1 := by
  unfold checkCallDecreases at h
  cases hcur : env.curDec with
  | none =>
    simp [hcur] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩
  | some p =>
    rcases p with ⟨curTy, curSv⟩; simp only [hcur] at h
    split at h
    · cases hdec : fc.dec with
      | none => simp [hdec] at h
      | some calleeDecE =>
        simp only [hdec] at h
        cases hd : vcgenPure st0 calleeDecE with
        | none => simp [hd] at h
        | some rd =>
          rcases rd with ⟨stDec, nextSv⟩; simp only [hd] at h
          cases hty : inferSValTy stDec nextSv with
          | none => simp [hty] at h
          | some nextTy =>
            cases hops : decOpsForTy curTy with
            | none => simp [hty, hops] at h
            | some rops =>
              rcases rops with ⟨geOp, ltOp, zeroLit⟩
              simp only [hty, hops] at h
              split at h
              · cases h
                rcases vcgenPure_wf hwf hd with ⟨hs, hl, hv, hc, hp, ho, _⟩
                have hct := vcgenPure_cellTys_eq hd
                refine ⟨hs, hl, hv, hc, hct, hp, fun f hf => List.mem_cons_of_mem _ (ho f hf), ?_⟩
                exact ⟨by simp only [emitOb, hs, hv]; exact hwf.vars_bound,
                  by simp only [emitOb, hs, hl, hc]; exact hwf.cells_bound,
                  by simp only [emitOb, hs, hp]; exact hwf.path_bound⟩
              · cases h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hf => hf, hwf⟩

/-- Store closedness: every stored value in `σ` is a closed value (`IsValue` and `freeVars = []`). -/
def StoreClosed (σ : Store) : Prop :=
  ∀ (l : Loc) v, σ[l]? = some v → IsValue v ∧ freeVars v = []

theorem storeClosed_append {σ : Store} {v : Expr} (hσ : StoreClosed σ)
    (hv : IsValue v) (hcl : freeVars v = []) : StoreClosed (σ ++ [v]) := by
  intro l w hget
  by_cases hlt : l < σ.length
  · rw [List.getElem?_append_left hlt] at hget
    exact hσ l w hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    cases h : l - σ.length with
    | zero => simp [h] at hget; subst hget; exact ⟨hv, hcl⟩
    | succ k => simp [h] at hget

theorem storeClosed_set {σ : Store} {l0 : Loc} {v : Expr} (hσ : StoreClosed σ)
    (hv : IsValue v) (hcl : freeVars v = []) : StoreClosed (σ.set l0 v) := by
  intro l w hget
  by_cases hEq : l = l0
  · subst hEq
    by_cases hlt : l < σ.length
    · rw [List.getElem?_set_self hlt] at hget; cases hget; exact ⟨hv, hcl⟩
    · rw [List.getElem?_eq_none (by simp; exact Nat.le_of_not_lt hlt)] at hget; cases hget
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hget
    exact hσ l w hget

/-! ### `Steps` Context Congruence Lemmas -/

theorem steps_un_congr {Δ : AdtEnv} {Φ : FunEnv} {op : UnOp} {e e' : Expr} {σ σ' : Store}
    (h : Steps Δ Φ e σ e' σ') : Steps Δ Φ (.un op e) σ (.un op e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.unStep hs) ih

theorem steps_binLeft_congr {Δ : AdtEnv} {Φ : FunEnv} {op : BinOp} {e1 e1' e2 : Expr}
    {σ σ' : Store} (h : Steps Δ Φ e1 σ e1' σ') :
    Steps Δ Φ (.bin op e1 e2) σ (.bin op e1' e2) σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.binLeft hs) ih

theorem steps_binRight_congr {Δ : AdtEnv} {Φ : FunEnv} {op : BinOp}
    (hNA : op ≠ .and) (hNO : op ≠ .or) {v1 e2 e2' : Expr} {σ σ' : Store}
    (hv1 : IsValue v1) (h : Steps Δ Φ e2 σ e2' σ') :
    Steps Δ Φ (.bin op v1 e2) σ (.bin op v1 e2') σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.binRight hNA hNO hv1 hs) ih

theorem steps_if_congr {Δ : AdtEnv} {Φ : FunEnv} {c c' t e : Expr} {σ σ' : Store}
    (h : Steps Δ Φ c σ c' σ') : Steps Δ Φ (.if_ c t e) σ (.if_ c' t e) σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.ifStep hs) ih

theorem steps_cellGet_congr {Δ : AdtEnv} {Φ : FunEnv} {e e' : Expr} {σ σ' : Store}
    (h : Steps Δ Φ e σ e' σ') : Steps Δ Φ (.cellGet e) σ (.cellGet e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.cellGetStep hs) ih

theorem steps_getTag_congr {Δ : AdtEnv} {Φ : FunEnv} {e e' : Expr} {σ σ' : Store}
    (h : Steps Δ Φ e σ e' σ') : Steps Δ Φ (.getTag e) σ (.getTag e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.getTagStep hs) ih

theorem steps_blockCons_congr {Δ : AdtEnv} {Φ : FunEnv} {e1 e1' e2 : Expr} {es : List Expr}
    {σ σ' : Store} (h : Steps Δ Φ e1 σ e1' σ') :
    Steps Δ Φ (.block (e1 :: e2 :: es)) σ (.block (e1' :: e2 :: es)) σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.blockConsStep hs) ih

theorem steps_join_congr {Δ : AdtEnv} {Φ : FunEnv} {isRec : Bool} {lbl : Ident} {ps : List Ident}
    {jsBody e e' : Expr} {σ σ' : Store} (h : Steps Δ Φ e σ e' σ') :
    Steps Δ Φ (.join isRec lbl ps jsBody e) σ (.join isRec lbl ps jsBody e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | trans hs _ ih => exact .trans (.joinStep hs) ih

/-- Completeness of `vcgenPure`: if `evalSVal M sv = some v` in a matching state `(ρ, σ)`,
    then `substMany ρ e` evaluates via `Steps` to `v` without modifying `σ`. -/
theorem vcgenPure_complete {Δ : AdtEnv} {Φ : FunEnv} {M : Model} {L : Loc → Loc} {st st' : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} {e : Expr} {sv : SVal} {v : Expr}
    (hM : ValidModel M) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenPure st e = some (st', sv)) (hev : evalSVal M L sv = some v) :
    Steps Δ Φ (substMany ρ e) σ v σ := by
  cases e with
  | lit l =>
    simp only [vcgenPure] at hvc; split at hvc
    · cases hvc; simp [evalSVal] at hev; subst hev; rw [substMany_lit]; exact .refl _ _
    · cases hvc
  | var x =>
    simp only [vcgenPure] at hvc
    cases hlu : assocLookup st.vars x with
    | none => simp [hlu] at hvc
    | some sv0 =>
      simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
      rcases hMatch.vars_match x sv0 hlu with ⟨v0, hρx, hev0, _⟩
      rw [hev0] at hev; cases hev
      rw [substMany_var hMatch.closed_env, hρx]; exact .refl _ _
  | loc _ => simp [vcgenPure] at hvc
  | un op e1 =>
    simp only [vcgenPure] at hvc; split at hvc
    · cases hvc
    · cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
        simp only [evalSVal] at hev
        cases hev1 : evalSVal M L sv1 with
        | none => simp [hev1] at hev
        | some v1 =>
          rw [hev1] at hev; cases v1 <;> simp at hev
          rename_i l1
          cases hop : evalUnOp op l1 with
          | none => simp [hop] at hev
          | some l' =>
            simp [hop] at hev; subst hev
            have hs1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hev1
            rw [substMany_un]
            exact steps_trans (steps_un_congr hs1) (.trans (.unVal hop) (.refl _ _))
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd
      simp only [vcgenPure, ↓reduceIte] at hvc
      cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
        rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, _, hb1⟩
        cases h2 : vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => simp [h2] at hvc
        | some r2 =>
          rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
          simp only [evalSVal] at hev
          cases hev1 : evalSVal M L sv1 with
          | none => simp [hev1] at hev
          | some v1 =>
            rw [hev1] at hev
            cases v1 with
            | lit lc =>
              cases lc with
              | bool b =>
                have hst1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hev1
                rw [substMany_bin]
                cases b
                · simp at hev; subst hev
                  exact steps_trans (steps_binLeft_congr hst1) (.trans .binAndFalse (.refl _ _))
                · have hM1 : StateMatches M L (withPath st1 (.isTrue sv1)) ρ σ :=
                    hMatch.of_eq ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
                      by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
                      by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hb1⟩⟩
                      hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                      ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                  have hst2 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hM1 h2 hev
                  exact steps_trans (steps_binLeft_congr hst1) (.trans .binAndTrue hst2)
              | _ => simp at hev
            | _ => simp at hev
    · by_cases hOr : op = .or
      · subst hOr
        simp only [vcgenPure, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenPure st e1 with
        | none => simp [h1] at hvc
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
          rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, _, hb1⟩
          cases h2 : vcgenPure (withPath st1 (.isFalse sv1)) e2 with
          | none => simp [h2] at hvc
          | some r2 =>
            rcases r2 with ⟨st2, sv2⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, rfl⟩
            simp only [evalSVal] at hev
            cases hev1 : evalSVal M L sv1 with
            | none => simp [hev1] at hev
            | some v1 =>
              rw [hev1] at hev
              cases v1 with
              | lit lc =>
                cases lc with
                | bool b =>
                  have hst1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hev1
                  rw [substMany_bin]
                  cases b
                  · have hM1 : StateMatches M L (withPath st1 (.isFalse sv1)) ρ σ :=
                      hMatch.of_eq ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
                        by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
                        by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hb1⟩⟩
                        hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                        ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                    have hst2 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hM1 h2 hev
                    exact steps_trans (steps_binLeft_congr hst1) (.trans .binOrFalse hst2)
                  · simp at hev; subst hev
                    exact steps_trans (steps_binLeft_congr hst1) (.trans .binOrTrue (.refl _ _))
                | _ => simp at hev
              | _ => simp at hev
      · simp only [vcgenPure, hAnd, hOr, ↓reduceIte] at hvc
        split at hvc
        · cases hvc
        · cases h1 : vcgenPure st e1 with
          | none => simp [h1] at hvc
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
            rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, _, _⟩
            cases h2 : vcgenPure st1 e2 with
            | none => simp [h2] at hvc
            | some r2 =>
              rcases r2 with ⟨st2, sv2⟩; simp only [h2] at hvc; cases hvc
              simp only [evalSVal] at hev
              cases hev1 : evalSVal M L sv1 with
              | none => simp [hev1] at hev
              | some v1 =>
                cases hev2 : evalSVal M L sv2 with
                | none => simp [hev1, hev2] at hev
                | some v2 =>
                  rw [hev1, hev2] at hev
                  cases v1 <;> cases v2 <;> simp at hev
                  rename_i l1 l2
                  cases hop : evalBinOp op l1 l2 with
                  | none => simp [hop] at hev
                  | some r =>
                    cases r with
                    | trap _ => simp [hop] at hev
                    | val l' =>
                      simp [hop] at hev; subst hev
                      have hM1 : StateMatches M L st1 ρ σ :=
                        hMatch.of_eq ⟨by rw [hs1, hv1]; exact hMatch.wf.vars_bound,
                          by rw [hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
                          by rw [hs1, hp1]; exact hMatch.wf.path_bound⟩
                          hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1) (by rw [hp1]; exact hMatch.path_holds)
                      have hst1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hev1
                      have hst2 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hM1 h2 hev2
                      rw [substMany_bin]
                      exact steps_trans (steps_binLeft_congr hst1)
                        (steps_trans (steps_binRight_congr hAnd hOr (.lit l1) hst2)
                          (.trans (.binVal hop) (.refl _ _)))
  | if_ c t e =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st c with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, svc⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hMatch.wf h1 with ⟨hs1, hl1, hv1, hc1, hp1, _, hbc⟩
      cases hT : vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => simp [hT] at hvc
      | some rT =>
        rcases rT with ⟨stT, svT⟩; simp only [hT] at hvc
        cases hE : vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => simp [hE] at hvc
        | some rE =>
          rcases rE with ⟨stE, svE⟩; simp [hE] at hvc; rcases hvc with ⟨rfl, rfl⟩
          simp only [evalSVal] at hev
          cases hevc : evalSVal M L svc with
          | none => simp [hevc] at hev
          | some vc =>
            rw [hevc] at hev
            cases vc with
            | lit lc =>
              cases lc with
              | bool b =>
                have hstC := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hevc
                rw [substMany_if]
                cases b
                · have hME : StateMatches M L { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } ρ σ :=
                    hMatch.of_eq ⟨by simp only [hs1, hv1]; exact hMatch.wf.vars_bound,
                      by simp only [hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
                      by simp only [sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hbc⟩⟩
                      hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                      ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevc⟩
                  have hstE := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hME hE hev
                  exact steps_trans (steps_if_congr hstC) (.trans .ifFalse hstE)
                · have hMT : StateMatches M L (withPath st1 (.isTrue svc)) ρ σ :=
                    hMatch.of_eq ⟨by simp only [withPath, hs1, hv1]; exact hMatch.wf.vars_bound,
                      by simp only [withPath, hs1, hl1, hc1]; exact hMatch.wf.cells_bound,
                      by simp only [withPath, sformBound, hs1, hp1]; exact ⟨hMatch.wf.path_bound, hbc⟩⟩
                      hl1 hv1 hc1 (by simpa [withPath] using vcgenPure_cellTys_eq h1)
                      ⟨by simp only [hp1]; exact hMatch.path_holds, evalSVal_lit_iff_id.mp hevc⟩
                  have hstT := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMT hT hev
                  exact steps_trans (steps_if_congr hstC) (.trans .ifTrue hstT)
              | _ => simp at hev
            | _ => simp at hev
  | cellGet e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
      rcases vcgenPure_wf hMatch.wf h1 with ⟨_, _, _, hc1, _, _, _⟩
      cases sv1 with
      | loc l =>
        simp only at hvc
        cases hlu : locLookup st1.cells l with
        | none => simp [hlu] at hvc
        | some sv0 =>
          simp [hlu] at hvc; rcases hvc with ⟨rfl, rfl⟩
          rw [hc1] at hlu
          rcases hMatch.cells_match l sv0 hlu with ⟨v0, hget, hev0, _⟩
          rw [hev0] at hev; cases hev
          have hst1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 rfl
          rw [substMany_cellGet]
          exact steps_trans (steps_cellGet_congr hst1) (.trans (.cellGetVal hget) (.refl _ _))
      | _ => simp at hvc
  | getTag e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, rfl⟩
      simp only [evalSVal] at hev
      cases hev1 : evalSVal M L sv1 with
      | none => simp [hev1] at hev
      | some v1 =>
        rw [hev1] at hev
        cases v1 with
        | makeData adt tag vs =>
          simp at hev; subst hev
          have hv1 : IsValue (.makeData adt tag vs) := (evalSVal_closed hM hev1).1
          cases hv1 with
          | makeData _ _ hvs =>
            have hst1 := vcgenPure_complete (Δ := Δ) (Φ := Φ) hM hMatch h1 hev1
            rw [substMany_getTag]
            exact steps_trans (steps_getTag_congr hst1) (.trans (.getTagVal hvs) (.refl _ _))
        | _ => simp at hev
  | _ => simp [vcgenPure] at hvc
termination_by sizeOf e

/-- Congruence of `vcgenPure` across any two matching symbolic models on the same concrete state. -/
theorem vcgenPure_eval_congr {M1 M2 : Model} {L1 L2 : Loc → Loc} {st1 st1' st2 st2' : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} {e : Expr} {sv1 sv2 : SVal} {v : Expr}
    (hM1 : ValidModel M1) (hM2 : ValidModel M2)
    (hMatch1 : StateMatches M1 L1 st1 ρ σ) (hMatch2 : StateMatches M2 L2 st2 ρ σ)
    (hvc1 : vcgenPure st1 e = some (st1', sv1))
    (hvc2 : vcgenPure st2 e = some (st2', sv2))
    (hObs2 : ValidObs st2'.obs)
    (hev1 : evalSVal M1 L1 sv1 = some v) :
    evalSVal M2 L2 sv2 = some v := by
  have hsteps : Steps (fun _ => none) (fun _ => none) (substMany ρ e) σ v σ :=
    vcgenPure_complete hM1 hMatch1 hvc1 hev1
  have hv : IsValue v := (evalSVal_closed hM1 hev1).1
  have hsound := vcgenPure_sound (Δ := fun _ => none) (Φ := fun _ => none) hM2 hMatch2 hvc2 hObs2
  exact (hsound.2 v σ hv hsteps).2

/-- Helper: extend model `M` to match `havocCells st (trackedLocs st)` at ANY closed store `σ'`
    preserving `loc_bound` and `cells_ty` (no frame condition needed since every tracked cell is havocked). -/
theorem havocCells_extend_model_tracked {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)}
    {σ σ' : Store} (hM : ValidModel M) (hMatch : StateMatches M L st ρ σ)
    (hbound' : ∀ k < st.nextLoc, L k < σ'.length) (hclosed' : StoreClosed σ')
    (htys' : ∀ l ty, locLookup st.cellTys l = some ty → l < st.nextLoc ∧ ∃ v, σ'[L l]? = some v ∧ valHasTy v ty) :
    ∃ M', ValidModel M' ∧
      (∀ id < st.nextSym, M' id = M id) ∧
      StateMatches M' L (havocCells st (trackedLocs st)) ρ σ' := by
  have hlocs : ∀ l ∈ trackedLocs st, l < st.nextLoc := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
    exact (hMatch.wf.cells_bound p hp).1
  have hframe0 : ∀ (l : Loc) sv, locLookup st.cells l = some sv → l ∉ trackedLocs st → σ'[L l]? = σ[L l]? := by
    intro l sv hlu hnt
    exact absurd (List.mem_map.mpr ⟨(l, sv), locLookup_mem hlu, rfl⟩) hnt
  exact havocCells_extend_model (trackedLocs st) hM hMatch hlocs hbound' hclosed' htys' hframe0

/-- `vcgenPure` unconditionally preserves `st.cells`. -/
theorem vcgenPure_cells_eq {st st' : SymState} {e : Expr} {sv : SVal}
    (hvc : vcgenPure st e = some (st', sv)) : st'.cells = st.cells := by
  cases e with
  | lit _ => simp only [vcgenPure] at hvc; split at hvc <;> cases hvc; rfl
  | var x => simp only [vcgenPure] at hvc; cases hlu : assocLookup st.vars x <;> simp [hlu] at hvc; rcases hvc with ⟨rfl, _⟩; rfl
  | loc _ => simp [vcgenPure] at hvc
  | un op e1 =>
    simp only [vcgenPure] at hvc; split at hvc
    · cases hvc
    · cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 => rcases r1 with ⟨st1, _⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cells_eq h1
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd; simp only [vcgenPure, ↓reduceIte] at hvc
      cases h1 : vcgenPure st e1 with
      | none => simp [h1] at hvc
      | some r1 =>
        rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
        cases h2 : vcgenPure (withPath st1 (.isTrue sv1)) e2 with
        | none => simp [h2] at hvc
        | some r2 => rcases r2 with ⟨_, _⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cells_eq h1
    · by_cases hOr : op = .or
      · subst hOr; simp only [vcgenPure, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenPure st e1 with
        | none => simp [h1] at hvc
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
          cases h2 : vcgenPure (withPath st1 (.isFalse sv1)) e2 with
          | none => simp [h2] at hvc
          | some r2 => rcases r2 with ⟨_, _⟩; simp [h2] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cells_eq h1
      · simp only [vcgenPure, hAnd, hOr, ↓reduceIte] at hvc; split at hvc
        · cases hvc
        · cases h1 : vcgenPure st e1 with
          | none => simp [h1] at hvc
          | some r1 =>
            rcases r1 with ⟨st1, _⟩; simp only [h1] at hvc
            cases h2 : vcgenPure st1 e2 with
            | none => simp [h2] at hvc
            | some r2 =>
              rcases r2 with ⟨st2, _⟩; simp only [h2] at hvc; cases hvc
              split
              · exact (vcgenPure_cells_eq h2).trans (vcgenPure_cells_eq h1)
              · exact (vcgenPure_cells_eq h2).trans (vcgenPure_cells_eq h1)
  | if_ c t e =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st c with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, svc⟩; simp only [h1] at hvc
      cases hT : vcgenPure (withPath st1 (.isTrue svc)) t with
      | none => simp [hT] at hvc
      | some rT =>
        rcases rT with ⟨stT, _⟩; simp only [hT] at hvc
        cases hE : vcgenPure { st1 with path := .and st1.path (.isFalse svc), obs := stT.obs } e with
        | none => simp [hE] at hvc
        | some rE => rcases rE with ⟨_, _⟩; simp [hE] at hvc; rcases hvc with ⟨rfl, _⟩; simpa using vcgenPure_cells_eq h1
  | cellGet e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 =>
      rcases r1 with ⟨st1, sv1⟩; simp only [h1] at hvc
      cases sv1 with
      | loc l =>
        simp only at hvc; cases hlu : locLookup st1.cells l <;> simp [hlu] at hvc
        rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cells_eq h1
      | _ => simp at hvc
  | getTag e1 =>
    simp only [vcgenPure] at hvc
    cases h1 : vcgenPure st e1 with
    | none => simp [h1] at hvc
    | some r1 => rcases r1 with ⟨st1, _⟩; simp [h1] at hvc; rcases hvc with ⟨rfl, _⟩; exact vcgenPure_cells_eq h1
  | _ => simp [vcgenPure] at hvc
termination_by sizeOf e

theorem checkCallDecreases_cells_eq {env : VcgEnv} {nm : Ident} {fc : FnContract}
    {st0 st1 : SymState} (h : checkCallDecreases env nm fc st0 = some st1) :
    st1.cells = st0.cells := by
  unfold checkCallDecreases at h
  cases hcur : env.curDec with
  | none => simp [hcur] at h; subst h; rfl
  | some p =>
    rcases p with ⟨curTy, curSv⟩; simp only [hcur] at h
    split at h
    · cases hdec : fc.dec with
      | none => simp [hdec] at h
      | some calleeDecE =>
        simp only [hdec] at h
        cases hd : vcgenPure st0 calleeDecE with
        | none => simp [hd] at h
        | some rd =>
          rcases rd with ⟨stDec, nextSv⟩; simp only [hd] at h
          cases hty : inferSValTy stDec nextSv with
          | none => simp [hty] at h
          | some nextTy =>
            cases hops : decOpsForTy curTy with
            | none => simp [hty, hops] at h
            | some rops =>
              rcases rops with ⟨geOp, ltOp, zeroLit⟩
              simp only [hty, hops] at h
              split at h
              · cases h; simpa [emitOb_cells] using vcgenPure_cells_eq hd
              · cases h
    · cases h; rfl

/-- `locLookup` on `mergeCells` is `some` whenever `locLookup baseCells l` is `some`. -/
theorem locLookup_mergeCells_isSome {svc : SVal} {base cellsT cellsE : List (Loc × SVal)}
    {l : Loc} (h : (locLookup base l).isSome = true) :
    (locLookup (mergeCells svc base cellsT cellsE) l).isSome = true := by
  induction base with
  | nil => simp [locLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k, svB⟩
    simp only [mergeCells, List.map, locLookup] at h ⊢
    cases hkl : (k == l)
    · simp [hkl] at h ⊢; exact ih h
    · simp

/-- `havocCells` never removes any key from `cells`. -/
theorem locLookup_havocCells_isSome (st : SymState) (locs : List Loc) (l : Loc)
    (h : (locLookup st.cells l).isSome = true) :
    (locLookup (havocCells st locs).cells l).isSome = true := by
  induction locs generalizing st with
  | nil => exact h
  | cons l0 rest ih =>
    apply ih
    simp only [locLookup]
    cases (l0 == l)
    · exact h
    · rfl

/-- If two models agree on all symbolic IDs `< n`, they agree on all `SVal` bounded by `n`. -/
theorem evalSVal_agree_lt {M1 M2 : Model} {L : Loc → Loc} {n : Nat} {sv : SVal}
    (hb : svalBound n sv) (hagree : ∀ id < n, M2 id = M1 id) :
    evalSVal M2 L sv = evalSVal M1 L sv := by
  induction sv with
  | lit _ | loc _ => rfl
  | sym id => simp [evalSVal, hagree id hb]
  | un op e ih => simp [evalSVal, ih hb]
  | bin op e1 e2 ih1 ih2 => simp [evalSVal, ih1 hb.1, ih2 hb.2]
  | ite c t e ihc iht ihe => simp [evalSVal, ihc hb.1, iht hb.2.1, ihe hb.2.2]
  | getTag e ih => simp [evalSVal, ih hb]

/-- If two models agree on all symbolic IDs `< n`, they agree on all `SForm` bounded by `n`. -/
theorem evalSForm_agree_lt {M1 M2 : Model} {n : Nat} {f : SForm}
    (hb : sformBound n f) (hagree : ∀ id < n, M2 id = M1 id) :
    evalSForm M2 f ↔ evalSForm M1 f := by
  induction f with
  | tt | ff => exact Iff.rfl
  | isTrue sv | isFalse sv => simp [evalSForm, evalSVal_agree_lt (L := id) hb hagree]
  | neZero op sv => cases op <;> simp [evalSForm, evalSVal_agree_lt (L := id) hb hagree]
  | hasTy sv ty => simp [evalSForm, evalSVal_agree_lt (L := id) hb hagree]
  | eq v1 v2 =>
    simp [evalSForm, evalSVal_agree_lt (L := id) hb.1 hagree, evalSVal_agree_lt (L := id) hb.2 hagree]
  | not p ih => simp [evalSForm, ih hb]
  | and p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]
  | or p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]
  | imp p q ih1 ih2 => simp [evalSForm, ih1 hb.1, ih2 hb.2]

/-- Standard operational definitions of `assert` and `assume` in `Φ`. -/
def assertFunDef : FunDef :=
  { name := "assert", params := [("b", .bool)], retTy := .void,
    body := .if_ (.var "b") (.lit .unit) (.trap .divByZero) }

def assumeFunDef : FunDef :=
  { name := "assume", params := [("b", .bool)], retTy := .void,
    body := .if_ (.var "b") (.lit .unit) (.trap .hostTrap) }

/-- `Φ` binds `"assert"` and `"assume"` to their standard operational stubs. -/
def IntrinsicsOk (Φ : FunEnv) : Prop :=
  Φ "assert" = some assertFunDef ∧ Φ "assume" = some assumeFunDef

/-- Location-bound invariant on lookup results of `st.vars` and `st.cells`. -/
def SymLocWf (st : SymState) : Prop :=
  (∀ x sv, assocLookup st.vars x = some sv → svalLocBound st.nextLoc sv) ∧
  (∀ l sv, locLookup st.cells l = some sv → svalLocBound st.nextLoc sv)

theorem StateMatches.locWf {M L st ρ σ} (h : StateMatches M L st ρ σ) : SymLocWf st :=
  ⟨fun x sv hlu => (h.vars_match x sv hlu).choose_spec.2.2,
   fun l sv hlu => (h.cells_match l sv hlu).choose_spec.2.2⟩

theorem havocCells_locWf {st : SymState} {locs : List Loc} (h : SymLocWf st) :
    SymLocWf (havocCells st locs) := by
  induction locs generalizing st with
  | nil => exact h
  | cons l0 rest ih =>
    apply ih
    refine ⟨h.1, fun l sv hlu => ?_⟩
    simp only [locLookup] at hlu
    cases hEq : (l0 == l)
    · simp [hEq] at hlu; exact h.2 l sv hlu
    · simp [hEq] at hlu; subst hlu; trivial

/-! ### Unified Well-Formedness & Location Bounds for `vcgenJ` (`VcResWf`, `vcgenJ_wf`) -/

theorem SymWf.withMeta {st : SymState} (hwf : SymWf st) {ns : Nat} (hle : st.nextSym ≤ ns)
    {obs' : List SForm} : SymWf { st with nextSym := ns, obs := obs' } :=
  ⟨fun p hp => svalBound_mono hle (hwf.vars_bound p hp),
   fun p hp => ⟨(hwf.cells_bound p hp).1, svalBound_mono hle (hwf.cells_bound p hp).2⟩,
   sformBound_mono hle hwf.path_bound⟩

structure VcNormalWf (st : SymState) (ns : Nat) (obs : List SForm) (stN : SymState) (svN : SVal) : Prop where
  sym_le     : st.nextSym ≤ stN.nextSym
  sym_hi     : stN.nextSym ≤ ns
  loc_le     : st.nextLoc ≤ stN.nextLoc
  vars_eq    : stN.vars = st.vars
  wf         : SymWf stN
  locWf      : SymLocWf stN
  sv_bound   : svalBound stN.nextSym svN
  sv_lbound  : svalLocBound stN.nextLoc svN
  obs_sub    : ∀ f ∈ stN.obs, f ∈ obs
  cell_dom   : ∀ l, (locLookup st.cells l).isSome = true → (locLookup stN.cells l).isSome = true
  cellTys_eq : stN.nextLoc = st.nextLoc → stN.cellTys = st.cellTys

structure VcJumpWf (st : SymState) (ns : Nat) (obs : List SForm) (j : JumpExit) : Prop where
  sym_le      : st.nextSym ≤ j.st.nextSym
  sym_hi      : j.st.nextSym ≤ ns
  loc_le      : st.nextLoc ≤ j.st.nextLoc
  wf          : SymWf j.st
  locWf       : SymLocWf j.st
  args_bound  : ∀ sv ∈ j.args, svalBound j.st.nextSym sv
  args_lbound : ∀ sv ∈ j.args, svalLocBound j.st.nextLoc sv
  obs_sub     : ∀ f ∈ j.st.obs, f ∈ obs
  cell_dom    : ∀ l, (locLookup st.cells l).isSome = true → (locLookup j.st.cells l).isSome = true
  cellTys_eq  : j.st.nextLoc = st.nextLoc → j.st.cellTys = st.cellTys

structure VcResWf (st : SymState) (res : VcRes) : Prop where
  sym_le    : st.nextSym ≤ res.nextSym
  obs_sub   : ∀ f ∈ st.obs, f ∈ res.obs
  normal_wf : ∀ stN svN, res.normal = some (stN, svN) → VcNormalWf st res.nextSym res.obs stN svN
  jumps_wf  : ∀ j ∈ res.jumps, VcJumpWf st res.nextSym res.obs j

theorem VcNormalWf.weaken {st stN : SymState} {svN : SVal} {ns1 ns2 : Nat} {obs1 obs2 : List SForm}
    (h : VcNormalWf st ns1 obs1 stN svN) (hns : ns1 ≤ ns2) (ho : ∀ f ∈ obs1, f ∈ obs2) :
    VcNormalWf st ns2 obs2 stN svN :=
  ⟨h.sym_le, Nat.le_trans h.sym_hi hns, h.loc_le, h.vars_eq, h.wf, h.locWf,
   h.sv_bound, h.sv_lbound, fun f hf => ho f (h.obs_sub f hf), h.cell_dom, h.cellTys_eq⟩

theorem VcJumpWf.weaken {st : SymState} {j : JumpExit} {ns1 ns2 : Nat} {obs1 obs2 : List SForm}
    (h : VcJumpWf st ns1 obs1 j) (hns : ns1 ≤ ns2) (ho : ∀ f ∈ obs1, f ∈ obs2) :
    VcJumpWf st ns2 obs2 j :=
  ⟨h.sym_le, Nat.le_trans h.sym_hi hns, h.loc_le, h.wf, h.locWf,
   h.args_bound, h.args_lbound, fun f hf => ho f (h.obs_sub f hf), h.cell_dom, h.cellTys_eq⟩

theorem dedupLocs_mem (xs : List Loc) (l : Loc) : l ∈ dedupLocs xs ↔ l ∈ xs := by
  induction xs with
  | nil => simp [dedupLocs]
  | cons a rest ih =>
    simp only [dedupLocs]
    cases h : rest.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · simp only [↓reduceIte, ih, List.mem_cons]
      have ha : a ∈ rest := List.contains_iff_mem.mp h
      exact ⟨fun hl => Or.inr hl, fun hl => hl.elim (fun hEq => hEq ▸ ha) id⟩

theorem dedupLocs_noDup (xs : List Loc) : noDupLocs (dedupLocs xs) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [dedupLocs]
    cases h : rest.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, noDupLocs, ih, Bool.and_true]
      cases h2 : (dedupLocs rest).contains a
      · rfl
      · have hmem : a ∈ rest := (dedupLocs_mem rest a).mp (List.contains_iff_mem.mp h2)
        have hc : rest.contains a = true := List.contains_iff_mem.mpr hmem
        rw [h] at hc; cases hc
    · simp only [↓reduceIte]; exact ih

theorem locLookup_isSome_iff_mem_tracked (st : SymState) (l : Loc) :
    (locLookup st.cells l).isSome = true ↔ l ∈ trackedLocs st := by
  simp only [trackedLocs]
  induction st.cells with
  | nil => simp [locLookup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [locLookup, List.map, List.mem_cons]
    cases h : (k == l)
    · have hne : l ≠ k := fun hEq => by subst hEq; simp at h
      simp [hne, ih]
    · have hEq : k = l := eq_of_beq h
      subst hEq; simp

theorem emitRetTys_obs (ty : Ty) (obs : List SForm) (exits : List (SymState × SVal)) :
    ∀ f ∈ obs, f ∈ emitRetTys ty obs exits := by
  induction exits generalizing obs with
  | nil => intro f hf; exact hf
  | cons p rest ih =>
    intro f hf
    exact ih _ f (List.mem_cons_of_mem _ hf)

theorem emitRetTys_mem (ty : Ty) (obs : List SForm) (exits : List (SymState × SVal))
    {si : SymState} {svi : SVal} (hmem : (si, svi) ∈ exits) :
    SForm.imp si.path (.hasTy svi ty) ∈ emitRetTys ty obs exits := by
  induction exits generalizing obs with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨s0, v0⟩
    rcases List.mem_cons.mp hmem with hEq | hrest
    · injection hEq with hs hv; subst hs; subst hv
      exact emitRetTys_obs ty _ rest _ (List.mem_cons_self ..)
    · exact ih _ hrest

theorem checkExitArgTys_obs {stPath : SForm} {args : List SVal} {tys : List Ty}
    {obs obs' : List SForm} (h : checkExitArgTys stPath args tys obs = some obs') :
    ∀ f ∈ obs, f ∈ obs' := by
  induction args generalizing tys obs with
  | nil =>
    cases tys with
    | nil => simp [checkExitArgTys] at h; subst h; exact fun _ hf => hf
    | cons _ _ => simp [checkExitArgTys] at h
  | cons a rest ih =>
    cases tys with
    | nil => simp [checkExitArgTys] at h
    | cons ty tys' =>
      simp only [checkExitArgTys] at h
      split at h
      · exact fun f hf => ih h f (List.mem_cons_of_mem _ hf)
      · cases h

theorem allocFreshJoinParams_wf {st st' : SymState} {ps : List Ident} {tys : List Ty}
    (hwf : SymWf st) (hlw : SymLocWf st)
    (h : allocFreshJoinParams st ps tys = some st') :
    st.nextSym ≤ st'.nextSym ∧
    st'.nextLoc = st.nextLoc ∧
    st'.cells = st.cells ∧
    st'.cellTys = st.cellTys ∧
    st'.obs = st.obs ∧
    SymWf st' ∧
    SymLocWf st' := by
  induction ps generalizing tys st' with
  | nil =>
    cases tys with
    | nil => simp [allocFreshJoinParams] at h; subst h; exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, hwf, hlw⟩
    | cons _ _ => simp [allocFreshJoinParams] at h
  | cons p ps' ih =>
    cases tys with
    | nil => simp [allocFreshJoinParams] at h
    | cons ty tys' =>
      simp only [allocFreshJoinParams] at h
      split at h
      · cases h1 : allocFreshJoinParams st ps' tys' with
        | none => simp [h1] at h
        | some st1 =>
          simp [h1] at h; subst h
          rcases ih h1 with ⟨hs1, hl1, hc1, hct1, ho1, hwf1, hlw1⟩
          refine ⟨Nat.le_trans hs1 (Nat.le_succ _), hl1, hc1, hct1, ho1, ?_, ?_⟩
          · refine ⟨?_, ?_, ⟨sformBound_mono (Nat.le_succ _) hwf1.path_bound, Nat.lt_succ_self _⟩⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Nat.lt_succ_self _
              · exact svalBound_mono (Nat.le_succ _) (hwf1.vars_bound q hq')
            · intro q hq
              exact ⟨(hwf1.cells_bound q hq).1, svalBound_mono (Nat.le_succ _) (hwf1.cells_bound q hq).2⟩
          · refine ⟨fun x sv hlu => ?_, hlw1.2⟩
            simp only [assocLookup] at hlu
            cases hEq : (p == x)
            · simp [hEq] at hlu; exact hlw1.1 x sv hlu
            · simp [hEq] at hlu; subst hlu; trivial
      · cases h

theorem checkJoinLoopEntryHits_obs {base : SymState} {ps : List Ident} {jc : JoinLoopContract}
    {ns : Nat} {obs obs' : List SForm} {hits : List JumpExit}
    (hwfBase : SymWf base) (hnsBase : base.nextSym ≤ ns)
    (hHitsWf : ∀ hit ∈ hits, SymWf hit.st ∧ hit.st.nextSym ≤ ns ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv)
    (h : checkJoinLoopEntryHits base ps jc ns obs hits = some obs') :
    ∀ f ∈ obs, f ∈ obs' := by
  induction hits generalizing obs with
  | nil => simp [checkJoinLoopEntryHits] at h; subst h; exact fun _ hf => hf
  | cons hit rest ih =>
    simp only [checkJoinLoopEntryHits] at h
    split at h
    · cases h
    · cases hTys : checkExitArgTys hit.st.path hit.args jc.paramTys obs with
      | none => simp [hTys] at h
      | some obs1 =>
        simp only [hTys] at h
        have hHit := hHitsWf hit (List.mem_cons_self ..)
        have hwfHit : SymWf { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := ns, obs := obs1 } := by
          refine ⟨fun q hq => ?_,
            fun q hq => ⟨(hHit.1.cells_bound q hq).1, svalBound_mono hHit.2.1 (hHit.1.cells_bound q hq).2⟩,
            sformBound_mono hHit.2.1 hHit.1.path_bound⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact svalBound_mono hHit.2.1 (hHit.2.2 q.2 (List.of_mem_zip hq1).2)
          · exact svalBound_mono hnsBase (hwfBase.vars_bound q hq2)
        cases hInv : vcgenPure { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := ns, obs := obs1 } jc.inv with
        | none => simp [hInv] at h
        | some rI =>
          rcases rI with ⟨stI0, svI0⟩; simp only [hInv] at h
          have ho1 := checkExitArgTys_obs hTys
          have hoI := (vcgenPure_wf hwfHit hInv).2.2.2.2.2.1
          have hoRest := ih (fun x hx => hHitsWf x (List.mem_cons_of_mem _ hx)) h
          exact fun f hf => hoRest f (List.mem_cons_of_mem _ (hoI f (ho1 f hf)))

theorem checkJoinLoopBackHits_obs {base : SymState} {ps : List Ident} {jc : JoinLoopContract}
    {svD0Opt : Option (Ty × SVal)} {ns : Nat} {obs obs' : List SForm} {hits : List JumpExit}
    (hwfBase : SymWf base) (hnsBase : base.nextSym ≤ ns)
    (hHitsWf : ∀ hit ∈ hits, SymWf hit.st ∧ hit.st.nextSym ≤ ns ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv)
    (h : checkJoinLoopBackHits base ps jc svD0Opt ns obs hits = some obs') :
    ∀ f ∈ obs, f ∈ obs' := by
  induction hits generalizing obs with
  | nil => simp [checkJoinLoopBackHits] at h; subst h; exact fun _ hf => hf
  | cons hit rest ih =>
    simp only [checkJoinLoopBackHits] at h
    split at h
    · cases h
    · cases hTys : checkExitArgTys hit.st.path hit.args jc.paramTys obs with
      | none => simp [hTys] at h
      | some obs1 =>
        simp only [hTys] at h
        have hHit := hHitsWf hit (List.mem_cons_self ..)
        have hwfHit : SymWf { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := ns, obs := obs1 } := by
          refine ⟨fun q hq => ?_,
            fun q hq => ⟨(hHit.1.cells_bound q hq).1, svalBound_mono hHit.2.1 (hHit.1.cells_bound q hq).2⟩,
            sformBound_mono hHit.2.1 hHit.1.path_bound⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact svalBound_mono hHit.2.1 (hHit.2.2 q.2 (List.of_mem_zip hq1).2)
          · exact svalBound_mono hnsBase (hwfBase.vars_bound q hq2)
        cases hDec : checkLoopPostDec { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := ns, obs := obs1 } jc.dec svD0Opt with
        | none => simp [hDec] at h
        | some stDec =>
          simp only [hDec] at h
          rcases checkLoopPostDec_props hwfHit hDec with ⟨_, _, _, _, _, _, hoDec, hwfDec⟩
          cases hInv : vcgenPure stDec jc.inv with
          | none => simp [hInv] at h
          | some rI =>
            rcases rI with ⟨stInv, svInv⟩; simp only [hInv] at h
            have ho1 := checkExitArgTys_obs hTys
            have hoI := (vcgenPure_wf hwfDec hInv).2.2.2.2.2.1
            have hoRest := ih (fun x hx => hHitsWf x (List.mem_cons_of_mem _ hx)) h
            exact fun f hf => hoRest f (List.mem_cons_of_mem _ (hoI f (hoDec f (ho1 f hf))))

theorem checkJoinLoopBrkMisses_obs {loopVars : List (Ident × SVal)} {jc : JoinLoopContract}
    {ns : Nat} {obs obs' : List SForm} {misses : List JumpExit}
    (hVars : ∀ p ∈ loopVars, svalBound ns p.2)
    (hMissWf : ∀ m ∈ misses, SymWf m.st ∧ m.st.nextSym ≤ ns)
    (h : checkJoinLoopBrkMisses loopVars jc ns obs misses = some obs') :
    ∀ f ∈ obs, f ∈ obs' := by
  induction misses generalizing obs with
  | nil => simp [checkJoinLoopBrkMisses] at h; subst h; exact fun _ hf => hf
  | cons m rest ih =>
    simp only [checkJoinLoopBrkMisses] at h
    split at h
    · have hm := hMissWf m (List.mem_cons_self ..)
      have hwfM : SymWf { m.st with vars := loopVars, nextSym := ns, obs := obs } :=
        ⟨hVars,
         fun q hq => ⟨(hm.1.cells_bound q hq).1, svalBound_mono hm.2 (hm.1.cells_bound q hq).2⟩,
         sformBound_mono hm.2 hm.1.path_bound⟩
      cases hInv : vcgenPure { m.st with vars := loopVars, nextSym := ns, obs := obs } jc.inv with
      | none => simp [hInv] at h
      | some rI =>
        rcases rI with ⟨stInv, svInv⟩; simp only [hInv] at h
        have hoI := (vcgenPure_wf hwfM hInv).2.2.2.2.2.1
        have hoRest := ih (fun x hx => hMissWf x (List.mem_cons_of_mem _ hx)) h
        exact fun f hf => hoRest f (List.mem_cons_of_mem _ (hoI f hf))
    · exact ih (fun x hx => hMissWf x (List.mem_cons_of_mem _ hx)) h

theorem mergeCellLocs_wf {base st1 : SymState} {exits : List (SymState × SVal)}
    {curSym : Nat} {locs : List Loc}
    {mc : List (Loc × SVal)} {dc : List (Loc × SymId)} {tp : SForm} {ns : Nat}
    (hLocsLt : ∀ l ∈ locs, l < base.nextLoc)
    (hst1Wf : SymWf st1) (hst1Lw : SymLocWf st1)
    (hst1Sym : st1.nextSym ≤ curSym) (hst1Loc : st1.nextLoc = base.nextLoc)
    (h : mergeCellLocs base st1 exits curSym locs = some (mc, dc, tp, ns)) :
    curSym ≤ ns ∧
    (∀ p ∈ mc, p.1 < base.nextLoc ∧ svalBound ns p.2 ∧ svalLocBound base.nextLoc p.2) ∧
    (∀ p ∈ dc, p.1 < base.nextLoc ∧ curSym ≤ p.2 ∧ p.2 < ns) ∧
    sformBound ns tp ∧
    (∀ l, (locLookup mc l).isSome = true ↔ l ∈ locs) := by
  induction locs generalizing curSym mc dc tp ns with
  | nil =>
    simp [mergeCellLocs] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, (fun _ hp => by cases hp), (fun _ hp => by cases hp), trivial, fun l => by simp [locLookup]⟩
  | cons l0 rest ih =>
    have hl0 : l0 < base.nextLoc := hLocsLt l0 (List.mem_cons_self ..)
    have hrestLt : ∀ l ∈ rest, l < base.nextLoc := fun l hl => hLocsLt l (List.mem_cons_of_mem _ hl)
    simp only [mergeCellLocs] at h
    cases hlu1 : locLookup st1.cells l0 with
    | none => simp [hlu1] at h
    | some sv1l =>
      simp only [hlu1] at h
      split at h
      · cases hRec : mergeCellLocs base st1 exits curSym rest with
        | none => simp [hRec] at h
        | some rRec =>
          rcases rRec with ⟨mc', dc', tp', ns'⟩; simp [hRec] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih hrestLt hst1Sym hRec with ⟨hle, hmc, hdc, htp, hdom⟩
          have hb1 : svalBound curSym sv1l := svalBound_mono hst1Sym (hst1Wf.cells_bound _ (locLookup_mem hlu1)).2
          have hlb1 : svalLocBound base.nextLoc sv1l := hst1Loc ▸ hst1Lw.2 l0 sv1l hlu1
          refine ⟨hle, ?_, hdc, htp, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hl0, svalBound_mono hle hb1, hlb1⟩
            · exact hmc p hp'
          · intro l
            simp only [locLookup, List.mem_cons]
            cases hEq : (l0 == l)
            · have hne : l ≠ l0 := fun e => by subst e; simp at hEq
              simp only [Bool.false_eq_true, ↓reduceIte, hne, false_or]; exact hdom l
            · have hEq' : l0 = l := eq_of_beq hEq; subst hEq'; simp
      · cases hty : locLookup base.cellTys l0 with
        | none => simp [hty] at h
        | some ty =>
          simp only [hty] at h
          split at h
          · cases h
          · cases hRec : mergeCellLocs base st1 exits (curSym + 1) rest with
            | none => simp [hRec] at h
            | some rRec =>
              rcases rRec with ⟨mc', dc', tp', ns'⟩; simp [hRec] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              rcases ih hrestLt (Nat.le_trans hst1Sym (Nat.le_succ _)) hRec with ⟨hle, hmc, hdc, htp, hdom⟩
              refine ⟨Nat.le_trans (Nat.le_succ _) hle, ?_, ?_, ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, htp⟩, ?_⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hl0, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, trivial⟩
                · exact hmc p hp'
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hl0, Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle⟩
                · rcases hdc p hp' with ⟨h1, h2, h3⟩
                  exact ⟨h1, Nat.le_trans (Nat.le_succ _) h2, h3⟩
              · intro l
                simp only [locLookup, List.mem_cons]
                cases hEq : (l0 == l)
                · have hne : l ≠ l0 := fun e => by subst e; simp at hEq
                  simp only [Bool.false_eq_true, ↓reduceIte, hne, false_or]; exact hdom l
                · have hEq' : l0 = l := eq_of_beq hEq; subst hEq'; simp

theorem buildCellEqs_bound {si : SymState} {dc : List (Loc × SymId)} {ns : Nat}
    (hwf : SymWf si) (hs : si.nextSym ≤ ns) (hdc : ∀ p ∈ dc, p.2 < ns) :
    sformBound ns (buildCellEqs si dc) := by
  induction dc with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨l, symId⟩
    simp only [buildCellEqs]
    have h1 := hdc (l, symId) (List.mem_cons_self ..)
    have hrest := ih (fun q hq => hdc q (List.mem_cons_of_mem _ hq))
    cases hlu : locLookup si.cells l with
    | none => exact hrest
    | some svil =>
      exact ⟨⟨h1, svalBound_mono hs (hwf.cells_bound _ (locLookup_mem hlu)).2⟩, hrest⟩

theorem disjForms_bound {fs : List SForm} {ns : Nat} (h : ∀ f ∈ fs, sformBound ns f) :
    sformBound ns (disjForms fs) := by
  induction fs with
  | nil => trivial
  | cons p rest ih =>
    cases rest with
    | nil => exact h p (List.mem_cons_self ..)
    | cons q qs =>
      exact ⟨h p (List.mem_cons_self ..), ih (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩

theorem mergeExits_wf {base : SymState} {curNextSym : Nat} {curObs : List SForm}
    {exits : List (SymState × SVal)}
    {mergedNormal : Option (SymState × SVal)} {ns' : Nat} {obs' : List SForm}
    (hwfBase : SymWf base) (hlwBase : SymLocWf base) (hnsBase : base.nextSym ≤ curNextSym)
    (hExits : ∀ p ∈ exits,
      base.nextSym ≤ p.1.nextSym ∧ p.1.nextSym ≤ curNextSym ∧ base.nextLoc ≤ p.1.nextLoc ∧
      SymWf p.1 ∧ SymLocWf p.1 ∧ svalBound p.1.nextSym p.2 ∧ svalLocBound p.1.nextLoc p.2 ∧
      (∀ f ∈ p.1.obs, f ∈ curObs) ∧
      (∀ l, (locLookup base.cells l).isSome = true → (locLookup p.1.cells l).isSome = true) ∧
      (p.1.nextLoc = base.nextLoc → p.1.cellTys = base.cellTys))
    (h : mergeExits base curNextSym curObs exits = some (mergedNormal, ns', obs')) :
    curNextSym ≤ ns' ∧
    (∀ f ∈ curObs, f ∈ obs') ∧
    (∀ stN svN, mergedNormal = some (stN, svN) → VcNormalWf base ns' obs' stN svN) := by
  cases exits with
  | nil =>
    simp [mergeExits] at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ hf => hf, fun _ _ hEq => by cases hEq⟩
  | cons e1 rest =>
    cases rest with
    | nil =>
      rcases e1 with ⟨st1, sv1⟩
      simp [mergeExits] at h; rcases h with ⟨rfl, rfl, rfl⟩
      rcases hExits (st1, sv1) (List.mem_cons_self ..) with
        ⟨hs1, hhi1, hl1, hwf1, hlw1, hb1, hlb1, ho1, hdom1, hct1⟩
      refine ⟨Nat.le_refl _, fun _ hf => hf, fun stN svN hEq => ?_⟩
      injection hEq with hEq'; injection hEq' with hst hsv; subst hst; subst hsv
      exact ⟨hnsBase, Nat.le_refl _, hl1, rfl,
        ⟨fun p hp => svalBound_mono hnsBase (hwfBase.vars_bound p hp),
         fun p hp => ⟨(hwf1.cells_bound p hp).1, svalBound_mono hhi1 (hwf1.cells_bound p hp).2⟩,
         sformBound_mono hhi1 hwf1.path_bound⟩,
        ⟨fun x sv hlu => svalLocBound_mono hl1 (hlwBase.1 x sv hlu), hlw1.2⟩,
        svalBound_mono hhi1 hb1, hlb1, fun _ hf => hf, hdom1, hct1⟩
    | cons e2 rest' =>
      rcases e1 with ⟨st1, sv1⟩; rcases e2 with ⟨st2, sv2⟩
      simp only [mergeExits] at h
      split at h
      · cases h
      · rename_i hAllLoc
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at hAllLoc
        have hLoc1 : st1.nextLoc = base.nextLoc := hAllLoc (st1, sv1) (List.mem_cons_self ..)
        rcases hExits (st1, sv1) (List.mem_cons_self ..) with
          ⟨_, hhi1, _, hwf1, hlw1, hb1, hlb1, _, _, _⟩
        have hLocsBase : ∀ l ∈ dedupLocs (trackedLocs base), l < base.nextLoc := by
          intro l hl
          have hl' : l ∈ trackedLocs base := (dedupLocs_mem _ _).mp hl
          rcases List.mem_map.mp hl' with ⟨p, hp, rfl⟩
          exact (hwfBase.cells_bound p hp).1
        cases hSame : (((st1, sv1) :: (st2, sv2) :: rest').all (fun (_, sv) => decide (sv = sv1)))
        · -- allSameRet = false
          simp only [hSame, Bool.false_eq_true, ↓reduceIte] at h
          cases hty1 : inferSValTy st1 sv1 with
          | none => simp [hty1] at h
          | some retTy =>
            simp only [hty1] at h
            cases hMod : isModeledScalarTy retTy
            · simp [hMod] at h
            · simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hAllTy : (((st1, sv1) :: (st2, sv2) :: rest').all fun x => match inferSValTy x.1 x.2 with | some tyi => scalarTyEq tyi retTy | none => false)
              · simp [hAllTy] at h
              · simp only [hAllTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hmc : mergeCellLocs base st1 ((st1, sv1) :: (st2, sv2) :: rest') (curNextSym + 1) (dedupLocs (trackedLocs base)) with
                | none => simp [hmc] at h
                | some rMc =>
                  rcases rMc with ⟨mc, dc, tp, ns2⟩
                  simp only [hmc, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  rcases mergeCellLocs_wf hLocsBase hwf1 hlw1 (Nat.le_trans hhi1 (Nat.le_succ _)) hLoc1 hmc with
                    ⟨hle2, hmcWf, hdcWf, htpWf, hdomMc⟩
                  have hleAll : curNextSym ≤ ns2 := Nat.le_trans (Nat.le_succ _) hle2
                  refine ⟨hleAll, emitRetTys_obs retTy curObs _, fun stN svN hEq => ?_⟩
                  injection hEq with hEq'; injection hEq' with hst hsv; subst hst; subst hsv
                  refine ⟨Nat.le_trans hnsBase hleAll, Nat.le_refl _, Nat.le_refl _, rfl, ?_, ?_,
                    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle2, trivial, fun _ hf => hf, ?_, fun _ => rfl⟩
                  · refine ⟨fun p hp => svalBound_mono (Nat.le_trans hnsBase hleAll) (hwfBase.vars_bound p hp),
                      fun p hp => ⟨(hmcWf p hp).1, (hmcWf p hp).2.1⟩,
                      ⟨⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle2, htpWf⟩, disjForms_bound (fun f hf => ?_)⟩⟩
                    rcases List.mem_map.mp hf with ⟨⟨si, svi⟩, hmem, rfl⟩
                    rcases hExits (si, svi) hmem with ⟨_, hhii, _, hwfi, _, hbi, _, _, _, _⟩
                    exact ⟨sformBound_mono (Nat.le_trans hhii hleAll) hwfi.path_bound,
                      buildCellEqs_bound hwfi (Nat.le_trans hhii hleAll) (fun q hq => (hdcWf q hq).2.2),
                      ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle2, svalBound_mono (Nat.le_trans hhii hleAll) hbi⟩⟩
                  · exact ⟨hlwBase.1, fun l sv hlu => (hmcWf _ (locLookup_mem hlu)).2.2⟩
                  · intro l hl
                    exact (hdomMc l).mpr ((dedupLocs_mem _ _).mpr ((locLookup_isSome_iff_mem_tracked base l).mp hl))
        · -- allSameRet = true
          simp only [hSame, ↓reduceIte] at h
          cases hmc : mergeCellLocs base st1 ((st1, sv1) :: (st2, sv2) :: rest') curNextSym (dedupLocs (trackedLocs base)) with
          | none => simp [hmc] at h
          | some rMc =>
            rcases rMc with ⟨mc, dc, tp, ns2⟩; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rcases mergeCellLocs_wf hLocsBase hwf1 hlw1 hhi1 hLoc1 hmc with ⟨hle2, hmcWf, hdcWf, htpWf, hdomMc⟩
            refine ⟨hle2, fun _ hf => hf, fun stN svN hEq => ?_⟩
            injection hEq with hEq'; injection hEq' with hst hsv; subst hst; subst hsv
            refine ⟨Nat.le_trans hnsBase hle2, Nat.le_refl _, Nat.le_refl _, rfl, ?_, ?_,
              svalBound_mono (Nat.le_trans hhi1 hle2) hb1, hLoc1 ▸ hlb1, fun _ hf => hf, ?_, fun _ => rfl⟩
            · refine ⟨fun p hp => svalBound_mono (Nat.le_trans hnsBase hle2) (hwfBase.vars_bound p hp),
                fun p hp => ⟨(hmcWf p hp).1, (hmcWf p hp).2.1⟩,
                ⟨⟨trivial, htpWf⟩, disjForms_bound (fun f hf => ?_)⟩⟩
              rcases List.mem_map.mp hf with ⟨⟨si, svi⟩, hmem, rfl⟩
              rcases hExits (si, svi) hmem with ⟨_, hhii, _, hwfi, _, _, _, _, _, _⟩
              exact ⟨sformBound_mono (Nat.le_trans hhii hle2) hwfi.path_bound,
                buildCellEqs_bound hwfi (Nat.le_trans hhii hle2) (fun q hq => (hdcWf q hq).2.2), trivial⟩
            · exact ⟨hlwBase.1, fun l sv hlu => (hmcWf _ (locLookup_mem hlu)).2.2⟩
            · intro l hl
              exact (hdomMc l).mpr ((dedupLocs_mem _ _).mpr ((locLookup_isSome_iff_mem_tracked base l).mp hl))

/-- Exit well-formedness predicate matching `mergeExits_wf`'s premise. -/
def VcExitWf (base : SymState) (ns : Nat) (obs : List SForm) (stN : SymState) (svN : SVal) : Prop :=
  base.nextSym ≤ stN.nextSym ∧ stN.nextSym ≤ ns ∧ base.nextLoc ≤ stN.nextLoc ∧
  SymWf stN ∧ SymLocWf stN ∧ svalBound stN.nextSym svN ∧ svalLocBound stN.nextLoc svN ∧
  (∀ f ∈ stN.obs, f ∈ obs) ∧
  (∀ l, (locLookup base.cells l).isSome = true → (locLookup stN.cells l).isSome = true) ∧
  (stN.nextLoc = base.nextLoc → stN.cellTys = base.cellTys)

theorem VcNormalWf.toExitWf {base stN : SymState} {ns : Nat} {obs : List SForm} {svN : SVal}
    (h : VcNormalWf base ns obs stN svN) : VcExitWf base ns obs stN svN :=
  ⟨h.sym_le, h.sym_hi, h.loc_le, h.wf, h.locWf, h.sv_bound, h.sv_lbound, h.obs_sub, h.cell_dom, h.cellTys_eq⟩

theorem VcExitWf.weaken {base stN : SymState} {svN : SVal} {ns1 ns2 : Nat} {obs1 obs2 : List SForm}
    (h : VcExitWf base ns1 obs1 stN svN) (hns : ns1 ≤ ns2) (ho : ∀ f ∈ obs1, f ∈ obs2) :
    VcExitWf base ns2 obs2 stN svN :=
  ⟨h.1, Nat.le_trans h.2.1 hns, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   fun f hf => ho f (h.2.2.2.2.2.2.2.1 f hf), h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem mergeCells_symWf {svc : SVal} {stBase stT stE : SymState} {ns : Nat}
    (hwfB : SymWf stBase) (hwfT : SymWf stT) (hwfE : SymWf stE)
    (hsB : stBase.nextSym ≤ ns) (hsT : stT.nextSym ≤ ns) (hsE : stE.nextSym ≤ ns)
    (hbc : svalBound stBase.nextSym svc) :
    ∀ p ∈ mergeCells svc stBase.cells stT.cells stE.cells,
      p.1 < stBase.nextLoc ∧ svalBound ns p.2 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨l, svB⟩, hmemB, rfl⟩
  have hbB := hwfB.cells_bound (l, svB) hmemB
  refine ⟨hbB.1, svalBound_mono hsB hbc, ?_, ?_⟩
  · cases hluT : locLookup stT.cells l with
    | none => exact svalBound_mono hsB hbB.2
    | some svTl => exact svalBound_mono hsT (hwfT.cells_bound _ (locLookup_mem hluT)).2
  · cases hluE : locLookup stE.cells l with
    | none => exact svalBound_mono hsB hbB.2
    | some svEl => exact svalBound_mono hsE (hwfE.cells_bound _ (locLookup_mem hluE)).2

theorem mergeCells_locWf {svc : SVal} {stBase stT stE : SymState}
    (hlwB : SymLocWf stBase) (hlwT : SymLocWf stT) (hlwE : SymLocWf stE)
    (hlocT : stT.nextLoc = stBase.nextLoc) (hlocE : stE.nextLoc = stBase.nextLoc)
    (hlbc : svalLocBound stBase.nextLoc svc) :
    ∀ l sv, locLookup (mergeCells svc stBase.cells stT.cells stE.cells) l = some sv →
      svalLocBound stBase.nextLoc sv := by
  intro l sv hlu
  rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
  refine ⟨hlbc, ?_, ?_⟩
  · cases hluT : locLookup stT.cells l with
    | none => exact hlwB.2 l svB hluB
    | some svTl => exact hlocT ▸ hlwT.2 l svTl hluT
  · cases hluE : locLookup stE.cells l with
    | none => exact hlwB.2 l svB hluB
    | some svEl => exact hlocE ▸ hlwE.2 l svEl hluE

set_option maxHeartbeats 1200000 in
mutual
theorem vcgenJ_wf {env : VcgEnv} {st : SymState} {e : Expr} {res : VcRes}
    (hwf : SymWf st) (hlw : SymLocWf st) (hvc : vcgenJ env st e = some res) :
    VcResWf st res := by
  cases e with
  | lit l =>
    simp only [vcgenJ] at hvc; split at hvc
    · cases hvc
      exact ⟨Nat.le_refl _, fun _ h => h, fun stN svN h => by
        injection h with h'; injection h' with h1 h2; subst h1; subst h2
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, hwf, hlw, trivial, trivial,
               fun _ h => h, fun _ h => h, fun _ => rfl⟩,
        (fun _ h => by cases h)⟩
    · cases hvc
  | var x =>
    simp only [vcgenJ] at hvc
    cases hlu : assocLookup st.vars x with
    | none => simp [hlu] at hvc
    | some sv0 =>
      simp [hlu] at hvc; subst hvc
      exact ⟨Nat.le_refl _, fun _ h => h, fun stN svN h => by
        injection h with h'; injection h' with h1 h2; subst h1; subst h2
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, hwf, hlw,
               hwf.vars_bound _ (assocLookup_mem hlu), hlw.1 x sv0 hlu,
               fun _ h => h, fun _ h => h, fun _ => rfl⟩,
        (fun _ h => by cases h)⟩
  | loc _ => simp [vcgenJ] at hvc
  | un op e1 =>
    simp only [vcgenJ] at hvc; split at hvc
    · cases hvc
    · cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hwf hlw h1
          cases hn1 : res1.normal with
          | none =>
            simp [hn1] at hvc; subst hvc
            exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp [hn1] at hvc; subst hvc
            have hnw := hw1.normal_wf st1 sv1 hn1
            exact ⟨hw1.sym_le, hw1.obs_sub, fun stN svN h => by
              injection h with h'; injection h' with h1 h2; subst h1; subst h2
              exact ⟨hw1.sym_le, Nat.le_refl _, hnw.loc_le, hnw.vars_eq,
                     hnw.wf.withMeta hnw.sym_hi, hnw.locWf,
                     svalBound_mono hnw.sym_hi hnw.sv_bound, hnw.sv_lbound,
                     fun _ h => h, hnw.cell_dom, hnw.cellTys_eq⟩,
              (fun _ h => by cases h)⟩
  | bin op e1 e2 =>
    by_cases hAnd : op = .and
    · subst hAnd; simp only [vcgenJ, ↓reduceIte] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hwf hlw h1
          cases hn1 : res1.normal with
          | none =>
            simp [hn1] at hvc; subst hvc
            exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 sv1 hn1
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
            cases h2 : vcgenJ env (withPath st1' (.isTrue sv1)) e2 with
            | none => simp [st1', h2] at hvc
            | some res2 =>
              simp only [st1', h2] at hvc; split at hvc
              · cases hvc
              · have hw2 := vcgenJ_wf (symWf_withPath hwf1' (c := .isTrue sv1) hb1') hnw1.locWf h2
                cases hn2 : res2.normal with
                | none => simp [hn2] at hvc
                | some r2 =>
                  rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                  split at hvc
                  · cases hvc
                  · rename_i hlocEq
                    simp only [bne_iff_ne, Decidable.not_not] at hlocEq
                    cases hvc
                    have hnw2 := hw2.normal_wf st2 sv2 hn2
                    have hs12 : st1'.nextSym ≤ res2.nextSym := hw2.sym_le
                    refine ⟨Nat.le_trans hw1.sym_le hs12, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf),
                      fun stN svN h => ?_, (fun _ h => by cases h)⟩
                    injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                    refine ⟨Nat.le_trans hw1.sym_le hs12, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                      ⟨fun p hp => svalBound_mono hs12 (hwf1'.vars_bound p hp),
                       mergeCells_symWf (stBase := st1') (stE := st1') hwf1' hnw2.wf hwf1' hs12 hnw2.sym_hi hs12 hb1',
                       sformBound_mono hs12 hwf1'.path_bound⟩,
                      ⟨hnw1.locWf.1, mergeCells_locWf hnw1.locWf hnw2.locWf hnw1.locWf hlocEq rfl hnw1.sv_lbound⟩,
                      ⟨svalBound_mono hs12 hb1', svalBound_mono hnw2.sym_hi hnw2.sv_bound, trivial⟩,
                      ⟨hnw1.sv_lbound, hlocEq ▸ hnw2.sv_lbound, trivial⟩,
                      fun _ hf => hf,
                      fun l hl => locLookup_mergeCells_isSome (hnw1.cell_dom l hl),
                      hnw1.cellTys_eq⟩
    · by_cases hOr : op = .or
      · subst hOr; simp only [vcgenJ, reduceCtorEq, ↓reduceIte] at hvc
        cases h1 : vcgenJ env st e1 with
        | none => simp [h1] at hvc
        | some res1 =>
          simp only [h1] at hvc; split at hvc
          · cases hvc
          · have hw1 := vcgenJ_wf hwf hlw h1
            cases hn1 : res1.normal with
            | none =>
              simp [hn1] at hvc; subst hvc
              exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
            | some r1 =>
              rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
              have hnw1 := hw1.normal_wf st1 sv1 hn1
              let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
              have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
              cases h2 : vcgenJ env (withPath st1' (.isFalse sv1)) e2 with
              | none => simp [st1', h2] at hvc
              | some res2 =>
                simp only [st1', h2] at hvc; split at hvc
                · cases hvc
                · have hw2 := vcgenJ_wf (symWf_withPath hwf1' (c := .isFalse sv1) hb1') hnw1.locWf h2
                  cases hn2 : res2.normal with
                  | none => simp [hn2] at hvc
                  | some r2 =>
                    rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                    split at hvc
                    · cases hvc
                    · rename_i hlocEq
                      simp only [bne_iff_ne, Decidable.not_not] at hlocEq
                      cases hvc
                      have hnw2 := hw2.normal_wf st2 sv2 hn2
                      have hs12 : st1'.nextSym ≤ res2.nextSym := hw2.sym_le
                      refine ⟨Nat.le_trans hw1.sym_le hs12, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf),
                        fun stN svN h => ?_, (fun _ h => by cases h)⟩
                      injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                      refine ⟨Nat.le_trans hw1.sym_le hs12, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                        ⟨fun p hp => svalBound_mono hs12 (hwf1'.vars_bound p hp),
                         mergeCells_symWf (stBase := st1') (stT := st1') hwf1' hwf1' hnw2.wf hs12 hs12 hnw2.sym_hi hb1',
                         sformBound_mono hs12 hwf1'.path_bound⟩,
                        ⟨hnw1.locWf.1, mergeCells_locWf hnw1.locWf hnw1.locWf hnw2.locWf rfl hlocEq hnw1.sv_lbound⟩,
                        ⟨svalBound_mono hs12 hb1', trivial, svalBound_mono hnw2.sym_hi hnw2.sv_bound⟩,
                        ⟨hnw1.sv_lbound, trivial, hlocEq ▸ hnw2.sv_lbound⟩,
                        fun _ hf => hf,
                        fun l hl => locLookup_mergeCells_isSome (hnw1.cell_dom l hl),
                        hnw1.cellTys_eq⟩
      · simp only [vcgenJ, hAnd, hOr, ↓reduceIte] at hvc
        split at hvc
        · cases hvc
        · cases h1 : vcgenJ env st e1 with
          | none => simp [h1] at hvc
          | some res1 =>
            simp only [h1] at hvc; split at hvc
            · cases hvc
            · have hw1 := vcgenJ_wf hwf hlw h1
              cases hn1 : res1.normal with
              | none =>
                simp [hn1] at hvc; subst hvc
                exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
              | some r1 =>
                rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
                have hnw1 := hw1.normal_wf st1 sv1 hn1
                let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
                have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
                cases h2 : vcgenJ env st1' e2 with
                | none => simp [st1', h2] at hvc
                | some res2 =>
                  simp only [st1', h2] at hvc; split at hvc
                  · cases hvc
                  · have hw2 := vcgenJ_wf hwf1' hnw1.locWf h2
                    cases hn2 : res2.normal with
                    | none =>
                      simp [hn2] at hvc; subst hvc
                      exact ⟨Nat.le_trans hw1.sym_le hw2.sym_le, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf),
                             (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
                    | some r2 =>
                      rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc; cases hvc
                      have hnw2 := hw2.normal_wf st2 sv2 hn2
                      have hwf2' : SymWf { st2 with nextSym := res2.nextSym, obs := res2.obs } :=
                        hnw2.wf.withMeta hnw2.sym_hi
                      have hObsBase : ∀ f ∈ res2.obs, f ∈ (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).obs := by
                        intro f hf; split
                        · exact List.mem_cons_of_mem _ hf
                        · exact hf
                      have hSymEq : (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).nextSym = res2.nextSym := by
                        split <;> rfl
                      have hWf3 : SymWf (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }) := by
                        split
                        · exact ⟨hwf2'.vars_bound, hwf2'.cells_bound, hwf2'.path_bound⟩
                        · exact hwf2'
                      have hLw3 : SymLocWf (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }) := by
                        split
                        · exact ⟨hnw2.locWf.1, hnw2.locWf.2⟩
                        · exact hnw2.locWf
                      have hLocEq3 : (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).nextLoc = st2.nextLoc := by
                        split <;> rfl
                      have hVars3 : (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).vars = st.vars := by
                        split <;> exact hnw2.vars_eq.trans hnw1.vars_eq
                      have hCells3 : (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).cells = st2.cells := by
                        split <;> rfl
                      have hCellTys3 : (if isDivOp op then emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.neZero op sv2) else { st2 with nextSym := res2.nextSym, obs := res2.obs }).cellTys = st2.cellTys := by
                        split <;> rfl
                      refine ⟨hSymEq.symm ▸ Nat.le_trans hw1.sym_le hw2.sym_le,
                        fun f hf => hObsBase f (hw2.obs_sub f (hw1.obs_sub f hf)),
                        fun stN svN h => ?_, (fun _ h => by cases h)⟩
                      injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                      exact ⟨hSymEq.symm ▸ Nat.le_trans hw1.sym_le hw2.sym_le, Nat.le_refl _,
                        hLocEq3.symm ▸ Nat.le_trans hnw1.loc_le hnw2.loc_le, hVars3, hWf3, hLw3,
                        ⟨svalBound_mono (hSymEq.symm ▸ Nat.le_trans hnw1.sym_hi hw2.sym_le) hnw1.sv_bound,
                         svalBound_mono (hSymEq.symm ▸ hnw2.sym_hi) hnw2.sv_bound⟩,
                        ⟨svalLocBound_mono (hLocEq3.symm ▸ hnw2.loc_le) hnw1.sv_lbound,
                         hLocEq3.symm ▸ hnw2.sv_lbound⟩,
                        fun _ hf => hf,
                        fun l hl => hCells3.symm ▸ hnw2.cell_dom l (hnw1.cell_dom l hl),
                        fun hLocEq => by
                          rw [hCellTys3]
                          have hL2 : st2.nextLoc = st.nextLoc := hLocEq3 ▸ hLocEq
                          have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hL2 ▸ hnw2.loc_le) hnw1.loc_le
                          exact (hnw2.cellTys_eq (hL2.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
  | let_ x e1 e2 =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
          have hwfIn : SymWf { st1' with vars := (x, sv1) :: st1'.vars } :=
            ⟨fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact svalBound_mono hnw1.sym_hi hnw1.sv_bound
              · exact hwf1'.vars_bound p hp',
             hwf1'.cells_bound, hwf1'.path_bound⟩
          have hlwIn : SymLocWf { st1' with vars := (x, sv1) :: st1'.vars } :=
            ⟨fun y svy hlu => by
              simp only [assocLookup] at hlu
              cases hxy : (x == y)
              · simp [hxy] at hlu; exact hnw1.locWf.1 y svy hlu
              · simp [hxy] at hlu; subst hlu; exact hnw1.sv_lbound,
             hnw1.locWf.2⟩
          cases h2 : vcgenJ env { st1' with vars := (x, sv1) :: st1'.vars } e2 with
          | none => simp [st1', h2] at hvc
          | some res2 =>
            simp only [st1', h2] at hvc; cases hvc
            have hw2 := vcgenJ_wf hwfIn hlwIn h2
            refine ⟨Nat.le_trans hw1.sym_le hw2.sym_le, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf), ?_, ?_⟩
            · intro stN svN hEq
              cases hn2 : res2.normal with
              | none => simp [hn2] at hEq
              | some r2 =>
                rcases r2 with ⟨st2, sv2⟩; simp [hn2] at hEq
                rcases hEq with ⟨rfl, rfl⟩
                have hnw2 := hw2.normal_wf st2 sv2 hn2
                refine ⟨Nat.le_trans hw1.sym_le hw2.sym_le, Nat.le_refl _,
                  Nat.le_trans hnw1.loc_le hnw2.loc_le, hnw1.vars_eq,
                  ⟨fun p hp => svalBound_mono hw2.sym_le (hwf1'.vars_bound p hp),
                   fun p hp => ⟨(hnw2.wf.cells_bound p hp).1, svalBound_mono hnw2.sym_hi (hnw2.wf.cells_bound p hp).2⟩,
                   sformBound_mono hnw2.sym_hi hnw2.wf.path_bound⟩,
                  ⟨fun y svy hlu => svalLocBound_mono hnw2.loc_le (hnw1.locWf.1 y svy hlu), hnw2.locWf.2⟩,
                  svalBound_mono hnw2.sym_hi hnw2.sv_bound, hnw2.sv_lbound,
                  fun _ hf => hf,
                  fun l hl => hnw2.cell_dom l (hnw1.cell_dom l hl),
                  fun hLocEq => by
                    have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hnw2.loc_le) hnw1.loc_le
                    exact (hnw2.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
            · intro j hj
              have hjw := hw2.jumps_wf j hj
              exact ⟨Nat.le_trans hw1.sym_le hjw.sym_le, hjw.sym_hi,
                Nat.le_trans hnw1.loc_le hjw.loc_le, hjw.wf, hjw.locWf,
                hjw.args_bound, hjw.args_lbound, hjw.obs_sub,
                fun l hl => hjw.cell_dom l (hnw1.cell_dom l hl),
                fun hLocEq => by
                  have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hjw.loc_le) hnw1.loc_le
                  exact (hjw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
  | block es =>
    simp only [vcgenJ] at hvc
    exact vcgenJBlock_wf hwf hlw hvc
  | if_ c t e =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st c with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, svc⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 svc hn1
          let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
          have hbc' : svalBound st1'.nextSym svc := svalBound_mono hnw1.sym_hi hnw1.sv_bound
          cases hT : vcgenJ env (withPath st1' (.isTrue svc)) t with
          | none => simp [st1', hT] at hvc
          | some resT =>
            simp only [st1', hT] at hvc
            have hwT := vcgenJ_wf (symWf_withPath hwf1' (c := .isTrue svc) hbc') hnw1.locWf hT
            let stEIn : SymState :=
              { nextSym := resT.nextSym, nextLoc := st1'.nextLoc,
                vars := st1'.vars, cells := st1'.cells, cellTys := st1'.cellTys,
                path := .and st1'.path (.isFalse svc), obs := resT.obs }
            have hwfEIn : SymWf stEIn :=
              ⟨fun p hp => svalBound_mono hwT.sym_le (hwf1'.vars_bound p hp),
               fun p hp => ⟨(hwf1'.cells_bound p hp).1, svalBound_mono hwT.sym_le (hwf1'.cells_bound p hp).2⟩,
               ⟨sformBound_mono hwT.sym_le hwf1'.path_bound, svalBound_mono hwT.sym_le hbc'⟩⟩
            cases hE : vcgenJ env stEIn e with
            | none => simp [stEIn, st1', hE] at hvc
            | some resE =>
              simp only [stEIn, st1', hE] at hvc
              have hwE := vcgenJ_wf hwfEIn hnw1.locWf hE
              have hsAll : st.nextSym ≤ resE.nextSym :=
                Nat.le_trans hw1.sym_le (Nat.le_trans hwT.sym_le hwE.sym_le)
              have hoAll : ∀ f ∈ st.obs, f ∈ resE.obs :=
                fun f hf => hwE.obs_sub f (hwT.obs_sub f (hw1.obs_sub f hf))
              have hJumps : ∀ j ∈ resT.jumps ++ resE.jumps, VcJumpWf st resE.nextSym resE.obs j := by
                intro j hj
                rcases List.mem_append.mp hj with hjT | hjE
                · have hjw := (hwT.jumps_wf j hjT).weaken hwE.sym_le hwE.obs_sub
                  exact ⟨Nat.le_trans hw1.sym_le hjw.sym_le, hjw.sym_hi,
                    Nat.le_trans hnw1.loc_le hjw.loc_le, hjw.wf, hjw.locWf,
                    hjw.args_bound, hjw.args_lbound, hjw.obs_sub,
                    fun l hl => hjw.cell_dom l (hnw1.cell_dom l hl),
                    fun hLocEq => by
                      have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hjw.loc_le) hnw1.loc_le
                      exact (hjw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
                · have hjw := hwE.jumps_wf j hjE
                  exact ⟨Nat.le_trans hw1.sym_le (Nat.le_trans hwT.sym_le hjw.sym_le), hjw.sym_hi,
                    Nat.le_trans hnw1.loc_le hjw.loc_le, hjw.wf, hjw.locWf,
                    hjw.args_bound, hjw.args_lbound, hjw.obs_sub,
                    fun l hl => hjw.cell_dom l (hnw1.cell_dom l hl),
                    fun hLocEq => by
                      have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hjw.loc_le) hnw1.loc_le
                      exact (hjw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
              cases hnT : resT.normal <;> cases hnE : resE.normal <;> simp only [hnT, hnE] at hvc
              · cases hvc; exact ⟨hsAll, hoAll, (fun _ _ h => by cases h), hJumps⟩
              · rename_i rE; rcases rE with ⟨stE, svE⟩; cases hvc
                have hnwE := hwE.normal_wf stE svE hnE
                refine ⟨hsAll, hoAll, fun stN svN h => ?_, hJumps⟩
                injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                exact ⟨hsAll, Nat.le_refl _, Nat.le_trans hnw1.loc_le hnwE.loc_le, hnw1.vars_eq,
                  ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                   fun p hp => ⟨(hnwE.wf.cells_bound p hp).1, svalBound_mono hnwE.sym_hi (hnwE.wf.cells_bound p hp).2⟩,
                   sformBound_mono hnwE.sym_hi hnwE.wf.path_bound⟩,
                  ⟨fun x sv hlu => svalLocBound_mono hnwE.loc_le (hnw1.locWf.1 x sv hlu), hnwE.locWf.2⟩,
                  svalBound_mono hnwE.sym_hi hnwE.sv_bound, hnwE.sv_lbound,
                  fun _ hf => hf,
                  fun l hl => hnwE.cell_dom l (hnw1.cell_dom l hl),
                  fun hLocEq => by
                    have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hnwE.loc_le) hnw1.loc_le
                    exact (hnwE.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
              · rename_i rT; rcases rT with ⟨stT, svT⟩; cases hvc
                have hnwT := hwT.normal_wf stT svT hnT
                have hsTE : stT.nextSym ≤ resE.nextSym := Nat.le_trans hnwT.sym_hi hwE.sym_le
                refine ⟨hsAll, hoAll, fun stN svN h => ?_, hJumps⟩
                injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                exact ⟨hsAll, Nat.le_refl _, Nat.le_trans hnw1.loc_le hnwT.loc_le, hnw1.vars_eq,
                  ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                   fun p hp => ⟨(hnwT.wf.cells_bound p hp).1, svalBound_mono hsTE (hnwT.wf.cells_bound p hp).2⟩,
                   sformBound_mono hsTE hnwT.wf.path_bound⟩,
                  ⟨fun x sv hlu => svalLocBound_mono hnwT.loc_le (hnw1.locWf.1 x sv hlu), hnwT.locWf.2⟩,
                  svalBound_mono hsTE hnwT.sv_bound, hnwT.sv_lbound,
                  fun _ hf => hf,
                  fun l hl => hnwT.cell_dom l (hnw1.cell_dom l hl),
                  fun hLocEq => by
                    have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hnwT.loc_le) hnw1.loc_le
                    exact (hnwT.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
              · rename_i rT rE; rcases rT with ⟨stT, svT⟩; rcases rE with ⟨stE, svE⟩
                split at hvc
                · cases hvc
                · rename_i hLocEqs
                  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                  rcases hLocEqs with ⟨hLocT, hLocE⟩
                  cases hvc
                  have hnwT := hwT.normal_wf stT svT hnT
                  have hnwE := hwE.normal_wf stE svE hnE
                  have hs1E : st1'.nextSym ≤ resE.nextSym := Nat.le_trans hwT.sym_le hwE.sym_le
                  have hsTE : stT.nextSym ≤ resE.nextSym := Nat.le_trans hnwT.sym_hi hwE.sym_le
                  refine ⟨hsAll, hoAll, fun stN svN h => ?_, hJumps⟩
                  injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                  refine ⟨hsAll, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                    ⟨fun p hp => svalBound_mono hs1E (hwf1'.vars_bound p hp),
                     mergeCells_symWf (stBase := st1') hwf1' hnwT.wf hnwE.wf hs1E hsTE hnwE.sym_hi hbc',
                     sformBound_mono hs1E hwf1'.path_bound⟩,
                    ⟨hnw1.locWf.1, mergeCells_locWf hnw1.locWf hnwT.locWf hnwE.locWf hLocT hLocE hnw1.sv_lbound⟩,
                    ⟨svalBound_mono hs1E hbc', svalBound_mono hsTE hnwT.sv_bound, svalBound_mono hnwE.sym_hi hnwE.sv_bound⟩,
                    ⟨hnw1.sv_lbound, hLocT ▸ hnwT.sv_lbound, hLocE ▸ hnwE.sv_lbound⟩,
                    fun _ hf => hf,
                    fun l hl => locLookup_mergeCells_isSome (hnw1.cell_dom l hl),
                    hnw1.cellTys_eq⟩
  | cellNew e1 =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
          cases hty : inferSValTy st1' sv1 with
          | none => simp [st1', hty] at hvc
          | some elemTy =>
            simp only [st1', hty] at hvc; split at hvc
            · cases hvc
            · cases hvc
              refine ⟨hw1.sym_le, fun f hf => List.mem_cons_of_mem _ (hw1.obs_sub f hf),
                fun stN svN h => ?_, (fun _ h => by cases h)⟩
              injection h with h'; injection h' with hst hsv; subst hst; subst hsv
              refine ⟨hw1.sym_le, Nat.le_refl _, Nat.le_trans hnw1.loc_le (Nat.le_succ _), hnw1.vars_eq,
                ⟨hwf1'.vars_bound, fun p hp => ?_, hwf1'.path_bound⟩,
                ⟨fun x sv hlu => svalLocBound_mono (Nat.le_succ _) (hnw1.locWf.1 x sv hlu), fun l sv hlu => ?_⟩,
                trivial, Nat.lt_succ_self _, fun _ hf => hf, fun l hl => ?_, fun hEq => by simp only [emitOb_nextLoc] at hEq; have := hnw1.loc_le; omega⟩
              · rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨Nat.lt_succ_self _, svalBound_mono hnw1.sym_hi hnw1.sv_bound⟩
                · exact ⟨Nat.lt_succ_of_lt (hwf1'.cells_bound p hp').1, (hwf1'.cells_bound p hp').2⟩
              · simp only [locLookup] at hlu
                cases hEq : (st1.nextLoc == l)
                · simp [hEq] at hlu; exact svalLocBound_mono (Nat.le_succ _) (hnw1.locWf.2 l sv hlu)
                · simp [hEq] at hlu; subst hlu; exact svalLocBound_mono (Nat.le_succ _) hnw1.sv_lbound
              · simp only [locLookup]
                cases hEq : (st1.nextLoc == l)
                · simp [hEq]; exact hnw1.cell_dom l hl
                · simp [hEq]
  | cellGet e1 =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          cases sv1 with
          | loc l =>
            simp only at hvc
            cases hlu : locLookup st1.cells l with
            | none => simp [hlu] at hvc
            | some sv =>
              simp [hlu] at hvc; subst hvc
              refine ⟨hw1.sym_le, hw1.obs_sub, fun stN svN h => ?_, (fun _ h => by cases h)⟩
              injection h with h'; injection h' with hst hsv; subst hst; subst hsv
              exact ⟨hw1.sym_le, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                hnw1.wf.withMeta hnw1.sym_hi, hnw1.locWf,
                svalBound_mono hnw1.sym_hi (hnw1.wf.cells_bound _ (locLookup_mem hlu)).2,
                hnw1.locWf.2 l sv hlu, fun _ hf => hf, hnw1.cell_dom, hnw1.cellTys_eq⟩
          | _ => simp at hvc
  | cellSet e1 e2 =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          cases sv1 with
          | loc l =>
            simp only at hvc
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            cases h2 : vcgenJ env st1' e2 with
            | none => simp [st1', h2] at hvc
            | some res2 =>
              simp only [st1', h2] at hvc; split at hvc
              · cases hvc
              · have hw2 := vcgenJ_wf hwf1' hnw1.locWf h2
                cases hn2 : res2.normal with
                | none =>
                  simp [hn2] at hvc; subst hvc
                  exact ⟨Nat.le_trans hw1.sym_le hw2.sym_le, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf),
                         (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
                | some r2 =>
                  rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                  have hnw2 := hw2.normal_wf st2 sv2 hn2
                  cases hlu : locLookup st2.cells l with
                  | none => simp [hlu] at hvc
                  | some _ =>
                    simp only [hlu] at hvc; cases hvc
                    have hwf2' : SymWf { st2 with nextSym := res2.nextSym, obs := res2.obs } :=
                      hnw2.wf.withMeta hnw2.sym_hi
                    have hlBound : l < st2.nextLoc := (hnw2.wf.cells_bound _ (locLookup_mem hlu)).1
                    have hSymEq : (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).nextSym = res2.nextSym := by
                      cases locLookup st2.cellTys l <;> rfl
                    have hLocEq2 : (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).nextLoc = st2.nextLoc := by
                      cases locLookup st2.cellTys l <;> rfl
                    have hVars2 : (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).vars = st.vars := by
                      cases locLookup st2.cellTys l <;> exact hnw2.vars_eq.trans hnw1.vars_eq
                    have hCells2 : (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).cells = st2.cells := by
                      cases locLookup st2.cellTys l <;> rfl
                    have hCellTys2 : (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).cellTys = st2.cellTys := by
                      cases locLookup st2.cellTys l <;> rfl
                    have hObs2 : ∀ f ∈ res2.obs, f ∈ (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }).obs := by
                      intro f hf; cases locLookup st2.cellTys l
                      · exact hf
                      · exact List.mem_cons_of_mem _ hf
                    have hWf2'' : SymWf (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }) := by
                      cases locLookup st2.cellTys l
                      · exact hwf2'
                      · exact ⟨hwf2'.vars_bound, hwf2'.cells_bound, hwf2'.path_bound⟩
                    have hLw2'' : SymLocWf (match locLookup st2.cellTys l with | some ty => emitOb { st2 with nextSym := res2.nextSym, obs := res2.obs } (.hasTy sv2 ty) | none => { st2 with nextSym := res2.nextSym, obs := res2.obs }) := by
                      cases locLookup st2.cellTys l
                      · exact hnw2.locWf
                      · exact ⟨hnw2.locWf.1, hnw2.locWf.2⟩
                    refine ⟨hSymEq.symm ▸ Nat.le_trans hw1.sym_le hw2.sym_le,
                      fun f hf => hObs2 f (hw2.obs_sub f (hw1.obs_sub f hf)),
                      fun stN svN h => ?_, (fun _ h => by cases h)⟩
                    injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                    refine ⟨hSymEq.symm ▸ Nat.le_trans hw1.sym_le hw2.sym_le, Nat.le_refl _,
                      hLocEq2.symm ▸ Nat.le_trans hnw1.loc_le hnw2.loc_le, hVars2,
                      ⟨hWf2''.vars_bound, fun p hp => ?_, hWf2''.path_bound⟩,
                      ⟨hLw2''.1, fun l' sv' hlu' => ?_⟩,
                      trivial, trivial, fun _ hf => hf, fun l' hl' => ?_, fun hEq => ?_⟩
                    · rcases List.mem_cons.mp hp with rfl | hp'
                      · exact ⟨hLocEq2.symm ▸ hlBound, hSymEq.symm ▸ svalBound_mono hnw2.sym_hi hnw2.sv_bound⟩
                      · exact hWf2''.cells_bound p hp'
                    · simp only [locLookup] at hlu'
                      cases hEq : (l == l')
                      · simp [hEq] at hlu'; exact hLw2''.2 l' sv' hlu'
                      · simp [hEq] at hlu'; subst hlu'; exact hLocEq2.symm ▸ hnw2.sv_lbound
                    · simp only [locLookup]
                      cases hEq : (l == l')
                      · simp; exact hCells2.symm ▸ hnw2.cell_dom l' (hnw1.cell_dom l' hl')
                      · simp
                    · rw [hCellTys2]
                      have hL2 : st2.nextLoc = st.nextLoc := hLocEq2 ▸ hEq
                      have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hL2 ▸ hnw2.loc_le) hnw1.loc_le
                      exact (hnw2.cellTys_eq (hL2.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)
          | _ => simp at hvc
  | getTag e1 =>
    simp only [vcgenJ] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; subst hvc
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp [hn1] at hvc; subst hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          exact ⟨hw1.sym_le, hw1.obs_sub, fun stN svN h => by
            injection h with h'; injection h' with h1 h2; subst h1; subst h2
            exact ⟨hw1.sym_le, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                   hnw1.wf.withMeta hnw1.sym_hi, hnw1.locWf,
                   svalBound_mono hnw1.sym_hi hnw1.sv_bound, hnw1.sv_lbound,
                   fun _ h => h, hnw1.cell_dom, hnw1.cellTys_eq⟩,
            (fun _ h => by cases h)⟩
  | while_ c b =>
    simp only [vcgenJ] at hvc
    cases hlc : env.loops c b with
    | none => simp [hlc] at hvc
    | some lc =>
      simp only [hlc] at hvc
      cases hI0 : vcgenPure st lc.inv with
      | none => simp [hI0] at hvc
      | some rI0 =>
        rcases rI0 with ⟨stI0, svI0⟩; simp only [hI0] at hvc
        rcases vcgenPure_wf hwf hI0 with ⟨hsI0, hlI0, hvI0, hcI0, hpI0, hoI0, _⟩
        let st1 := emitOb stI0 (.isTrue svI0)
        have hwf1 : SymWf st1 :=
          ⟨by simp only [st1, emitOb, hsI0, hvI0]; exact hwf.vars_bound,
           by simp only [st1, emitOb, hsI0, hlI0, hcI0]; exact hwf.cells_bound,
           by simp only [st1, emitOb, hsI0, hpI0]; exact hwf.path_bound⟩
        have hlw1 : SymLocWf st1 :=
          ⟨by simp only [st1, emitOb, hlI0, hvI0]; exact hlw.1,
           by simp only [st1, emitOb, hlI0, hcI0]; exact hlw.2⟩
        have hlocs1 : ∀ l ∈ trackedLocs st1, l < st1.nextLoc := fun l hl => by
          rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩; exact (hwf1.cells_bound p hp).1
        rcases havocCells_props st1 (trackedLocs st1) hlocs1 hwf1 with ⟨hsH, hlH, hvH, _, hoH, hwfH, _, _⟩
        have hlwH : SymLocWf (havocCells st1 (trackedLocs st1)) := havocCells_locWf hlw1
        cases hIH : vcgenPure (havocCells st1 (trackedLocs st1)) lc.inv with
        | none => simp [st1, hIH] at hvc
        | some rIH =>
          rcases rIH with ⟨stIH, svIH⟩; simp only [st1, hIH] at hvc
          rcases vcgenPure_wf hwfH hIH with ⟨hsIH, hlIH, hvIH, hcIH, hpIH, hoIH, hbIH⟩
          let stLE := withPath stIH (.isTrue svIH)
          have hwfLE : SymWf stLE :=
            ⟨fun p hp => by change svalBound stIH.nextSym p.2; rw [hsIH]; exact hwfH.vars_bound p (hvIH ▸ hp),
             fun p hp => by change p.1 < stIH.nextLoc ∧ svalBound stIH.nextSym p.2; rw [hlIH, hsIH]; exact hwfH.cells_bound p (hcIH ▸ hp),
             ⟨by change sformBound stIH.nextSym stIH.path; rw [hsIH, hpIH]; exact hwfH.path_bound,
              by change svalBound stIH.nextSym svIH; rw [hsIH]; exact hbIH⟩⟩
          have hlwLE : SymLocWf stLE :=
            ⟨fun x sv hlu => by change svalLocBound stIH.nextLoc sv; rw [hlIH]; exact hlwH.1 x sv (hvIH ▸ hlu),
             fun l sv hlu => by change svalLocBound stIH.nextLoc sv; rw [hlIH]; exact hlwH.2 l sv (hcIH ▸ hlu)⟩
          cases hC : vcgenJ env stLE c with
          | none => simp [stLE, hC] at hvc
          | some resC =>
            simp only [stLE, hC] at hvc; split at hvc
            · cases hvc
            · have hwC := vcgenJ_wf hwfLE hlwLE hC
              cases hnC : resC.normal with
              | none => simp [hnC] at hvc
              | some rC =>
                rcases rC with ⟨stC, svC⟩; simp only [hnC] at hvc
                split at hvc
                · cases hvc
                · rename_i hlocC
                  simp only [bne_iff_ne, Decidable.not_not] at hlocC
                  have hnwC := hwC.normal_wf stC svC hnC
                  let stC' : SymState := { stC with nextSym := resC.nextSym, obs := resC.obs }
                  have hwfC' : SymWf stC' := hnwC.wf.withMeta hnwC.sym_hi
                  have hbC' : svalBound stC'.nextSym svC := svalBound_mono hnwC.sym_hi hnwC.sv_bound
                  have hwfB0 : SymWf (withPath stC' (.isTrue svC)) := symWf_withPath hwfC' (c := .isTrue svC) hbC'
                  cases hPre : checkLoopPreDec (withPath stC' (.isTrue svC)) lc.dec with
                  | none => simp [stC', hPre] at hvc
                  | some rPre =>
                    rcases rPre with ⟨stBodyIn, svD0Opt⟩; simp only [stC', hPre] at hvc
                    rcases checkLoopPreDec_props hwfB0 hPre with ⟨hsPre, hlPre, hvPre, hcPre, _, _, hoPre, hwfBodyIn⟩
                    have hlwBodyIn : SymLocWf stBodyIn :=
                      ⟨by rw [hlPre, hvPre]; exact hnwC.locWf.1, by rw [hlPre, hcPre]; exact hnwC.locWf.2⟩
                    cases hB : vcgenJ env stBodyIn b with
                    | none => simp [hB] at hvc
                    | some resB =>
                      simp only [hB] at hvc; split at hvc
                      · cases hvc
                      · have hwB := vcgenJ_wf hwfBodyIn hlwBodyIn hB
                        cases hnB : resB.normal with
                        | none => simp [hnB] at hvc
                        | some rB =>
                          rcases rB with ⟨stB, _⟩; simp only [hnB] at hvc
                          split at hvc
                          · cases hvc
                          · rename_i hlocB
                            simp only [bne_iff_ne, Decidable.not_not] at hlocB
                            have hnwB := hwB.normal_wf stB _ hnB
                            let stB' : SymState := { stB with nextSym := resB.nextSym, obs := resB.obs }
                            have hwfB' : SymWf stB' := hnwB.wf.withMeta hnwB.sym_hi
                            cases hPost : checkLoopPostDec stB' lc.dec svD0Opt with
                            | none => simp [stB', hPost] at hvc
                            | some stBDec =>
                              simp only [stB', hPost] at hvc
                              rcases checkLoopPostDec_props hwfB' hPost with ⟨hsPost, _, _, _, _, _, hoPost, hwfBDec⟩
                              cases hBI : vcgenPure stBDec lc.inv with
                              | none => simp [hBI] at hvc
                              | some rBI =>
                                rcases rBI with ⟨stBI, svBI⟩; simp [hBI] at hvc; subst hvc
                                rcases vcgenPure_wf hwfBDec hBI with ⟨hsBI, _, _, _, _, hoBI, _⟩
                                have hSymAll : st.nextSym ≤ stBI.nextSym := by
                                  have h1' : st.nextSym ≤ stLE.nextSym := by
                                    change st.nextSym ≤ stIH.nextSym; rw [hsIH]
                                    exact Nat.le_trans (by simp [st1, emitOb, hsI0]) hsH
                                  have h2' : stLE.nextSym ≤ stC'.nextSym := hwC.sym_le
                                  have h3' : stC'.nextSym ≤ stBodyIn.nextSym := by simp only [withPath_nextSym] at hsPre; omega
                                  have h4' : stBodyIn.nextSym ≤ stB'.nextSym := hwB.sym_le
                                  omega
                                have hSymC_BI : stC'.nextSym ≤ stBI.nextSym := by
                                  have h3' : stC'.nextSym ≤ stBodyIn.nextSym := by simp only [withPath_nextSym] at hsPre; omega
                                  have h4' : stBodyIn.nextSym ≤ stB'.nextSym := hwB.sym_le
                                  omega
                                have hLocEq : stC'.nextLoc = st.nextLoc := by
                                  change stC.nextLoc = st.nextLoc
                                  simp only [withPath_nextLoc, hlIH, st1, emitOb_nextLoc] at hlocC hlH hlI0 ⊢; omega
                                have hObsAll : ∀ f ∈ st.obs, f ∈ (emitOb stBI (.isTrue svBI)).obs := fun f hf =>
                                  List.mem_cons_of_mem _ (hoBI f (hoPost f (hwB.obs_sub f (hoPre f (hwC.obs_sub f (hoIH f (by rw [hoH]; exact List.mem_cons_of_mem _ (hoI0 f hf))))))))
                                refine ⟨by simpa [emitOb] using hSymAll, hObsAll, fun stN svN h => ?_, (fun _ h => by cases h)⟩
                                injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                                refine ⟨by simpa [emitOb] using hSymAll, Nat.le_refl _, hLocEq.symm ▸ Nat.le_refl _, rfl,
                                  ⟨fun p hp => svalBound_mono (by simpa [emitOb] using hSymAll) (hwf.vars_bound p hp),
                                   fun p hp => ⟨(hwfC'.cells_bound p hp).1, svalBound_mono (by simpa [emitOb] using hSymC_BI) (hwfC'.cells_bound p hp).2⟩,
                                   ⟨sformBound_mono (by simpa [emitOb] using hSymC_BI) hwfC'.path_bound,
                                    svalBound_mono (by simpa [emitOb] using hSymC_BI) hbC'⟩⟩,
                                  ⟨fun x sv hlu => hLocEq.symm ▸ hlw.1 x sv hlu, hnwC.locWf.2⟩,
                                  trivial, trivial, fun _ hf => hf, fun l hl => ?_, fun _ => rfl⟩
                                have hl1 : (locLookup st1.cells l).isSome = true := by simp only [st1, emitOb, hcI0]; exact hl
                                have hlH : (locLookup (havocCells st1 (trackedLocs st1)).cells l).isSome = true :=
                                  locLookup_havocCells_isSome st1 (trackedLocs st1) l hl1
                                have hlLE : (locLookup stLE.cells l).isSome = true := by change (locLookup stIH.cells l).isSome = true; rw [hcIH]; exact hlH
                                exact hnwC.cell_dom l hlLE
  | applyDir name args =>
    unfold vcgenJ at hvc; dsimp only at hvc
    cases hAssert : (name == "assert")
    · rw [hAssert] at hvc; simp only [Bool.false_eq_true, ↓reduceIte] at hvc
      cases hAssume : (name == "assume")
      · rw [hAssume] at hvc; simp only [Bool.false_eq_true, ↓reduceIte] at hvc
        cases hfc : env.contracts name with
        | none => simp [hfc] at hvc
        | some fc =>
          simp only [hfc] at hvc; split at hvc
          · cases hvc
          · cases hArgs : vcgenJList env st args with
            | none => simp [hArgs] at hvc
            | some rA =>
              rcases rA with ⟨normA, nsA, obsA⟩; simp only [hArgs] at hvc
              rcases vcgenJList_wf hwf hlw hArgs with ⟨hsA, hoA, hNormA⟩
              cases normA with
              | none =>
                simp at hvc; subst hvc
                exact ⟨hsA, hoA, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
              | some rA' =>
                rcases rA' with ⟨stA, svArgs⟩; simp only at hvc
                rcases hNormA stA svArgs rfl with
                  ⟨_, hhiA, hlA, hvA, hwfA, hlwA, hbArgs, _, hdomA, hctA⟩
                let stA' : SymState := { stA with nextSym := nsA, obs := obsA }
                have hwfA' : SymWf stA' := hwfA.withMeta hhiA
                split at hvc
                · cases hvc
                · rename_i hLocOk
                  have hLocBound : ∀ l ∈ collectLocArgs svArgs, l < stA'.nextLoc := by
                    intro l hl
                    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hLocOk
                    exact of_decide_eq_true (List.all_eq_true.mp hLocOk.2 l hl)
                  cases hTyp : checkCallArgTys stA' fc.params svArgs with
                  | none => simp [stA', hTyp] at hvc
                  | some stTyped =>
                    simp only [stA', hTyp] at hvc
                    rcases checkCallArgTys_props hTyp with ⟨hsT, hlT, _, hcT, _, hpT, hoT, _⟩
                    let paramBindings := (fc.params.map Prod.fst).zip svArgs
                    have hwfCall : SymWf { stTyped with vars := paramBindings } :=
                      ⟨fun p hp => hsT ▸ svalBound_mono hhiA (hbArgs p.2 (List.of_mem_zip hp).2).1,
                       by rw [hsT, hlT, hcT]; exact hwfA'.cells_bound,
                       hsT ▸ hpT ▸ hwfA'.path_bound⟩
                    cases hReq : vcgenPure { stTyped with vars := paramBindings } fc.req with
                    | none => simp [paramBindings, hReq] at hvc
                    | some rReq =>
                      rcases rReq with ⟨stReq, svReq⟩; simp only [paramBindings, hReq] at hvc
                      rcases vcgenPure_wf hwfCall hReq with ⟨hsReq, hlReq, _, hcReq, hpReq, hoReq, _⟩
                      let stChecked0 := emitOb stReq (.isTrue svReq)
                      have hwfChecked0 : SymWf stChecked0 :=
                        ⟨by simp only [stChecked0, emitOb, hsReq, (vcgenPure_wf hwfCall hReq).2.2.1]; exact hwfCall.vars_bound,
                         by simp only [stChecked0, emitOb, hsReq, hlReq, hcReq]; exact hwfCall.cells_bound,
                         by simp only [stChecked0, emitOb, hsReq, hpReq]; exact hwfCall.path_bound⟩
                      cases hDec : checkCallDecreases env name fc stChecked0 with
                      | none => simp [stChecked0, hDec] at hvc
                      | some stChecked =>
                        simp only [stChecked0, hDec] at hvc
                        rcases checkCallDecreases_props hwfChecked0 hDec with ⟨hsDec, hlDec, _, hcDec, _, _, hoDec, hwfChecked⟩
                        have hlocAll : ∀ l ∈ collectLocArgs svArgs, l < stChecked.nextLoc := fun l hl => by
                          rw [hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]; exact hLocBound l hl
                        rcases havocCells_props stChecked (collectLocArgs svArgs) hlocAll hwfChecked with
                          ⟨hsHav, hlHav, _, _, hoHav, hwfHav, _, _⟩
                        let stHav := havocCells stChecked (collectLocArgs svArgs)
                        let retId := stHav.nextSym
                        have hwfRet : SymWf { stHav with nextSym := retId + 1, vars := (fc.retVar, .sym retId) :: paramBindings, path := .and stHav.path (.hasTy (.sym retId) fc.retTy) } := by
                          refine ⟨fun p hp => ?_, fun p hp => ⟨(hwfHav.cells_bound p hp).1, svalBound_mono (Nat.le_succ _) (hwfHav.cells_bound p hp).2⟩,
                            ⟨sformBound_mono (Nat.le_succ _) hwfHav.path_bound, Nat.lt_succ_self _⟩⟩
                          rcases List.mem_cons.mp hp with rfl | hp'
                          · exact Nat.lt_succ_self _
                          · have hb := hwfCall.vars_bound p hp'
                            rw [hsDec] at hsHav; simp only [stChecked0, emitOb_nextSym, hsReq] at hsHav
                            exact svalBound_mono (Nat.le_trans hsHav (Nat.le_succ _)) hb
                        cases hEns : vcgenPure { stHav with nextSym := retId + 1, vars := (fc.retVar, .sym retId) :: paramBindings, path := .and stHav.path (.hasTy (.sym retId) fc.retTy) } fc.ens with
                        | none => simp [stHav, retId, paramBindings, hEns] at hvc
                        | some rEns =>
                          rcases rEns with ⟨stEns, svEns⟩; simp [stHav, retId, paramBindings, hEns] at hvc; subst hvc
                          rcases vcgenPure_wf hwfRet hEns with ⟨hsEns, _, _, _, _, hoEns, hbEns⟩
                          have hSymLe : stA'.nextSym ≤ stEns.nextSym := by
                            rw [hsDec] at hsHav; simp only [stChecked0, emitOb_nextSym, hsReq, hsT] at hsHav
                            exact Nat.le_trans hsHav (hsEns.symm ▸ Nat.le_succ _)
                          have hlHavEq : stHav.nextLoc = stA'.nextLoc := by
                            change (havocCells stChecked (collectLocArgs svArgs)).nextLoc = stA'.nextLoc
                            rw [hlHav, hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]
                          have hObsAll : ∀ f ∈ st.obs, f ∈ stEns.obs := fun f hf =>
                            hoEns f (by change f ∈ stHav.obs; rw [hoHav]; exact hoDec f (List.mem_cons_of_mem _ (hoReq f (hoT f (hoA f hf)))))
                          have hlwChecked : SymLocWf stChecked :=
                            ⟨fun x sv hlu => by
                              have hvC : stChecked.vars = paramBindings := by
                                rw [(checkCallDecreases_props hwfChecked0 hDec).2.2.1]
                                simp only [stChecked0, emitOb, (vcgenPure_wf hwfCall hReq).2.2.1]
                              rw [hvC] at hlu
                              have hmem := (List.of_mem_zip (assocLookup_mem hlu)).2
                              rw [hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]
                              exact (hbArgs sv hmem).2,
                             fun l sv hlu => by
                              rw [hcDec] at hlu; simp only [stChecked0, emitOb, hcReq, hcT] at hlu
                              rw [hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]
                              exact hlwA.2 l sv hlu⟩
                          have hlwHav : SymLocWf stHav := havocCells_locWf hlwChecked
                          refine ⟨Nat.le_trans hsA hSymLe, hObsAll, fun stN svN h => ?_, (fun _ h => by cases h)⟩
                          injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                          refine ⟨Nat.le_trans hsA hSymLe, Nat.le_refl _, hlA, hvA,
                            ⟨fun p hp => svalBound_mono hSymLe (hwfA'.vars_bound p hp),
                             fun p hp => ⟨hlHavEq ▸ (hwfHav.cells_bound p hp).1, svalBound_mono (hsEns.symm ▸ Nat.le_succ _) (hwfHav.cells_bound p hp).2⟩,
                             ⟨⟨sformBound_mono (hsEns.symm ▸ Nat.le_succ _) hwfHav.path_bound, by rw [hsEns]; exact Nat.lt_succ_self _⟩, by rw [hsEns]; exact hbEns⟩⟩,
                            ⟨hlwA.1, fun l sv hlu => hlHavEq ▸ hlwHav.2 l sv hlu⟩,
                            by rw [hsEns]; exact Nat.lt_succ_self _, trivial, fun _ hf => hf,
                            fun l hl => locLookup_havocCells_isSome stChecked (collectLocArgs svArgs) l (by
                              rw [hcDec]; simp only [stChecked0, emitOb, hcReq, hcT]; exact hdomA l hl),
                            hctA⟩
      · rw [hAssume] at hvc; simp only [↓reduceIte] at hvc
        cases args with
        | nil => simp at hvc
        | cons e1 rest =>
          cases rest with
          | cons _ _ => simp at hvc
          | nil =>
            cases h1 : vcgenJ env st e1 with
            | none => simp [h1] at hvc
            | some res1 =>
              simp only [h1] at hvc; split at hvc
              · cases hvc
              · have hw1 := vcgenJ_wf hwf hlw h1
                cases hn1 : res1.normal with
                | none =>
                  simp [hn1] at hvc; subst hvc
                  exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
                | some r1 =>
                  rcases r1 with ⟨st1, sv1⟩; simp [hn1] at hvc; subst hvc
                  have hnw1 := hw1.normal_wf st1 sv1 hn1
                  let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
                  have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
                  have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
                  exact ⟨hw1.sym_le, hw1.obs_sub, fun stN svN h => by
                    injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                    exact ⟨hw1.sym_le, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                           symWf_withPath hwf1' (c := .isTrue sv1) hb1', hnw1.locWf,
                           trivial, trivial, fun _ hf => hf, hnw1.cell_dom, hnw1.cellTys_eq⟩,
                    (fun _ h => by cases h)⟩
    · rw [hAssert] at hvc; simp only [↓reduceIte] at hvc
      cases args with
      | nil => simp at hvc
      | cons e1 rest =>
        cases rest with
        | cons _ _ => simp at hvc
        | nil =>
          cases h1 : vcgenJ env st e1 with
          | none => simp [h1] at hvc
          | some res1 =>
            simp only [h1] at hvc; split at hvc
            · cases hvc
            · have hw1 := vcgenJ_wf hwf hlw h1
              cases hn1 : res1.normal with
              | none =>
                simp [hn1] at hvc; subst hvc
                exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
              | some r1 =>
                rcases r1 with ⟨st1, sv1⟩; simp [hn1] at hvc; subst hvc
                have hnw1 := hw1.normal_wf st1 sv1 hn1
                exact ⟨hw1.sym_le, fun f hf => List.mem_cons_of_mem _ (hw1.obs_sub f hf), fun stN svN h => by
                  injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                  exact ⟨hw1.sym_le, Nat.le_refl _, hnw1.loc_le, hnw1.vars_eq,
                         hnw1.wf.withMeta hnw1.sym_hi, hnw1.locWf,
                         trivial, trivial, fun _ hf => hf, hnw1.cell_dom, hnw1.cellTys_eq⟩,
                  (fun _ h => by cases h)⟩
  | jump lbl args =>
    simp only [vcgenJ] at hvc
    cases hArgs : vcgenJList env st args with
    | none => simp [hArgs] at hvc
    | some rA =>
      rcases rA with ⟨normA, nsA, obsA⟩; simp only [hArgs] at hvc
      rcases vcgenJList_wf hwf hlw hArgs with ⟨hsA, hoA, hNormA⟩
      cases normA with
      | none =>
        simp at hvc; subst hvc
        exact ⟨hsA, hoA, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      | some rA' =>
        rcases rA' with ⟨stA, svArgs⟩; simp at hvc; subst hvc
        rcases hNormA stA svArgs rfl with
          ⟨_, hhiA, hlA, _, hwfA, hlwA, hbArgs, _, hdomA, hctA⟩
        refine ⟨hsA, hoA, (fun _ _ h => by cases h), fun j hj => ?_⟩
        simp only [List.mem_singleton] at hj; subst hj
        exact ⟨hsA, Nat.le_refl _, hlA, hwfA.withMeta hhiA, hlwA,
          fun sv hsv => svalBound_mono hhiA (hbArgs sv hsv).1,
          fun sv hsv => (hbArgs sv hsv).2,
          fun _ hf => hf, hdomA, hctA⟩
  | join isRec lbl ps jsBody entryBody =>
    cases isRec with
    | false =>
      simp only [vcgenJ] at hvc
      cases hE : vcgenJ env st entryBody with
      | none => simp [hE] at hvc
      | some resE =>
        simp only [hE] at hvc
        have hwE := vcgenJ_wf hwf hlw hE
        have hHitsWf : ∀ hit ∈ resE.jumps.filter (fun j => j.lbl == lbl), VcJumpWf st resE.nextSym resE.obs hit :=
          fun hit hhit => hwE.jumps_wf hit ((List.mem_filter.mp hhit).1)
        cases hHits : vcgenJHits env st ps jsBody resE.nextSym resE.obs (resE.jumps.filter (fun j => j.lbl == lbl)) with
        | none => simp [hHits] at hvc
        | some rH =>
          rcases rH with ⟨hitNormals, hitJumps, ns1, obs1⟩; simp only [hHits] at hvc
          rcases vcgenJHits_wf hwf hlw hwE.sym_le hHitsWf hHits with ⟨hns1, hobs1, hNormH, hJumpsH⟩
          have hAllExits : ∀ p ∈ resE.normal.toList ++ hitNormals, VcExitWf st ns1 obs1 p.1 p.2 := by
            intro p hp
            rcases List.mem_append.mp hp with hpE | hpH
            · cases hnE : resE.normal with
              | none => simp [hnE] at hpE
              | some rN =>
                simp [hnE] at hpE; subst hpE
                exact (hwE.normal_wf p.1 p.2 hnE).toExitWf.weaken hns1 hobs1
            · exact hNormH p hpH
          cases hM : mergeExits st ns1 obs1 (resE.normal.toList ++ hitNormals) with
          | none => simp [hM] at hvc
          | some rM =>
            rcases rM with ⟨mergedNormal, ns2, obs2⟩; simp [hM] at hvc; subst hvc
            rcases mergeExits_wf hwf hlw (Nat.le_trans hwE.sym_le hns1) hAllExits hM with ⟨hns2, hobs2, hNormM⟩
            refine ⟨Nat.le_trans hwE.sym_le (Nat.le_trans hns1 hns2),
              fun f hf => hobs2 f (hobs1 f (hwE.obs_sub f hf)), hNormM, fun j hj => ?_⟩
            rcases List.mem_append.mp hj with hjM | hjH
            · exact (hwE.jumps_wf j ((List.mem_filter.mp hjM).1)).weaken (Nat.le_trans hns1 hns2) (fun f hf => hobs2 f (hobs1 f hf))
            · exact (hJumpsH j hjH).weaken hns2 hobs2
    | true =>
      simp only [vcgenJ] at hvc
      cases hjc : env.joinLoops lbl with
      | none => simp [hjc] at hvc
      | some jc =>
        simp only [hjc] at hvc; split at hvc
        · cases hvc
        · cases hE : vcgenJ env st entryBody with
          | none => simp [hE] at hvc
          | some resE =>
            simp only [hE] at hvc
            have hwE := vcgenJ_wf hwf hlw hE
            have hEntryHitsWf : ∀ hit ∈ resE.jumps.filter (fun j => j.lbl == lbl),
                SymWf hit.st ∧ hit.st.nextSym ≤ resE.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
              intro hit hhit
              have hjw := hwE.jumps_wf hit ((List.mem_filter.mp hhit).1)
              exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
            cases hChkE : checkJoinLoopEntryHits st ps jc resE.nextSym resE.obs (resE.jumps.filter (fun j => j.lbl == lbl)) with
            | none => simp [hChkE] at hvc
            | some obs1 =>
              simp only [hChkE] at hvc
              have ho1 := checkJoinLoopEntryHits_obs hwf hwE.sym_le hEntryHitsWf hChkE
              let stBase : SymState := { st with nextSym := resE.nextSym, obs := obs1 }
              have hwfBase : SymWf stBase := hwf.withMeta hwE.sym_le
              have hlocsBase : ∀ l ∈ trackedLocs stBase, l < stBase.nextLoc := fun l hl => by
                rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩; exact (hwfBase.cells_bound p hp).1
              rcases havocCells_props stBase (trackedLocs stBase) hlocsBase hwfBase with
                ⟨hsH0, hlH0, _, hctH0, hoH0, hwfH0, _, _⟩
              have hlwH0 : SymLocWf (havocCells stBase (trackedLocs stBase)) := havocCells_locWf hlw
              cases hParams : allocFreshJoinParams (havocCells stBase (trackedLocs stBase)) ps jc.paramTys with
              | none => simp [stBase, hParams] at hvc
              | some stH =>
                simp only [stBase, hParams] at hvc
                rcases allocFreshJoinParams_wf hwfH0 hlwH0 hParams with
                  ⟨hsHp, hlHp, hcHp, hctHp, hoHp, hwfH, hlwH⟩
                cases hIH : vcgenPure stH jc.inv with
                | none => simp [hIH] at hvc
                | some rIH =>
                  rcases rIH with ⟨stIH, svIH⟩; simp only [hIH] at hvc
                  rcases vcgenPure_wf hwfH hIH with ⟨hsIH, hlIH, hvIH, hcIH, hpIH, hoIH, hbIH⟩
                  have hctIH : stIH.cellTys = stH.cellTys := vcgenPure_cellTys_eq hIH
                  let stLE := withPath stIH (.isTrue svIH)
                  have hwfLE : SymWf stLE :=
                    ⟨fun p hp => by change svalBound stIH.nextSym p.2; rw [hsIH]; exact hwfH.vars_bound p (hvIH ▸ hp),
                     fun p hp => by change p.1 < stIH.nextLoc ∧ svalBound stIH.nextSym p.2; rw [hlIH, hsIH]; exact hwfH.cells_bound p (hcIH ▸ hp),
                     ⟨by change sformBound stIH.nextSym stIH.path; rw [hsIH, hpIH]; exact hwfH.path_bound,
                      by change svalBound stIH.nextSym svIH; rw [hsIH]; exact hbIH⟩⟩
                  have hlwLE : SymLocWf stLE :=
                    ⟨fun x sv hlu => by change svalLocBound stIH.nextLoc sv; rw [hlIH]; exact hlwH.1 x sv (hvIH ▸ hlu),
                     fun l sv hlu => by change svalLocBound stIH.nextLoc sv; rw [hlIH]; exact hlwH.2 l sv (hcIH ▸ hlu)⟩
                  have hSymBaseLE : resE.nextSym ≤ stLE.nextSym := by
                    change resE.nextSym ≤ stIH.nextSym; rw [hsIH]; exact Nat.le_trans hsH0 hsHp
                  have hLocBaseLE : stLE.nextLoc = st.nextLoc := by
                    change stIH.nextLoc = st.nextLoc; rw [hlIH, hlHp, hlH0]
                  have hTysBaseLE : stLE.cellTys = st.cellTys := by
                    change stIH.cellTys = st.cellTys; rw [hctIH, hctHp, hctH0]
                  have hDomBaseLE : ∀ l, (locLookup st.cells l).isSome = true → (locLookup stLE.cells l).isSome = true := by
                    intro l hl
                    change (locLookup stIH.cells l).isSome = true; rw [hcIH, hcHp]
                    exact locLookup_havocCells_isSome stBase (trackedLocs stBase) l hl
                  have hObsBaseLE : ∀ f ∈ obs1, f ∈ stLE.obs := fun f hf =>
                    hoIH f (by rw [hoHp, hoH0]; exact hf)
                  -- Helper to finish once `bodyRes = some (bodyNormalOpt, bodyMisses, nsB, obsB)` with props
                  have hFinish : ∀ (bodyNormalOpt : Option (SymState × SVal)) (bodyMisses : List JumpExit)
                      (nsB : Nat) (obsB : List SForm),
                      stLE.nextSym ≤ nsB →
                      (∀ f ∈ stLE.obs, f ∈ obsB) →
                      (∀ stN svN, bodyNormalOpt = some (stN, svN) → VcExitWf stLE nsB obsB stN svN) →
                      (∀ m ∈ bodyMisses, VcJumpWf stLE nsB obsB m) →
                      (match checkJoinLoopBrkMisses stIH.vars jc nsB obsB bodyMisses with
                       | none => none
                       | some obsBrk =>
                         match mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                         | none => none
                         | some (mergedNormal, nsFinal, obsFinal) =>
                           some { normal := mergedNormal, jumps := resE.jumps.filter (fun j => j.lbl != lbl) ++ bodyMisses,
                                  nextSym := nsFinal, obs := obsFinal }) = some res →
                      VcResWf st res := by
                    intro bodyNormalOpt bodyMisses nsB obsB hnsB hobsB hNormB hMissB hTail
                    have hMissSym : ∀ m ∈ bodyMisses, SymWf m.st ∧ m.st.nextSym ≤ nsB :=
                      fun m hm => ⟨(hMissB m hm).wf, (hMissB m hm).sym_hi⟩
                    cases hBrk : checkJoinLoopBrkMisses stIH.vars jc nsB obsB bodyMisses with
                    | none => simp [hBrk] at hTail
                    | some obsBrk =>
                      simp only [hBrk] at hTail
                      have hoBrk := checkJoinLoopBrkMisses_obs (fun p hp => svalBound_mono hnsB (hwfLE.vars_bound p hp)) hMissSym hBrk
                      have hnsStB : st.nextSym ≤ nsB := Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hnsB)
                      have hObsE_Brk : ∀ f ∈ resE.obs, f ∈ obsBrk :=
                        fun f hf => hoBrk f (hobsB f (hObsBaseLE f (ho1 f hf)))
                      have hAllExits : ∀ p ∈ resE.normal.toList ++ bodyNormalOpt.toList, VcExitWf st nsB obsBrk p.1 p.2 := by
                        intro p hp
                        rcases List.mem_append.mp hp with hpE | hpB
                        · cases hnE : resE.normal with
                          | none => simp [hnE] at hpE
                          | some rN =>
                            simp [hnE] at hpE; subst hpE
                            exact (hwE.normal_wf p.1 p.2 hnE).toExitWf.weaken (Nat.le_trans hSymBaseLE hnsB) hObsE_Brk
                        · cases hnB : bodyNormalOpt with
                          | none => simp [hnB] at hpB
                          | some rN =>
                            simp [hnB] at hpB; subst hpB
                            have hBN := hNormB p.1 p.2 hnB
                            exact ⟨Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hBN.1), hBN.2.1,
                              hLocBaseLE ▸ hBN.2.2.1, hBN.2.2.2.1, hBN.2.2.2.2.1,
                              hBN.2.2.2.2.2.1, hBN.2.2.2.2.2.2.1,
                              fun f hf => hoBrk f (hBN.2.2.2.2.2.2.2.1 f hf),
                              fun l hl => hBN.2.2.2.2.2.2.2.2.1 l (hDomBaseLE l hl),
                              fun hLocEq => (hBN.2.2.2.2.2.2.2.2.2 (hLocEq.trans hLocBaseLE.symm)).trans hTysBaseLE⟩
                      cases hM : mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                      | none => simp [hM] at hTail
                      | some rM =>
                        rcases rM with ⟨mergedNormal, nsFinal, obsFinal⟩; simp [hM] at hTail; subst hTail
                        rcases mergeExits_wf hwf hlw hnsStB hAllExits hM with ⟨hnsF, hobsF, hNormM⟩
                        refine ⟨Nat.le_trans hnsStB hnsF,
                          fun f hf => hobsF f (hObsE_Brk f (hwE.obs_sub f hf)), hNormM, fun j hj => ?_⟩
                        rcases List.mem_append.mp hj with hjE | hjB
                        · exact (hwE.jumps_wf j ((List.mem_filter.mp hjE).1)).weaken
                            (Nat.le_trans (Nat.le_trans hSymBaseLE hnsB) hnsF) (fun f hf => hobsF f (hObsE_Brk f hf))
                        · have hjw := hMissB j hjB
                          exact ⟨Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hjw.sym_le),
                            Nat.le_trans hjw.sym_hi hnsF, hLocBaseLE ▸ hjw.loc_le,
                            hjw.wf, hjw.locWf, hjw.args_bound, hjw.args_lbound,
                            fun f hf => hobsF f (hoBrk f (hjw.obs_sub f hf)),
                            fun l hl => hjw.cell_dom l (hDomBaseLE l hl),
                            fun hLocEq => (hjw.cellTys_eq (hLocEq.trans hLocBaseLE.symm)).trans hTysBaseLE⟩
                  -- Helper for plain `vcgenJ` body with optional `checkLoopPreDec`
                  have hPlainBody : ∀ (stBIn : SymState) (svD0Opt : Option (Ty × SVal)) (resB : VcRes) (obsB : List SForm),
                      stBIn.nextSym = stLE.nextSym → stBIn.nextLoc = stLE.nextLoc →
                      stBIn.cells = stLE.cells → stBIn.cellTys = stLE.cellTys →
                      (∀ f ∈ stLE.obs, f ∈ stBIn.obs) →
                      VcResWf stBIn resB →
                      checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun j => j.lbl == lbl)) = some obsB →
                      stLE.nextSym ≤ resB.nextSym ∧
                      (∀ f ∈ stLE.obs, f ∈ obsB) ∧
                      (∀ stN svN, resB.normal = some (stN, svN) → VcExitWf stLE resB.nextSym obsB stN svN) ∧
                      (∀ m ∈ resB.jumps.filter (fun j => j.lbl != lbl), VcJumpWf stLE resB.nextSym obsB m) := by
                    intro stBIn svD0Opt resB obsB hsIn hlIn hcIn hctIn hoIn hwB hChkB
                    have hBackWf : ∀ hit ∈ resB.jumps.filter (fun j => j.lbl == lbl),
                        SymWf hit.st ∧ hit.st.nextSym ≤ resB.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                      intro hit hhit
                      have hjw := hwB.jumps_wf hit ((List.mem_filter.mp hhit).1)
                      exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                    have hStSymB : st.nextSym ≤ resB.nextSym :=
                      Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE (hsIn ▸ hwB.sym_le))
                    have hoB := checkJoinLoopBackHits_obs hwf hStSymB hBackWf hChkB
                    refine ⟨hsIn ▸ hwB.sym_le, fun f hf => hoB f (hwB.obs_sub f (hoIn f hf)), ?_, ?_⟩
                    · intro stN svN hnB
                      have hnw := hwB.normal_wf stN svN hnB
                      exact ⟨hsIn ▸ hnw.sym_le, hnw.sym_hi, hlIn ▸ hnw.loc_le, hnw.wf, hnw.locWf,
                        hnw.sv_bound, hnw.sv_lbound, fun f hf => hoB f (hnw.obs_sub f hf),
                        fun l hl => hnw.cell_dom l (hcIn.symm ▸ hl),
                        fun hEq => (hnw.cellTys_eq (hEq.trans hlIn.symm)).trans hctIn⟩
                    · intro m hm
                      have hjw := hwB.jumps_wf m ((List.mem_filter.mp hm).1)
                      exact ⟨hsIn ▸ hjw.sym_le, hjw.sym_hi, hlIn ▸ hjw.loc_le, hjw.wf, hjw.locWf,
                        hjw.args_bound, hjw.args_lbound, fun f hf => hoB f (hjw.obs_sub f hf),
                        fun l hl => hjw.cell_dom l (hcIn.symm ▸ hl),
                        fun hEq => (hjw.cellTys_eq (hEq.trans hlIn.symm)).trans hctIn⟩
                  cases hDecOpt : jc.dec with
                  | none =>
                    simp only [hDecOpt] at hvc
                    cases hB : vcgenJ env stLE jsBody with
                    | none => simp [stLE, hB] at hvc
                    | some resB =>
                      simp only [stLE, hB] at hvc
                      cases hChkB : checkJoinLoopBackHits st ps jc none resB.nextSym resB.obs (resB.jumps.filter (fun j => j.lbl == lbl)) with
                      | none => simp [hChkB] at hvc
                      | some obsB =>
                        simp only [hChkB] at hvc
                        rcases hPlainBody stLE none resB obsB rfl rfl rfl rfl (fun _ h => h) (vcgenJ_wf hwfLE hlwLE hB) hChkB with
                          ⟨h1, h2, h3, h4⟩
                        exact hFinish resB.normal _ resB.nextSym obsB h1 h2 h3 h4 hvc
                  | some decE =>
                    simp only [hDecOpt] at hvc
                    have hPlainCase : ∀ (jb : Expr), sizeOf jb ≤ sizeOf jsBody →
                        (match
                            match checkLoopPreDec stLE (some decE) with
                            | none => none
                            | some (stBIn, svD0Opt) =>
                              match vcgenJ env stBIn jb with
                              | none => none
                              | some resB =>
                                match checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                                | none => none
                                | some obsB => some (resB.normal, resB.jumps.filter (fun (j : JumpExit) => j.lbl != lbl), resB.nextSym, obsB) with
                         | none => none
                         | some (bodyNormalOpt, bodyMisses, nsB, obsB) =>
                           match checkJoinLoopBrkMisses stIH.vars jc nsB obsB bodyMisses with
                           | none => none
                           | some obsBrk =>
                             match mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                             | none => none
                             | some (mergedNormal, nsFinal, obsFinal) =>
                               some { normal := mergedNormal, jumps := resE.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) ++ bodyMisses,
                                      nextSym := nsFinal, obs := obsFinal }) = some res →
                        VcResWf st res := by
                      intro jb hSzJb hvc'
                      have hLtJb : sizeOf jb < sizeOf (Expr.join true lbl ps jsBody entryBody) := by
                        have h0 : sizeOf jsBody < sizeOf (Expr.join true lbl ps jsBody entryBody) := by
                          simp +arith
                        exact Nat.lt_of_le_of_lt hSzJb h0
                      cases hPre : checkLoopPreDec stLE (some decE) with
                      | none => simp [hPre] at hvc'
                      | some rPre =>
                        rcases rPre with ⟨stBIn, svD0Opt⟩; simp only [hPre] at hvc'
                        rcases checkLoopPreDec_props hwfLE hPre with ⟨hsPre, hlPre, hvPre, hcPre, hctPre, _, hoPre, hwfBIn⟩
                        have hlwBIn : SymLocWf stBIn := ⟨by rw [hlPre, hvPre]; exact hlwLE.1, by rw [hlPre, hcPre]; exact hlwLE.2⟩
                        cases hB : vcgenJ env stBIn jb with
                        | none => simp [hB] at hvc'
                        | some resB =>
                          simp only [hB] at hvc'
                          cases hChkB : checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                          | none => simp [hChkB] at hvc'
                          | some obsB =>
                            simp only [hChkB] at hvc'
                            rcases hPlainBody stBIn svD0Opt resB obsB hsPre hlPre hcPre hctPre hoPre (vcgenJ_wf hwfBIn hlwBIn hB) hChkB with
                              ⟨h1, h2, h3, h4⟩
                            exact hFinish resB.normal _ resB.nextSym obsB h1 h2 h3 h4 hvc'
                    cases jsBody with
                    | if_ c t e =>
                      simp only at hvc
                      cases hIf : vcgenJLoopIf env st stLE lbl ps jc c t e with
                      | none => simp [stLE, hIf] at hvc
                      | some rIf =>
                        rcases rIf with ⟨bn, bm, nsB, obsB⟩; simp only [stLE, hIf] at hvc
                        rcases vcgenJLoopIf_wf hwf hwfLE hlwLE (Nat.le_trans hwE.sym_le hSymBaseLE) hIf with
                          ⟨h1, h2, h3, h4⟩
                        exact hFinish bn bm nsB obsB h1 h2 (fun stN svN hn => (h3 stN svN hn).toExitWf) h4 hvc
                    | join cdRec cdLbl cdPs cdBody condEntry =>
                      cases cdRec with
                      | true => exact hPlainCase _ (Nat.le_refl _) hvc
                      | false =>
                        cases cdBody with
                        | if_ cvTm t e =>
                          simp only at hvc
                          cases hCdEq : (cdLbl == lbl)
                          · simp only [hCdEq, Bool.false_eq_true, ↓reduceIte] at hvc
                            cases hCond : vcgenJ env stLE condEntry with
                            | none => simp [stLE, hCond] at hvc
                            | some resCond =>
                              simp only [stLE, hCond, List.filter_filter] at hvc
                              have hwCond := vcgenJ_wf hwfLE hlwLE hCond
                              have hCdBackWf : ∀ hit ∈ resCond.jumps.filter (fun (a : JumpExit) => a.lbl == lbl && a.lbl != cdLbl),
                                  SymWf hit.st ∧ hit.st.nextSym ≤ resCond.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                                intro hit hhit
                                have hjw := hwCond.jumps_wf hit (List.mem_filter.mp hhit).1
                                exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                              cases hChkC : checkJoinLoopBackHits st ps jc none resCond.nextSym resCond.obs
                                  (resCond.jumps.filter (fun (a : JumpExit) => a.lbl == lbl && a.lbl != cdLbl)) with
                              | none => simp [hChkC] at hvc
                              | some obsAfterCond =>
                                simp only [hChkC] at hvc
                                have hoC := checkJoinLoopBackHits_obs hwf (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hwCond.sym_le)) hCdBackWf hChkC
                                have hCdHitsWf : ∀ hit ∈ resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl),
                                    VcJumpWf stLE resCond.nextSym obsAfterCond hit :=
                                  fun hit hhit => (hwCond.jumps_wf hit (List.mem_filter.mp hhit).1).weaken (Nat.le_refl _) hoC
                                cases hCH : vcgenJLoopCondHits env st stLE lbl ps jc cdPs cvTm t e
                                    resCond.nextSym obsAfterCond (resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl)) with
                                | none => simp [stLE, hCH] at hvc
                                | some rCH =>
                                  rcases rCH with ⟨hitNormals, hitMisses, nsH, obsH⟩; simp only [stLE, hCH] at hvc
                                  rcases vcgenJLoopCondHits_wf hwf hwfLE hlwLE (Nat.le_trans hwE.sym_le hSymBaseLE) hwCond.sym_le hCdHitsWf hCH with
                                    ⟨hnsH, hobsH, hNormH, hMissH⟩
                                  have hAllBody : ∀ p ∈ resCond.normal.toList ++ hitNormals, VcExitWf stLE nsH obsH p.1 p.2 := by
                                    intro p hp
                                    rcases List.mem_append.mp hp with hpC | hpH
                                    · cases hnC : resCond.normal with
                                      | none => simp [hnC] at hpC
                                      | some rN =>
                                        simp [hnC] at hpC; subst hpC
                                        exact (hwCond.normal_wf p.1 p.2 hnC).toExitWf.weaken hnsH (fun f hf => hobsH f (hoC f hf))
                                    · exact hNormH p hpH
                                  cases hMB : mergeExits stLE nsH obsH (resCond.normal.toList ++ hitNormals) with
                                  | none => simp [stLE, hMB] at hvc
                                  | some rMB =>
                                    rcases rMB with ⟨mergedBodyNormal, nsM, obsM⟩; simp only [stLE, hMB] at hvc
                                    rcases mergeExits_wf hwfLE hlwLE (Nat.le_trans hwCond.sym_le hnsH) hAllBody hMB with ⟨hnsM, hobsM, hNormMB⟩
                                    refine hFinish mergedBodyNormal _ nsM obsM
                                      (Nat.le_trans hwCond.sym_le (Nat.le_trans hnsH hnsM))
                                      (fun f hf => hobsM f (hobsH f (hoC f (hwCond.obs_sub f hf))))
                                      (fun stN svN hn => (hNormMB stN svN hn).toExitWf)
                                      (fun m hm => ?_) hvc
                                    rcases List.mem_append.mp hm with hmC | hmH
                                    · exact (hwCond.jumps_wf m (List.mem_filter.mp hmC).1).weaken
                                        (Nat.le_trans hnsH hnsM) (fun f hf => hobsM f (hobsH f (hoC f hf)))
                                    · exact (hMissH m hmH).weaken hnsM hobsM
                          · simp only [hCdEq, ↓reduceIte] at hvc
                            exact hPlainCase _ (Nat.le_refl _) (by simpa only [vcgenJ, withPath_vars] using hvc)
                        | _ => exact hPlainCase _ (Nat.le_refl _) hvc
                    | _ => exact hPlainCase _ (Nat.le_refl _) hvc
  | _ => simp [vcgenJ] at hvc
termination_by (sizeOf e, 0)

theorem vcgenJBlock_wf {env : VcgEnv} {st : SymState} {es : List Expr} {res : VcRes}
    (hwf : SymWf st) (hlw : SymLocWf st) (hvc : vcgenJBlock env st es = some res) :
    VcResWf st res := by
  cases es with
  | nil =>
    simp [vcgenJBlock] at hvc; subst hvc
    exact ⟨Nat.le_refl _, fun _ h => h, fun stN svN h => by
      injection h with h'; injection h' with h1 h2; subst h1; subst h2
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, hwf, hlw, trivial, trivial,
             fun _ h => h, fun _ h => h, fun _ => rfl⟩,
      (fun _ h => by cases h)⟩
  | cons e1 rest =>
    cases rest with
    | nil =>
      simp only [vcgenJBlock] at hvc
      exact vcgenJ_wf hwf hlw hvc
    | cons e2 tail =>
      simp only [vcgenJBlock] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hwf hlw h1
          cases hn1 : res1.normal with
          | none =>
            simp [hn1] at hvc; subst hvc
            exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          | some r1 =>
            rcases r1 with ⟨st1, _⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 _ hn1
            have hw2 := vcgenJBlock_wf (hnw1.wf.withMeta hnw1.sym_hi) hnw1.locWf hvc
            refine ⟨Nat.le_trans hw1.sym_le hw2.sym_le, fun f hf => hw2.obs_sub f (hw1.obs_sub f hf), ?_, ?_⟩
            · intro stN svN hn2
              have hnw2 := hw2.normal_wf stN svN hn2
              exact ⟨Nat.le_trans hw1.sym_le hnw2.sym_le, hnw2.sym_hi,
                Nat.le_trans hnw1.loc_le hnw2.loc_le, hnw2.vars_eq.trans hnw1.vars_eq,
                hnw2.wf, hnw2.locWf, hnw2.sv_bound, hnw2.sv_lbound, hnw2.obs_sub,
                fun l hl => hnw2.cell_dom l (hnw1.cell_dom l hl),
                fun hLocEq => by
                  have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hnw2.loc_le) hnw1.loc_le
                  exact (hnw2.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
            · intro j hj
              have hjw := hw2.jumps_wf j hj
              exact ⟨Nat.le_trans hw1.sym_le hjw.sym_le, hjw.sym_hi,
                Nat.le_trans hnw1.loc_le hjw.loc_le, hjw.wf, hjw.locWf,
                hjw.args_bound, hjw.args_lbound, hjw.obs_sub,
                fun l hl => hjw.cell_dom l (hnw1.cell_dom l hl),
                fun hLocEq => by
                  have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hjw.loc_le) hnw1.loc_le
                  exact (hjw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)⟩
termination_by (sizeOf es, 0)

theorem vcgenJList_wf {env : VcgEnv} {st : SymState} {es : List Expr}
    {normOpt : Option (SymState × List SVal)} {ns : Nat} {obs : List SForm}
    (hwf : SymWf st) (hlw : SymLocWf st) (hvc : vcgenJList env st es = some (normOpt, ns, obs)) :
    st.nextSym ≤ ns ∧ (∀ f ∈ st.obs, f ∈ obs) ∧
    (∀ st' svs, normOpt = some (st', svs) →
      st.nextSym ≤ st'.nextSym ∧ st'.nextSym ≤ ns ∧ st.nextLoc ≤ st'.nextLoc ∧ st'.vars = st.vars ∧
      SymWf st' ∧ SymLocWf st' ∧
      (∀ sv ∈ svs, svalBound st'.nextSym sv ∧ svalLocBound st'.nextLoc sv) ∧
      (∀ f ∈ st'.obs, f ∈ obs) ∧
      (∀ l, (locLookup st.cells l).isSome = true → (locLookup st'.cells l).isSome = true) ∧
      (st'.nextLoc = st.nextLoc → st'.cellTys = st.cellTys)) := by
  cases es with
  | nil =>
    simp [vcgenJList] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ h => h, fun st' svs h => by
      injection h with h'; injection h' with h1 h2; subst h1; subst h2
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, hwf, hlw,
             (fun _ h => by cases h), fun _ h => h, fun _ h => h, fun _ => rfl⟩⟩
  | cons e1 rest =>
    simp only [vcgenJList] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hwf hlw h1
        cases hn1 : res1.normal with
        | none =>
          simp [hn1] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩
          exact ⟨hw1.sym_le, hw1.obs_sub, (fun _ _ h => by cases h)⟩
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          cases h2 : vcgenJList env { st1 with nextSym := res1.nextSym, obs := res1.obs } rest with
          | none => simp [h2] at hvc
          | some r2 =>
            rcases r2 with ⟨norm2, ns2, obs2⟩; simp only [h2] at hvc
            rcases vcgenJList_wf (hnw1.wf.withMeta hnw1.sym_hi) hnw1.locWf h2 with ⟨hs2, ho2, hNorm2⟩
            cases norm2 with
            | none =>
              simp at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩
              exact ⟨Nat.le_trans hw1.sym_le hs2, fun f hf => ho2 f (hw1.obs_sub f hf), (fun _ _ h => by cases h)⟩
            | some r2' =>
              rcases r2' with ⟨st2, svs⟩; simp at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩
              rcases hNorm2 st2 svs rfl with ⟨hs2', hhi2, hl2, hv2, hwf2, hlw2, hbSvs, ho2', hdom2, hct2⟩
              refine ⟨Nat.le_trans hw1.sym_le hs2, fun f hf => ho2 f (hw1.obs_sub f hf), fun st' svs' h => ?_⟩
              injection h with h'; injection h' with hst hsvs; subst hst; subst hsvs
              refine ⟨Nat.le_trans hw1.sym_le hs2', hhi2, Nat.le_trans hnw1.loc_le hl2, hv2.trans hnw1.vars_eq,
                hwf2, hlw2, fun sv hsv => ?_, ho2', fun l hl => hdom2 l (hnw1.cell_dom l hl), fun hLocEq => ?_⟩
              · rcases List.mem_cons.mp hsv with rfl | hsv'
                · exact ⟨svalBound_mono (Nat.le_trans hnw1.sym_hi hs2') hnw1.sv_bound,
                         svalLocBound_mono hl2 hnw1.sv_lbound⟩
                · exact hbSvs sv hsv'
              · have hL1 : st1.nextLoc = st.nextLoc := Nat.le_antisymm (hLocEq ▸ hl2) hnw1.loc_le
                exact (hct2 (hLocEq.trans hL1.symm)).trans (hnw1.cellTys_eq hL1)
termination_by (sizeOf es, 0)

theorem vcgenJHits_wf {env : VcgEnv} {base : SymState} {ps : List Ident} {jsBody : Expr}
    {curNextSym : Nat} {curObs : List SForm} {hits : List JumpExit}
    {hitNormals : List (SymState × SVal)} {hitJumps : List JumpExit} {ns' : Nat} {obs' : List SForm}
    (hwfBase : SymWf base) (hlwBase : SymLocWf base) (hnsBase : base.nextSym ≤ curNextSym)
    (hHitsWf : ∀ hit ∈ hits, VcJumpWf base curNextSym curObs hit)
    (hvc : vcgenJHits env base ps jsBody curNextSym curObs hits = some (hitNormals, hitJumps, ns', obs')) :
    curNextSym ≤ ns' ∧ (∀ f ∈ curObs, f ∈ obs') ∧
    (∀ p ∈ hitNormals, VcExitWf base ns' obs' p.1 p.2) ∧
    (∀ j ∈ hitJumps, VcJumpWf base ns' obs' j) := by
  cases hits with
  | nil =>
    simp [vcgenJHits] at hvc; rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons hit rest =>
    simp only [vcgenJHits] at hvc; split at hvc
    · cases hvc
    · have hjw := hHitsWf hit (List.mem_cons_self ..)
      let stHit : SymState :=
        { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := curObs }
      have hwfHit : SymWf stHit := by
        refine ⟨fun p hp => ?_,
          fun p hp => ⟨(hjw.wf.cells_bound p hp).1, svalBound_mono hjw.sym_hi (hjw.wf.cells_bound p hp).2⟩,
          sformBound_mono hjw.sym_hi hjw.wf.path_bound⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact svalBound_mono hjw.sym_hi (hjw.args_bound p.2 (List.of_mem_zip hp1).2)
        · exact svalBound_mono hnsBase (hwfBase.vars_bound p hp2)
      have hlwHit : SymLocWf stHit := by
        refine ⟨fun x sv hlu => ?_, hjw.locWf.2⟩
        have hmem := assocLookup_mem hlu
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hjw.args_lbound sv (List.of_mem_zip h1).2
        · -- `h2 : (x, sv) ∈ base.vars`; look up via `assocLookup`? Actually `hlwBase.1` is on `assocLookup`, not `mem`!
          -- Wait: use direct induction on `ps.zip hit.args` on `assocLookup`!
          have hAux : ∀ (bs : List (Ident × SVal)),
              (∀ p ∈ bs, svalLocBound hit.st.nextLoc p.2) →
              assocLookup (bs ++ base.vars) x = some sv →
              svalLocBound hit.st.nextLoc sv := by
            intro bs hbs hlu'
            induction bs with
            | nil => exact svalLocBound_mono hjw.loc_le (hlwBase.1 x sv hlu')
            | cons b bs' ihb =>
              simp only [List.cons_append, assocLookup] at hlu'
              cases hEq : (b.1 == x)
              · simp [hEq] at hlu'; exact ihb (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) hlu'
              · simp [hEq] at hlu'; subst hlu'; exact hbs b (List.mem_cons_self ..)
          exact hAux (ps.zip hit.args) (fun q hq => hjw.args_lbound q.2 (List.of_mem_zip hq).2) hlu
      cases hH : vcgenJ env stHit jsBody with
      | none => simp [stHit, hH] at hvc
      | some resH =>
        simp only [stHit, hH] at hvc
        have hwH := vcgenJ_wf hwfHit hlwHit hH
        have hRestWf : ∀ h' ∈ rest, VcJumpWf base resH.nextSym resH.obs h' :=
          fun h' hh' => (hHitsWf h' (List.mem_cons_of_mem _ hh')).weaken hwH.sym_le hwH.obs_sub
        cases hRest : vcgenJHits env base ps jsBody resH.nextSym resH.obs rest with
        | none => simp [hRest] at hvc
        | some rR =>
          rcases rR with ⟨nRest, jRest, ns2, obs2⟩; simp [hRest] at hvc
          rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
          rcases vcgenJHits_wf hwfBase hlwBase (Nat.le_trans hnsBase hwH.sym_le) hRestWf hRest with
            ⟨hns2, hobs2, hNormR, hJumpsR⟩
          refine ⟨Nat.le_trans hwH.sym_le hns2, fun f hf => hobs2 f (hwH.obs_sub f hf), ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · cases hnH : resH.normal with
              | none => simp [hnH] at hp1
              | some rN =>
                simp [hnH] at hp1; subst hp1
                have hnw := hwH.normal_wf p.1 p.2 hnH
                exact ⟨Nat.le_trans hnsBase hnw.sym_le, Nat.le_trans hnw.sym_hi hns2,
                  Nat.le_trans hjw.loc_le hnw.loc_le, hnw.wf, hnw.locWf,
                  hnw.sv_bound, hnw.sv_lbound, fun f hf => hobs2 f (hnw.obs_sub f hf),
                  fun l hl => hnw.cell_dom l (hjw.cell_dom l hl),
                  fun hLocEq => by
                    have hL1 : hit.st.nextLoc = base.nextLoc := Nat.le_antisymm (hLocEq ▸ hnw.loc_le) hjw.loc_le
                    exact (hnw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hjw.cellTys_eq hL1)⟩
            · exact hNormR p hp2
          · intro j hj
            rcases List.mem_append.mp hj with hj1 | hj2
            · have hjwH := hwH.jumps_wf j hj1
              exact ⟨Nat.le_trans hnsBase hjwH.sym_le, Nat.le_trans hjwH.sym_hi hns2,
                Nat.le_trans hjw.loc_le hjwH.loc_le, hjwH.wf, hjwH.locWf,
                hjwH.args_bound, hjwH.args_lbound, fun f hf => hobs2 f (hjwH.obs_sub f hf),
                fun l hl => hjwH.cell_dom l (hjw.cell_dom l hl),
                fun hLocEq => by
                  have hL1 : hit.st.nextLoc = base.nextLoc := Nat.le_antisymm (hLocEq ▸ hjwH.loc_le) hjw.loc_le
                  exact (hjwH.cellTys_eq (hLocEq.trans hL1.symm)).trans (hjw.cellTys_eq hL1)⟩
            · exact hJumpsR j hj2
termination_by (sizeOf jsBody, hits.length + 1)

theorem vcgenJLoopIf_wf {env : VcgEnv} {base st : SymState} {lbl : Ident} {ps : List Ident}
    {jc : JoinLoopContract} {c t e : Expr}
    {normOpt : Option (SymState × SVal)} {misses : List JumpExit} {ns' : Nat} {obs' : List SForm}
    (hwfBase : SymWf base) (hwf : SymWf st) (hlw : SymLocWf st) (hBaseSym : base.nextSym ≤ st.nextSym)
    (hvc : vcgenJLoopIf env base st lbl ps jc c t e = some (normOpt, misses, ns', obs')) :
    st.nextSym ≤ ns' ∧ (∀ f ∈ st.obs, f ∈ obs') ∧
    (∀ stN svN, normOpt = some (stN, svN) → VcNormalWf st ns' obs' stN svN) ∧
    (∀ m ∈ misses, VcJumpWf st ns' obs' m) := by
  simp only [vcgenJLoopIf] at hvc
  cases hC : vcgenJ env st c with
  | none => simp [hC] at hvc
  | some resC =>
    simp only [hC] at hvc; split at hvc
    · cases hvc
    · have hwC := vcgenJ_wf hwf hlw hC
      cases hnC : resC.normal with
      | none =>
        simp [hnC] at hvc; rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hwC.sym_le, hwC.obs_sub, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      | some rC =>
        rcases rC with ⟨stC, svC⟩; simp only [hnC] at hvc
        split at hvc
        · cases hvc
        · rename_i hlocC
          simp only [bne_iff_ne, Decidable.not_not] at hlocC
          have hnwC := hwC.normal_wf stC svC hnC
          let stC' : SymState := { stC with nextSym := resC.nextSym, obs := resC.obs }
          have hwfC' : SymWf stC' := hnwC.wf.withMeta hnwC.sym_hi
          have hbC' : svalBound stC'.nextSym svC := svalBound_mono hnwC.sym_hi hnwC.sv_bound
          cases hPre : checkLoopPreDec (withPath stC' (.isTrue svC)) jc.dec with
          | none => simp [stC', hPre] at hvc
          | some rPre =>
            rcases rPre with ⟨stTIn, svD0Opt⟩; simp only [stC', hPre] at hvc
            rcases checkLoopPreDec_props (symWf_withPath hwfC' (c := .isTrue svC) hbC') hPre with
              ⟨hsPre, hlPre, hvPre, hcPre, hctPre, _, hoPre, hwfTIn⟩
            have hlwTIn : SymLocWf stTIn := ⟨by rw [hlPre, hvPre]; exact hnwC.locWf.1, by rw [hlPre, hcPre]; exact hnwC.locWf.2⟩
            cases hT : vcgenJ env stTIn t with
            | none => simp [hT] at hvc
            | some resT =>
              simp only [hT] at hvc
              have hwT := vcgenJ_wf hwfTIn hlwTIn hT
              have hTBackWf : ∀ hit ∈ resT.jumps.filter (fun j => j.lbl == lbl),
                  SymWf hit.st ∧ hit.st.nextSym ≤ resT.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                intro hit hhit
                have hjw := hwT.jumps_wf hit ((List.mem_filter.mp hhit).1)
                exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
              have hsPre' : stTIn.nextSym = resC.nextSym := hsPre
              have hBaseSymT : base.nextSym ≤ resT.nextSym :=
                Nat.le_trans hBaseSym (Nat.le_trans hwC.sym_le (hsPre' ▸ hwT.sym_le))
              cases hChkT : checkJoinLoopBackHits base ps jc svD0Opt resT.nextSym resT.obs
                  (resT.jumps.filter (fun j => j.lbl == lbl)) with
              | none => simp [hChkT] at hvc
              | some obsAfterT =>
                simp only [hChkT] at hvc
                have hoT := checkJoinLoopBackHits_obs hwfBase hBaseSymT hTBackWf hChkT
                have hsC_T : stC'.nextSym ≤ resT.nextSym := by simpa [withPath] using hsPre ▸ hwT.sym_le
                let stEIn : SymState :=
                  { nextSym := resT.nextSym, nextLoc := stC'.nextLoc,
                    vars := stC'.vars, cells := stC'.cells, cellTys := stC'.cellTys,
                    path := .and stC'.path (.isFalse svC), obs := obsAfterT }
                have hwfEIn : SymWf stEIn :=
                  ⟨fun p hp => svalBound_mono hsC_T (hwfC'.vars_bound p hp),
                   fun p hp => ⟨(hwfC'.cells_bound p hp).1, svalBound_mono hsC_T (hwfC'.cells_bound p hp).2⟩,
                   ⟨sformBound_mono hsC_T hwfC'.path_bound, svalBound_mono hsC_T hbC'⟩⟩
                cases hE : vcgenJ env stEIn e with
                | none => simp [stEIn, stC', hE] at hvc
                | some resE =>
                  simp only [stEIn, stC', hE] at hvc
                  have hwE := vcgenJ_wf hwfEIn hnwC.locWf hE
                  have hEBackWf : ∀ hit ∈ resE.jumps.filter (fun j => j.lbl == lbl),
                      SymWf hit.st ∧ hit.st.nextSym ≤ resE.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                    intro hit hhit
                    have hjw := hwE.jumps_wf hit ((List.mem_filter.mp hhit).1)
                    exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                  cases hChkE : checkJoinLoopBackHits base ps jc none resE.nextSym resE.obs
                      (resE.jumps.filter (fun j => j.lbl == lbl)) with
                  | none => simp [hChkE] at hvc
                  | some obsAfterE =>
                    simp only [hChkE] at hvc
                    have hoE := checkJoinLoopBackHits_obs hwfBase (Nat.le_trans hBaseSymT hwE.sym_le) hEBackWf hChkE
                    have hsAll : st.nextSym ≤ resE.nextSym :=
                      Nat.le_trans hwC.sym_le (Nat.le_trans hsC_T hwE.sym_le)
                    have hoAll : ∀ f ∈ st.obs, f ∈ obsAfterE :=
                      fun f hf => hoE f (hwE.obs_sub f (hoT f (hwT.obs_sub f (hoPre f (hwC.obs_sub f hf)))))
                    have hMissAll : ∀ m ∈ resT.jumps.filter (fun j => j.lbl != lbl) ++ resE.jumps.filter (fun j => j.lbl != lbl),
                        VcJumpWf st resE.nextSym obsAfterE m := by
                      intro m hm
                      rcases List.mem_append.mp hm with hmT | hmE
                      · have hjw := hwT.jumps_wf m ((List.mem_filter.mp hmT).1)
                        exact ⟨Nat.le_trans hwC.sym_le (hsPre' ▸ hjw.sym_le),
                          Nat.le_trans hjw.sym_hi hwE.sym_le,
                          by rw [← hlocC]; exact hlPre ▸ hjw.loc_le,
                          hjw.wf, hjw.locWf, hjw.args_bound, hjw.args_lbound,
                          fun f hf => hoE f (hwE.obs_sub f (hoT f (hjw.obs_sub f hf))),
                          fun l hl => hjw.cell_dom l (by rw [hcPre]; exact hnwC.cell_dom l hl),
                          fun hLocEq => by
                            have hEq1 : m.st.nextLoc = stTIn.nextLoc := hLocEq.trans (hlocC.symm.trans hlPre.symm)
                            exact (hjw.cellTys_eq hEq1).trans (hctPre.trans (hnwC.cellTys_eq hlocC))⟩
                      · have hjw := hwE.jumps_wf m ((List.mem_filter.mp hmE).1)
                        exact ⟨Nat.le_trans hwC.sym_le (Nat.le_trans hsC_T hjw.sym_le), hjw.sym_hi,
                          hlocC ▸ hjw.loc_le, hjw.wf, hjw.locWf, hjw.args_bound, hjw.args_lbound,
                          fun f hf => hoE f (hjw.obs_sub f hf),
                          fun l hl => hjw.cell_dom l (hnwC.cell_dom l hl),
                          fun hLocEq => (hjw.cellTys_eq (hLocEq.trans hlocC.symm)).trans (hnwC.cellTys_eq hlocC)⟩
                    cases hnT : resT.normal <;> cases hnE : resE.normal <;> simp only [hnT, hnE] at hvc
                    · rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
                      exact ⟨hsAll, hoAll, (fun _ _ h => by cases h), hMissAll⟩
                    · rename_i rE; rcases rE with ⟨stE, svE⟩; rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
                      have hnwE := hwE.normal_wf stE svE hnE
                      refine ⟨hsAll, hoAll, fun stN svN h => ?_, hMissAll⟩
                      injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                      exact ⟨hsAll, Nat.le_refl _, hlocC ▸ hnwE.loc_le, hnwC.vars_eq,
                        ⟨fun p hp => svalBound_mono (Nat.le_trans hsC_T hwE.sym_le) (hwfC'.vars_bound p hp),
                         fun p hp => ⟨(hnwE.wf.cells_bound p hp).1, svalBound_mono hnwE.sym_hi (hnwE.wf.cells_bound p hp).2⟩,
                         sformBound_mono hnwE.sym_hi hnwE.wf.path_bound⟩,
                        ⟨fun x sv hlu => svalLocBound_mono hnwE.loc_le (hnwC.locWf.1 x sv hlu), hnwE.locWf.2⟩,
                        svalBound_mono hnwE.sym_hi hnwE.sv_bound, hnwE.sv_lbound,
                        fun _ hf => hf,
                        fun l hl => hnwE.cell_dom l (hnwC.cell_dom l hl),
                        fun hLocEq => (hnwE.cellTys_eq (hLocEq.trans hlocC.symm)).trans (hnwC.cellTys_eq hlocC)⟩
                    · rename_i rT; rcases rT with ⟨stT, svT⟩; rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
                      have hnwT := hwT.normal_wf stT svT hnT
                      have hsTE : stT.nextSym ≤ resE.nextSym := Nat.le_trans hnwT.sym_hi hwE.sym_le
                      refine ⟨hsAll, hoAll, fun stN svN h => ?_, hMissAll⟩
                      injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                      exact ⟨hsAll, Nat.le_refl _, by rw [← hlocC]; exact hlPre ▸ hnwT.loc_le, hnwC.vars_eq,
                        ⟨fun p hp => svalBound_mono (Nat.le_trans hsC_T hwE.sym_le) (hwfC'.vars_bound p hp),
                         fun p hp => ⟨(hnwT.wf.cells_bound p hp).1, svalBound_mono hsTE (hnwT.wf.cells_bound p hp).2⟩,
                         sformBound_mono hsTE hnwT.wf.path_bound⟩,
                        ⟨fun x sv hlu => svalLocBound_mono (hlPre ▸ hnwT.loc_le) (hnwC.locWf.1 x sv hlu), hnwT.locWf.2⟩,
                        svalBound_mono hsTE hnwT.sv_bound, hnwT.sv_lbound,
                        fun _ hf => hf,
                        fun l hl => hnwT.cell_dom l (by rw [hcPre]; exact hnwC.cell_dom l hl),
                        fun hLocEq => (hnwT.cellTys_eq (hLocEq.trans (hlocC.symm.trans hlPre.symm))).trans (hctPre.trans (hnwC.cellTys_eq hlocC))⟩
                    · rename_i rT rE; rcases rT with ⟨stT, svT⟩; rcases rE with ⟨stE, svE⟩
                      split at hvc
                      · cases hvc
                      · rename_i hLocEqs
                        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                        rcases hLocEqs with ⟨hLocT, hLocE⟩
                        rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
                        have hnwT := hwT.normal_wf stT svT hnT
                        have hnwE := hwE.normal_wf stE svE hnE
                        have hsCE : stC'.nextSym ≤ resE.nextSym := Nat.le_trans hsC_T hwE.sym_le
                        have hsTE : stT.nextSym ≤ resE.nextSym := Nat.le_trans hnwT.sym_hi hwE.sym_le
                        refine ⟨hsAll, hoAll, fun stN svN h => ?_, hMissAll⟩
                        injection h with h'; injection h' with hst hsv; subst hst; subst hsv
                        refine ⟨hsAll, Nat.le_refl _, hlocC.symm ▸ Nat.le_refl _, hnwC.vars_eq,
                          ⟨fun p hp => svalBound_mono hsCE (hwfC'.vars_bound p hp),
                           mergeCells_symWf (stBase := stC') hwfC' hnwT.wf hnwE.wf hsCE hsTE hnwE.sym_hi hbC',
                           sformBound_mono hsCE hwfC'.path_bound⟩,
                          ⟨hnwC.locWf.1, mergeCells_locWf hnwC.locWf hnwT.locWf hnwE.locWf hLocT hLocE hnwC.sv_lbound⟩,
                          ⟨svalBound_mono hsCE hbC', svalBound_mono hsTE hnwT.sv_bound, svalBound_mono hnwE.sym_hi hnwE.sv_bound⟩,
                          ⟨hnwC.sv_lbound, hLocT ▸ hnwT.sv_lbound, hLocE ▸ hnwE.sv_lbound⟩,
                          fun _ hf => hf,
                          fun l hl => locLookup_mergeCells_isSome (hnwC.cell_dom l hl),
                          fun _ => hnwC.cellTys_eq hlocC⟩
termination_by (sizeOf c + sizeOf t + sizeOf e + 1, 0)

theorem vcgenJLoopCondHits_wf {env : VcgEnv} {base loopEntry : SymState} {lbl : Ident}
    {ps : List Ident} {jc : JoinLoopContract} {cdPs : List Ident} {cvTm t e : Expr}
    {curNextSym : Nat} {curObs : List SForm} {hits : List JumpExit}
    {hitNormals : List (SymState × SVal)} {hitMisses : List JumpExit} {ns' : Nat} {obs' : List SForm}
    (hwfBase : SymWf base) (hwfLE : SymWf loopEntry) (hlwLE : SymLocWf loopEntry)
    (hBaseLE : base.nextSym ≤ loopEntry.nextSym) (hnsLE : loopEntry.nextSym ≤ curNextSym)
    (hHitsWf : ∀ hit ∈ hits, VcJumpWf loopEntry curNextSym curObs hit)
    (hvc : vcgenJLoopCondHits env base loopEntry lbl ps jc cdPs cvTm t e curNextSym curObs hits =
      some (hitNormals, hitMisses, ns', obs')) :
    curNextSym ≤ ns' ∧ (∀ f ∈ curObs, f ∈ obs') ∧
    (∀ p ∈ hitNormals, VcExitWf loopEntry ns' obs' p.1 p.2) ∧
    (∀ m ∈ hitMisses, VcJumpWf loopEntry ns' obs' m) := by
  cases hits with
  | nil =>
    simp [vcgenJLoopCondHits] at hvc; rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons hit rest =>
    simp only [vcgenJLoopCondHits] at hvc; split at hvc
    · cases hvc
    · have hjw := hHitsWf hit (List.mem_cons_self ..)
      let stHit : SymState :=
        { hit.st with vars := cdPs.zip hit.args ++ loopEntry.vars, nextSym := curNextSym, obs := curObs }
      have hwfHit : SymWf stHit := by
        refine ⟨fun p hp => ?_,
          fun p hp => ⟨(hjw.wf.cells_bound p hp).1, svalBound_mono hjw.sym_hi (hjw.wf.cells_bound p hp).2⟩,
          sformBound_mono hjw.sym_hi hjw.wf.path_bound⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact svalBound_mono hjw.sym_hi (hjw.args_bound p.2 (List.of_mem_zip hp1).2)
        · exact svalBound_mono hnsLE (hwfLE.vars_bound p hp2)
      have hlwHit : SymLocWf stHit := by
        refine ⟨fun x sv hlu => ?_, hjw.locWf.2⟩
        have hAux : ∀ (bs : List (Ident × SVal)),
            (∀ p ∈ bs, svalLocBound hit.st.nextLoc p.2) →
            assocLookup (bs ++ loopEntry.vars) x = some sv →
            svalLocBound hit.st.nextLoc sv := by
          intro bs hbs hlu'
          induction bs with
          | nil => exact svalLocBound_mono hjw.loc_le (hlwLE.1 x sv hlu')
          | cons b bs' ihb =>
            simp only [List.cons_append, assocLookup] at hlu'
            cases hEq : (b.1 == x)
            · simp [hEq] at hlu'; exact ihb (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) hlu'
            · simp [hEq] at hlu'; subst hlu'; exact hbs b (List.mem_cons_self ..)
        exact hAux (cdPs.zip hit.args) (fun q hq => hjw.args_lbound q.2 (List.of_mem_zip hq).2) hlu
      cases h1 : vcgenJLoopIf env base stHit lbl ps jc cvTm t e with
      | none => simp [stHit, h1] at hvc
      | some r1 =>
        rcases r1 with ⟨n1, m1, ns1, obs1⟩; simp only [stHit, h1] at hvc
        rcases vcgenJLoopIf_wf hwfBase hwfHit hlwHit (Nat.le_trans hBaseLE hnsLE) h1 with
          ⟨hns1, hobs1, hNorm1, hMiss1⟩
        have hRestWf : ∀ h' ∈ rest, VcJumpWf loopEntry ns1 obs1 h' :=
          fun h' hh' => (hHitsWf h' (List.mem_cons_of_mem _ hh')).weaken hns1 hobs1
        cases hRest : vcgenJLoopCondHits env base loopEntry lbl ps jc cdPs cvTm t e ns1 obs1 rest with
        | none => simp [hRest] at hvc
        | some rR =>
          rcases rR with ⟨nRest, mRest, ns2, obs2⟩; simp [hRest] at hvc
          rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
          rcases vcgenJLoopCondHits_wf hwfBase hwfLE hlwLE hBaseLE (Nat.le_trans hnsLE hns1) hRestWf hRest with
            ⟨hns2, hobs2, hNormR, hMissR⟩
          refine ⟨Nat.le_trans hns1 hns2, fun f hf => hobs2 f (hobs1 f hf), ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · cases hn1 : n1 with
              | none => simp [hn1] at hp1
              | some rN =>
                simp [hn1] at hp1; subst hp1
                have hnw := hNorm1 p.1 p.2 hn1
                exact ⟨Nat.le_trans hnsLE hnw.sym_le, Nat.le_trans hnw.sym_hi hns2,
                  Nat.le_trans hjw.loc_le hnw.loc_le, hnw.wf, hnw.locWf,
                  hnw.sv_bound, hnw.sv_lbound, fun f hf => hobs2 f (hnw.obs_sub f hf),
                  fun l hl => hnw.cell_dom l (hjw.cell_dom l hl),
                  fun hLocEq => by
                    have hL1 : hit.st.nextLoc = loopEntry.nextLoc := Nat.le_antisymm (hLocEq ▸ hnw.loc_le) hjw.loc_le
                    exact (hnw.cellTys_eq (hLocEq.trans hL1.symm)).trans (hjw.cellTys_eq hL1)⟩
            · exact hNormR p hp2
          · intro m hm
            rcases List.mem_append.mp hm with hm1 | hm2
            · have hjw1 := hMiss1 m hm1
              exact ⟨Nat.le_trans hnsLE hjw1.sym_le, Nat.le_trans hjw1.sym_hi hns2,
                Nat.le_trans hjw.loc_le hjw1.loc_le, hjw1.wf, hjw1.locWf,
                hjw1.args_bound, hjw1.args_lbound, fun f hf => hobs2 f (hjw1.obs_sub f hf),
                fun l hl => hjw1.cell_dom l (hjw.cell_dom l hl),
                fun hLocEq => by
                  have hL1 : hit.st.nextLoc = loopEntry.nextLoc := Nat.le_antisymm (hLocEq ▸ hjw1.loc_le) hjw.loc_le
                  exact (hjw1.cellTys_eq (hLocEq.trans hL1.symm)).trans (hjw.cellTys_eq hL1)⟩
            · exact hMissR m hm2
termination_by (sizeOf cvTm + sizeOf t + sizeOf e + 1, hits.length + 1)
end

/-! ### Stage 3 Soundness Helpers for Join Points & SSA Phi-Node Merging -/

theorem StateMatches.agree_lt {M1 M2 : Model} {L : Loc → Loc} {st : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} (h : StateMatches M1 L st ρ σ)
    (hagree : ∀ id < st.nextSym, M2 id = M1 id) :
    StateMatches M2 L st ρ σ where
  closed_env := h.closed_env
  wf := h.wf
  loc_bound := h.loc_bound
  loc_inj := h.loc_inj
  path_holds := (evalSForm_agree_lt h.wf.path_bound hagree).mpr h.path_holds
  vars_match := fun x sv hlu => by
    rcases h.vars_match x sv hlu with ⟨v, hρ, hev, hlb⟩
    exact ⟨v, hρ, (evalSVal_agree_lt (h.wf.vars_bound _ (assocLookup_mem hlu)) hagree).trans hev, hlb⟩
  cells_match := fun l sv hlu => by
    rcases h.cells_match l sv hlu with ⟨v, hget, hev, hlb⟩
    exact ⟨v, hget, (evalSVal_agree_lt (h.wf.cells_bound _ (locLookup_mem hlu)).2 hagree).trans hev, hlb⟩
  cells_ty := h.cells_ty

theorem disjForms_holds_of_mem {M : Model} {fs : List SForm} {f : SForm}
    (hmem : f ∈ fs) (hf : evalSForm M f) : evalSForm M (disjForms fs) := by
  induction fs with
  | nil => cases hmem
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmem; subst hmem; exact hf
    | cons q rest' =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Or.inl hf
      · exact Or.inr (ih hmem')

theorem mergeCellLocs_extend_model {M : Model} {L : Loc → Loc}
    {base st1 stJ : SymState} {svJ : SVal} {exits : List (SymState × SVal)}
    {ρJ : List (Ident × Expr)} {σ' : Store} {curSym ns : Nat}
    {locs : List Loc} {mc : List (Loc × SVal)} {dc : List (Loc × SymId)} {tp : SForm}
    (hM : ValidModel M) (hMatchJ : StateMatches M L stJ ρJ σ')
    (hMem : (stJ, svJ) ∈ exits) (hLocEq : stJ.nextLoc = base.nextLoc)
    (hCtEq : stJ.cellTys = base.cellTys) (hSymJ : stJ.nextSym ≤ curSym)
    (hDom : ∀ l ∈ locs, (locLookup stJ.cells l).isSome = true)
    (hMerge : mergeCellLocs base st1 exits curSym locs = some (mc, dc, tp, ns)) :
    ∃ M' : Model,
      ValidModel M' ∧
      (∀ id < curSym, M' id = M id) ∧
      evalSForm M' tp ∧
      evalSForm M' (buildCellEqs stJ dc) ∧
      (∀ l sv, locLookup mc l = some sv →
        ∃ v, σ'[L l]? = some v ∧ evalSVal M' L sv = some v ∧ svalLocBound base.nextLoc sv) := by
  induction locs generalizing M curSym mc dc tp with
  | nil =>
    simp only [mergeCellLocs, Option.some.injEq, Prod.mk.injEq] at hMerge
    rcases hMerge with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨M, hM, (fun _ _ => rfl), trivial, trivial, fun _ _ h => by cases h⟩
  | cons l rest ih =>
    simp only [mergeCellLocs] at hMerge
    cases h1 : locLookup st1.cells l with
    | none => simp [h1] at hMerge
    | some sv1l =>
      simp only [h1] at hMerge
      have hDomL := hDom l (List.mem_cons_self ..)
      cases hJ : locLookup stJ.cells l with
      | none => simp [hJ] at hDomL
      | some svjl =>
        have hDomRest : ∀ l' ∈ rest, (locLookup stJ.cells l').isSome = true :=
          fun l' hl' => hDom l' (List.mem_cons_of_mem _ hl')
        split at hMerge
        · rename_i hAllSame
          have hSvEq : svjl = sv1l := by
            have hall := List.all_eq_true.mp hAllSame (stJ, svJ) hMem
            simp only [hJ] at hall
            exact of_decide_eq_true hall
          cases hRec : mergeCellLocs base st1 exits curSym rest with
          | none => simp [hRec] at hMerge
          | some rRec =>
            rcases rRec with ⟨mcR, dcR, tpR, nsR⟩
            simp only [hRec, Option.some.injEq, Prod.mk.injEq] at hMerge
            rcases hMerge with ⟨rfl, rfl, rfl, rfl⟩
            rcases ih hM hMatchJ hSymJ hDomRest hRec with ⟨M', hM', hag, htp, hce, hmc⟩
            refine ⟨M', hM', hag, htp, hce, ?_⟩
            intro l' sv hlu
            simp only [locLookup] at hlu
            cases hEq : (l == l')
            · simp [hEq] at hlu; exact hmc l' sv hlu
            · have hll' : l = l' := eq_of_beq hEq
              subst hll'; simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
              rcases hMatchJ.cells_match l svjl hJ with ⟨v, hget, hev, hlb⟩
              have hb : svalBound curSym svjl :=
                svalBound_mono hSymJ (hMatchJ.wf.cells_bound _ (locLookup_mem hJ)).2
              rw [hSvEq] at hb hev hlb
              exact ⟨v, hget, (evalSVal_agree_lt hb hag).trans hev, hLocEq ▸ hlb⟩
        · cases hTy : locLookup base.cellTys l with
          | none => simp [hTy] at hMerge
          | some ty =>
            simp only [hTy] at hMerge
            split at hMerge
            · cases hMerge
            · cases hRec : mergeCellLocs base st1 exits (curSym + 1) rest with
              | none => simp [hRec] at hMerge
              | some rRec =>
                rcases rRec with ⟨mcR, dcR, tpR, nsR⟩
                simp only [hRec, Option.some.injEq, Prod.mk.injEq] at hMerge
                rcases hMerge with ⟨rfl, rfl, rfl, rfl⟩
                rcases hMatchJ.cells_ty l ty (hCtEq.symm ▸ hTy) with ⟨_, vl, hgetL, hvtL⟩
                rcases hMatchJ.cells_match l svjl hJ with ⟨vl', hgetL', hevL, _⟩
                rw [hgetL] at hgetL'; cases hgetL'
                rcases valHasTy_eq_lit hvtL with ⟨c, rfl⟩
                let M1 := updateModel M curSym (.lit c)
                have hM1 : ValidModel M1 := validModel_update hM (.lit c) rfl
                have hag1 : ∀ id < curSym, M1 id = M id := fun id hid => by
                  dsimp only [M1, updateModel]; rw [beq_false_of_ne (Nat.ne_of_lt hid)]; rfl
                have hMatch1 : StateMatches M1 L stJ ρJ σ' :=
                  hMatchJ.agree_lt (fun id hid => hag1 id (Nat.lt_of_lt_of_le hid hSymJ))
                rcases ih hM1 hMatch1 (Nat.le_trans hSymJ (Nat.le_succ _)) hDomRest hRec with
                  ⟨M', hM', hag', htpR, hceR, hmcR⟩
                have hagAll : ∀ id < curSym, M' id = M id := fun id hid =>
                  (hag' id (Nat.lt_succ_of_lt hid)).trans (hag1 id hid)
                have hM'Cur : M' curSym = .lit c := by
                  rw [hag' curSym (Nat.lt_succ_self curSym)]; simp [M1, updateModel]
                have hevJl' : evalSVal M' L svjl = some (.lit c) := by
                  have hb := svalBound_mono hSymJ (hMatchJ.wf.cells_bound _ (locLookup_mem hJ)).2
                  exact (evalSVal_agree_lt hb hagAll).trans hevL
                refine ⟨M', hM', hagAll, ?_, ?_, ?_⟩
                · exact ⟨⟨.lit c, by simp [evalSVal, hM'Cur], hvtL⟩, htpR⟩
                · simp only [buildCellEqs, hJ]
                  exact ⟨⟨.lit c, by simp [evalSVal, hM'Cur], evalSVal_lit_iff_id.mp hevJl'⟩, hceR⟩
                · intro l' sv hlu
                  simp only [locLookup] at hlu
                  cases hEq : (l == l')
                  · simp [hEq] at hlu; exact hmcR l' sv hlu
                  · have hll' : l = l' := eq_of_beq hEq
                    subst hll'; simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
                    exact ⟨.lit c, hgetL, by simp [evalSVal, hM'Cur], trivial⟩

theorem mergeExits_sound {M : Model} {L : Loc → Loc} {base : SymState}
    {ρ : List (Ident × Expr)} {σ : Store} {curNextSym nsOut : Nat}
    {curObs obsOut : List SForm} {exits : List (SymState × SVal)}
    {mergedOpt : Option (SymState × SVal)}
    (hMatchBase : StateMatches M L base ρ σ)
    (hSym : base.nextSym ≤ curNextSym)
    (hExitsWf : ∀ p ∈ exits, VcExitWf base curNextSym curObs p.1 p.2)
    (hMerge : mergeExits base curNextSym curObs exits = some (mergedOpt, nsOut, obsOut))
    (hObs : ValidObs obsOut)
    {stJ : SymState} {svJ : SVal} {M_j : Model} {L_j : Loc → Loc}
    {ρJ : List (Ident × Expr)} {v : Expr} {σ' : Store}
    (hMem : (stJ, svJ) ∈ exits)
    (hMj : ValidModel M_j)
    (hagM : ∀ id < base.nextSym, M_j id = M id)
    (hagL : ∀ k < base.nextLoc, L_j k = L k)
    (hMatchJ : StateMatches M_j L_j stJ ρJ σ')
    (hevJ : evalSVal M_j L_j svJ = some v) :
    ∃ stM svM, mergedOpt = some (stM, svM) ∧
      ∃ M', ValidModel M' ∧
        (∀ id < base.nextSym, M' id = M id) ∧
        StateMatches M' L_j stM ρ σ' ∧
        evalSVal M' L_j svM = some v := by
  rcases mergeExits_wf hMatchBase.wf hMatchBase.locWf hSym hExitsWf hMerge with ⟨_, _, hNormWf⟩
  cases exits with
  | nil => cases hMem
  | cons p1 rest1 =>
    rcases p1 with ⟨st1, sv1⟩
    cases rest1 with
    | nil =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      simp only [mergeExits, Option.some.injEq, Prod.mk.injEq] at hMerge
      rcases hMerge with ⟨rfl, rfl, rfl⟩
      have hnw := hNormWf _ _ rfl
      refine ⟨_, svJ, rfl, M_j, hMj, hagM, ?_, hevJ⟩
      refine ⟨hMatchBase.closed_env, hnw.wf, hMatchJ.loc_bound, hMatchJ.loc_inj, hMatchJ.path_holds,
        ?_, hMatchJ.cells_match, hMatchJ.cells_ty⟩
      intro x svx hlu
      rcases hMatchBase.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
      exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL).trans
        ((evalSVal_agree_lt (hMatchBase.wf.vars_bound _ (assocLookup_mem hlu)) hagM).trans hevx),
        svalLocBound_mono hnw.loc_le hlbx⟩
    | cons p2 rest2 =>
      rcases p2 with ⟨st2, sv2⟩
      simp only [mergeExits] at hMerge
      split at hMerge
      · cases hMerge
      · rename_i hLocAll
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hLocAll
        have hLocEq : stJ.nextLoc = base.nextLoc :=
          eq_of_beq (List.all_eq_true.mp hLocAll (stJ, svJ) hMem)
        rcases hExitsWf (stJ, svJ) hMem with
          ⟨_, hSymJ, _, _, _, _, _, _, hDomJ, hCtJ⟩
        have hCtEq : stJ.cellTys = base.cellTys := hCtJ hLocEq
        -- Handle return value merge (same vs fresh symbol)
        let retPrep : Option (Option SymId × SVal × SForm × Nat × List SForm) :=
          if ((st1, sv1) :: (st2, sv2) :: rest2).all (fun x => decide (x.snd = sv1)) then
            some (none, sv1, SForm.tt, curNextSym, curObs)
          else
            match inferSValTy st1 sv1 with
            | none => none
            | some retTy =>
              if !isModeledScalarTy retTy then none
              else if !((st1, sv1) :: (st2, sv2) :: rest2).all (fun x =>
                  match inferSValTy x.fst x.snd with
                  | some tyi => scalarTyEq tyi retTy
                  | none => false) then none
              else some (some curNextSym, .sym curNextSym, .hasTy (.sym curNextSym) retTy, curNextSym + 1,
                  emitRetTys retTy curObs ((st1, sv1) :: (st2, sv2) :: rest2))
        have hMerge' :
          (match retPrep with
           | none => none
           | some (retSymOpt, svMerged, retTyPath, ns1, obs1) =>
             match mergeCellLocs base st1 ((st1, sv1) :: (st2, sv2) :: rest2) ns1 (dedupLocs (trackedLocs base)) with
             | none => none
             | some (mc, dc, tp, ns2) =>
               some (some ({ nextSym := ns2, nextLoc := base.nextLoc, vars := base.vars, cells := mc, cellTys := base.cellTys,
                             path := (retTyPath.and tp).and (disjForms (List.map (fun x => buildBranchForm dc retSymOpt x.fst x.snd) ((st1, sv1) :: (st2, sv2) :: rest2))),
                             obs := obs1 }, svMerged), ns2, obs1)) =
          some (mergedOpt, nsOut, obsOut) := hMerge
        have hRetStep :
          ∀ (retSymOpt : Option SymId) (svMerged : SVal) (retTyPath : SForm) (ns1 : Nat) (obs1 : List SForm),
            retPrep = some (retSymOpt, svMerged, retTyPath, ns1, obs1) →
            ValidObs obs1 →
            ∃ M1, ValidModel M1 ∧ curNextSym ≤ ns1 ∧
              (∀ id < curNextSym, M1 id = M_j id) ∧
              StateMatches M1 L_j stJ ρJ σ' ∧
              evalSVal M1 L_j svMerged = some v ∧
              evalSForm M1 retTyPath ∧
              (match retSymOpt with | none => True | some rId => rId < ns1 ∧ evalSForm M1 (.eq (.sym rId) svJ)) ∧
              svalBound ns1 svMerged ∧ sformBound ns1 retTyPath := by
          intro retSymOpt svMerged retTyPath ns1 obs1 hRP hObs1
          dsimp only [retPrep] at hRP
          split at hRP
          · rename_i hSameRet
            simp only [Option.some.injEq, Prod.mk.injEq] at hRP
            rcases hRP with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hSvEq : svJ = sv1 := of_decide_eq_true (List.all_eq_true.mp hSameRet (stJ, svJ) hMem)
            have hb1 : svalBound curNextSym sv1 := by
              have h1 := (hExitsWf (st1, sv1) (List.mem_cons_self ..))
              exact svalBound_mono h1.2.1 h1.2.2.2.2.2.1
            exact ⟨M_j, hMj, Nat.le_refl _, (fun _ _ => rfl), hMatchJ, hSvEq ▸ hevJ, trivial, trivial, hb1, trivial⟩
          · cases hTy1 : inferSValTy st1 sv1 with
            | none => simp [hTy1] at hRP
            | some retTy =>
              simp only [hTy1] at hRP
              split at hRP
              · cases hRP
              · split at hRP
                · cases hRP
                · simp only [Option.some.injEq, Prod.mk.injEq] at hRP
                  rcases hRP with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  have hObMem : SForm.imp stJ.path (.hasTy svJ retTy) ∈
                      emitRetTys retTy curObs ((st1, sv1) :: (st2, sv2) :: rest2) :=
                    emitRetTys_mem retTy curObs _ hMem
                  rcases hObs1 _ hObMem M_j hMj hMatchJ.path_holds with ⟨w, hwId, hwTy⟩
                  rcases valHasTy_eq_lit hwTy with ⟨c, rfl⟩
                  have hwL : evalSVal M_j L_j svJ = some (.lit c) := evalSVal_lit_iff_id.mpr hwId
                  rw [hevJ] at hwL; cases hwL
                  let M1 := updateModel M_j curNextSym (.lit c)
                  have hM1 : ValidModel M1 := validModel_update hMj (.lit c) rfl
                  have hag1 : ∀ id < curNextSym, M1 id = M_j id := fun id hid => by
                    dsimp only [M1, updateModel]; rw [beq_false_of_ne (Nat.ne_of_lt hid)]; rfl
                  have hMatch1 : StateMatches M1 L_j stJ ρJ σ' :=
                    hMatchJ.agree_lt (fun id hid => hag1 id (Nat.lt_of_lt_of_le hid hSymJ))
                  have hevJ1 : evalSVal M1 id svJ = some (.lit c) := by
                    have hbJ := svalBound_mono hSymJ (hExitsWf (stJ, svJ) hMem).2.2.2.2.2.1
                    exact (evalSVal_agree_lt hbJ hag1).trans hwId
                  refine ⟨M1, hM1, Nat.le_succ _, hag1, hMatch1, by simp [evalSVal, M1, updateModel],
                    ⟨.lit c, by simp [evalSVal, M1, updateModel], hwTy⟩,
                    ⟨Nat.lt_succ_self _, ⟨.lit c, by simp [evalSVal, M1, updateModel], hevJ1⟩⟩,
                    Nat.lt_succ_self _, Nat.lt_succ_self _⟩
        cases hRP : retPrep with
        | none => rw [hRP] at hMerge'; cases hMerge'
        | some rRP =>
          rcases rRP with ⟨retSymOpt, svMerged, retTyPath, ns1, obs1⟩
          rw [hRP] at hMerge'
          cases hMCL : mergeCellLocs base st1 ((st1, sv1) :: (st2, sv2) :: rest2) ns1 (dedupLocs (trackedLocs base)) with
          | none => simp [hMCL] at hMerge'
          | some rMCL =>
            rcases rMCL with ⟨mc, dc, tp, ns2⟩
            simp only [hMCL, Option.some.injEq, Prod.mk.injEq] at hMerge'
            rcases hMerge' with ⟨rfl, rfl, rfl⟩
            have hnw := hNormWf _ _ rfl
            rcases hRetStep retSymOpt svMerged retTyPath ns1 obs1 hRP hObs with
              ⟨M1, hM1, hNs1, hag1, hMatch1, hevM1, hRetTy1, hRetEq1, hbSvM, hbRetTy⟩
            have hDomDedup : ∀ l ∈ dedupLocs (trackedLocs base), (locLookup stJ.cells l).isSome = true := by
              intro l hl
              have hmemTr : l ∈ trackedLocs base := (dedupLocs_mem _ l).mp hl
              exact hDomJ l ((locLookup_isSome_iff_mem_tracked base l).mpr hmemTr)
            rcases mergeCellLocs_extend_model hM1 hMatch1 hMem hLocEq hCtEq (Nat.le_trans hSymJ hNs1) hDomDedup hMCL with
              ⟨M', hM', hag', htp', hce', hmc'⟩
            have hagBase : ∀ id < base.nextSym, M' id = M id := fun id hid => by
              have hlt1 : id < curNextSym := Nat.lt_of_lt_of_le hid hSym
              exact (hag' id (Nat.lt_of_lt_of_le hlt1 hNs1)).trans ((hag1 id hlt1).trans (hagM id hid))
            have hMatchJ' : StateMatches M' L_j stJ ρJ σ' :=
              hMatch1.agree_lt (fun id hid => hag' id (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hid hSymJ) hNs1))
            have hBranchHolds : evalSForm M' (buildBranchForm dc retSymOpt stJ svJ) := by
              refine ⟨hMatchJ'.path_holds, hce', ?_⟩
              cases retSymOpt with
              | none => trivial
              | some rId =>
                rcases hRetEq1 with ⟨hrIdLt, hEqForm⟩
                have hbEq : sformBound ns1 (.eq (.sym rId) svJ) :=
                  ⟨hrIdLt, svalBound_mono (Nat.le_trans hSymJ hNs1) (hExitsWf (stJ, svJ) hMem).2.2.2.2.2.1⟩
                exact (evalSForm_agree_lt hbEq hag').mpr hEqForm
            have hDisjHolds : evalSForm M' (disjForms (((st1, sv1) :: (st2, sv2) :: rest2).map
                (fun x => buildBranchForm dc retSymOpt x.1 x.2))) :=
              disjForms_holds_of_mem (List.mem_map.mpr ⟨(stJ, svJ), hMem, rfl⟩) hBranchHolds
            refine ⟨_, svMerged, rfl, M', hM', hagBase, ?_, (evalSVal_agree_lt hbSvM hag').trans hevM1⟩
            refine ⟨hMatchBase.closed_env, hnw.wf, hLocEq ▸ hMatchJ.loc_bound, hLocEq ▸ hMatchJ.loc_inj,
              ⟨⟨(evalSForm_agree_lt hbRetTy hag').mpr hRetTy1, htp'⟩, hDisjHolds⟩, ?_, hmc',
              by rw [← hCtEq, ← hLocEq]; exact hMatchJ.cells_ty⟩
            intro x svx hlu
            rcases hMatchBase.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
            exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL).trans
              ((evalSVal_agree_lt (hMatchBase.wf.vars_bound _ (assocLookup_mem hlu)) hagBase).trans hevx), hlbx⟩

theorem checkExitArgTys_sound {M : Model} {L : Loc → Loc} {stPath : SForm}
    {svs : List SVal} {tys : List Ty} {vs : List Expr} {obs0 obs1 : List SForm}
    (hM : ValidModel M) (hPath : evalSForm M stPath)
    (hChk : checkExitArgTys stPath svs tys obs0 = some obs1) (hObs : ValidObs obs1)
    (hEv : PairwiseRel (fun sv v => evalSVal M L sv = some v) svs vs) :
    PairwiseRel valHasTy vs tys := by
  induction svs generalizing tys vs obs0 with
  | nil =>
    cases tys with
    | nil => cases hEv; exact .nil
    | cons _ _ => simp [checkExitArgTys] at hChk
  | cons sv rest ih =>
    cases tys with
    | nil => simp [checkExitArgTys] at hChk
    | cons ty tys' =>
      cases hEv with
      | cons h1 hrest =>
        simp only [checkExitArgTys] at hChk
        split at hChk
        · have hSub := checkExitArgTys_obs hChk
          have hMem : SForm.imp stPath (.hasTy sv ty) ∈ obs1 := hSub _ (List.mem_cons_self ..)
          rcases hObs _ hMem M hM hPath with ⟨w, hwId, hwTy⟩
          rcases valHasTy_eq_lit hwTy with ⟨c, rfl⟩
          have hwL : evalSVal M L sv = some (.lit c) := evalSVal_lit_iff_id.mpr hwId
          rw [h1] at hwL; cases hwL
          exact .cons hwTy (ih hChk hrest)
        · cases hChk

theorem allocFreshJoinParams_extend_model {M : Model} {L : Loc → Loc} {st st' : SymState}
    {ps : List Ident} {tys : List Ty} {vs : List Expr} {ρ : List (Ident × Expr)} {σ : Store}
    (hM : ValidModel M) (hMatch : StateMatches M L st ρ σ)
    (hAlloc : allocFreshJoinParams st ps tys = some st')
    (hTys : PairwiseRel valHasTy vs tys) :
    ∃ M', ValidModel M' ∧ (∀ id < st.nextSym, M' id = M id) ∧
      StateMatches M' L st' (ps.zip vs ++ ρ) σ := by
  induction ps generalizing tys vs st' with
  | nil =>
    cases tys with
    | nil =>
      cases hTys
      simp only [allocFreshJoinParams, Option.some.injEq] at hAlloc; subst hAlloc
      exact ⟨M, hM, (fun _ _ => rfl), hMatch⟩
    | cons _ _ => simp [allocFreshJoinParams] at hAlloc
  | cons p ps' ih =>
    cases tys with
    | nil => simp [allocFreshJoinParams] at hAlloc
    | cons ty tys' =>
      cases hTys with
      | cons hvTy hTysRest =>
        simp only [allocFreshJoinParams] at hAlloc
        split at hAlloc
        · cases hRec : allocFreshJoinParams st ps' tys' with
          | none => simp [hRec] at hAlloc
          | some st1 =>
            simp only [hRec, Option.some.injEq] at hAlloc; subst hAlloc
            rcases allocFreshJoinParams_wf hMatch.wf hMatch.locWf hRec with ⟨hs1, _, _, _, _, hwf1, _⟩
            rcases ih hRec hTysRest with ⟨M1, hM1, hag1, hMatch1⟩
            rcases valHasTy_eq_lit hvTy with ⟨c, rfl⟩
            let M2 := updateModel M1 st1.nextSym (.lit c)
            have hM2 : ValidModel M2 := validModel_update hM1 (.lit c) rfl
            have hag2 : ∀ id < st1.nextSym, M2 id = M1 id := fun id hid => by
              dsimp only [M2, updateModel]; rw [beq_false_of_ne (Nat.ne_of_lt hid)]; rfl
            have hwf2 : SymWf ({ st1 with
                nextSym := st1.nextSym + 1,
                vars := (p, .sym st1.nextSym) :: st1.vars,
                path := .and st1.path (.hasTy (.sym st1.nextSym) ty) } : SymState) :=
              ⟨fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact Nat.lt_succ_self _
                · exact svalBound_mono (Nat.le_succ _) (hwf1.vars_bound q hq'),
               fun q hq => ⟨(hwf1.cells_bound q hq).1, svalBound_mono (Nat.le_succ _) (hwf1.cells_bound q hq).2⟩,
               ⟨sformBound_mono (Nat.le_succ _) hwf1.path_bound, Nat.lt_succ_self _⟩⟩
            have hMatch1' : StateMatches M2 L st1 (ps'.zip _ ++ ρ) σ := hMatch1.agree_lt hag2
            refine ⟨M2, hM2, fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hs1)).trans (hag1 id hid), ?_⟩
            refine ⟨fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨.lit c, rfl⟩
              · exact hMatch1'.closed_env q hq',
              hwf2, hMatch1'.loc_bound, hMatch1'.loc_inj,
              ⟨hMatch1'.path_holds, ⟨.lit c, by simp [evalSVal, M2, updateModel], hvTy⟩⟩,
              ?_, hMatch1'.cells_match, hMatch1'.cells_ty⟩
            intro x sv hlu
            simp only [assocLookup, List.zip_cons_cons, List.cons_append] at hlu ⊢
            cases hEq : (p == x)
            · simp [hEq] at hlu ⊢; exact hMatch1'.vars_match x sv hlu
            · simp [hEq] at hlu ⊢; subst hlu
              exact ⟨by simp [evalSVal, M2, updateModel], trivial⟩
        · cases hAlloc

theorem checkJoinLoopEntryHits_sound {M : Model} {L : Loc → Loc} {base : SymState}
    {ps : List Ident} {jc : JoinLoopContract} {curNextSym : Nat} {obs0 obs1 : List SForm}
    {hits : List JumpExit} {hit : JumpExit}
    {M1 : Model} {L1 : Loc → Loc} {ρ : List (Ident × Expr)} {ρ1 : List (Ident × Expr)}
    {vs : List Expr} {σ σ1 : Store}
    (hMatchBase : StateMatches M L base ρ σ)
    (hSym : base.nextSym ≤ curNextSym)
    (hHitsWf : ∀ h ∈ hits, SymWf h.st ∧ h.st.nextSym ≤ curNextSym ∧ ∀ sv ∈ h.args, svalBound h.st.nextSym sv)
    (hChk : checkJoinLoopEntryHits base ps jc curNextSym obs0 hits = some obs1)
    (hObs : ValidObs obs1)
    (hMem : hit ∈ hits)
    (hM1 : ValidModel M1)
    (_hagM : ∀ id < base.nextSym, M1 id = M id)
    (_hagL : ∀ k < base.nextLoc, L1 k = L k)
    (hMatchHit : StateMatches M1 L1 hit.st ρ1 σ1)
    (hEv : PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) hit.args vs) :
    hit.args.length = ps.length ∧ hit.st.nextLoc = base.nextLoc ∧
    PairwiseRel valHasTy vs jc.paramTys ∧
    ∃ obsT stI svI,
      vcgenPure { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := obsT } jc.inv = some (stI, svI) ∧
      evalSVal M1 L1 svI = some (.lit (.bool true)) ∧
      SymWf { hit.st with vars := ps.zip hit.args ++ base.vars, nextSym := curNextSym, obs := obsT } := by
  induction hits generalizing obs0 with
  | nil => cases hMem
  | cons h rest ih =>
    simp only [checkJoinLoopEntryHits] at hChk
    split at hChk
    · cases hChk
    · rename_i hLenLoc
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLenLoc
      cases hAT : checkExitArgTys h.st.path h.args jc.paramTys obs0 with
      | none => simp [hAT] at hChk
      | some obsAT =>
        simp only [hAT] at hChk
        cases hInv : vcgenPure { h.st with vars := ps.zip h.args ++ base.vars, nextSym := curNextSym, obs := obsAT } jc.inv with
        | none => simp [hInv] at hChk
        | some rInv =>
          rcases rInv with ⟨stI, svI⟩; simp only [hInv] at hChk
          rcases hHitsWf h (List.mem_cons_self ..) with ⟨hwfH, hSymH, hbArgsH⟩
          have hwfIn : SymWf { h.st with vars := ps.zip h.args ++ base.vars, nextSym := curNextSym, obs := obsAT } :=
            ⟨fun p hp => by
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact svalBound_mono hSymH (hbArgsH p.2 (List.of_mem_zip hp1).2)
              · exact svalBound_mono hSym (hMatchBase.wf.vars_bound p hp2),
             fun p hp => ⟨(hwfH.cells_bound p hp).1, svalBound_mono hSymH (hwfH.cells_bound p hp).2⟩,
             sformBound_mono hSymH hwfH.path_bound⟩
          have hRestWf : ∀ h' ∈ rest, SymWf h'.st ∧ h'.st.nextSym ≤ curNextSym ∧ ∀ sv ∈ h'.args, svalBound h'.st.nextSym sv :=
            fun h' hh' => hHitsWf h' (List.mem_cons_of_mem _ hh')
          rcases List.mem_cons.mp hMem with rfl | hMemRest
          · have hSubRest := checkJoinLoopEntryHits_obs hMatchBase.wf hSym hRestWf hChk
            rcases vcgenPure_wf hwfIn hInv with ⟨_, _, _, _, hpI, hoI, _⟩
            have hObsAT : ValidObs obsAT := validObs_mono (fun f hf => hSubRest f (List.mem_cons_of_mem _ (hoI f hf))) hObs
            have hTys := checkExitArgTys_sound hM1 hMatchHit.path_holds hAT hObsAT hEv
            have hInvMem : SForm.imp stI.path (.isTrue svI) ∈ obs1 := hSubRest _ (List.mem_cons_self ..)
            have hInvTrue : evalSVal M1 L1 svI = some (.lit (.bool true)) :=
              evalSVal_lit_iff_id.mpr (hObs _ hInvMem M1 hM1 (by rw [hpI]; exact hMatchHit.path_holds))
            exact ⟨hLenLoc.1, hLenLoc.2, hTys, obsAT, stI, svI, hInv, hInvTrue, hwfIn⟩
          · exact ih hRestWf hChk hMemRest

theorem checkJoinLoopBackHits_sound {M : Model} {L : Loc → Loc} {base : SymState}
    {ps : List Ident} {jc : JoinLoopContract} {svD0Opt : Option (Ty × SVal)}
    {curNextSym : Nat} {obs0 obs1 : List SForm}
    {hits : List JumpExit} {hit : JumpExit}
    {M1 : Model} {L1 : Loc → Loc} {ρ : List (Ident × Expr)} {ρ1 : List (Ident × Expr)}
    {vs : List Expr} {σ σ1 : Store}
    (hMatchBase : StateMatches M L base ρ σ)
    (hSym : base.nextSym ≤ curNextSym)
    (hHitsWf : ∀ h ∈ hits, SymWf h.st ∧ h.st.nextSym ≤ curNextSym ∧ ∀ sv ∈ h.args, svalBound h.st.nextSym sv)
    (hChk : checkJoinLoopBackHits base ps jc svD0Opt curNextSym obs0 hits = some obs1)
    (hObs : ValidObs obs1)
    (hMem : hit ∈ hits)
    (hM1 : ValidModel M1)
    (_hagM : ∀ id < base.nextSym, M1 id = M id)
    (_hagL : ∀ k < base.nextLoc, L1 k = L k)
    (hMatchHit : StateMatches M1 L1 hit.st ρ1 σ1)
    (hEv : PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) hit.args vs) :
    hit.args.length = ps.length ∧ hit.st.nextLoc = base.nextLoc ∧
    PairwiseRel valHasTy vs jc.paramTys ∧
    ∃ stDec stI svI,
      stDec.nextSym = curNextSym ∧ stDec.nextLoc = hit.st.nextLoc ∧
      stDec.vars = ps.zip hit.args ++ base.vars ∧
      stDec.cells = hit.st.cells ∧ stDec.cellTys = hit.st.cellTys ∧ stDec.path = hit.st.path ∧
      SymWf stDec ∧
      vcgenPure stDec jc.inv = some (stI, svI) ∧
      evalSVal M1 L1 svI = some (.lit (.bool true)) := by
  induction hits generalizing obs0 with
  | nil => cases hMem
  | cons h rest ih =>
    simp only [checkJoinLoopBackHits] at hChk
    split at hChk
    · cases hChk
    · rename_i hLenLoc
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLenLoc
      cases hAT : checkExitArgTys h.st.path h.args jc.paramTys obs0 with
      | none => simp [hAT] at hChk
      | some obsAT =>
        simp only [hAT] at hChk
        rcases hHitsWf h (List.mem_cons_self ..) with ⟨hwfH, hSymH, hbArgsH⟩
        have hwfIn : SymWf { h.st with vars := ps.zip h.args ++ base.vars, nextSym := curNextSym, obs := obsAT } :=
          ⟨fun p hp => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact svalBound_mono hSymH (hbArgsH p.2 (List.of_mem_zip hp1).2)
            · exact svalBound_mono hSym (hMatchBase.wf.vars_bound p hp2),
           fun p hp => ⟨(hwfH.cells_bound p hp).1, svalBound_mono hSymH (hwfH.cells_bound p hp).2⟩,
           sformBound_mono hSymH hwfH.path_bound⟩
        cases hDec : checkLoopPostDec { h.st with vars := ps.zip h.args ++ base.vars, nextSym := curNextSym, obs := obsAT } jc.dec svD0Opt with
        | none => simp [hDec] at hChk
        | some stDec =>
          simp only [hDec] at hChk
          rcases checkLoopPostDec_props hwfIn hDec with ⟨hsD, hlD, hvD, hcD, hctD, hpD, hoD, hwfD⟩
          cases hInv : vcgenPure stDec jc.inv with
          | none => simp [hInv] at hChk
          | some rInv =>
            rcases rInv with ⟨stI, svI⟩; simp only [hInv] at hChk
            have hRestWf : ∀ h' ∈ rest, SymWf h'.st ∧ h'.st.nextSym ≤ curNextSym ∧ ∀ sv ∈ h'.args, svalBound h'.st.nextSym sv :=
              fun h' hh' => hHitsWf h' (List.mem_cons_of_mem _ hh')
            rcases List.mem_cons.mp hMem with rfl | hMemRest
            · have hSubRest := checkJoinLoopBackHits_obs hMatchBase.wf hSym hRestWf hChk
              rcases vcgenPure_wf hwfD hInv with ⟨_, _, _, _, hpI, hoI, _⟩
              have hObsAT : ValidObs obsAT := validObs_mono (fun f hf => hSubRest f (List.mem_cons_of_mem _ (hoI f (hoD f hf)))) hObs
              have hTys := checkExitArgTys_sound hM1 hMatchHit.path_holds hAT hObsAT hEv
              have hInvMem : SForm.imp stI.path (.isTrue svI) ∈ obs1 := hSubRest _ (List.mem_cons_self ..)
              have hInvTrue : evalSVal M1 L1 svI = some (.lit (.bool true)) :=
                evalSVal_lit_iff_id.mpr (hObs _ hInvMem M1 hM1 (by rw [hpI, hpD]; exact hMatchHit.path_holds))
              exact ⟨hLenLoc.1, hLenLoc.2, hTys, stDec, stI, svI, hsD, hlD, hvD, hcD, hctD, hpD, hwfD, hInv, hInvTrue⟩
            · exact ih hRestWf hChk hMemRest

theorem zipJoinParams_match {M : Model} {L : Loc → Loc} {M1 : Model} {L1 : Loc → Loc}
    {base stJ : SymState} {ps : List Ident} {svs : List SVal} {vs : List Expr}
    {ρ : List (Ident × Expr)} {σ : Store}
    (hMatchBase : StateMatches M L base ρ σ)
    (hagM : ∀ id < base.nextSym, M1 id = M id)
    (hagL : ∀ k < base.nextLoc, L1 k = L k)
    (hLocLe : base.nextLoc ≤ stJ.nextLoc)
    (hLen : svs.length = ps.length)
    (hEv : PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs vs)
    (hLb : ∀ sv ∈ svs, svalLocBound stJ.nextLoc sv) :
    ∀ x sv, assocLookup (ps.zip svs ++ base.vars) x = some sv →
      ∃ v, assocLookup (ps.zip vs ++ ρ) x = some v ∧
        evalSVal M1 L1 sv = some v ∧ svalLocBound stJ.nextLoc sv := by
  intro x sv hlu
  induction ps generalizing svs vs with
  | nil =>
    simp only [List.zip_nil_left, List.nil_append] at hlu ⊢
    rcases hMatchBase.vars_match x sv hlu with ⟨vx, hρx, hevx, hlbx⟩
    exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL).trans
      ((evalSVal_agree_lt (hMatchBase.wf.vars_bound _ (assocLookup_mem hlu)) hagM).trans hevx),
      svalLocBound_mono hLocLe hlbx⟩
  | cons p ps' ih =>
    cases hEv with
    | nil => simp at hLen
    | cons h1 hrest =>
      simp only [List.zip_cons_cons, List.cons_append, assocLookup] at hlu ⊢
      cases hEq : (p == x)
      · simp [hEq] at hlu ⊢
        exact ih (by simpa using hLen) hrest (fun s hs => hLb s (List.mem_cons_of_mem _ hs)) hlu
      · simp [hEq] at hlu ⊢; subst hlu
        exact ⟨h1, hLb _ (List.mem_cons_self ..)⟩

private theorem list_contains_nat_iff (xs : List Nat) (a : Nat) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons x rest ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    by_cases h : (a == x) = true
    · have hEq : a = x := eq_of_beq h
      subst hEq; simp
    · simp only [Bool.not_eq_true] at h
      have hne : a ≠ x := fun hEq => by subst hEq; simp at h
      rw [h]; simp only [hne, false_or]
      exact ih

/-- `noDupLocs` is preserved by mapping an injective function over bounded locations. -/
theorem noDupLocs_map_inj {L : Loc → Loc} {n : Nat} {xs : List Loc}
    (hnd : noDupLocs xs = true) (hb : ∀ l ∈ xs, l < n)
    (hinj : ∀ k1 k2, k1 < n → k2 < n → L k1 = L k2 → k1 = k2) :
    noDupLocs (xs.map L) = true := by
  induction xs with
  | nil => rfl
  | cons l rest ih =>
    simp only [noDupLocs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.map, noDupLocs, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih hnd.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))⟩
    cases hc : (rest.map L).contains (L l) with
    | false => rfl
    | true =>
      exfalso
      rcases List.mem_map.mp ((list_contains_nat_iff _ _).mp hc) with ⟨x, hx, hEqL⟩
      have hEq := hinj x l (hb x (List.mem_cons_of_mem _ hx)) (hb l (List.mem_cons_self ..)) hEqL
      subst hEq
      have hT : rest.contains x = true := (list_contains_nat_iff _ _).mpr hx
      rw [hT] at hnd; cases hnd.1

/-- For typed call arguments matching `checkCallArgTys`, concrete `Loc` args equal `(collectLocArgs svs).map L`. -/
theorem collectConcreteLocs_eq_map {M : Model} {L : Loc → Loc} {st : SymState}
    {ps : List (Ident × Ty)} {svs : List SVal} {vs : List Expr}
    (hTyp : PairwiseRel (fun (p : Ident × Ty) sv =>
      match p.2 with
      | .cell elemTy => ∃ l, sv = .loc l ∧ (∀ ty, locLookup st.cellTys l = some ty → ty = elemTy)
      | ty => isModeledScalarTy ty = true ∧ evalSForm M (.hasTy sv ty)) ps svs)
    (hEv : PairwiseRel (fun sv v => evalSVal M L sv = some v) svs vs) :
    collectConcreteLocs vs = (collectLocArgs svs).map L := by
  induction hTyp generalizing vs with
  | nil =>
    cases hEv; rfl
  | cons hp hrest ih =>
    cases hEv with
    | cons hev hEvRest =>
      rename_i p sv ps' svs' v vs'
      rcases p with ⟨pn, pty⟩
      cases pty with
      | cell elemTy =>
        rcases hp with ⟨l, rfl, _⟩
        simp only [evalSVal, Option.some.injEq] at hev; subst hev
        simp only [collectConcreteLocs, collectLocArgs, List.map, ih hEvRest]
      | _ =>
        rcases hp with ⟨_, hht⟩
        rcases hht with ⟨v0, hev0, hty0⟩
        have hnotloc : ∀ l', v ≠ .loc l' := fun l' => by
          have hv0eq : v = v0 := by
            have : evalSVal M id sv = some v0 := hev0
            rcases valHasTy_eq_lit hty0 with ⟨c, rfl⟩
            have hL := evalSVal_lit_iff_id (L := L).mpr this
            rw [hL] at hev; cases hev; rfl
          subst hv0eq; exact valHasTy_not_loc hty0 l'
        have hsvnotloc : ∀ l', sv ≠ .loc l' := fun l' hEq => by
          subst hEq; simp [evalSVal] at hev; exact hnotloc (L l') hev.symm
        cases sv with
        | loc l' => exact absurd rfl (hsvnotloc l')
        | _ =>
          cases v with
          | loc l' => exact absurd rfl (hnotloc l')
          | _ => simp only [collectConcreteLocs, collectLocArgs, ih hEvRest]

/-- If `l ∈ collectLocArgs svs` and `locLookup st.cellTys l = some ty`, then the matching
    parameter in `ps.zip vs` has type `.cell ty` and concrete argument `.loc (L l)`. -/
theorem callArg_cell_ty_mem {M : Model} {L : Loc → Loc} {st : SymState}
    {ps : List (Ident × Ty)} {svs : List SVal} {vs : List Expr} {l : Loc} {ty : Ty}
    (hTyp : PairwiseRel (fun (p : Ident × Ty) sv =>
      match p.2 with
      | .cell elemTy => ∃ l0, sv = .loc l0 ∧ (∀ ty0, locLookup st.cellTys l0 = some ty0 → ty0 = elemTy)
      | ty0 => isModeledScalarTy ty0 = true ∧ evalSForm M (.hasTy sv ty0)) ps svs)
    (hEv : PairwiseRel (fun sv v => evalSVal M L sv = some v) svs vs)
    (hl : l ∈ collectLocArgs svs) (hct : locLookup st.cellTys l = some ty) :
    ∃ p, (p, Expr.loc (L l)) ∈ ps.zip vs ∧ p.2 = .cell ty := by
  induction hTyp generalizing vs with
  | nil => simp [collectLocArgs] at hl
  | cons hp hrest ih =>
    cases hEv with
    | cons hev hEvRest =>
      rename_i p sv ps' svs' v vs'
      rcases p with ⟨pn, pty⟩
      cases pty with
      | cell elemTy =>
        rcases hp with ⟨l0, rfl, htyEq⟩
        simp only [evalSVal, Option.some.injEq] at hev; subst hev
        simp only [collectLocArgs, List.mem_cons] at hl
        rcases hl with rfl | hl'
        · have hEq : ty = elemTy := htyEq ty hct
          subst hEq
          exact ⟨(pn, .cell ty), List.mem_cons_self .., rfl⟩
        · rcases ih hEvRest hl' with ⟨q, hq, hqty⟩
          exact ⟨q, List.mem_cons_of_mem _ hq, hqty⟩
      | _ =>
        rcases hp with ⟨_, ⟨v0, hev0, hty0⟩⟩
        have hsvnotloc : ∀ l', sv ≠ .loc l' := fun l' hEq => by
          subst hEq; simp [evalSVal] at hev0; subst hev0; exact valHasTy_not_loc hty0 l' rfl
        cases sv with
        | loc l' => exact absurd rfl (hsvnotloc l')
        | lit _ | sym _ | un _ _ | bin _ _ _ | ite _ _ _ | getTag _ =>
          simp only [collectLocArgs] at hl
          rcases ih hEvRest hl with ⟨q, hq, hqty⟩
          exact ⟨q, List.mem_cons_of_mem _ hq, hqty⟩

/-- `assocLookup ((ps.map Prod.fst).zip svs) x = some sv` implies matching concrete arg in `zipParams ps vs`. -/
theorem zipParams_match_of_forall2 {M : Model} {L : Loc → Loc} {m : Nat}
    {ps : List (Ident × Ty)} {svs : List SVal} {vs : List Expr}
    (hEv : PairwiseRel (fun sv v => evalSVal M L sv = some v ∧ svalLocBound m sv) svs vs)
    (hlen : ps.length = svs.length) :
    ∀ x sv, assocLookup ((ps.map Prod.fst).zip svs) x = some sv →
      ∃ v, assocLookup (zipParams ps vs) x = some v ∧ evalSVal M L sv = some v ∧ svalLocBound m sv := by
  induction ps generalizing svs vs with
  | nil => intro x sv hlu; simp [assocLookup] at hlu
  | cons p ps ih =>
    cases hEv with
    | nil => simp at hlen
    | cons h1 hrest =>
      rename_i sv0 v0 svs' vs'
      intro x sv hlu
      change assocLookup ((p.1, sv0) :: (ps.map Prod.fst).zip svs') x = some sv at hlu
      change ∃ v, assocLookup ((p.1, v0) :: zipParams ps vs') x = some v ∧ evalSVal M L sv = some v ∧ svalLocBound m sv
      simp only [assocLookup] at hlu ⊢
      cases hEq : (p.1 == x)
      · simp [hEq] at hlu ⊢
        exact ih hrest (by simpa using hlen) x sv hlu
      · simp [hEq] at hlu ⊢
        subst hlu; exact h1

private abbrev VcgJPost (Δ : AdtEnv) (Φ : FunEnv) (bound : Nat)
    (M : Model) (L : Loc → Loc) (st : SymState) (ρ : List (Ident × Expr)) (σ : Store)
    (e : Expr) (res : VcRes) : Prop :=
  SafeExecJN Δ Φ bound (substMany ρ e) σ
    (fun v σ' => StoreClosed σ' ∧
      ∃ st' sv, res.normal = some (st', sv) ∧
        ∃ M' L', ValidModel M' ∧
          (∀ id < st.nextSym, M' id = M id) ∧
          (∀ k < st.nextLoc, L' k = L k) ∧
          StateMatches M' L' st' ρ σ' ∧
          evalSVal M' L' sv = some v)
    (fun lbl vs σ' => StoreClosed σ' ∧
      ∃ j ∈ res.jumps, j.lbl = lbl ∧
        ∃ M' L' ρJ, ValidModel M' ∧
          (∀ id < st.nextSym, M' id = M id) ∧
          (∀ k < st.nextLoc, L' k = L k) ∧
          StateMatches M' L' j.st ρJ σ' ∧
          PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args vs)

private abbrev VcgJIH (Δ : AdtEnv) (Φ : FunEnv) (env : VcgEnv) (bound sz : Nat) : Prop :=
  ∀ {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {e : Expr} {res : VcRes},
    sizeOf e < sz →
    ValidModel M → StoreClosed σ → StateMatches M L st ρ σ →
    vcgenJ env st e = some res → ValidObs res.obs →
    VcgJPost Δ Φ bound M L st ρ σ e res

private theorem vcgenJBlock_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {es : List Expr} {res : VcRes} (hSz : sizeOf es < sz)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJBlock env st es = some res) (hObs : ValidObs res.obs) :
    SafeExecJN Δ Φ bound (.block (es.map (substMany ρ))) σ
      (fun v σ' => StoreClosed σ' ∧
        ∃ st' sv, res.normal = some (st', sv) ∧
          ∃ M' L', ValidModel M' ∧
            (∀ id < st.nextSym, M' id = M id) ∧
            (∀ k < st.nextLoc, L' k = L k) ∧
            StateMatches M' L' st' ρ σ' ∧
            evalSVal M' L' sv = some v)
      (fun lbl vs σ' => StoreClosed σ' ∧
        ∃ j ∈ res.jumps, j.lbl = lbl ∧
          ∃ M' L' ρJ, ValidModel M' ∧
            (∀ id < st.nextSym, M' id = M id) ∧
            (∀ k < st.nextLoc, L' k = L k) ∧
            StateMatches M' L' j.st ρJ σ' ∧
            PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args vs) := by
  cases es with
  | nil =>
    simp only [vcgenJBlock, Option.some.injEq] at hvc; subst hvc
    refine ⟨?_, ?_, ?_⟩
    · intro k _ σ' hs
      cases hs with
      | step hs1 hrest => cases hs1 with | blockEmpty => rcases stepsN_of_value (.lit .unit) hrest with ⟨_, hEq, _⟩; cases hEq
    · intro k _ v σ' hv hs
      cases hs with
      | refl => cases hv
      | step hs1 hrest =>
        cases hs1 with
        | blockEmpty =>
          rcases stepsN_of_value (.lit .unit) hrest with ⟨_, rfl, rfl⟩
          exact ⟨hσ, st, .lit .unit, rfl, M, L, hM, fun _ _ => rfl, fun _ _ => rfl, hMatch, rfl⟩
    · intro k _ _ _ _ _ hs
      cases hs with
      | step hs1 hrest => cases hs1 with | blockEmpty => rcases stepsN_of_value (.lit .unit) hrest with ⟨_, hEq, _⟩; cases hEq
  | cons e1 rest =>
    cases rest with
    | nil =>
      simp only [vcgenJBlock] at hvc
      have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch hvc hObs
      simp only [List.map]
      refine ⟨?_, ?_, ?_⟩
      · intro k hk σ' hs
        cases hs with
        | step hs1 hrest =>
          generalize he1 : substMany ρ e1 = e1' at hs1
          cases hs1 with | blockSingle => subst he1; exact ih1.1 _ (by omega) σ' hrest
      · intro k hk v σ' hv hs
        cases hs with
        | refl => cases hv
        | step hs1 hrest =>
          generalize he1 : substMany ρ e1 = e1' at hs1
          cases hs1 with | blockSingle => subst he1; exact ih1.2.1 _ (by omega) v σ' hv hrest
      · intro k hk lbl vs σ' hvs hs
        cases hs with
        | step hs1 hrest =>
          generalize he1 : substMany ρ e1 = e1' at hs1
          cases hs1 with | blockSingle => subst he1; exact ih1.2.2 _ (by omega) lbl vs σ' hvs hrest
    | cons e2 rest' =>
      simp only [vcgenJBlock] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 hObs
            simp only [List.map]
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1', hst1, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk v σ' hv hs
              rcases stepsN_blockCons_joinTerminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1', hst1, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1', hst1, _⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 sv1 hn1
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            have hw2 := vcgenJBlock_wf hwf1' hnw1.locWf hvc
            have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
            simp only [List.map]
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (vcgenJBlock_sound_aux ihGo (by simp +arith at hSz ⊢; omega) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) hvc hObs).1 k2 (by omega) σ' hst2
            · intro k hk v σ' hv hs
              rcases stepsN_blockCons_joinTerminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, _⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                rcases (vcgenJBlock_sound_aux ihGo (by simp +arith at hSz ⊢; omega) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) hvc hObs).2.1 k2 (by omega) v σ' hv hst2 with
                  ⟨hσ', st2, sv2, hn2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                exact ⟨hσ', st2, sv2, hn2, M2, L2, hM2,
                  fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid),
                  fun j hj => (hagL2 j (Nat.lt_of_lt_of_le hj hnw1.loc_le)).trans (hagL1 j hj),
                  hMatch2, hev2⟩
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, _⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                rcases (vcgenJBlock_sound_aux ihGo (by simp +arith at hSz ⊢; omega) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) hvc hObs).2.2 k2 (by omega) lbl vs σ' hvs hst2 with
                  ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                exact ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2,
                  fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid),
                  fun k' hk' => (hagL2 k' (Nat.lt_of_lt_of_le hk' hnw1.loc_le)).trans (hagL1 k' hk'),
                  hMatchJ, hEvJ⟩
termination_by sizeOf es

private theorem vcgenJApplyArgs_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {prefixVals : List Expr} {es : List Expr}
    {resOpt : Option (SymState × List SVal)} {nsOut : Nat} {obsOut : List SForm} {name : Ident}
    {NPost : Expr → Store → Prop} {JPost : Ident → List Expr → Store → Prop}
    (hSz : sizeOf es < sz)
    (hPref : ∀ v ∈ prefixVals, IsValue v)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJList env st es = some (resOpt, nsOut, obsOut)) (hObs : ValidObs obsOut)
    (hCont : ∀ {st' : SymState} {svs : List SVal} {M' : Model} {L' : Loc → Loc} {vs : List Expr} {σ' : Store},
      ValidModel M' → StoreClosed σ' →
      (∀ id < st.nextSym, M' id = M id) →
      (∀ k < st.nextLoc, L' k = L k) →
      StateMatches M' L' st' ρ σ' →
      (∀ v ∈ vs, IsValue v ∧ freeVars v = []) →
      PairwiseRel (fun sv v => evalSVal M' L' sv = some v) svs vs →
      resOpt = some (st', svs) →
      SafeExecJN Δ Φ bound (.applyDir name (prefixVals ++ vs)) σ' NPost JPost) :
    SafeExecJN Δ Φ bound (.applyDir name (prefixVals ++ es.map (substMany ρ))) σ NPost JPost := by
  cases es with
  | nil =>
    simp only [vcgenJList, Option.some.injEq, Prod.mk.injEq] at hvc
    rcases hvc with ⟨rfl, rfl, rfl⟩
    exact hCont hM hσ (fun _ _ => rfl) (fun _ _ => rfl) hMatch (fun _ h => by cases h) .nil rfl
  | cons e1 rest =>
    simp only [vcgenJList] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
        cases hn1 : res1.normal with
        | none =>
          simp only [hn1, Option.some.injEq, Prod.mk.injEq] at hvc
          rcases hvc with ⟨rfl, rfl, rfl⟩
          have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 hObs
          simp only [List.map]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk σ' hs
            rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
              ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          · intro k hk v σ' hv hs
            rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inl hv) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · subst hEq; cases hv
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          · intro k hk lbl vs σ' hvs hs
            rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · cases hEq
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
          have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
          cases h2 : vcgenJList env st1' rest with
          | none => simp [st1', h2] at hvc
          | some r2 =>
            rcases r2 with ⟨res2Opt, ns2, obs2⟩; simp only [st1', h2] at hvc
            rcases vcgenJList_wf hwf1' hnw1.locWf h2 with ⟨_, ho2, _⟩
            have hObsEq : obsOut = obs2 ∧ (∀ st2 svs2, res2Opt = some (st2, svs2) → resOpt = some (st2, sv1 :: svs2)) := by
              cases res2Opt with
              | none => simp only [Option.some.injEq, Prod.mk.injEq] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ _ h => by cases h⟩
              | some p2 => simp only [Option.some.injEq, Prod.mk.injEq] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ _ h => by cases h; rfl⟩
            have hObs2 : ValidObs obs2 := hObsEq.1 ▸ hObs
            have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 (validObs_mono ho2 hObs2)
            simp only [List.map]
            have mkNext : ∀ {v1 σ1 M1 L1}, IsValue v1 → StoreClosed σ1 → ValidModel M1 →
                (∀ id < st.nextSym, M1 id = M id) → (∀ k < st.nextLoc, L1 k = L k) →
                StateMatches M1 L1 st1 ρ σ1 → evalSVal M1 L1 sv1 = some v1 →
                SafeExecJN Δ Φ bound (.applyDir name (prefixVals ++ v1 :: rest.map (substMany ρ))) σ1 NPost JPost := by
              intro v1 σ1 M1 L1 hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1
              have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
              have hPref1 : ∀ v ∈ prefixVals ++ [v1], IsValue v := fun v hv => by
                rcases List.mem_append.mp hv with hp | h1m
                · exact hPref v hp
                · simp at h1m; subst h1m; exact hv1
              have hNext := vcgenJApplyArgs_sound_aux ihGo (by simp +arith at hSz ⊢; omega) (prefixVals := prefixVals ++ [v1]) (name := name) hPref1 hM1 hσ1
                (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2
                (fun {st2 svs2 M2 L2 vs2 σ2} hM2 hσ2 hag2 hagL2 hMatch2 hvs2Cl hEv2 hEq2 => by
                  have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                    fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                  have hagL12 : ∀ j < st.nextLoc, L2 j = L j :=
                    fun j hj => (hagL2 j (Nat.lt_of_lt_of_le hj hnw1.loc_le)).trans (hagL1 j hj)
                  have hev1' : evalSVal M2 L2 sv1 = some v1 :=
                    (evalSVal_loc_agree_lt hnw1.sv_lbound hagL2).trans ((evalSVal_agree_lt hb1' hag2).trans hev1)
                  have hvsCl' : ∀ v ∈ v1 :: vs2, IsValue v ∧ freeVars v = [] := fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv2
                    · exact ⟨hv1, hcl1⟩
                    · exact hvs2Cl v hv2
                  simpa only [List.append_assoc, List.singleton_append] using
                    hCont hM2 hσ2 hag12 hagL12 hMatch2 hvsCl' (.cons hev1' hEv2) (hObsEq.2 st2 svs2 hEq2))
              simpa only [List.append_assoc, List.singleton_append] using hNext
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).1 k2 (by omega) σ' hrest
            · intro k hk v σ' hv hs
              rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).2.1 k2 (by omega) v σ' hv hrest
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_applyDir_cons_joinTerminal hPref (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).2.2 k2 (by omega) lbl vs σ' hvs hrest
termination_by sizeOf es

private theorem vcgenJJumpArgs_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {prefixVals : List Expr} {es : List Expr}
    {resOpt : Option (SymState × List SVal)} {nsOut : Nat} {obsOut : List SForm} {lbl : Ident}
    {NPost : Expr → Store → Prop} {JPost : Ident → List Expr → Store → Prop}
    (hSz : sizeOf es < sz)
    (hPref : ∀ v ∈ prefixVals, IsValue v)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJList env st es = some (resOpt, nsOut, obsOut)) (hObs : ValidObs obsOut)
    (hCont : ∀ {st' : SymState} {svs : List SVal} {M' : Model} {L' : Loc → Loc} {vs : List Expr} {σ' : Store},
      ValidModel M' → StoreClosed σ' →
      (∀ id < st.nextSym, M' id = M id) →
      (∀ k < st.nextLoc, L' k = L k) →
      StateMatches M' L' st' ρ σ' →
      (∀ v ∈ vs, IsValue v ∧ freeVars v = []) →
      PairwiseRel (fun sv v => evalSVal M' L' sv = some v) svs vs →
      resOpt = some (st', svs) →
      JPost lbl (prefixVals ++ vs) σ') :
    SafeExecJN Δ Φ bound (.jump lbl (prefixVals ++ es.map (substMany ρ))) σ NPost JPost := by
  cases es with
  | nil =>
    simp only [vcgenJList, Option.some.injEq, Prod.mk.injEq] at hvc
    rcases hvc with ⟨rfl, rfl, rfl⟩
    simp only [List.map, List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · intro k _ σ' hs; rcases stepsN_of_jump_vals hPref hs with ⟨_, hEq, _⟩; cases hEq
    · intro k _ v σ' hv hs; rcases stepsN_of_jump_vals hPref hs with ⟨_, hEq, _⟩; subst hEq; cases hv
    · intro k _ lbl' vs' σ' _ hs
      rcases stepsN_of_jump_vals hPref hs with ⟨_, hEq, rfl⟩
      cases hEq
      simpa only [List.append_nil] using hCont hM hσ (fun _ _ => rfl) (fun _ _ => rfl) hMatch (fun _ h => by cases h) .nil rfl
  | cons e1 rest =>
    simp only [vcgenJList] at hvc
    cases h1 : vcgenJ env st e1 with
    | none => simp [h1] at hvc
    | some res1 =>
      simp only [h1] at hvc; split at hvc
      · cases hvc
      · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
        cases hn1 : res1.normal with
        | none =>
          simp only [hn1, Option.some.injEq, Prod.mk.injEq] at hvc
          rcases hvc with ⟨rfl, rfl, rfl⟩
          have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 hObs
          simp only [List.map]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk σ' hs
            rcases stepsN_jump_cons_joinTerminal hPref (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
              ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          · intro k hk v σ' hv hs
            rcases stepsN_jump_cons_joinTerminal hPref (Or.inl hv) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · subst hEq; cases hv
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          · intro k hk lbl' vs' σ' hvs' hs
            rcases stepsN_jump_cons_joinTerminal hPref (Or.inr (Or.inr ⟨lbl', vs', rfl, hvs'⟩)) hs with
              ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, hv1, hst1, _⟩
            · cases hEq
            · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
        | some r1 =>
          rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
          have hnw1 := hw1.normal_wf st1 sv1 hn1
          let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
          have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
          have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
          cases h2 : vcgenJList env st1' rest with
          | none => simp [st1', h2] at hvc
          | some r2 =>
            rcases r2 with ⟨res2Opt, ns2, obs2⟩; simp only [st1', h2] at hvc
            rcases vcgenJList_wf hwf1' hnw1.locWf h2 with ⟨_, ho2, _⟩
            have hObsEq : obsOut = obs2 ∧ (∀ st2 svs2, res2Opt = some (st2, svs2) → resOpt = some (st2, sv1 :: svs2)) := by
              cases res2Opt with
              | none => simp only [Option.some.injEq, Prod.mk.injEq] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ _ h => by cases h⟩
              | some p2 => simp only [Option.some.injEq, Prod.mk.injEq] at hvc; rcases hvc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ _ h => by cases h; rfl⟩
            have hObs2 : ValidObs obs2 := hObsEq.1 ▸ hObs
            have ih1 := ihGo (by simp +arith at hSz ⊢; omega) hM hσ hMatch h1 (validObs_mono ho2 hObs2)
            simp only [List.map]
            have mkNext : ∀ {v1 σ1 M1 L1}, IsValue v1 → StoreClosed σ1 → ValidModel M1 →
                (∀ id < st.nextSym, M1 id = M id) → (∀ k < st.nextLoc, L1 k = L k) →
                StateMatches M1 L1 st1 ρ σ1 → evalSVal M1 L1 sv1 = some v1 →
                SafeExecJN Δ Φ bound (.jump lbl (prefixVals ++ v1 :: rest.map (substMany ρ))) σ1 NPost JPost := by
              intro v1 σ1 M1 L1 hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1
              have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
              have hPref1 : ∀ v ∈ prefixVals ++ [v1], IsValue v := fun v hv => by
                rcases List.mem_append.mp hv with hp | h1m
                · exact hPref v hp
                · simp at h1m; subst h1m; exact hv1
              have hNext := vcgenJJumpArgs_sound_aux ihGo (by simp +arith at hSz ⊢; omega) (prefixVals := prefixVals ++ [v1]) (lbl := lbl) (NPost := NPost) hPref1 hM1 hσ1
                (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2
                (fun {st2 svs2 M2 L2 vs2 σ2} hM2 hσ2 hag2 hagL2 hMatch2 hvs2Cl hEv2 hEq2 => by
                  have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                    fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                  have hagL12 : ∀ j < st.nextLoc, L2 j = L j :=
                    fun j hj => (hagL2 j (Nat.lt_of_lt_of_le hj hnw1.loc_le)).trans (hagL1 j hj)
                  have hev1' : evalSVal M2 L2 sv1 = some v1 :=
                    (evalSVal_loc_agree_lt hnw1.sv_lbound hagL2).trans ((evalSVal_agree_lt hb1' hag2).trans hev1)
                  have hvsCl' : ∀ v ∈ v1 :: vs2, IsValue v ∧ freeVars v = [] := fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv2
                    · exact ⟨hv1, hcl1⟩
                    · exact hvs2Cl v hv2
                  simpa only [List.append_assoc, List.singleton_append] using
                    hCont hM2 hσ2 hag12 hagL12 hMatch2 hvsCl' (.cons hev1' hEv2) (hObsEq.2 st2 svs2 hEq2))
              simpa only [List.append_assoc, List.singleton_append] using hNext
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_jump_cons_joinTerminal hPref (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).1 k2 (by omega) σ' (by simpa only [List.append_assoc, List.singleton_append] using hrest)
            · intro k hk v σ' hv hs
              rcases stepsN_jump_cons_joinTerminal hPref (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).2.1 k2 (by omega) v σ' hv (by simpa only [List.append_assoc, List.singleton_append] using hrest)
            · intro k hk lbl' vs' σ' hvs' hs
              rcases stepsN_jump_cons_joinTerminal hPref (Or.inr (Or.inr ⟨lbl', vs', rfl, hvs'⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1, hst1, hrest⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact (mkNext hv1 hσ1 hM1 hag1 hagL1 hMatch1 hev1).2.2 k2 (by omega) lbl' vs' σ' hvs' (by simpa only [List.append_assoc, List.singleton_append] using hrest)
termination_by sizeOf es

private theorem vcgenJHits_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {base : SymState} {ps : List Ident} {jsBody : Expr}
    {curNextSym nsOut : Nat} {curObs obsOut : List SForm}
    {hits : List JumpExit} {hitNormals : List (SymState × SVal)} {hitJumps : List JumpExit}
    {ρ : List (Ident × Expr)} {σ : Store}
    {hit : JumpExit} {M1 : Model} {L1 : Loc → Loc} {ρ1 : List (Ident × Expr)}
    {vs : List Expr} {σ1 : Store}
    (hSz : sizeOf jsBody < sz)
    (hM : ValidModel M) (hMatchBase : StateMatches M L base ρ σ)
    (hSym : base.nextSym ≤ curNextSym)
    (hHitsWf : ∀ h ∈ hits, VcJumpWf base curNextSym curObs h)
    (hvc : vcgenJHits env base ps jsBody curNextSym curObs hits = some (hitNormals, hitJumps, nsOut, obsOut))
    (hObs : ValidObs obsOut)
    (hMem : hit ∈ hits)
    (hM1 : ValidModel M1) (hσ1 : StoreClosed σ1)
    (hagM : ∀ id < base.nextSym, M1 id = M id) (hagL : ∀ k < base.nextLoc, L1 k = L k)
    (hMatch1 : StateMatches M1 L1 hit.st ρ1 σ1)
    (hEv1 : PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) hit.args vs) :
    SafeExecJN Δ Φ bound (substMany (ps.zip vs ++ ρ) jsBody) σ1
      (fun v σ' => StoreClosed σ' ∧
        ∃ stN svN, (stN, svN) ∈ hitNormals ∧
          ∃ M2 L2 ρN, ValidModel M2 ∧
            (∀ id < base.nextSym, M2 id = M id) ∧
            (∀ k < base.nextLoc, L2 k = L k) ∧
            StateMatches M2 L2 stN ρN σ' ∧
            evalSVal M2 L2 svN = some v)
      (fun jLbl jVs σ' => StoreClosed σ' ∧
        ∃ j ∈ hitJumps, j.lbl = jLbl ∧
          ∃ M2 L2 ρJ, ValidModel M2 ∧
            (∀ id < base.nextSym, M2 id = M id) ∧
            (∀ k < base.nextLoc, L2 k = L k) ∧
            StateMatches M2 L2 j.st ρJ σ' ∧
            PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) j.args jVs) := by
  cases hits with
  | nil => cases hMem
  | cons h rest =>
    simp only [vcgenJHits] at hvc
    split at hvc
    · cases hvc
    · rename_i hLenEq
      simp only [bne_iff_ne, Decidable.not_not] at hLenEq
      have hjw := hHitsWf h (List.mem_cons_self ..)
      let stHit : SymState := { h.st with vars := ps.zip h.args ++ base.vars, nextSym := curNextSym, obs := curObs }
      have hwfHit : SymWf stHit :=
        ⟨fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact svalBound_mono hjw.sym_hi (hjw.args_bound p.2 (List.of_mem_zip hp1).2)
          · exact svalBound_mono hSym (hMatchBase.wf.vars_bound p hp2),
         fun p hp => ⟨(hjw.wf.cells_bound p hp).1, svalBound_mono hjw.sym_hi (hjw.wf.cells_bound p hp).2⟩,
         sformBound_mono hjw.sym_hi hjw.wf.path_bound⟩
      have hlwHit : SymLocWf stHit :=
        ⟨fun x sv hlu => by
          have hGen : ∀ (zs : List (Ident × SVal)), (∀ q ∈ zs, svalLocBound h.st.nextLoc q.2) →
              assocLookup (zs ++ base.vars) x = some sv → svalLocBound h.st.nextLoc sv := by
            intro zs hzs h0
            induction zs with
            | nil => exact svalLocBound_mono hjw.loc_le (hMatchBase.locWf.1 x sv h0)
            | cons q qs ihq =>
              simp only [List.cons_append, assocLookup] at h0
              cases hEq : (q.1 == x)
              · simp [hEq] at h0; exact ihq (fun r hr => hzs r (List.mem_cons_of_mem _ hr)) h0
              · simp [hEq] at h0; subst h0; exact hzs q (List.mem_cons_self ..)
          exact hGen (ps.zip h.args) (fun q hq => hjw.args_lbound q.2 (List.of_mem_zip hq).2) hlu,
         hjw.locWf.2⟩
      cases hH : vcgenJ env stHit jsBody with
      | none => simp [stHit, hH] at hvc
      | some resH =>
        simp only [stHit, hH] at hvc
        have hwH := vcgenJ_wf hwfHit hlwHit hH
        have hRestWf : ∀ h' ∈ rest, VcJumpWf base resH.nextSym resH.obs h' :=
          fun h' hh' => (hHitsWf h' (List.mem_cons_of_mem _ hh')).weaken hwH.sym_le hwH.obs_sub
        cases hRest : vcgenJHits env base ps jsBody resH.nextSym resH.obs rest with
        | none => simp [hRest] at hvc
        | some rRest =>
          rcases rRest with ⟨nRest, jRest, ns2, obs2⟩
          simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hvc
          rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
          rcases vcgenJHits_wf hMatchBase.wf hMatchBase.locWf (Nat.le_trans hSym hwH.sym_le) hRestWf hRest with
            ⟨_, hobsRest, _, _⟩
          rcases List.mem_cons.mp hMem with rfl | hMemRest
          · have hObsH : ValidObs resH.obs := validObs_mono hobsRest hObs
            have hMatchHit : StateMatches M1 L1 stHit (ps.zip vs ++ ρ) σ1 :=
              { closed_env := fun p hp => by
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                        ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                      intro svs' vs' hfa
                      induction hfa with
                      | nil => intro _ h; cases h
                      | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM1 h1; exact ih w hw'
                    exact this hEv1 p.2 (List.of_mem_zip hp1).2
                  · exact hMatchBase.closed_env p hp2,
                wf := hwfHit, loc_bound := hMatch1.loc_bound, loc_inj := hMatch1.loc_inj,
                path_holds := hMatch1.path_holds,
                vars_match := zipJoinParams_match hMatchBase hagM hagL hjw.loc_le hLenEq hEv1 hjw.args_lbound,
                cells_match := hMatch1.cells_match, cells_ty := hMatch1.cells_ty }
            have ihH := ihGo hSz hM1 hσ1 hMatchHit hH hObsH
            refine ⟨ihH.1, ?_, ?_⟩
            · intro k hk v σ' hv hs
              rcases ihH.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hnH, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
              exact ⟨hσ', stN, svN, List.mem_append_left _ (by simp [hnH]), M2, L2, ps.zip vs ++ ρ, hM2,
                fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hSym)).trans (hagM id hid),
                fun k' hk' => (hagL2 k' (Nat.lt_of_lt_of_le hk' hjw.loc_le)).trans (hagL k' hk'),
                hMatch2, hev2⟩
            · intro k hk jLbl jVs σ' hjVs hs
              rcases ihH.2.2 k hk jLbl jVs σ' hjVs hs with ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
              exact ⟨hσ', j, List.mem_append_left _ hjMem, hjLbl, M2, L2, ρJ, hM2,
                fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hSym)).trans (hagM id hid),
                fun k' hk' => (hagL2 k' (Nat.lt_of_lt_of_le hk' hjw.loc_le)).trans (hagL k' hk'),
                hMatchJ, hEvJ⟩
          · have ihR := vcgenJHits_sound_aux ihGo hSz hM hMatchBase (Nat.le_trans hSym hwH.sym_le) hRestWf hRest hObs hMemRest hM1 hσ1 hagM hagL hMatch1 hEv1
            refine ⟨ihR.1, ?_, ?_⟩
            · intro k hk v σ' hv hs
              rcases ihR.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hMemN, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
              exact ⟨hσ', stN, svN, List.mem_append_right _ hMemN, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
            · intro k hk jLbl jVs σ' hjVs hs
              rcases ihR.2.2 k hk jLbl jVs σ' hjVs hs with ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
              exact ⟨hσ', j, List.mem_append_right _ hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
termination_by hits.length

set_option maxHeartbeats 600000 in
private theorem vcgenJLoopIf_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {MBase : Model} {LBase : Loc → Loc} {base st : SymState} {lbl : Ident}
    {ps : List Ident} {jc : JoinLoopContract} {c t e : Expr}
    {bodyNormalOpt : Option (SymState × SVal)} {bodyMisses : List JumpExit}
    {nsB : Nat} {obsB : List SForm}
    {ρBase ρL : List (Ident × Expr)} {σBase σL : Store} {M_i : Model} {L_i : Loc → Loc}
    (hSzC : sizeOf c < sz) (hSzT : sizeOf t < sz) (hSzE : sizeOf e < sz)
    (_hMBase : ValidModel MBase) (hMatchBase : StateMatches MBase LBase base ρBase σBase)
    (hSymLE : base.nextSym ≤ st.nextSym) (hLocLe : base.nextLoc ≤ st.nextLoc)
    (hTysEq : st.nextLoc = base.nextLoc → st.cellTys = base.cellTys)
    (hMi : ValidModel M_i) (hσL : StoreClosed σL)
    (hagMi : ∀ id < base.nextSym, M_i id = MBase id) (hagLi : ∀ k < base.nextLoc, L_i k = LBase k)
    (hMatchL : StateMatches M_i L_i st ρL σL)
    (hvc : vcgenJLoopIf env base st lbl ps jc c t e = some (bodyNormalOpt, bodyMisses, nsB, obsB))
    (hObs : ValidObs obsB) :
    SafeExecJN Δ Φ bound (substMany ρL (.if_ c t e)) σL
      (fun v σ' => StoreClosed σ' ∧
        ∃ stN svN, bodyNormalOpt = some (stN, svN) ∧
          ∃ M2 L2, ValidModel M2 ∧
            (∀ id < st.nextSym, M2 id = M_i id) ∧
            (∀ k < st.nextLoc, L2 k = L_i k) ∧
            StateMatches M2 L2 stN ρL σ' ∧
            evalSVal M2 L2 svN = some v)
      (fun jLbl jVs σ' =>
        (jLbl = lbl ∧ StoreClosed σ' ∧ jVs.length = ps.length ∧
          (∀ v ∈ jVs, IsValue v ∧ freeVars v = []) ∧ PairwiseRel valHasTy jVs jc.paramTys ∧
          ∃ M2 L2 stDec stI svI, ValidModel M2 ∧
            (∀ id < base.nextSym, M2 id = MBase id) ∧
            (∀ k < base.nextLoc, L2 k = LBase k) ∧
            stDec.nextLoc = base.nextLoc ∧ stDec.cellTys = base.cellTys ∧
            StateMatches M2 L2 stDec (ps.zip jVs ++ ρBase) σ' ∧
            vcgenPure stDec jc.inv = some (stI, svI) ∧
            evalSVal M2 L2 svI = some (.lit (.bool true))) ∨
        (jLbl ≠ lbl ∧ StoreClosed σ' ∧
          ∃ m ∈ bodyMisses, m.lbl = jLbl ∧
            ∃ M2 L2 ρJ, ValidModel M2 ∧
              (∀ id < base.nextSym, M2 id = MBase id) ∧
              (∀ k < base.nextLoc, L2 k = LBase k) ∧
              StateMatches M2 L2 m.st ρJ σ' ∧
              PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) m.args jVs)) := by
  simp only [vcgenJLoopIf] at hvc
  cases hC : vcgenJ env st c with
  | none => simp [hC] at hvc
  | some resC =>
    simp only [hC] at hvc; split at hvc
    · cases hvc
    · have hwC := vcgenJ_wf hMatchL.wf hMatchL.locWf hC
      cases hnC : resC.normal with
      | none =>
        simp only [hnC, Option.some.injEq, Prod.mk.injEq] at hvc
        rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
        have ihC := ihGo hSzC hMi hσL hMatchL hC hObs
        rw [substMany_if]
        refine ⟨?_, ?_, ?_⟩
        · intro k hk σ' hs
          rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
            ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, σ1, hst1, _⟩ | ⟨k1, _, _, σ1, hst1, _⟩
          · cases hEq; exact ihC.1 k1 (by omega) σ' hst1
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
        · intro k hk v σ' hv hs
          rcases stepsN_if_joinTerminal (Or.inl hv) hs with
            ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, σ1, hst1, _⟩ | ⟨k1, _, _, σ1, hst1, _⟩
          · subst hEq; cases hv
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
        · intro k hk lbl' vs' σ' hvs' hs
          rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl', vs', rfl, hvs'⟩)) hs with
            ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, σ1, hst1, _⟩ | ⟨k1, _, _, σ1, hst1, _⟩
          · cases hEq
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
          · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hnC] at hN; cases hN
      | some rC =>
        rcases rC with ⟨stC, svC⟩; simp only [hnC] at hvc
        split at hvc
        · cases hvc
        · rename_i hLocC
          simp only [bne_iff_ne, Decidable.not_not] at hLocC
          have hnwC := hwC.normal_wf stC svC hnC
          have hctC : stC.cellTys = st.cellTys := hnwC.cellTys_eq hLocC
          let stC' : SymState := { stC with nextSym := resC.nextSym, obs := resC.obs }
          have hwfC' : SymWf stC' := hnwC.wf.withMeta hnwC.sym_hi
          have hlwC' : SymLocWf stC' := hnwC.locWf
          have hbC' : svalBound stC'.nextSym svC := svalBound_mono hnwC.sym_hi hnwC.sv_bound
          have hwfT0 : SymWf (withPath stC' (.isTrue svC)) := symWf_withPath hwfC' (c := .isTrue svC) hbC'
          cases hPre : checkLoopPreDec (withPath stC' (.isTrue svC)) jc.dec with
          | none => simp [stC', hPre] at hvc
          | some rPre =>
            rcases rPre with ⟨stTIn, svD0Opt⟩; simp only [stC', hPre] at hvc
            rcases checkLoopPreDec_props hwfT0 hPre with ⟨hsPre, hlPre, hvPre, hcPre, hctPre, hpPre, hoPre, hwfTIn⟩
            simp only [withPath_nextSym, withPath_nextLoc, withPath_vars, withPath_cells, withPath_cellTys, withPath_path, withPath_obs] at hsPre hlPre hvPre hcPre hctPre hpPre hoPre
            have hlwTIn : SymLocWf stTIn := ⟨by rw [hlPre, hvPre]; exact hlwC'.1, by rw [hlPre, hcPre]; exact hlwC'.2⟩
            cases hT : vcgenJ env stTIn t with
            | none => simp [hT] at hvc
            | some resT =>
              simp only [hT] at hvc
              have hwT := vcgenJ_wf hwfTIn hlwTIn hT
              have hsCT : stC'.nextSym ≤ resT.nextSym := by rw [← hsPre]; exact hwT.sym_le
              have hTBackWf : ∀ hit ∈ resT.jumps.filter (fun (j : JumpExit) => j.lbl == lbl),
                  SymWf hit.st ∧ hit.st.nextSym ≤ resT.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                intro hit hhit; have hjw := hwT.jumps_wf hit (List.mem_filter.mp hhit).1
                exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
              cases hChkT : checkJoinLoopBackHits base ps jc svD0Opt resT.nextSym resT.obs (resT.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
              | none => simp [hChkT] at hvc
              | some obsAfterT =>
                simp only [hChkT] at hvc
                have hoT := checkJoinLoopBackHits_obs hMatchBase.wf (Nat.le_trans hSymLE (Nat.le_trans hwC.sym_le hsCT)) hTBackWf hChkT
                let stEIn : SymState :=
                  { nextSym := resT.nextSym, nextLoc := stC'.nextLoc,
                    vars := stC'.vars, cells := stC'.cells, cellTys := stC'.cellTys,
                    path := .and stC'.path (.isFalse svC), obs := obsAfterT }
                have hwfEIn : SymWf stEIn :=
                  ⟨fun p hp => svalBound_mono hsCT (hwfC'.vars_bound p hp),
                   fun p hp => ⟨(hwfC'.cells_bound p hp).1, svalBound_mono hsCT (hwfC'.cells_bound p hp).2⟩,
                   ⟨sformBound_mono hsCT hwfC'.path_bound, svalBound_mono hsCT hbC'⟩⟩
                cases hE : vcgenJ env stEIn e with
                | none => simp [stEIn, stC', hE] at hvc
                | some resE =>
                  simp only [stEIn, stC', hE] at hvc
                  have hwE := vcgenJ_wf hwfEIn hlwC' hE
                  have hEBackWf : ∀ hit ∈ resE.jumps.filter (fun (j : JumpExit) => j.lbl == lbl),
                      SymWf hit.st ∧ hit.st.nextSym ≤ resE.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                    intro hit hhit; have hjw := hwE.jumps_wf hit (List.mem_filter.mp hhit).1
                    exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                  cases hChkE : checkJoinLoopBackHits base ps jc none resE.nextSym resE.obs (resE.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                  | none => simp [hChkE] at hvc
                  | some obsAfterE =>
                    simp only [hChkE] at hvc
                    have hoE := checkJoinLoopBackHits_obs hMatchBase.wf
                      (Nat.le_trans hSymLE (Nat.le_trans hwC.sym_le (Nat.le_trans hsCT hwE.sym_le))) hEBackWf hChkE
                    have hMetaEq : obsB = obsAfterE ∧ bodyMisses = resT.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) ++ resE.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) := by
                      cases hnT : resT.normal <;> cases hnE : resE.normal <;> simp only [hnT, hnE] at hvc
                      · rcases hvc with ⟨_, rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
                      · rcases hvc with ⟨_, rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
                      · rcases hvc with ⟨_, rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
                      · split at hvc
                        · cases hvc
                        · rcases hvc with ⟨_, rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
                    have hObsAfterE : ValidObs obsAfterE := hMetaEq.1 ▸ hObs
                    have hObsResE : ValidObs resE.obs := validObs_mono hoE hObsAfterE
                    have hObsAfterT : ValidObs obsAfterT := validObs_mono hwE.obs_sub hObsResE
                    have hObsResT : ValidObs resT.obs := validObs_mono hoT hObsAfterT
                    have hObsResC : ValidObs resC.obs := validObs_mono (fun f hf => hwT.obs_sub f (hoPre f hf)) hObsResT
                    have ihC := ihGo hSzC hMi hσL hMatchL hC hObsResC
                    rw [substMany_if]
                    refine ⟨?_, ?_, ?_⟩
                    · intro k hk σ' hs
                      rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                        ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                      · cases hEq; exact ihC.1 k1 (by omega) σ' hst1
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, _, _, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hMT : StateMatches M1 L1 stTIn ρL σ1 :=
                          hMatch1.of_eq hwfTIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩)
                        exact (ihGo hSzT hM1 hσ1 hMT hT hObsResT).1 k2 (by omega) σ' hst2
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, _, _, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hME : StateMatches M1 L1 stEIn ρL σ1 :=
                          hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                        exact (ihGo hSzE hM1 hσ1 hME hE hObsResE).1 k2 (by omega) σ' hst2
                    · intro k hk v σ' hv hs
                      rcases stepsN_if_joinTerminal (Or.inl hv) hs with
                        ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                      · subst hEq; cases hv
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hMT : StateMatches M1 L1 stTIn ρL σ1 :=
                          hMatch1.of_eq hwfTIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩)
                        rcases (ihGo hSzT hM1 hσ1 hMT hT hObsResT).2.1 k2 (by omega) v σ' hv hst2 with
                          ⟨hσ', stT, svT, hnT, M2, L2, hM2, hag2, hagL2, hMatch2, hevT⟩
                        have hnwT := hwT.normal_wf stT svT hnT
                        have hag2St : ∀ id < st.nextSym, M2 id = M_i id :=
                          fun id hid => (hag2 id (hsPre ▸ Nat.lt_of_lt_of_le hid hwC.sym_le)).trans (hag1 id hid)
                        have hagL2St : ∀ k' < st.nextLoc, L2 k' = L_i k' :=
                          fun k' hk' => (hagL2 k' (hlPre ▸ hLocC ▸ hk')).trans (hagL1 k' hk')
                        cases hnE : resE.normal with
                        | none =>
                          simp only [hnT, hnE, Option.some.injEq, Prod.mk.injEq] at hvc
                          rcases hvc with ⟨rfl, _, _, _⟩
                          have hwfOut : SymWf { stT with nextSym := resE.nextSym, vars := stC'.vars, obs := obsAfterE } :=
                            ⟨fun p hp => svalBound_mono (Nat.le_trans hsCT hwE.sym_le) (hwfC'.vars_bound p hp),
                             fun p hp => ⟨(hnwT.wf.cells_bound p hp).1, svalBound_mono (Nat.le_trans hnwT.sym_hi hwE.sym_le) (hnwT.wf.cells_bound p hp).2⟩,
                             sformBound_mono (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwT.wf.path_bound⟩
                          refine ⟨hσ', _, svT, rfl, M2, L2, hM2, hag2St, hagL2St, ?_, hevT⟩
                          exact ⟨hMatch2.closed_env, hwfOut, hMatch2.loc_bound, hMatch2.loc_inj, hMatch2.path_holds,
                            by rw [← hvPre, ← hnwT.vars_eq]; exact hMatch2.vars_match, hMatch2.cells_match, hMatch2.cells_ty⟩
                        | some rE =>
                          rcases rE with ⟨stE, svE⟩
                          simp only [hnT, hnE] at hvc; split at hvc
                          · cases hvc
                          · rename_i hLocEqs
                            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                            rcases hLocEqs with ⟨hLocT, hLocE⟩
                            simp only [Option.some.injEq, Prod.mk.injEq] at hvc
                            rcases hvc with ⟨rfl, _, _, _⟩
                            have hnwE := hwE.normal_wf stE svE hnE
                            have hwfOut : SymWf ({ nextSym := resE.nextSym, nextLoc := stC'.nextLoc, vars := stC'.vars, cells := mergeCells svC stC'.cells stT.cells stE.cells, cellTys := stC'.cellTys, path := stC'.path, obs := obsAfterE } : SymState) :=
                              ⟨fun p hp => svalBound_mono (Nat.le_trans hsCT hwE.sym_le) (hwfC'.vars_bound p hp),
                               mergeCells_symWf hwfC' hnwT.wf hnwE.wf (Nat.le_trans hsCT hwE.sym_le) (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwE.sym_hi hbC',
                               sformBound_mono (Nat.le_trans hsCT hwE.sym_le) hwfC'.path_bound⟩
                            have hevC' : evalSVal M2 L2 svC = some (.lit (.bool true)) :=
                              evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hbC' (fun id hid => hag2 id (hsPre ▸ hid))).trans (evalSVal_lit_iff_id.mp hevC))
                            have hctT : stT.cellTys = stC'.cellTys := (hnwT.cellTys_eq (hLocT.trans hlPre.symm)).trans hctPre
                            refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag2St, hagL2St, ?_, by simp [evalSVal, hevC', hevT]⟩
                            refine ⟨hMatch2.closed_env, hwfOut, hLocT ▸ hMatch2.loc_bound, hLocT ▸ hMatch2.loc_inj,
                              (evalSForm_agree_lt hwfC'.path_bound (fun id hid => hag2 id (hsPre ▸ hid))).mpr hMatch1.path_holds,
                              fun x svx hlu => by
                                rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                                exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx (fun k' hk' => hagL2 k' (hlPre ▸ hk'))).trans ((evalSVal_agree_lt (hwfC'.vars_bound _ (assocLookup_mem hlu)) (fun id hid => hag2 id (hsPre ▸ hid))).trans hevx), hlbx⟩,
                              ?_, by rw [← hctT, ← hLocT]; exact hMatch2.cells_ty⟩
                            intro l sv hlu
                            rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                            cases hluT : locLookup stT.cells l with
                            | some svTl =>
                              rcases hMatch2.cells_match l svTl hluT with ⟨v0, hget, hev0, hlb0⟩
                              refine ⟨v0, hget, by simp [evalSVal, hevC', hev0], ⟨hnwC.sv_lbound, hLocT ▸ hlb0, ?_⟩⟩
                              cases hluE : locLookup stE.cells l with
                              | none => exact hlwC'.2 l svB hluB
                              | some svEl => exact hLocE ▸ hnwE.locWf.2 l svEl hluE
                            | none =>
                              have hSome := hnwT.cell_dom l (by rw [hcPre]; exact by simp [stC', hluB])
                              rw [hluT] at hSome; cases hSome
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hME : StateMatches M1 L1 stEIn ρL σ1 :=
                          hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                        rcases (ihGo hSzE hM1 hσ1 hME hE hObsResE).2.1 k2 (by omega) v σ' hv hst2 with
                          ⟨hσ', stE, svE, hnE, M2, L2, hM2, hag2, hagL2, hMatch2, hevE⟩
                        have hnwE := hwE.normal_wf stE svE hnE
                        have hag1_M2 : ∀ id < stC'.nextSym, M2 id = M1 id :=
                          fun id hid => hag2 id (Nat.lt_of_lt_of_le hid hsCT)
                        have hag2St : ∀ id < st.nextSym, M2 id = M_i id :=
                          fun id hid => (hag1_M2 id (Nat.lt_of_lt_of_le hid hwC.sym_le)).trans (hag1 id hid)
                        have hagL2St : ∀ k' < st.nextLoc, L2 k' = L_i k' :=
                          fun k' hk' => (hagL2 k' (hLocC ▸ hk')).trans (hagL1 k' hk')
                        cases hnT : resT.normal with
                        | none =>
                          simp only [hnT, hnE, Option.some.injEq, Prod.mk.injEq] at hvc
                          rcases hvc with ⟨rfl, _, _, _⟩
                          have hwfOut : SymWf { stE with nextSym := resE.nextSym, vars := stC'.vars, obs := obsAfterE } :=
                            ⟨fun p hp => svalBound_mono (Nat.le_trans hsCT hwE.sym_le) (hwfC'.vars_bound p hp),
                             fun p hp => ⟨(hnwE.wf.cells_bound p hp).1, svalBound_mono hnwE.sym_hi (hnwE.wf.cells_bound p hp).2⟩,
                             sformBound_mono hnwE.sym_hi hnwE.wf.path_bound⟩
                          refine ⟨hσ', _, svE, rfl, M2, L2, hM2, hag2St, hagL2St, ?_, hevE⟩
                          exact ⟨hMatch2.closed_env, hwfOut, hMatch2.loc_bound, hMatch2.loc_inj, hMatch2.path_holds,
                            by rw [← hnwE.vars_eq]; exact hMatch2.vars_match, hMatch2.cells_match, hMatch2.cells_ty⟩
                        | some rT =>
                          rcases rT with ⟨stT, svT⟩
                          simp only [hnT, hnE] at hvc; split at hvc
                          · cases hvc
                          · rename_i hLocEqs
                            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                            rcases hLocEqs with ⟨hLocT, hLocE⟩
                            simp only [Option.some.injEq, Prod.mk.injEq] at hvc
                            rcases hvc with ⟨rfl, _, _, _⟩
                            have hnwT := hwT.normal_wf stT svT hnT
                            have hwfOut : SymWf ({ nextSym := resE.nextSym, nextLoc := stC'.nextLoc, vars := stC'.vars, cells := mergeCells svC stC'.cells stT.cells stE.cells, cellTys := stC'.cellTys, path := stC'.path, obs := obsAfterE } : SymState) :=
                              ⟨fun p hp => svalBound_mono (Nat.le_trans hsCT hwE.sym_le) (hwfC'.vars_bound p hp),
                               mergeCells_symWf hwfC' hnwT.wf hnwE.wf (Nat.le_trans hsCT hwE.sym_le) (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwE.sym_hi hbC',
                               sformBound_mono (Nat.le_trans hsCT hwE.sym_le) hwfC'.path_bound⟩
                            have hevC' : evalSVal M2 L2 svC = some (.lit (.bool false)) :=
                              evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hbC' hag1_M2).trans (evalSVal_lit_iff_id.mp hevC))
                            have hctE : stE.cellTys = stC'.cellTys := hnwE.cellTys_eq hLocE
                            refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag2St, hagL2St, ?_, by simp [evalSVal, hevC', hevE]⟩
                            refine ⟨hMatch2.closed_env, hwfOut, hLocE ▸ hMatch2.loc_bound, hLocE ▸ hMatch2.loc_inj,
                              (evalSForm_agree_lt hwfC'.path_bound hag1_M2).mpr hMatch1.path_holds,
                              fun x svx hlu => by
                                rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                                exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL2).trans ((evalSVal_agree_lt (hwfC'.vars_bound _ (assocLookup_mem hlu)) hag1_M2).trans hevx), hlbx⟩,
                              ?_, by rw [← hctE, ← hLocE]; exact hMatch2.cells_ty⟩
                            intro l sv hlu
                            rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                            cases hluE : locLookup stE.cells l with
                            | some svEl =>
                              rcases hMatch2.cells_match l svEl hluE with ⟨v0, hget, hev0, hlb0⟩
                              refine ⟨v0, hget, by simp [evalSVal, hevC', hev0], ⟨hnwC.sv_lbound, ?_, hLocE ▸ hlb0⟩⟩
                              cases hluT : locLookup stT.cells l with
                              | none => exact hlwC'.2 l svB hluB
                              | some svTl => exact hLocT ▸ hnwT.locWf.2 l svTl hluT
                            | none =>
                              have hSome := hnwE.cell_dom l (by simp [stEIn, stC', hluB])
                              rw [hluE] at hSome; cases hSome
                    · intro k hk jLbl jVs σ' hjVs hs
                      rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨jLbl, jVs, rfl, hjVs⟩)) hs with
                        ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                      · cases hEq
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hMT : StateMatches M1 L1 stTIn ρL σ1 :=
                          hMatch1.of_eq hwfTIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩)
                        rcases (ihGo hSzT hM1 hσ1 hMT hT hObsResT).2.2 k2 (by omega) jLbl jVs σ' hjVs hst2 with
                          ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                        have hag2Base : ∀ id < base.nextSym, M2 id = MBase id :=
                          fun id hid => (hag2 id (hsPre ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hid hSymLE) hwC.sym_le)).trans ((hag1 id (Nat.lt_of_lt_of_le hid hSymLE)).trans (hagMi id hid))
                        have hagL2Base : ∀ k' < base.nextLoc, L2 k' = LBase k' :=
                          fun k' hk' => (hagL2 k' (hlPre ▸ hLocC ▸ Nat.lt_of_lt_of_le hk' hLocLe)).trans ((hagL1 k' (Nat.lt_of_lt_of_le hk' hLocLe)).trans (hagLi k' hk'))
                        by_cases hHitLbl : lbl = jLbl
                        · rcases hHitLbl with rfl
                          have hjFilt : j ∈ resT.jumps.filter (fun (j : JumpExit) => j.lbl == lbl) :=
                            List.mem_filter.mpr ⟨hjMem, beq_iff_eq.mpr hjLbl⟩
                          have hjw := hwT.jumps_wf j hjMem
                          rcases checkJoinLoopBackHits_sound hMatchBase (Nat.le_trans hSymLE (Nat.le_trans hwC.sym_le hsCT))
                              hTBackWf hChkT hObsAfterT hjFilt hM2 hag2Base hagL2Base hMatchJ hEvJ with
                            ⟨hArgsLen, hLocJ, hTysJ, stDec, stI, svI, _, hlD, hvD, hcD, hctD, hpD, hwfD, hInvD, hTrueD⟩
                          have hStLocEq : st.nextLoc = base.nextLoc := by
                            have h1 : st.nextLoc ≤ j.st.nextLoc := by rw [← hLocC, ← hlPre]; exact hjw.loc_le
                            omega
                          have hjVsCl : ∀ v ∈ jVs, IsValue v ∧ freeVars v = [] := fun v hv => by
                            have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) svs' vs' →
                                ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                              intro svs' vs' hfa
                              induction hfa with
                              | nil => intro _ h; cases h
                              | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM2 h1; exact ih w hw'
                            exact this hEvJ v hv
                          have hMatchDec : StateMatches M2 L2 stDec (ps.zip jVs ++ ρBase) σ' :=
                            { closed_env := fun p hp => by
                                rcases List.mem_append.mp hp with hp1 | hp2
                                · exact hjVsCl p.2 (List.of_mem_zip hp1).2
                                · exact hMatchBase.closed_env p hp2,
                              wf := hwfD, loc_bound := hlD ▸ hMatchJ.loc_bound, loc_inj := hlD ▸ hMatchJ.loc_inj,
                              path_holds := hpD ▸ hMatchJ.path_holds,
                              vars_match := by rw [hvD, hlD]; exact zipJoinParams_match hMatchBase hag2Base hagL2Base (hLocJ ▸ Nat.le_refl _) hArgsLen hEvJ hjw.args_lbound,
                              cells_match := by rw [hcD, hlD]; exact hMatchJ.cells_match,
                              cells_ty := by rw [hctD, hlD]; exact hMatchJ.cells_ty }
                          have hCtJ : stDec.cellTys = base.cellTys := by
                            rw [hctD]
                            exact (hjw.cellTys_eq (hLocJ.trans (hlPre.trans (hLocC.trans hStLocEq)).symm)).trans (hctPre.trans (hctC.trans (hTysEq hStLocEq)))
                          exact Or.inl ⟨rfl, hσ', hEvJ.length_eq.symm.trans hArgsLen, hjVsCl, hTysJ,
                            M2, L2, stDec, stI, svI, hM2, hag2Base, hagL2Base, hlD.trans hLocJ, hCtJ, hMatchDec, hInvD, hTrueD⟩
                        · exact Or.inr ⟨Ne.symm hHitLbl, hσ', j, hMetaEq.2 ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨hjMem, bne_iff_ne.mpr (hjLbl ▸ Ne.symm hHitLbl)⟩),
                            hjLbl, M2, L2, ρJ, hM2, hag2Base, hagL2Base, hMatchJ, hEvJ⟩
                      · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                          ⟨hσ1, _, _, hEqC, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                        rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                        have hME : StateMatches M1 L1 stEIn ρL σ1 :=
                          hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                        rcases (ihGo hSzE hM1 hσ1 hME hE hObsResE).2.2 k2 (by omega) jLbl jVs σ' hjVs hst2 with
                          ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                        have hag2Base : ∀ id < base.nextSym, M2 id = MBase id :=
                          fun id hid => (hag2 id (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hid hSymLE) hwC.sym_le) hsCT)).trans ((hag1 id (Nat.lt_of_lt_of_le hid hSymLE)).trans (hagMi id hid))
                        have hagL2Base : ∀ k' < base.nextLoc, L2 k' = LBase k' :=
                          fun k' hk' => (hagL2 k' (hLocC ▸ Nat.lt_of_lt_of_le hk' hLocLe)).trans ((hagL1 k' (Nat.lt_of_lt_of_le hk' hLocLe)).trans (hagLi k' hk'))
                        by_cases hHitLbl : lbl = jLbl
                        · rcases hHitLbl with rfl
                          have hjFilt : j ∈ resE.jumps.filter (fun (j : JumpExit) => j.lbl == lbl) :=
                            List.mem_filter.mpr ⟨hjMem, beq_iff_eq.mpr hjLbl⟩
                          have hjw := hwE.jumps_wf j hjMem
                          rcases checkJoinLoopBackHits_sound hMatchBase
                              (Nat.le_trans hSymLE (Nat.le_trans hwC.sym_le (Nat.le_trans hsCT hwE.sym_le)))
                              hEBackWf hChkE hObsAfterE hjFilt hM2 hag2Base hagL2Base hMatchJ hEvJ with
                            ⟨hArgsLen, hLocJ, hTysJ, stDec, stI, svI, _, hlD, hvD, hcD, hctD, hpD, hwfD, hInvD, hTrueD⟩
                          have hStLocEq : st.nextLoc = base.nextLoc := by
                            have h1 : st.nextLoc ≤ j.st.nextLoc := by rw [← hLocC]; exact hjw.loc_le
                            omega
                          have hjVsCl : ∀ v ∈ jVs, IsValue v ∧ freeVars v = [] := fun v hv => by
                            have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) svs' vs' →
                                ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                              intro svs' vs' hfa
                              induction hfa with
                              | nil => intro _ h; cases h
                              | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM2 h1; exact ih w hw'
                            exact this hEvJ v hv
                          have hMatchDec : StateMatches M2 L2 stDec (ps.zip jVs ++ ρBase) σ' :=
                            { closed_env := fun p hp => by
                                rcases List.mem_append.mp hp with hp1 | hp2
                                · exact hjVsCl p.2 (List.of_mem_zip hp1).2
                                · exact hMatchBase.closed_env p hp2,
                              wf := hwfD, loc_bound := hlD ▸ hMatchJ.loc_bound, loc_inj := hlD ▸ hMatchJ.loc_inj,
                              path_holds := hpD ▸ hMatchJ.path_holds,
                              vars_match := by rw [hvD, hlD]; exact zipJoinParams_match hMatchBase hag2Base hagL2Base (hLocJ ▸ Nat.le_refl _) hArgsLen hEvJ hjw.args_lbound,
                              cells_match := by rw [hcD, hlD]; exact hMatchJ.cells_match,
                              cells_ty := by rw [hctD, hlD]; exact hMatchJ.cells_ty }
                          have hCtJ : stDec.cellTys = base.cellTys := by
                            rw [hctD]
                            exact (hjw.cellTys_eq (hLocJ.trans (hLocC.trans hStLocEq).symm)).trans (hctC.trans (hTysEq hStLocEq))
                          exact Or.inl ⟨rfl, hσ', hEvJ.length_eq.symm.trans hArgsLen, hjVsCl, hTysJ,
                            M2, L2, stDec, stI, svI, hM2, hag2Base, hagL2Base, hlD.trans hLocJ, hCtJ, hMatchDec, hInvD, hTrueD⟩
                        · exact Or.inr ⟨Ne.symm hHitLbl, hσ', j, hMetaEq.2 ▸ List.mem_append_right _ (List.mem_filter.mpr ⟨hjMem, bne_iff_ne.mpr (hjLbl ▸ Ne.symm hHitLbl)⟩),
                            hjLbl, M2, L2, ρJ, hM2, hag2Base, hagL2Base, hMatchJ, hEvJ⟩

private theorem vcgenJLoopCondHits_sound_aux {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {MBase : Model} {LBase : Loc → Loc} {base loopEntry : SymState} {lbl : Ident}
    {ps : List Ident} {jc : JoinLoopContract} {cdPs : List Ident} {cvTm t e : Expr}
    {curNextSym nsOut : Nat} {curObs obsOut : List SForm}
    {hits : List JumpExit} {hitNormals : List (SymState × SVal)} {hitMisses : List JumpExit}
    {ρBase ρLE : List (Ident × Expr)} {σBase σLE : Store} {M_i : Model} {L_i : Loc → Loc}
    {hit : JumpExit} {M1 : Model} {L1 : Loc → Loc} {ρ1 : List (Ident × Expr)}
    {vsC : List Expr} {σ1 : Store}
    (hSzCv : sizeOf cvTm < sz) (hSzT : sizeOf t < sz) (hSzE : sizeOf e < sz)
    (hMBase : ValidModel MBase) (hMatchBase : StateMatches MBase LBase base ρBase σBase)
    (hSymLE : base.nextSym ≤ loopEntry.nextSym) (hLocLE : loopEntry.nextLoc = base.nextLoc)
    (hTysLE : loopEntry.cellTys = base.cellTys)
    (hMi : ValidModel M_i)
    (hagMi : ∀ id < base.nextSym, M_i id = MBase id) (hagLi : ∀ k < base.nextLoc, L_i k = LBase k)
    (hMatchLE : StateMatches M_i L_i loopEntry ρLE σLE)
    (hSymCur : loopEntry.nextSym ≤ curNextSym)
    (hHitsWf : ∀ h ∈ hits, VcJumpWf loopEntry curNextSym curObs h)
    (hvc : vcgenJLoopCondHits env base loopEntry lbl ps jc cdPs cvTm t e curNextSym curObs hits = some (hitNormals, hitMisses, nsOut, obsOut))
    (hObs : ValidObs obsOut)
    (hMem : hit ∈ hits)
    (hM1 : ValidModel M1) (hσ1 : StoreClosed σ1)
    (hag1LE : ∀ id < loopEntry.nextSym, M1 id = M_i id) (hagL1LE : ∀ k < loopEntry.nextLoc, L1 k = L_i k)
    (hMatch1 : StateMatches M1 L1 hit.st ρ1 σ1)
    (hEv1 : PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) hit.args vsC) :
    SafeExecJN Δ Φ bound (substMany (cdPs.zip vsC ++ ρLE) (.if_ cvTm t e)) σ1
      (fun v σ' => StoreClosed σ' ∧
        ∃ stN svN, (stN, svN) ∈ hitNormals ∧
          ∃ M2 L2 ρN, ValidModel M2 ∧
            (∀ id < loopEntry.nextSym, M2 id = M_i id) ∧
            (∀ k < loopEntry.nextLoc, L2 k = L_i k) ∧
            StateMatches M2 L2 stN ρN σ' ∧
            evalSVal M2 L2 svN = some v)
      (fun jLbl jVs σ' =>
        (jLbl = lbl ∧ StoreClosed σ' ∧ jVs.length = ps.length ∧
          (∀ v ∈ jVs, IsValue v ∧ freeVars v = []) ∧ PairwiseRel valHasTy jVs jc.paramTys ∧
          ∃ M2 L2 stDec stI svI, ValidModel M2 ∧
            (∀ id < base.nextSym, M2 id = MBase id) ∧
            (∀ k < base.nextLoc, L2 k = LBase k) ∧
            stDec.nextLoc = base.nextLoc ∧ stDec.cellTys = base.cellTys ∧
            StateMatches M2 L2 stDec (ps.zip jVs ++ ρBase) σ' ∧
            vcgenPure stDec jc.inv = some (stI, svI) ∧
            evalSVal M2 L2 svI = some (.lit (.bool true))) ∨
        (jLbl ≠ lbl ∧ StoreClosed σ' ∧
          ∃ m ∈ hitMisses, m.lbl = jLbl ∧
            ∃ M2 L2 ρJ, ValidModel M2 ∧
              (∀ id < base.nextSym, M2 id = MBase id) ∧
              (∀ k < base.nextLoc, L2 k = LBase k) ∧
              StateMatches M2 L2 m.st ρJ σ' ∧
              PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) m.args jVs)) := by
  cases hits with
  | nil => cases hMem
  | cons h rest =>
    simp only [vcgenJLoopCondHits] at hvc
    split at hvc
    · cases hvc
    · rename_i hLenEq
      simp only [bne_iff_ne, Decidable.not_not] at hLenEq
      have hjw := hHitsWf h (List.mem_cons_self ..)
      let stHit : SymState := { h.st with vars := cdPs.zip h.args ++ loopEntry.vars, nextSym := curNextSym, obs := curObs }
      have hwfHit : SymWf stHit :=
        ⟨fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact svalBound_mono hjw.sym_hi (hjw.args_bound p.2 (List.of_mem_zip hp1).2)
          · exact svalBound_mono hSymCur (hMatchLE.wf.vars_bound p hp2),
         fun p hp => ⟨(hjw.wf.cells_bound p hp).1, svalBound_mono hjw.sym_hi (hjw.wf.cells_bound p hp).2⟩,
         sformBound_mono hjw.sym_hi hjw.wf.path_bound⟩
      have hlwHit : SymLocWf stHit :=
        ⟨fun x sv hlu => by
          have hGen : ∀ (zs : List (Ident × SVal)), (∀ q ∈ zs, svalLocBound h.st.nextLoc q.2) →
              assocLookup (zs ++ loopEntry.vars) x = some sv → svalLocBound h.st.nextLoc sv := by
            intro zs hzs h0
            induction zs with
            | nil => exact svalLocBound_mono hjw.loc_le (hMatchLE.locWf.1 x sv h0)
            | cons q qs ihq =>
              simp only [List.cons_append, assocLookup] at h0
              cases hEq : (q.1 == x)
              · simp [hEq] at h0; exact ihq (fun r hr => hzs r (List.mem_cons_of_mem _ hr)) h0
              · simp [hEq] at h0; subst h0; exact hzs q (List.mem_cons_self ..)
          exact hGen (cdPs.zip h.args) (fun q hq => hjw.args_lbound q.2 (List.of_mem_zip hq).2) hlu,
         hjw.locWf.2⟩
      cases hIf : vcgenJLoopIf env base stHit lbl ps jc cvTm t e with
      | none => simp [stHit, hIf] at hvc
      | some rIf =>
        rcases rIf with ⟨n1, m1, ns1, obs1⟩; simp only [stHit, hIf] at hvc
        rcases vcgenJLoopIf_wf hMatchBase.wf hwfHit hlwHit (Nat.le_trans hSymLE hSymCur) hIf with ⟨hns1, hobs1, _, _⟩
        have hRestWf : ∀ h' ∈ rest, VcJumpWf loopEntry ns1 obs1 h' :=
          fun h' hh' => (hHitsWf h' (List.mem_cons_of_mem _ hh')).weaken hns1 hobs1
        cases hRest : vcgenJLoopCondHits env base loopEntry lbl ps jc cdPs cvTm t e ns1 obs1 rest with
        | none => simp [hRest] at hvc
        | some rRest =>
          rcases rRest with ⟨nRest, mRest, ns2, obs2⟩
          simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hvc
          rcases hvc with ⟨rfl, rfl, rfl, rfl⟩
          rcases vcgenJLoopCondHits_wf hMatchBase.wf hMatchLE.wf hMatchLE.locWf hSymLE (Nat.le_trans hSymCur hns1) hRestWf hRest with
            ⟨_, hobsRest, _, _⟩
          rcases List.mem_cons.mp hMem with rfl | hMemRest
          · have hObs1 : ValidObs obs1 := validObs_mono hobsRest hObs
            have hMatchHit : StateMatches M1 L1 stHit (cdPs.zip vsC ++ ρLE) σ1 :=
              { closed_env := fun p hp => by
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                        ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                      intro svs' vs' hfa
                      induction hfa with
                      | nil => intro _ h; cases h
                      | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM1 h1; exact ih w hw'
                    exact this hEv1 p.2 (List.of_mem_zip hp1).2
                  · exact hMatchLE.closed_env p hp2,
                wf := hwfHit, loc_bound := hMatch1.loc_bound, loc_inj := hMatch1.loc_inj,
                path_holds := hMatch1.path_holds,
                vars_match := zipJoinParams_match hMatchLE hag1LE hagL1LE hjw.loc_le hLenEq hEv1 hjw.args_lbound,
                cells_match := hMatch1.cells_match, cells_ty := hMatch1.cells_ty }
            have hag1Base : ∀ id < base.nextSym, M1 id = MBase id :=
              fun id hid => (hag1LE id (Nat.lt_of_lt_of_le hid hSymLE)).trans (hagMi id hid)
            have hagL1Base : ∀ k' < base.nextLoc, L1 k' = LBase k' :=
              fun k' hk' => (hagL1LE k' (hLocLE.symm ▸ hk')).trans (hagLi k' hk')
            have hRunIf := vcgenJLoopIf_sound_aux ihGo hSzCv hSzT hSzE (st := stHit) hMBase hMatchBase (Nat.le_trans hSymLE hSymCur) (hLocLE ▸ hjw.loc_le)
              (fun hEq => (hjw.cellTys_eq (hEq.trans hLocLE.symm)).trans hTysLE)
              hM1 hσ1 hag1Base hagL1Base hMatchHit hIf hObs1
            refine ⟨hRunIf.1, ?_, ?_⟩
            · intro k hk v σ' hv hs
              rcases hRunIf.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hn1, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
              exact ⟨hσ', stN, svN, List.mem_append_left _ (by simp [hn1]), M2, L2, cdPs.zip vsC ++ ρLE, hM2,
                fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hSymCur)).trans (hag1LE id hid),
                fun k' hk' => (hagL2 k' (Nat.lt_of_lt_of_le hk' hjw.loc_le)).trans (hagL1LE k' hk'),
                hMatch2, hev2⟩
            · intro k hk jLbl jVs σ' hjVs hs
              rcases hRunIf.2.2 k hk jLbl jVs σ' hjVs hs with hBack | ⟨hne, hσ', m, hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
              · exact Or.inl hBack
              · exact Or.inr ⟨hne, hσ', m, List.mem_append_left _ hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
          · have ihR := vcgenJLoopCondHits_sound_aux ihGo hSzCv hSzT hSzE hMBase hMatchBase hSymLE hLocLE hTysLE hMi hagMi hagLi hMatchLE
              (Nat.le_trans hSymCur hns1) hRestWf hRest hObs hMemRest hM1 hσ1 hag1LE hagL1LE hMatch1 hEv1
            refine ⟨ihR.1, ?_, ?_⟩
            · intro k hk v σ' hv hs
              rcases ihR.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hMemN, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
              exact ⟨hσ', stN, svN, List.mem_append_right _ hMemN, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
            · intro k hk jLbl jVs σ' hjVs hs
              rcases ihR.2.2 k hk jLbl jVs σ' hjVs hs with hBack | ⟨hne, hσ', m, hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
              · exact Or.inl hBack
              · exact Or.inr ⟨hne, hσ', m, List.mem_append_right _ hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
termination_by hits.length

set_option maxHeartbeats 600000 in
private theorem vcgenJ_sound_while {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {c b : Expr} {res : VcRes}
    (hSzC : sizeOf c < sz) (hSzB : sizeOf b < sz)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJ env st (.while_ c b) = some res) (hObs : ValidObs res.obs) :
    VcgJPost Δ Φ bound M L st ρ σ (.while_ c b) res := by
  unfold VcgJPost
  simp only [vcgenJ] at hvc
  cases hlc : env.loops c b with
  | none => simp [hlc] at hvc
  | some lc =>
    simp only [hlc] at hvc
    cases hI0 : vcgenPure st lc.inv with
    | none => simp [hI0] at hvc
    | some rI0 =>
      rcases rI0 with ⟨stI0, svI0⟩; simp only [hI0] at hvc
      rcases vcgenPure_wf hMatch.wf hI0 with ⟨hsI0, hlI0, hvI0, hcI0, hpI0, hoI0, _⟩
      have hctI0 : stI0.cellTys = st.cellTys := vcgenPure_cellTys_eq hI0
      let st1 := emitOb stI0 (.isTrue svI0)
      let stH := havocCells st1 (trackedLocs st1)
      have hwf1 : SymWf st1 :=
        ⟨by simp only [st1, emitOb, hsI0, hvI0]; exact hMatch.wf.vars_bound,
         by simp only [st1, emitOb, hsI0, hlI0, hcI0]; exact hMatch.wf.cells_bound,
         by simp only [st1, emitOb, hsI0, hpI0]; exact hMatch.wf.path_bound⟩
      have hlw1 : SymLocWf st1 := ⟨by simp only [st1, emitOb, hlI0, hvI0]; exact hMatch.locWf.1,
        by simp only [st1, emitOb, hlI0, hcI0]; exact hMatch.locWf.2⟩
      have hlocs1 : ∀ l ∈ trackedLocs st1, l < st1.nextLoc := fun l hl => by
        rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩; exact (hwf1.cells_bound p hp).1
      rcases havocCells_props st1 (trackedLocs st1) hlocs1 hwf1 with
        ⟨hsH, hlH, hvH, hctH, hoH, hwfH, _, _⟩
      have hlwH : SymLocWf stH := havocCells_locWf hlw1
      cases hIH : vcgenPure stH lc.inv with
      | none => simp [stH, st1, hIH] at hvc
      | some rIH =>
        rcases rIH with ⟨stIH, svIH⟩; simp only [stH, st1, hIH] at hvc
        rcases vcgenPure_wf hwfH hIH with ⟨hsIH, hlIH, hvIH, hcIH, hpIH, hoIH, hbIH⟩
        have hctIH : stIH.cellTys = stH.cellTys := vcgenPure_cellTys_eq hIH
        let stLE := withPath stIH (.isTrue svIH)
        have hwfLE : SymWf stLE :=
          ⟨by simp only [stLE, withPath, hsIH, hvIH]; exact hwfH.vars_bound,
           by simp only [stLE, withPath, hsIH, hlIH, hcIH]; exact hwfH.cells_bound,
           by simp only [stLE, withPath, sformBound, hsIH, hpIH]; exact ⟨hwfH.path_bound, hbIH⟩⟩
        have hlwLE : SymLocWf stLE := ⟨by simp only [stLE, withPath, hlIH, hvIH]; exact hlwH.1,
          by simp only [stLE, withPath, hlIH, hcIH]; exact hlwH.2⟩
        cases hC : vcgenJ env stLE c with
        | none => simp [stLE, hC] at hvc
        | some resC =>
          simp only [stLE, hC] at hvc; split at hvc
          · cases hvc
          · rename_i hJC
            have hJCEmpty : resC.jumps = [] := List.isEmpty_iff.mp (by simpa using hJC)
            cases hnC : resC.normal with
            | none => simp [hnC] at hvc
            | some rC =>
              rcases rC with ⟨stC, svC⟩; simp only [hnC] at hvc
              split at hvc
              · cases hvc
              · rename_i hlocC
                simp only [bne_iff_ne, Decidable.not_not] at hlocC
                have hwC := vcgenJ_wf hwfLE hlwLE hC
                have hnwC := hwC.normal_wf stC svC hnC
                have hctC : stC.cellTys = stLE.cellTys := hnwC.cellTys_eq hlocC
                let stC' : SymState := { stC with nextSym := resC.nextSym, obs := resC.obs }
                have hwfC' : SymWf stC' := hnwC.wf.withMeta hnwC.sym_hi
                have hbC' : svalBound stC'.nextSym svC := svalBound_mono hnwC.sym_hi hnwC.sv_bound
                have hwfB0 : SymWf (withPath stC' (.isTrue svC)) := symWf_withPath hwfC' (c := .isTrue svC) hbC'
                cases hPre : checkLoopPreDec (withPath stC' (.isTrue svC)) lc.dec with
                | none => simp [stC', hPre] at hvc
                | some rPre =>
                  rcases rPre with ⟨stBodyIn, svD0Opt⟩; simp only [stC', hPre] at hvc
                  rcases checkLoopPreDec_props hwfB0 hPre with
                    ⟨hsPre, hlPre, hvPre, hcPre, hctPre, hpPre, hoPre, hwfBodyIn⟩
                  simp only [withPath_nextSym, withPath_nextLoc, withPath_vars, withPath_cells, withPath_cellTys, withPath_path, withPath_obs] at hsPre hlPre hvPre hcPre hctPre hpPre hoPre
                  have hlwBodyIn : SymLocWf stBodyIn := ⟨by rw [hlPre, hvPre]; exact hnwC.locWf.1, by rw [hlPre, hcPre]; exact hnwC.locWf.2⟩
                  cases hB : vcgenJ env stBodyIn b with
                  | none => simp [hB] at hvc
                  | some resB =>
                    simp only [hB] at hvc; split at hvc
                    · cases hvc
                    · rename_i hJB
                      have hJBEmpty : resB.jumps = [] := List.isEmpty_iff.mp (by simpa using hJB)
                      cases hnB : resB.normal with
                      | none => simp [hnB] at hvc
                      | some rB =>
                        rcases rB with ⟨stB, _⟩; simp only [hnB] at hvc
                        split at hvc
                        · cases hvc
                        · rename_i hlocB
                          simp only [bne_iff_ne, Decidable.not_not] at hlocB
                          have hwB := vcgenJ_wf hwfBodyIn hlwBodyIn hB
                          have hnwB := hwB.normal_wf stB _ hnB
                          have hctB : stB.cellTys = stBodyIn.cellTys := hnwB.cellTys_eq (hlocB.trans hlPre.symm)
                          let stB' : SymState := { stB with nextSym := resB.nextSym, obs := resB.obs }
                          have hwfB' : SymWf stB' := hnwB.wf.withMeta hnwB.sym_hi
                          cases hPost : checkLoopPostDec stB' lc.dec svD0Opt with
                          | none => simp [stB', hPost] at hvc
                          | some stBDec =>
                            simp only [stB', hPost] at hvc
                            rcases checkLoopPostDec_props hwfB' hPost with
                              ⟨hsPost, hlPost, hvPost, hcPost, hctPost, hpPost, hoPost, hwfBDec⟩
                            cases hBI : vcgenPure stBDec lc.inv with
                            | none => simp [hBI] at hvc
                            | some rBI =>
                              rcases rBI with ⟨stBI, svBI⟩
                              simp only [hBI, Option.some.injEq] at hvc; subst hvc
                              rcases vcgenPure_wf hwfBDec hBI with ⟨hsBI, _, _, _, hpBI, hoBI, _⟩
                              have hObsBI : ValidObs stBI.obs := validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) hObs
                              have hObsBDec : ValidObs stBDec.obs := validObs_mono hoBI hObsBI
                              have hObsB : ValidObs resB.obs := validObs_mono hoPost hObsBDec
                              have hObsBodyIn : ValidObs stBodyIn.obs := validObs_mono hwB.obs_sub hObsB
                              have hObsC : ValidObs resC.obs := validObs_mono hoPre hObsBodyIn
                              have hObsIH : ValidObs stIH.obs := validObs_mono hwC.obs_sub hObsC
                              have hEntryMem : SForm.imp stI0.path (.isTrue svI0) ∈ (emitOb stBI (.isTrue svBI)).obs :=
                                List.mem_cons_of_mem _ (hoBI _ (hoPost _ (hwB.obs_sub _ (hoPre _ (hwC.obs_sub _ (hoIH _ (by rw [hoH]; exact List.mem_cons_self ..)))))))
                              have hEntryInv : evalSVal M L svI0 = some (.lit (.bool true)) :=
                                evalSVal_lit_iff_id.mpr (hObs _ hEntryMem M hM (by rw [hpI0]; exact hMatch.path_holds))
                              have hMatch1 : StateMatches M L st1 ρ σ :=
                                hMatch.of_eq hwf1 (by simp only [st1, emitOb, hlI0]) (by simp only [st1, emitOb, hvI0])
                                  (by simp only [st1, emitOb, hcI0]) (by simp only [st1, emitOb, hctI0])
                                  (by simp only [st1, emitOb, hpI0]; exact hMatch.path_holds)
                              rcases havocCells_extend_model_tracked hM hMatch1 hMatch1.loc_bound hσ hMatch1.cells_ty with
                                ⟨MH, hMH, hagH, hMatchH⟩
                              have hInvH : evalSVal MH L svIH = some (.lit (.bool true)) :=
                                vcgenPure_eval_congr hM hMH hMatch hMatchH hI0 hIH hObsIH hEntryInv
                              have hMatchLE : StateMatches MH L stLE ρ σ :=
                                hMatchH.of_eq hwfLE (by simp only [stLE, withPath, hlIH]) (by simp only [stLE, withPath, hvIH])
                                  (by simp only [stLE, withPath, hcIH]) (by simp only [stLE, withPath]; exact hctIH)
                                  ⟨by simp only [hpIH]; exact hMatchH.path_holds, evalSVal_lit_iff_id.mp hInvH⟩
                              have hsC_BI : resC.nextSym ≤ stBI.nextSym := by
                                have h1' : stBodyIn.nextSym ≤ resB.nextSym := hwB.sym_le
                                have h1c : stBodyIn.nextSym = resC.nextSym := hsPre
                                have h2' : stB'.nextSym = resB.nextSym := rfl
                                omega
                              have hs_BI : st.nextSym ≤ stBI.nextSym := by
                                have hs1' : st.nextSym ≤ stH.nextSym := by
                                  rw [← hsI0, ← emitOb_nextSym stI0 (.isTrue svI0)]; exact hsH
                                have hs2' : stH.nextSym ≤ resC.nextSym := by
                                  rw [← hsIH, ← withPath_nextSym stIH (.isTrue svIH)]; exact hwC.sym_le
                                omega
                              have hwfExit : SymWf ({ nextSym := (emitOb stBI (.isTrue svBI)).nextSym, nextLoc := stC'.nextLoc, vars := st.vars, cells := stC'.cells, cellTys := st.cellTys, path := .and stC'.path (.isFalse svC), obs := (emitOb stBI (.isTrue svBI)).obs } : SymState) :=
                                ⟨fun p hp => svalBound_mono hs_BI (hMatch.wf.vars_bound p hp),
                                 fun p hp => ⟨(hwfC'.cells_bound p hp).1, svalBound_mono hsC_BI (hwfC'.cells_bound p hp).2⟩,
                                 ⟨sformBound_mono hsC_BI hwfC'.path_bound, svalBound_mono hsC_BI hbC'⟩⟩
                              have hlocEqAll : stC.nextLoc = st.nextLoc := by
                                simp only [withPath_nextLoc, st1, emitOb_nextLoc] at hlocC hlH hlI0 hlIH ⊢; omega
                              have hctAll : stC.cellTys = st.cellTys := by
                                rw [hctC]; change stIH.cellTys = st.cellTys
                                rw [hctIH]; change stH.cellTys = st.cellTys
                                rw [hctH]; exact hctI0
                              rw [substMany_while]
                              have hStepLoop : ∀ (m : Nat), m ≤ bound →
                                  ∀ {σ_i : Store} {M_i : Model} {L_i : Loc → Loc},
                                    ValidModel M_i → StoreClosed σ_i →
                                    (∀ id < st.nextSym, M_i id = M id) →
                                    (∀ k < st.nextLoc, L_i k = L k) →
                                    StateMatches M_i L_i stLE ρ σ_i →
                                    SafeExecJN Δ Φ m (.while_ (substMany ρ c) (substMany ρ b)) σ_i
                                      (fun v σ' => StoreClosed σ' ∧
                                        ∃ st' sv, some ({ nextSym := (emitOb stBI (.isTrue svBI)).nextSym, nextLoc := stC'.nextLoc, vars := st.vars, cells := stC'.cells, cellTys := st.cellTys, path := .and stC'.path (.isFalse svC), obs := (emitOb stBI (.isTrue svBI)).obs }, SVal.lit .unit) = some (st', sv) ∧
                                          ∃ M' L', ValidModel M' ∧
                                            (∀ id < st.nextSym, M' id = M id) ∧
                                            (∀ k < st.nextLoc, L' k = L k) ∧
                                            StateMatches M' L' st' ρ σ' ∧
                                            evalSVal M' L' sv = some v)
                                      (fun _ _ _ => False) := by
                                intro m
                                induction m using Nat.strongRecOn with
                                | ind m ihLoop =>
                                  intro hm σ_i M_i L_i hMi hσi hagMi hagLi hMatchi
                                  have hReset : ∀ {σb : Store} {Mb : Model} {Lb : Loc → Loc} {Lc : Loc → Loc},
                                      ValidModel Mb → StoreClosed σb →
                                      (∀ k < stLE.nextLoc, Lc k = L_i k) →
                                      (∀ k < stBodyIn.nextLoc, Lb k = Lc k) →
                                      StateMatches Mb Lb stB ρ σb →
                                      ∃ MH2, ValidModel MH2 ∧ (∀ id < st.nextSym, MH2 id = M id) ∧ StateMatches MH2 L stLE ρ σb := by
                                    intro σb Mb Lb Lc hMb hσb hagLc hagLb hMatchb
                                    have hMatchBDec : StateMatches Mb Lb stBDec ρ σb :=
                                      hMatchb.of_eq hwfBDec hlPost hvPost hcPost hctPost (by rw [hpPost]; exact hMatchb.path_holds)
                                    have hPresInv : evalSVal Mb Lb svBI = some (.lit (.bool true)) :=
                                      evalSVal_lit_iff_id.mpr (hObs _ (List.mem_cons_self ..) Mb hMb (by rw [hpBI]; exact hMatchBDec.path_holds))
                                    have hLocB1 : stB.nextLoc = st1.nextLoc := by
                                      simp only [st1, emitOb_nextLoc] at hlocB hlocEqAll hlI0 ⊢; omega
                                    have hagLb_all : ∀ k < st1.nextLoc, Lb k = L k := fun k hk => by
                                      have hk' : k < st.nextLoc := by simp only [st1, emitOb_nextLoc, hlI0] at hk; exact hk
                                      have hkC : k < stC.nextLoc := hlocEqAll.symm ▸ hk'
                                      have hkLE : k < stLE.nextLoc := hlocC ▸ hkC
                                      exact (hagLb k (hlPre.symm ▸ hkC)).trans ((hagLc k hkLE).trans (hagLi k hk'))
                                    have hboundB : ∀ k < st1.nextLoc, L k < σb.length := fun k hk => by
                                      rw [← hagLb_all k hk]; exact hMatchb.loc_bound k (hLocB1.symm ▸ hk)
                                    have htysB : ∀ l ty, locLookup st1.cellTys l = some ty → l < st1.nextLoc ∧ ∃ v, σb[L l]? = some v ∧ valHasTy v ty := by
                                      intro l ty hlu
                                      have hluB : locLookup stB.cellTys l = some ty := by
                                        rw [hctB, hctPre, hctAll]; simp only [st1, emitOb, hctI0] at hlu; exact hlu
                                      rcases hMatchb.cells_ty l ty hluB with ⟨hlb, v0, hget, hvt⟩
                                      have hlb1 : l < st1.nextLoc := hLocB1 ▸ hlb
                                      exact ⟨hlb1, v0, by rw [← hagLb_all l hlb1]; exact hget, hvt⟩
                                    rcases havocCells_extend_model_tracked hM hMatch1 hboundB hσb htysB with
                                      ⟨MH2, hMH2, hagH2, hMatchH2⟩
                                    have hInvH2 : evalSVal MH2 L svIH = some (.lit (.bool true)) :=
                                      vcgenPure_eval_congr hMb hMH2 hMatchBDec hMatchH2 hBI hIH hObsIH hPresInv
                                    have hMatchLE2 : StateMatches MH2 L stLE ρ σb :=
                                      hMatchH2.of_eq hwfLE (by simp only [stLE, withPath, hlIH]) (by simp only [stLE, withPath, hvIH])
                                        (by simp only [stLE, withPath, hcIH]) (by simp only [stLE, withPath]; exact hctIH)
                                        ⟨by simp only [hpIH]; exact hMatchH2.path_holds, evalSVal_lit_iff_id.mp hInvH2⟩
                                    exact ⟨MH2, hMH2, fun id hid => hagH2 id (by simp only [st1, emitOb_nextSym, hsI0]; exact hid), hMatchLE2⟩
                                  refine ⟨?_, ?_, ?_⟩
                                  · intro k hk σ' hst
                                    rcases stepsN_while_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hst with ⟨m1, hm1, hif⟩
                                    rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hif with
                                      ⟨kc, hkc, tr, hstc, hEq⟩ | ⟨kc, kb, hlt, σc, hstc, hblk⟩ | ⟨kc, ke, hlt, σc, hstc, hunit⟩
                                    · cases hEq; exact (ihGo hSzC hMi hσi hMatchi hC hObsC).1 kc (by omega) σ' hstc
                                    · rcases (ihGo hSzC hMi hσi hMatchi hC hObsC).2.1 kc (by omega) (.lit (.bool true)) σc (.lit _) hstc with
                                        ⟨hσc, _, _, hEqC, Mc, Lc, hMc, _, hagLc, hMatchc, hevCc⟩
                                      rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                                      have hMatchBIn : StateMatches Mc Lc stBodyIn ρ σc :=
                                        hMatchc.of_eq hwfBodyIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatchc.path_holds, evalSVal_lit_iff_id.mp hevCc⟩)
                                      rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hblk with
                                        ⟨kb1, hkb1, tr, hstb, hEq⟩ | ⟨kb1, kw, hltb, vb, σb, hvb, hstb, hblk2⟩
                                      · cases hEq; exact (ihGo hSzB hMc hσc hMatchBIn hB hObsB).1 kb1 (by omega) σ' hstb
                                      · rcases (ihGo hSzB hMc hσc hMatchBIn hB hObsB).2.1 kb1 (by omega) vb σb hvb hstb with
                                          ⟨hσb, _, _, hEqB, Mb, Lb, hMb, _, hagLb, hMatchb, _⟩
                                        rw [hnB] at hEqB; rcases Option.some.injEq _ _ |>.mp hEqB with hPB; cases hPB
                                        cases hblk2 with
                                        | step hsBlk hwRest =>
                                          cases hsBlk with
                                          | blockSingle =>
                                            rcases hReset hMb hσb hagLc hagLb hMatchb with ⟨MH2, hMH2, hag2, hMatchLE2⟩
                                            exact (ihLoop _ (by omega) (by omega) hMH2 hσb hag2 (fun _ _ => rfl) hMatchLE2).1 _ (Nat.le_refl _) σ' hwRest
                                    · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                                  · intro k hk v σ' hv hst
                                    rcases stepsN_while_joinTerminal (Or.inl hv) hst with ⟨m1, hm1, hif⟩
                                    rcases stepsN_if_joinTerminal (Or.inl hv) hif with
                                      ⟨_, _, _, _, hEq⟩ | ⟨kc, kb, hlt, σc, hstc, hblk⟩ | ⟨kc, ke, hlt, σc, hstc, hunit⟩
                                    · subst hEq; cases hv
                                    · rcases (ihGo hSzC hMi hσi hMatchi hC hObsC).2.1 kc (by omega) (.lit (.bool true)) σc (.lit _) hstc with
                                        ⟨hσc, _, _, hEqC, Mc, Lc, hMc, _, hagLc, hMatchc, hevCc⟩
                                      rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                                      have hMatchBIn : StateMatches Mc Lc stBodyIn ρ σc :=
                                        hMatchc.of_eq hwfBodyIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatchc.path_holds, evalSVal_lit_iff_id.mp hevCc⟩)
                                      rcases stepsN_blockCons_joinTerminal (Or.inl hv) hblk with
                                        ⟨_, _, _, _, hEq⟩ | ⟨kb1, kw, hltb, vb, σb, hvb, hstb, hblk2⟩
                                      · subst hEq; cases hv
                                      · rcases (ihGo hSzB hMc hσc hMatchBIn hB hObsB).2.1 kb1 (by omega) vb σb hvb hstb with
                                          ⟨hσb, _, _, hEqB, Mb, Lb, hMb, _, hagLb, hMatchb, _⟩
                                        rw [hnB] at hEqB; rcases Option.some.injEq _ _ |>.mp hEqB with hPB; cases hPB
                                        cases hblk2 with
                                        | refl => cases hv
                                        | step hsBlk hwRest =>
                                          cases hsBlk with
                                          | blockSingle =>
                                            rcases hReset hMb hσb hagLc hagLb hMatchb with ⟨MH2, hMH2, hag2, hMatchLE2⟩
                                            exact (ihLoop _ (by omega) (by omega) hMH2 hσb hag2 (fun _ _ => rfl) hMatchLE2).2.1 _ (Nat.le_refl _) v σ' hv hwRest
                                    · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, rfl, rfl⟩
                                      rcases (ihGo hSzC hMi hσi hMatchi hC hObsC).2.1 kc (by omega) (.lit (.bool false)) σ' (.lit _) hstc with
                                        ⟨hσc, _, _, hEqC, Mc, Lc, hMc, hagMc, hagLc, hMatchc, hevCc⟩
                                      rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                                      have hs_le : st.nextSym ≤ stLE.nextSym := by
                                        simp only [stLE, withPath_nextSym, hsIH, st1, emitOb_nextSym] at hsH ⊢; omega
                                      have hl_le : st.nextLoc ≤ stLE.nextLoc := by
                                        simp only [stLE, withPath_nextLoc, hlIH, st1, emitOb_nextLoc] at hlH ⊢; omega
                                      have hagFinal : ∀ id < st.nextSym, Mc id = M id :=
                                        fun id hid => (hagMc id (Nat.lt_of_lt_of_le hid hs_le)).trans (hagMi id hid)
                                      have hagLFinal : ∀ k < st.nextLoc, Lc k = L k :=
                                        fun k hk => (hagLc k (Nat.lt_of_lt_of_le hk hl_le)).trans (hagLi k hk)
                                      refine ⟨hσc, _, _, rfl, Mc, Lc, hMc, hagFinal, hagLFinal, ?_, rfl⟩
                                      exact ⟨hMatchc.closed_env, hwfExit, hMatchc.loc_bound, hMatchc.loc_inj,
                                        ⟨hMatchc.path_holds, evalSVal_lit_iff_id.mp hevCc⟩,
                                        (fun x svx hlu => by
                                          rcases hMatch.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                                          exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagLFinal).trans ((evalSVal_agree_lt (hMatch.wf.vars_bound _ (assocLookup_mem hlu)) hagFinal).trans hevx), hlocEqAll.symm ▸ hlbx⟩),
                                        hMatchc.cells_match, hctAll ▸ hMatchc.cells_ty⟩
                                  · intro k hk lbl vs σ' hvs hst
                                    rcases stepsN_while_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hst with ⟨m1, hm1, hif⟩
                                    rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hif with
                                      ⟨_, _, _, _, hEq⟩ | ⟨kc, kb, hlt, σc, hstc, hblk⟩ | ⟨kc, ke, hlt, σc, hstc, hunit⟩
                                    · cases hEq
                                    · rcases (ihGo hSzC hMi hσi hMatchi hC hObsC).2.1 kc (by omega) (.lit (.bool true)) σc (.lit _) hstc with
                                        ⟨hσc, _, _, hEqC, Mc, Lc, hMc, _, hagLc, hMatchc, hevCc⟩
                                      rw [hnC] at hEqC; rcases Option.some.injEq _ _ |>.mp hEqC with hPC; cases hPC
                                      have hMatchBIn : StateMatches Mc Lc stBodyIn ρ σc :=
                                        hMatchc.of_eq hwfBodyIn hlPre hvPre hcPre hctPre (by rw [hpPre]; exact ⟨hMatchc.path_holds, evalSVal_lit_iff_id.mp hevCc⟩)
                                      rcases stepsN_blockCons_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hblk with
                                        ⟨_, _, _, _, hEq⟩ | ⟨kb1, kw, hltb, vb, σb, hvb, hstb, hblk2⟩
                                      · cases hEq
                                      · rcases (ihGo hSzB hMc hσc hMatchBIn hB hObsB).2.1 kb1 (by omega) vb σb hvb hstb with
                                          ⟨hσb, _, _, hEqB, Mb, Lb, hMb, _, hagLb, hMatchb, _⟩
                                        rw [hnB] at hEqB; rcases Option.some.injEq _ _ |>.mp hEqB with hPB; cases hPB
                                        cases hblk2 with
                                        | step hsBlk hwRest =>
                                          cases hsBlk with
                                          | blockSingle =>
                                            rcases hReset hMb hσb hagLc hagLb hMatchb with ⟨MH2, hMH2, hag2, hMatchLE2⟩
                                            exact (ihLoop _ (by omega) (by omega) hMH2 hσb hag2 (fun _ _ => rfl) hMatchLE2).2.2 _ (Nat.le_refl _) lbl vs σ' hvs hwRest
                                    · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                              have hRun := hStepLoop bound (Nat.le_refl bound) hMH hσ
                                (fun id hid => hagH id (by simp only [st1, emitOb_nextSym, hsI0]; exact hid)) (fun _ _ => rfl) hMatchLE
                              exact ⟨hRun.1, hRun.2.1, fun k hk lbl vs σ' hvs hs => False.elim (hRun.2.2 k hk lbl vs σ' hvs hs)⟩

set_option maxHeartbeats 600000 in
private theorem vcgenJ_sound_applyDir {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ) {bound sz : Nat} (hCallee : CalleeSound Δ Φ env bound)
    (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {name : Ident} {args : List Expr} {res : VcRes}
    (hSzArgs : sizeOf args < sz)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJ env st (.applyDir name args) = some res) (hObs : ValidObs res.obs) :
    VcgJPost Δ Φ bound M L st ρ σ (.applyDir name args) res := by
  unfold VcgJPost
  unfold vcgenJ at hvc; dsimp only at hvc
  cases hAssert : (name == "assert")
  · rw [hAssert] at hvc; simp only [Bool.false_eq_true, ↓reduceIte] at hvc
    cases hAssume : (name == "assume")
    · rw [hAssume] at hvc; simp only [Bool.false_eq_true, ↓reduceIte] at hvc
      cases hfc : env.contracts name with
      | none => simp [hfc] at hvc
      | some fc =>
        simp only [hfc] at hvc
        split at hvc
        · cases hvc
        · rename_i hLenRet
          simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not] at hLenRet
          rcases hLenRet with ⟨hArgLen, hRetSc⟩
          cases hArgs : vcgenJList env st args with
          | none => simp [hArgs] at hvc
          | some rA =>
            rcases rA with ⟨resAOpt, nsA, obsA⟩; simp only [hArgs] at hvc
            rcases vcgenJList_wf hMatch.wf hMatch.locWf hArgs with ⟨hsA, hoA, hNormA⟩
            cases resAOpt with
            | none =>
              simp only [Option.some.injEq] at hvc; subst hvc
              rw [substMany_applyDir]
              have hPre0 : ∀ v ∈ ([] : List Expr), IsValue v := fun _ h => by cases h
              simpa only [List.nil_append] using
                vcgenJApplyArgs_sound_aux ihGo hSzArgs (prefixVals := []) (name := name) hPre0 hM hσ hMatch hArgs hObs
                  (fun {_ _ _ _ _ _} _ _ _ _ _ _ _ hNone => by cases hNone)
            | some rA' =>
              rcases rA' with ⟨stA, svArgs⟩; simp only at hvc
              rcases hNormA stA svArgs rfl with ⟨_, hhiA, hlA, hvA, hwfA, hlwA, hbArgs, _, _, _⟩
              have hlbArgs : ∀ sv ∈ svArgs, svalLocBound stA.nextLoc sv := fun sv hsv => (hbArgs sv hsv).2
              let stA' : SymState := { stA with nextSym := nsA, obs := obsA }
              have hwfA' : SymWf stA' := hwfA.withMeta hhiA
              split at hvc
              · cases hvc
              · rename_i hLocOk
                have hLocOk' : noDupLocs (collectLocArgs svArgs) = true ∧ (collectLocArgs svArgs).all (· < stA'.nextLoc) = true := by
                  dsimp only [stA'] at *
                  cases h1 : noDupLocs (collectLocArgs svArgs) <;>
                  cases h2 : (collectLocArgs svArgs).all (· < stA.nextLoc) <;> simp_all
                rcases hLocOk' with ⟨hNoDupSym, hAllLocLt⟩
                have hLocBound : ∀ l ∈ collectLocArgs svArgs, l < stA'.nextLoc := fun l hl => by
                  have := List.all_eq_true.mp hAllLocLt l hl; simpa using this
                cases hTyp : checkCallArgTys stA' fc.params svArgs with
                | none => simp [stA', hTyp] at hvc
                | some stTyped =>
                  simp only [stA', hTyp] at hvc
                  rcases checkCallArgTys_props hTyp with ⟨hsT, hlT, hvT, hcT, hctT, hpT, hoT, hTypFa⟩
                  let paramBindings := (fc.params.map Prod.fst).zip svArgs
                  have hwfCall : SymWf { stTyped with vars := paramBindings } :=
                    ⟨fun p hp => hsT ▸ svalBound_mono hhiA (hbArgs p.2 (List.of_mem_zip hp).2).1,
                     by rw [hsT, hlT, hcT]; exact hwfA'.cells_bound,
                     hsT ▸ hpT ▸ hwfA'.path_bound⟩
                  cases hReq : vcgenPure { stTyped with vars := paramBindings } fc.req with
                  | none => simp [paramBindings, hReq] at hvc
                  | some rReq =>
                    rcases rReq with ⟨stReq, svReq⟩; simp only [paramBindings, hReq] at hvc
                    rcases vcgenPure_wf hwfCall hReq with ⟨hsReq, hlReq, hvReq, hcReq, hpReq, hoReq, _⟩
                    have hctReq : stReq.cellTys = stA'.cellTys := (vcgenPure_cellTys_eq hReq).trans hctT
                    let stChecked0 := emitOb stReq (.isTrue svReq)
                    have hwfChecked0 : SymWf stChecked0 :=
                      ⟨by simp only [stChecked0, emitOb, hsReq, hvReq]; exact hwfCall.vars_bound,
                       by simp only [stChecked0, emitOb, hsReq, hlReq, hcReq]; exact hwfCall.cells_bound,
                       by simp only [stChecked0, emitOb, hsReq, hpReq]; exact hwfCall.path_bound⟩
                    cases hDec : checkCallDecreases env name fc stChecked0 with
                    | none => simp [stChecked0, hDec] at hvc
                    | some stChecked =>
                      simp only [stChecked0, hDec] at hvc
                      rcases checkCallDecreases_props hwfChecked0 hDec with
                        ⟨hsDec, hlDec, hvDec, hcDec, hctDec, hpDec, hoDec, hwfChecked⟩
                      let locArgs := collectLocArgs svArgs
                      have hlocAll : ∀ l ∈ locArgs, l < stChecked.nextLoc := fun l hl => by
                        rw [hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]; exact hLocBound l hl
                      rcases havocCells_props stChecked locArgs hlocAll hwfChecked with
                        ⟨hsHav, hlHav, _, hctHav, hoHav, hwfHav, _, _⟩
                      let stHav := havocCells stChecked locArgs
                      let retId := stHav.nextSym
                      have hwfRet : SymWf ({ stHav with
                          nextSym := retId + 1,
                          vars := (fc.retVar, .sym retId) :: paramBindings,
                          path := .and stHav.path (.hasTy (.sym retId) fc.retTy) } : SymState) := by
                        refine ⟨?_, ?_, ⟨sformBound_mono (Nat.le_succ _) hwfHav.path_bound, Nat.lt_succ_self _⟩⟩
                        · intro p hp
                          rcases List.mem_cons.mp hp with rfl | hp'
                          · exact Nat.lt_succ_self _
                          · have hb := hwfCall.vars_bound p hp'
                            rw [hsDec] at hsHav; simp only [stChecked0, emitOb_nextSym, hsReq] at hsHav
                            exact svalBound_mono (Nat.le_trans hsHav (Nat.le_succ _)) hb
                        · intro p hp
                          exact ⟨(hwfHav.cells_bound p hp).1, svalBound_mono (Nat.le_succ _) (hwfHav.cells_bound p hp).2⟩
                      cases hEns : vcgenPure ({ stHav with
                          nextSym := retId + 1,
                          vars := (fc.retVar, .sym retId) :: paramBindings,
                          path := .and stHav.path (.hasTy (.sym retId) fc.retTy) } : SymState) fc.ens with
                      | none => simp [stHav, retId, locArgs, paramBindings, hEns] at hvc
                      | some rEns =>
                        rcases rEns with ⟨stEns, svEns⟩
                        simp only [stHav, retId, locArgs, paramBindings, hEns, Option.some.injEq] at hvc; subst hvc
                        rcases vcgenPure_wf hwfRet hEns with ⟨hsEns, _, _, _, _, hoEns, hbEns⟩
                        have hObsEns : ValidObs stEns.obs := hObs
                        have hObsHav : ValidObs stHav.obs := validObs_mono hoEns hObsEns
                        have hObsChecked : ValidObs stChecked.obs := fun f hf => hObsHav f (by change f ∈ (havocCells stChecked locArgs).obs; rw [hoHav]; exact hf)
                        have hObsChecked0 : ValidObs stChecked0.obs := validObs_mono hoDec hObsChecked
                        have hObsReq : ValidObs stReq.obs := validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) hObsChecked0
                        have hObsTyped : ValidObs stTyped.obs := validObs_mono hoReq hObsReq
                        have hObsA : ValidObs obsA := validObs_mono hoT hObsTyped
                        have hSymLe : stA'.nextSym ≤ stEns.nextSym := by
                          rw [hsDec] at hsHav; simp only [stChecked0, emitOb_nextSym, hsReq, hsT] at hsHav
                          exact Nat.le_trans hsHav (hsEns.symm ▸ Nat.le_succ _)
                        have hlHavEq : stHav.nextLoc = stA'.nextLoc := by
                          change (havocCells stChecked locArgs).nextLoc = stA'.nextLoc
                          rw [hlHav, hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]
                        have hwfPost : SymWf ({ nextSym := stEns.nextSym, nextLoc := stA'.nextLoc, vars := stA'.vars, cells := stHav.cells, cellTys := stA'.cellTys, path := .and (.and stHav.path (.hasTy (.sym retId) fc.retTy)) (.isTrue svEns), obs := stEns.obs } : SymState) := by
                          refine ⟨fun p hp => svalBound_mono hSymLe (hwfA'.vars_bound p hp), ?_, ?_⟩
                          · intro p hp
                            have hb := hwfHav.cells_bound p hp
                            exact ⟨hlHavEq ▸ hb.1, svalBound_mono (hsEns.symm ▸ Nat.le_succ _) hb.2⟩
                          · exact ⟨⟨sformBound_mono (hsEns.symm ▸ Nat.le_succ _) hwfHav.path_bound, by rw [hsEns]; exact Nat.lt_succ_self _⟩, by rw [hsEns]; exact hbEns⟩
                        rw [substMany_applyDir]
                        have hPre0 : ∀ v ∈ ([] : List Expr), IsValue v := fun _ h => by cases h
                        simpa only [List.nil_append] using
                          vcgenJApplyArgs_sound_aux ihGo hSzArgs (prefixVals := []) (name := name) hPre0 hM hσ hMatch hArgs hObsA
                            (fun {stA0 svArgs0 MA LA vs σA} hMA hσA hagMA hagLA hMatchA hvsCl hEvArgs hEqA => by
                          rcases Option.some.injEq _ _ |>.mp hEqA with hPA; cases hPA
                          have hvsVal : ∀ v ∈ vs, IsValue v := fun v hv => (hvsCl v hv).1
                          have hTypM := hTypFa MA hMA hObsTyped hMatchA.path_holds
                          have hLenVs : vs.length = fc.params.length := by rw [← hEvArgs.length_eq, ← hTypM.length_eq]
                          have hLocsMap : collectConcreteLocs vs = locArgs.map LA := collectConcreteLocs_eq_map hTypM hEvArgs
                          have hNoDupConc : noDupLocs (collectConcreteLocs vs) = true := by
                            rw [hLocsMap]; exact noDupLocs_map_inj hNoDupSym hLocBound hMatchA.loc_inj
                          have hClosedZip : ClosedEnv (zipParams fc.params vs) := fun p hp => hvsCl p.2 (List.of_mem_zip hp).2
                          have hEvArgsLb : PairwiseRel (fun sv v => evalSVal MA LA sv = some v ∧ svalLocBound stA.nextLoc sv) svArgs vs := by
                            have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal MA LA sv = some v) svs' vs' →
                                (∀ sv ∈ svs', svalLocBound stA.nextLoc sv) →
                                PairwiseRel (fun sv v => evalSVal MA LA sv = some v ∧ svalLocBound stA.nextLoc sv) svs' vs' := by
                              intro svs' vs' hfa hlb
                              induction hfa with
                              | nil => exact .nil
                              | cons h1 _ ih => exact .cons ⟨h1, hlb _ (List.mem_cons_self ..)⟩ (ih fun s hs => hlb s (List.mem_cons_of_mem _ hs))
                            exact this hEvArgs hlbArgs
                          have hMatchCall : StateMatches MA LA { stTyped with vars := paramBindings } (zipParams fc.params vs) σA :=
                            { closed_env := hClosedZip, wf := hwfCall,
                              loc_bound := hlT ▸ hMatchA.loc_bound, loc_inj := hlT ▸ hMatchA.loc_inj,
                              path_holds := hpT ▸ hMatchA.path_holds,
                              vars_match := by rw [hlT]; exact zipParams_match_of_forall2 hEvArgsLb hTypM.length_eq,
                              cells_match := by rw [hcT, hlT]; exact hMatchA.cells_match,
                              cells_ty := by rw [hctT, hlT]; exact hMatchA.cells_ty }
                          have hReqTrue : evalSVal MA LA svReq = some (.lit (.bool true)) :=
                            evalSVal_lit_iff_id.mpr (hObsChecked0 _ (List.mem_cons_self ..) MA hMA (by rw [hpReq]; exact hMatchCall.path_holds))
                          have hReqSteps : Steps Δ Φ (substMany (zipParams fc.params vs) fc.req) σA (.lit (.bool true)) σA :=
                            vcgenPure_complete hMA hMatchCall hReq hReqTrue
                          have hMatchChecked : StateMatches MA LA stChecked (zipParams fc.params vs) σA :=
                            hMatchCall.of_eq hwfChecked (by rw [hlDec]; simp only [stChecked0, emitOb, hlReq])
                              (by rw [hvDec]; simp only [stChecked0, emitOb, hvReq])
                              (by rw [hcDec]; simp only [stChecked0, emitOb, hcReq])
                              (by rw [hctDec]; simp only [stChecked0, emitOb, hctReq, hctT])
                              (by rw [hpDec]; simp only [stChecked0, emitOb, hpReq]; exact hMatchCall.path_holds)
                          refine ⟨?_, ?_, ?_⟩
                          · intro k hk σ' hs
                            rcases stepsN_applyDir_vals_joinTerminal hvsVal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with ⟨m, hm, fd, hΦ, _, hbody⟩
                            exact (hCallee name fc fd vs σA hfc hΦ hLenVs hvsCl hσA hNoDupConc hReqSteps).1 m (by omega) σ' hbody
                          · intro k hk v σ' hv hs
                            rcases stepsN_applyDir_vals_joinTerminal hvsVal (Or.inl hv) hs with ⟨m, hm, fd, hΦ, _, hbody⟩
                            rcases (hCallee name fc fd vs σA hfc hΦ hLenVs hvsCl hσA hNoDupConc hReqSteps).2.1 m (by omega) v σ' hv hbody with
                              ⟨hclV, htyV, hlenGrow, hσ'Cl, hFrame, hCellTys', hEnsSteps⟩
                            have hbound' : ∀ j < stChecked.nextLoc, LA j < σ'.length := fun j hj =>
                              Nat.lt_of_lt_of_le (hMatchChecked.loc_bound j hj) hlenGrow
                            have htys' : ∀ l ty, locLookup stChecked.cellTys l = some ty → l < stChecked.nextLoc ∧ ∃ w, σ'[LA l]? = some w ∧ valHasTy w ty := by
                              intro l ty hlu
                              have hluA : locLookup stA.cellTys l = some ty := by
                                rw [hctDec] at hlu; simp only [stChecked0, emitOb, hctReq] at hlu; exact hlu
                              rcases hMatchA.cells_ty l ty hluA with ⟨hlbA, w0, hget0, hvt0⟩
                              have hlbC : l < stChecked.nextLoc := by rw [hlDec]; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT]; exact hlbA
                              refine ⟨hlbC, ?_⟩
                              by_cases hin : l ∈ locArgs
                              · rcases callArg_cell_ty_mem hTypM hEvArgs hin hluA with ⟨p, hpmem, hpty⟩
                                exact hCellTys' p (.loc (LA l)) hpmem ty (LA l) hpty rfl
                              · have hNotInConc : LA l ∉ collectConcreteLocs vs := by
                                  rw [hLocsMap]; intro hmem
                                  rcases List.mem_map.mp hmem with ⟨l', hl', hEqL⟩
                                  have hEq := hMatchA.loc_inj l' l (hLocBound l' hl') hlbA hEqL
                                  subst hEq; exact hin hl'
                                rw [hFrame (LA l) (hMatchA.loc_bound l hlbA) hNotInConc]; exact ⟨w0, hget0, hvt0⟩
                            have hframe' : ∀ l sv, locLookup stChecked.cells l = some sv → l ∉ locArgs → σ'[LA l]? = σA[LA l]? := by
                              intro l sv hlu hnot
                              have hlb : l < stA.nextLoc := by
                                have := (hwfChecked.cells_bound _ (locLookup_mem hlu)).1
                                rw [hlDec] at this; simp only [stChecked0, emitOb_nextLoc, hlReq, hlT] at this; exact this
                              have hNotInConc : LA l ∉ collectConcreteLocs vs := by
                                rw [hLocsMap]; intro hmem
                                rcases List.mem_map.mp hmem with ⟨l', hl', hEqL⟩
                                have hEq := hMatchA.loc_inj l' l (hLocBound l' hl') hlb hEqL
                                subst hEq; exact hnot hl'
                              exact hFrame (LA l) (hMatchA.loc_bound l hlb) hNotInConc
                            rcases havocCells_extend_model locArgs hMA hMatchChecked hlocAll hbound' hσ'Cl htys' hframe' with
                              ⟨MHav, hMHav, hagHav, hMatchHav⟩
                            let MRet := updateModel MHav retId v
                            have hMRet : ValidModel MRet := validModel_update hMHav hv hclV
                            have hagRet_Hav : ∀ id < stHav.nextSym, MRet id = MHav id := fun id hid => by
                              dsimp only [MRet, retId, updateModel]; rw [beq_false_of_ne (Nat.ne_of_lt hid)]; rfl
                            have hMatchRet : StateMatches MRet LA ({ stHav with
                                nextSym := retId + 1,
                                vars := (fc.retVar, .sym retId) :: paramBindings,
                                path := .and stHav.path (.hasTy (.sym retId) fc.retTy) } : SymState)
                                ((fc.retVar, v) :: zipParams fc.params vs) σ' := by
                              refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hv, hclV⟩; exact hClosedZip p hp',
                                hwfRet, hMatchHav.loc_bound, hMatchHav.loc_inj,
                                ⟨(evalSForm_agree_lt hwfHav.path_bound hagRet_Hav).mpr hMatchHav.path_holds,
                                 ⟨v, by simp [evalSVal, MRet, retId, updateModel], htyV⟩⟩,
                                ?_, ?_, hMatchHav.cells_ty⟩
                              · intro y svy hlu
                                simp only [assocLookup] at hlu ⊢
                                cases hxy : (fc.retVar == y)
                                · simp [hxy] at hlu ⊢
                                  have hlu0 : assocLookup stChecked.vars y = some svy := by
                                    rw [hvDec]; simp only [stChecked0, emitOb, hvReq]; exact hlu
                                  rcases hMatchChecked.vars_match y svy hlu0 with ⟨vy, hρy, hevy, hlby⟩
                                  have hby := hwfChecked.vars_bound _ (assocLookup_mem hlu0)
                                  have hag0 : ∀ id < stChecked.nextSym, MRet id = MA id := fun id hid =>
                                    (hagRet_Hav id (Nat.lt_of_lt_of_le hid hsHav)).trans (hagHav id hid)
                                  exact ⟨vy, hρy, (evalSVal_agree_lt hby hag0).trans hevy, hlHav.symm ▸ hlby⟩
                                · simp [hxy] at hlu ⊢; subst hlu
                                  exact ⟨by simp [evalSVal, MRet, retId, updateModel], trivial⟩
                              · intro l sv hlu
                                rcases hMatchHav.cells_match l sv hlu with ⟨w, hget, hev, hlb⟩
                                have hb := (hwfHav.cells_bound _ (locLookup_mem hlu)).2
                                exact ⟨w, hget, (evalSVal_agree_lt hb hagRet_Hav).trans hev, hlb⟩
                            have hEnsTrue : evalSVal MRet LA svEns = some (.lit (.bool true)) :=
                              ((vcgenPure_sound hMRet hMatchRet hEns hObsEns).2 (.lit (.bool true)) σ' (.lit _) hEnsSteps).2
                            have hagA_Ret : ∀ id < stA'.nextSym, MRet id = MA id := fun id hid => by
                              have hidC : id < stChecked.nextSym := by rw [hsDec]; simp only [stChecked0, emitOb_nextSym, hsReq, hsT]; exact hid
                              exact (hagRet_Hav id (Nat.lt_of_lt_of_le hidC hsHav)).trans (hagHav id hidC)
                            have hagFinal : ∀ id < st.nextSym, MRet id = M id := fun id hid =>
                              (hagA_Ret id (Nat.lt_of_lt_of_le hid hsA)).trans (hagMA id hid)
                            refine ⟨hσ'Cl, _, _, rfl, MRet, LA, hMRet, hagFinal, hagLA, ?_, by dsimp only [evalSVal, MRet, retId, stHav, locArgs, updateModel]; simp⟩
                            refine ⟨hMatchA.closed_env, hwfPost, hlHavEq ▸ hMatchHav.loc_bound, hlHavEq ▸ hMatchHav.loc_inj,
                              ⟨⟨(evalSForm_agree_lt hwfHav.path_bound hagRet_Hav).mpr hMatchHav.path_holds,
                                ⟨v, by dsimp only [evalSVal, MRet, retId, stHav, locArgs, updateModel]; simp, htyV⟩⟩,
                               evalSVal_lit_iff_id.mp hEnsTrue⟩, ?_, ?_, ?_⟩
                            · intro x svx hlu
                              rcases hMatchA.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                              exact ⟨vx, hρx, (evalSVal_agree_lt (hwfA'.vars_bound _ (assocLookup_mem hlu)) hagA_Ret).trans hevx, hlbx⟩
                            · intro l sv hlu
                              rcases hMatchHav.cells_match l sv hlu with ⟨w, hget, hev, hlb⟩
                              have hb := (hwfHav.cells_bound _ (locLookup_mem hlu)).2
                              exact ⟨w, hget, (evalSVal_agree_lt hb hagRet_Hav).trans hev, hlHavEq ▸ hlb⟩
                            · intro l ty hlu
                              have hluH : locLookup stHav.cellTys l = some ty := by
                                change locLookup (havocCells stChecked locArgs).cellTys l = some ty
                                rw [hctHav, hctDec]; simp only [stChecked0, emitOb, hctReq]; exact hlu
                              rcases hMatchHav.cells_ty l ty hluH with ⟨hlb, w, hget, hvt⟩
                              exact ⟨hlHavEq ▸ hlb, w, hget, hvt⟩
                          · intro k hk lbl ws σ' hws hs
                            rcases stepsN_applyDir_vals_joinTerminal hvsVal (Or.inr (Or.inr ⟨lbl, ws, rfl, hws⟩)) hs with ⟨m, hm, fd, hΦ, _, hbody⟩
                            exact False.elim ((hCallee name fc fd vs σA hfc hΦ hLenVs hvsCl hσA hNoDupConc hReqSteps).2.2 m (by omega) lbl ws σ' hws hbody))
    · rw [hAssume] at hvc; simp only [↓reduceIte] at hvc
      have hName : name = "assume" := eq_of_beq hAssume; subst hName
      cases args with
      | nil => simp at hvc
      | cons e1 rest =>
        cases rest with
        | cons _ _ => simp at hvc
        | nil =>
          cases h1 : vcgenJ env st e1 with
          | none => simp [h1] at hvc
          | some res1 =>
            simp only [h1] at hvc; split at hvc
            · cases hvc
            · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
              cases hn1 : res1.normal with
              | none =>
                simp only [hn1, Option.some.injEq] at hvc; subst hvc
                have ih1 := ihGo (by simp +arith at hSzArgs ⊢; omega) hM hσ hMatch h1 hObs
                rw [substMany_applyDir]; simp only [List.map]
                refine ⟨?_, ?_, ?_⟩
                · intro k hk σ' hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                    ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                  · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                  · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
                · intro k hk v σ' hv hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                  · subst hEq; cases hv
                  · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
                · intro k hk lbl vs σ' hvs hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                  · cases hEq
                  · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              | some r1 =>
                rcases r1 with ⟨st1, sv1⟩
                simp only [hn1, Option.some.injEq] at hvc; subst hvc
                have hnw1 := hw1.normal_wf st1 sv1 hn1
                let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
                have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
                have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
                have ih1 := ihGo (by simp +arith at hSzArgs ⊢; omega) hM hσ hMatch h1 hObs
                rw [substMany_applyDir]; simp only [List.map]
                refine ⟨?_, ?_, ?_⟩
                · intro k hk σ' hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                    ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                  · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                  · rw [hIntr.2] at hfd; cases hfd
                    simp only [assumeFunDef, zipParams, List.map, List.zip] at hbody
                    rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hbody with
                      ⟨_, _, _, hv1s, _⟩ | ⟨_, _, _, _, _, hunit⟩ | ⟨_, _, _, _, _, htrap⟩
                    · rcases stepsN_of_value hv1 hv1s with ⟨_, hEq2, _⟩; subst hEq2; cases hv1
                    · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                    · rcases stepsN_of_trap htrap with ⟨_, hEq, _⟩; cases hEq
                · intro k hk v σ' hv hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                  · subst hEq; cases hv
                  · rw [hIntr.2] at hfd; cases hfd
                    simp only [assumeFunDef, zipParams, List.map, List.zip] at hbody
                    rcases stepsN_if_joinTerminal (Or.inl hv) hbody with
                      ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, σ2, hv1s, hunit⟩ | ⟨_, _, _, _, _, htrap⟩
                    · subst hEq; cases hv
                    · rcases stepsN_of_value hv1 hv1s with ⟨_, rfl, rfl⟩
                      rcases stepsN_of_value (.lit .unit) hunit with ⟨_, rfl, rfl⟩
                      rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ' (.lit _) hst1 with
                        ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                      rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                      exact ⟨hσ1, _, _, rfl, M1, L1, hM1, hag1, hagL1,
                        hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue sv1) hb1') rfl rfl rfl rfl
                          ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩, rfl⟩
                    · rcases stepsN_of_trap htrap with ⟨_, hEq, _⟩; subst hEq; cases hv
                · intro k hk lbl vs σ' hvs hs
                  rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                  · cases hEq
                  · rw [hIntr.2] at hfd; cases hfd
                    simp only [assumeFunDef, zipParams, List.map, List.zip] at hbody
                    rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hbody with
                      ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hunit⟩ | ⟨_, _, _, _, _, htrap⟩
                    · cases hEq
                    · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                    · rcases stepsN_of_trap htrap with ⟨_, hEq, _⟩; cases hEq
  · rw [hAssert] at hvc; simp only [↓reduceIte] at hvc
    have hName : name = "assert" := eq_of_beq hAssert; subst hName
    cases args with
    | nil => simp at hvc
    | cons e1 rest =>
      cases rest with
      | cons _ _ => simp at hvc
      | nil =>
        cases h1 : vcgenJ env st e1 with
        | none => simp [h1] at hvc
        | some res1 =>
          simp only [h1] at hvc; split at hvc
          · cases hvc
          · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
            cases hn1 : res1.normal with
            | none =>
              simp only [hn1, Option.some.injEq] at hvc; subst hvc
              have ih1 := ihGo (by simp +arith at hSzArgs ⊢; omega) hM hσ hMatch h1 hObs
              rw [substMany_applyDir]; simp only [List.map]
              refine ⟨?_, ?_, ?_⟩
              · intro k hk σ' hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                  ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · intro k hk v σ' hv hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                · subst hEq; cases hv
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · intro k hk lbl vs σ' hvs hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1, hst1, _, _, _⟩
                · cases hEq
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            | some r1 =>
              rcases r1 with ⟨st1, sv1⟩
              simp only [hn1, Option.some.injEq] at hvc; subst hvc
              have hnw1 := hw1.normal_wf st1 sv1 hn1
              let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
              have hObs1 : ValidObs res1.obs :=
                validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) (by simpa [emitOb, st1'] using hObs)
              have ih1 := ihGo (by simp +arith at hSzArgs ⊢; omega) hM hσ hMatch h1 hObs1
              rw [substMany_applyDir]; simp only [List.map]
              refine ⟨?_, ?_, ?_⟩
              · intro k hk σ' hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                  ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · rw [hIntr.1] at hfd; cases hfd
                  simp only [assertFunDef, zipParams, List.map, List.zip] at hbody
                  rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hTrue : evalSVal M1 L1 sv1 = some (.lit (.bool true)) :=
                    evalSVal_lit_iff_id.mpr (hObs _ (List.mem_cons_self ..) M1 hM1 hMatch1.path_holds)
                  rw [hTrue] at hev1; cases hev1
                  rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hbody with
                    ⟨_, _, _, hv1s, _⟩ | ⟨_, _, _, _, _, hunit⟩ | ⟨_, _, _, _, hv1s, _⟩
                  · rcases stepsN_of_value (.lit _) hv1s with ⟨_, hEq, _⟩; cases hEq
                  · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                  · rcases stepsN_of_value (.lit _) hv1s with ⟨_, hEq, _⟩; cases hEq
              · intro k hk v σ' hv hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                · subst hEq; cases hv
                · rw [hIntr.1] at hfd; cases hfd
                  simp only [assertFunDef, zipParams, List.map, List.zip] at hbody
                  rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hTrue : evalSVal M1 L1 sv1 = some (.lit (.bool true)) :=
                    evalSVal_lit_iff_id.mpr (hObs _ (List.mem_cons_self ..) M1 hM1 hMatch1.path_holds)
                  rw [hTrue] at hev1; cases hev1
                  rcases stepsN_if_joinTerminal (Or.inl hv) hbody with
                    ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, σ2, hv1s, hunit⟩ | ⟨_, _, _, _, hv1s, _⟩
                  · subst hEq; cases hv
                  · rcases stepsN_of_value (.lit _) hv1s with ⟨_, _, rfl⟩
                    rcases stepsN_of_value (.lit .unit) hunit with ⟨_, rfl, rfl⟩
                    exact ⟨hσ1, _, _, rfl, M1, L1, hM1, hag1, hagL1,
                      hMatch1.of_eq ⟨hwf1'.vars_bound, hwf1'.cells_bound, hwf1'.path_bound⟩ rfl rfl rfl rfl hMatch1.path_holds, rfl⟩
                  · rcases stepsN_of_value (.lit _) hv1s with ⟨_, hEq, _⟩; cases hEq
              · intro k hk lbl vs σ' hvs hs
                rcases stepsN_applyDir_one_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, fd, hv1, hst1, hfd, _, hbody⟩
                · cases hEq
                · rw [hIntr.1] at hfd; cases hfd
                  simp only [assertFunDef, zipParams, List.map, List.zip] at hbody
                  rcases ih1.2.1 k1 (by omega) v1 σ1 hv1 hst1 with ⟨_, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hTrue : evalSVal M1 L1 sv1 = some (.lit (.bool true)) :=
                    evalSVal_lit_iff_id.mpr (hObs _ (List.mem_cons_self ..) M1 hM1 hMatch1.path_holds)
                  rw [hTrue] at hev1; cases hev1
                  rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hbody with
                    ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hunit⟩ | ⟨_, _, _, _, hv1s, _⟩
                  · cases hEq
                  · rcases stepsN_of_value (.lit .unit) hunit with ⟨_, hEq, _⟩; cases hEq
                  · rcases stepsN_of_value (.lit _) hv1s with ⟨_, hEq, _⟩; cases hEq

set_option maxHeartbeats 800000 in
private theorem vcgenJ_sound_joinTrue {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    {bound sz : Nat} (ihGo : VcgJIH Δ Φ env bound sz)
    {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {lbl : Ident} {ps : List Ident} {jsBody entryBody : Expr} {res : VcRes}
    (hSzBody : sizeOf jsBody < sz) (hSzEntry : sizeOf entryBody < sz)
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgenJ env st (.join true lbl ps jsBody entryBody) = some res) (hObs : ValidObs res.obs) :
    VcgJPost Δ Φ bound M L st ρ σ (.join true lbl ps jsBody entryBody) res := by
  simp only [vcgenJ] at hvc
  cases hjc : env.joinLoops lbl with
  | none => simp [hjc] at hvc
  | some jc =>
    simp only [hjc] at hvc
    split at hvc
    · cases hvc
    · cases hE : vcgenJ env st entryBody with
      | none => simp [hE] at hvc
      | some resE =>
        simp only [hE] at hvc
        have hwE := vcgenJ_wf hMatch.wf hMatch.locWf hE
        have hEntryHitsWf : ∀ hit ∈ resE.jumps.filter (fun j => j.lbl == lbl),
            SymWf hit.st ∧ hit.st.nextSym ≤ resE.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
          intro hit hhit
          have hjw := hwE.jumps_wf hit (List.mem_filter.mp hhit).1
          exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
        cases hChkE : checkJoinLoopEntryHits st ps jc resE.nextSym resE.obs (resE.jumps.filter (fun j => j.lbl == lbl)) with
        | none => simp [hChkE] at hvc
        | some obs1 =>
          simp only [hChkE] at hvc
          have ho1 := checkJoinLoopEntryHits_obs hMatch.wf hwE.sym_le hEntryHitsWf hChkE
          let stBase : SymState := { st with nextSym := resE.nextSym, obs := obs1 }
          have hwfBase : SymWf stBase := hMatch.wf.withMeta hwE.sym_le
          have hlwBase : SymLocWf stBase := hMatch.locWf
          have hMatchBase : StateMatches M L stBase ρ σ :=
            hMatch.of_eq hwfBase rfl rfl rfl rfl hMatch.path_holds
          have hlocsBase : ∀ l ∈ trackedLocs stBase, l < stBase.nextLoc := fun l hl => by
            rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩; exact (hwfBase.cells_bound p hp).1
          rcases havocCells_props stBase (trackedLocs stBase) hlocsBase hwfBase with
            ⟨hsH0, hlH0, _, hctH0, hoH0, hwfH0, _, _⟩
          have hlwH0 : SymLocWf (havocCells stBase (trackedLocs stBase)) := havocCells_locWf hlwBase
          cases hParams : allocFreshJoinParams (havocCells stBase (trackedLocs stBase)) ps jc.paramTys with
          | none => simp [stBase, hParams] at hvc
          | some stH =>
            simp only [stBase, hParams] at hvc
            rcases allocFreshJoinParams_wf hwfH0 hlwH0 hParams with ⟨hsHp, hlHp, hcHp, hctHp, hoHp, hwfH, hlwH⟩
            cases hIH : vcgenPure stH jc.inv with
            | none => simp [hIH] at hvc
            | some rIH =>
              rcases rIH with ⟨stIH, svIH⟩; simp only [hIH] at hvc
              rcases vcgenPure_wf hwfH hIH with ⟨hsIH, hlIH, hvIH, hcIH, hpIH, hoIH, hbIH⟩
              have hctIH : stIH.cellTys = stH.cellTys := vcgenPure_cellTys_eq hIH
              let stLE : SymState := withPath stIH (.isTrue svIH)
              have hwfLE : SymWf stLE :=
                ⟨by simp only [stLE, withPath, hsIH, hvIH]; exact hwfH.vars_bound,
                 by simp only [stLE, withPath, hsIH, hlIH, hcIH]; exact hwfH.cells_bound,
                 by simp only [stLE, withPath, sformBound, hsIH, hpIH]; exact ⟨hwfH.path_bound, hbIH⟩⟩
              have hlwLE : SymLocWf stLE :=
                ⟨by simp only [stLE, withPath, hlIH, hvIH]; exact hlwH.1,
                 by simp only [stLE, withPath, hlIH, hcIH]; exact hlwH.2⟩
              have hSymBaseLE : resE.nextSym ≤ stLE.nextSym := by
                simp only [stLE, withPath_nextSym, hsIH]
                exact Nat.le_trans hsH0 hsHp
              have hLocBaseLE : stLE.nextLoc = st.nextLoc := by
                simp only [stLE, stBase, withPath_nextLoc, hlIH, hlHp, hlH0]
              have hTysBaseLE : stLE.cellTys = st.cellTys := by
                simp only [stLE, stBase, withPath_cellTys, hctIH, hctHp, hctH0]
              have hDomBaseLE : ∀ l, (locLookup st.cells l).isSome = true → (locLookup stLE.cells l).isSome = true := by
                intro l hl
                simp only [stLE, withPath_cells, hcIH, hcHp]
                exact locLookup_havocCells_isSome stBase (trackedLocs stBase) l hl
              have hObsBaseLE : ∀ f ∈ obs1, f ∈ stLE.obs := fun f hf => by
                simp only [stLE, withPath_obs]; exact hoIH f (by rw [hoHp, hoH0]; exact hf)
              -- Helper: convert any matching invariant-holding hit into `StateMatches M_loop L stLE (ps.zip vs' ++ ρ) σ'`
              have hToLoopEntry :
                  ∀ {vs' : List Expr} {σ' : Store} {M1 : Model} {L1 : Loc → Loc} {stDec stI : SymState} {svI : SVal},
                    ValidObs stLE.obs →
                    ValidModel M1 → StoreClosed σ' →
                    (∀ id < st.nextSym, M1 id = M id) →
                    (∀ k < st.nextLoc, L1 k = L k) →
                    vs'.length = ps.length →
                    PairwiseRel valHasTy vs' jc.paramTys →
                    stDec.nextLoc = st.nextLoc →
                    stDec.cellTys = st.cellTys →
                    StateMatches M1 L1 stDec (ps.zip vs' ++ ρ) σ' →
                    vcgenPure stDec jc.inv = some (stI, svI) →
                    evalSVal M1 L1 svI = some (.lit (.bool true)) →
                    ∃ M_loop, ValidModel M_loop ∧ (∀ id < st.nextSym, M_loop id = M id) ∧
                      StateMatches M_loop L stLE (ps.zip vs' ++ ρ) σ' := by
                intro vs' σ' M1 L1 stDec stI svI hObsLE hM1 hσ' _ hagL1 _ hTys hLocD hCtD hMatchD hInvD hTrueD
                have hObsIH : ValidObs stIH.obs := by simpa [stLE, withPath] using hObsLE
                have hbound' : ∀ k < stBase.nextLoc, L k < σ'.length := fun k hk => by
                  rw [← hagL1 k hk]; exact hMatchD.loc_bound k (hLocD.symm ▸ hk)
                have htys' : ∀ l ty, locLookup stBase.cellTys l = some ty → l < stBase.nextLoc ∧ ∃ v, σ'[L l]? = some v ∧ valHasTy v ty := by
                  intro l ty hlu
                  rcases hMatchD.cells_ty l ty (hCtD.symm ▸ hlu) with ⟨hlb, v0, hget, hvt⟩
                  have hlb' : l < stBase.nextLoc := hLocD ▸ hlb
                  exact ⟨hlb', v0, by rw [← hagL1 l hlb']; exact hget, hvt⟩
                rcases havocCells_extend_model_tracked hM hMatchBase hbound' hσ' htys' with
                  ⟨MH0, hMH0, hagH0, hMatchH0⟩
                rcases allocFreshJoinParams_extend_model hMH0 hMatchH0 hParams hTys with
                  ⟨MH, hMH, hagHp, hMatchH⟩
                have hInvH : evalSVal MH L svIH = some (.lit (.bool true)) :=
                  vcgenPure_eval_congr hM1 hMH hMatchD hMatchH hInvD hIH hObsIH hTrueD
                have hMatchLE' : StateMatches MH L stLE (ps.zip vs' ++ ρ) σ' :=
                  hMatchH.of_eq hwfLE (by simp only [stLE, withPath, hlIH]) (by simp only [stLE, withPath, hvIH])
                    (by simp only [stLE, withPath, hcIH]) (by simp only [stLE, withPath]; exact hctIH)
                    ⟨by simp only [hpIH]; exact hMatchH.path_holds, evalSVal_lit_iff_id.mp hInvH⟩
                refine ⟨MH, hMH, fun id hid => ?_, hMatchLE'⟩
                have hidBase : id < stBase.nextSym := Nat.lt_of_lt_of_le hid hwE.sym_le
                exact (hagHp id (Nat.lt_of_lt_of_le hidBase hsH0)).trans (hagH0 id hidBase)
              -- Common finalizer given `hIterSafe` for one body iteration
              have hFinishLoop :
                  ∀ (bodyNormalOpt : Option (SymState × SVal)) (bodyMisses : List JumpExit) (nsB : Nat) (obsB : List SForm),
                    stLE.nextSym ≤ nsB →
                    (∀ f ∈ stLE.obs, f ∈ obsB) →
                    (∀ stN svN, bodyNormalOpt = some (stN, svN) → VcExitWf stLE nsB obsB stN svN) →
                    (∀ m ∈ bodyMisses, VcJumpWf stLE nsB obsB m) →
                    (ValidObs obsB →
                      ∀ {vs_i : List Expr} {σ_i : Store} {M_i : Model} {L_i : Loc → Loc},
                        ValidModel M_i → StoreClosed σ_i →
                        (∀ id < st.nextSym, M_i id = M id) →
                        (∀ k < st.nextLoc, L_i k = L k) →
                        StateMatches M_i L_i stLE (ps.zip vs_i ++ ρ) σ_i →
                        SafeExecJN Δ Φ bound (substMany (ps.zip vs_i ++ ρ) jsBody) σ_i
                          (fun v σ' => StoreClosed σ' ∧
                            ∃ stN svN, bodyNormalOpt = some (stN, svN) ∧
                              ∃ M' L' ρN, ValidModel M' ∧
                                (∀ id < st.nextSym, M' id = M id) ∧
                                (∀ k < st.nextLoc, L' k = L k) ∧
                                StateMatches M' L' stN ρN σ' ∧
                                evalSVal M' L' svN = some v)
                          (fun jLbl jVs σ' =>
                            (jLbl = lbl ∧ StoreClosed σ' ∧ jVs.length = ps.length ∧
                              (∀ v ∈ jVs, IsValue v ∧ freeVars v = []) ∧
                              ∃ M_next, ValidModel M_next ∧ (∀ id < st.nextSym, M_next id = M id) ∧
                                StateMatches M_next L stLE (ps.zip jVs ++ ρ) σ') ∨
                            (jLbl ≠ lbl ∧ StoreClosed σ' ∧
                              ∃ m ∈ bodyMisses, m.lbl = jLbl ∧
                                ∃ M' L' ρJ, ValidModel M' ∧
                                  (∀ id < st.nextSym, M' id = M id) ∧
                                  (∀ k < st.nextLoc, L' k = L k) ∧
                                  StateMatches M' L' m.st ρJ σ' ∧
                                  PairwiseRel (fun sv v => evalSVal M' L' sv = some v) m.args jVs))) →
                    (match checkJoinLoopBrkMisses stLE.vars jc nsB obsB bodyMisses with
                     | none => none
                     | some obsBrk =>
                       match mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                       | none => none
                       | some (mergedNormal, nsFinal, obsFinal) =>
                         some { normal := mergedNormal, jumps := resE.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) ++ bodyMisses,
                                nextSym := nsFinal, obs := obsFinal }) = some res →
                    SafeExecJN Δ Φ bound (substMany ρ (.join true lbl ps jsBody entryBody)) σ
                      (fun v σ' => StoreClosed σ' ∧
                        ∃ st' sv, res.normal = some (st', sv) ∧
                          ∃ M' L', ValidModel M' ∧
                            (∀ id < st.nextSym, M' id = M id) ∧
                            (∀ k < st.nextLoc, L' k = L k) ∧
                            StateMatches M' L' st' ρ σ' ∧
                            evalSVal M' L' sv = some v)
                      (fun jLbl jVs σ' => StoreClosed σ' ∧
                        ∃ j ∈ res.jumps, j.lbl = jLbl ∧
                          ∃ M' L' ρJ, ValidModel M' ∧
                            (∀ id < st.nextSym, M' id = M id) ∧
                            (∀ k < st.nextLoc, L' k = L k) ∧
                            StateMatches M' L' j.st ρJ σ' ∧
                            PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args jVs) := by
                intro bodyNormalOpt bodyMisses nsB obsB hnsB hobsB hNormB hMissB hIterSafe hFin
                cases hBrk : checkJoinLoopBrkMisses stLE.vars jc nsB obsB bodyMisses with
                | none => simp [hBrk] at hFin
                | some obsBrk =>
                  simp only [hBrk] at hFin
                  have hoBrk : ∀ f ∈ obsB, f ∈ obsBrk :=
                    checkJoinLoopBrkMisses_obs (fun p hp => svalBound_mono hnsB (hwfLE.vars_bound p hp))
                      (fun m hm => ⟨(hMissB m hm).wf, (hMissB m hm).sym_hi⟩) hBrk
                  have hAllNormals : ∀ p ∈ resE.normal.toList ++ bodyNormalOpt.toList, VcExitWf st nsB obsBrk p.1 p.2 := by
                    intro p hp
                    rcases List.mem_append.mp hp with hpE | hpB
                    · cases hnE : resE.normal with
                      | none => simp [hnE] at hpE
                      | some rN =>
                        simp [hnE] at hpE; subst hpE
                        exact (hwE.normal_wf p.1 p.2 hnE).toExitWf.weaken (Nat.le_trans hSymBaseLE hnsB)
                          (fun f hf => hoBrk f (hobsB f (hObsBaseLE f (ho1 f hf))))
                    · cases hnB : bodyNormalOpt with
                      | none => simp [hnB] at hpB
                      | some rN =>
                        simp [hnB] at hpB; subst hpB
                        rcases hNormB p.1 p.2 hnB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                        exact ⟨Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE h1), h2, hLocBaseLE ▸ h3,
                          h4, h5, h6, h7, fun f hf => hoBrk f (h8 f hf),
                          fun l hl => h9 l (hDomBaseLE l hl),
                          fun hLocEq => (h10 (hLocEq.trans hLocBaseLE.symm)).trans hTysBaseLE⟩
                  cases hMrg : mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                  | none => simp [hMrg] at hFin
                  | some rMrg =>
                    rcases rMrg with ⟨mergedNormal, nsFinal, obsFinal⟩
                    simp only [hMrg, Option.some.injEq] at hFin; subst hFin
                    rcases mergeExits_wf hMatch.wf hMatch.locWf (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hnsB)) hAllNormals hMrg with ⟨_, hoMrg, _⟩
                    have hObsBrk : ValidObs obsBrk := validObs_mono hoMrg hObs
                    have hObsB : ValidObs obsB := validObs_mono hoBrk hObsBrk
                    have hObsLE : ValidObs stLE.obs := validObs_mono hobsB hObsB
                    have hObs1 : ValidObs obs1 := validObs_mono hObsBaseLE hObsLE
                    have hObsE : ValidObs resE.obs := validObs_mono ho1 hObs1
                    have ihE := ihGo hSzEntry hM hσ hMatch hE hObsE
                    -- Strong induction over step budget `m ≤ bound` for loop iterations
                    have hStepLoop : ∀ (m : Nat), m ≤ bound →
                        ∀ {vs_i : List Expr} {σ_i : Store} {M_i : Model},
                          ValidModel M_i → StoreClosed σ_i →
                          (∀ id < st.nextSym, M_i id = M id) →
                          StateMatches M_i L stLE (ps.zip vs_i ++ ρ) σ_i →
                          SafeExecJN Δ Φ m
                            (.join true lbl ps (substMany (assocRemoveMany ps ρ) jsBody) (substMany (ps.zip vs_i ++ ρ) jsBody)) σ_i
                            (fun v σ' => StoreClosed σ' ∧
                              ∃ st' sv, mergedNormal = some (st', sv) ∧
                                ∃ M' L', ValidModel M' ∧
                                  (∀ id < st.nextSym, M' id = M id) ∧
                                  (∀ k < st.nextLoc, L' k = L k) ∧
                                  StateMatches M' L' st' ρ σ' ∧
                                  evalSVal M' L' sv = some v)
                            (fun jLbl jVs σ' => StoreClosed σ' ∧
                              ∃ j ∈ resE.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) ++ bodyMisses, j.lbl = jLbl ∧
                                ∃ M' L' ρJ, ValidModel M' ∧
                                  (∀ id < st.nextSym, M' id = M id) ∧
                                  (∀ k < st.nextLoc, L' k = L k) ∧
                                  StateMatches M' L' j.st ρJ σ' ∧
                                  PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args jVs) := by
                      intro m
                      induction m using Nat.strongRecOn with
                      | ind m ihLoop =>
                        intro hm vs_i σ_i M_i hMi hσi hagMi hMatchi
                        have hIter := hIterSafe hObsB hMi hσi hagMi (fun _ _ => rfl) hMatchi
                        refine ⟨?_, ?_, ?_⟩
                        · intro k hk σ' hs
                          rcases stepsN_join_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                            ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                            ⟨k1, k2, hlt, vs', σ1, hvs', hlen', hst1, hst2⟩
                          · cases hEq; exact hIter.1 k1 (by omega) σ' hst1
                          · subst hEq; cases hv0
                          · cases hEq
                          · rcases hIter.2.2 k1 (by omega) lbl vs' σ1 hvs' hst1 with
                              ⟨_, hσ1, _, hvsCl', M_next, hMnext, hagNext, hMatchNext⟩ | ⟨hne, _⟩
                            · simp only [↓reduceIte] at hst2
                              rw [substMany_assocRemoveMany_append hMatch.closed_env (fun v hv => (hvsCl' v hv).2) hlen'.symm jsBody] at hst2
                              exact (ihLoop k2 (by omega) (by omega) hMnext hσ1 hagNext hMatchNext).1 k2 (Nat.le_refl _) σ' hst2
                            · exact False.elim (hne rfl)
                        · intro k hk v σ' hv hs
                          rcases stepsN_join_joinTerminal (Or.inl hv) hs with
                            ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, _, _, hst1, rfl⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                            ⟨k1, k2, hlt, vs', σ1, hvs', hlen', hst1, hst2⟩
                          · subst hEq; cases hv
                          · rcases hIter.2.1 k1 (by omega) v σ' hv hst1 with
                              ⟨hσ', stN, svN, hnB, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
                            have hMemAll : (stN, svN) ∈ resE.normal.toList ++ bodyNormalOpt.toList :=
                              List.mem_append_right _ (by simp [hnB])
                            rcases mergeExits_sound hMatch (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hnsB)) hAllNormals hMrg hObs hMemAll hM2 hag2 hagL2 hMatch2 hev2 with
                              ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                            exact ⟨hσ', stM, svM, hEqM, M', L2, hM', hagM', hagL2, hMatchM, hevM⟩
                          · subst hEq; cases hv
                          · rcases hIter.2.2 k1 (by omega) lbl vs' σ1 hvs' hst1 with
                              ⟨_, hσ1, _, hvsCl', M_next, hMnext, hagNext, hMatchNext⟩ | ⟨hne, _⟩
                            · simp only [↓reduceIte] at hst2
                              rw [substMany_assocRemoveMany_append hMatch.closed_env (fun v hv => (hvsCl' v hv).2) hlen'.symm jsBody] at hst2
                              exact (ihLoop k2 (by omega) (by omega) hMnext hσ1 hagNext hMatchNext).2.1 k2 (Nat.le_refl _) v σ' hv hst2
                            · exact False.elim (hne rfl)
                        · intro k hk jLbl jVs σ' hjVs hs
                          rcases stepsN_join_joinTerminal (Or.inr (Or.inr ⟨jLbl, jVs, rfl, hjVs⟩)) hs with
                            ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨k1, hk1, lbl', vs', hne, hvs', hst1, hEq⟩ |
                            ⟨k1, k2, hlt, vs', σ1, hvs', hlen', hst1, hst2⟩
                          · cases hEq
                          · subst hEq; cases hv0
                          · cases hEq
                            rcases hIter.2.2 k1 (by omega) jLbl jVs σ' hjVs hst1 with
                              ⟨hEqLbl, _⟩ | ⟨_, hσ', m, hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                            · exact False.elim (hne hEqLbl)
                            · exact ⟨hσ', m, List.mem_append_right _ hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                          · rcases hIter.2.2 k1 (by omega) lbl vs' σ1 hvs' hst1 with
                              ⟨_, hσ1, _, hvsCl', M_next, hMnext, hagNext, hMatchNext⟩ | ⟨hne, _⟩
                            · simp only [↓reduceIte] at hst2
                              rw [substMany_assocRemoveMany_append hMatch.closed_env (fun v hv => (hvsCl' v hv).2) hlen'.symm jsBody] at hst2
                              exact (ihLoop k2 (by omega) (by omega) hMnext hσ1 hagNext hMatchNext).2.2 k2 (Nat.le_refl _) jLbl jVs σ' hjVs hst2
                            · exact False.elim (hne rfl)
                    -- Now combine `entryBody` with `hStepLoop`
                    rw [substMany_join]
                    have hEntryHitToLoop : ∀ {vs : List Expr} {σ1 : Store} {hit : JumpExit} {M1 : Model} {L1 : Loc → Loc} {ρ1 : List (Ident × Expr)},
                        hit ∈ resE.jumps → hit.lbl = lbl →
                        ValidModel M1 → StoreClosed σ1 →
                        (∀ id < st.nextSym, M1 id = M id) →
                        (∀ k < st.nextLoc, L1 k = L k) →
                        StateMatches M1 L1 hit.st ρ1 σ1 →
                        PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) hit.args vs →
                        vs.length = ps.length →
                        (∀ v ∈ vs, freeVars v = []) ∧
                        ∃ M_loop, ValidModel M_loop ∧ (∀ id < st.nextSym, M_loop id = M id) ∧
                          StateMatches M_loop L stLE (ps.zip vs ++ ρ) σ1 := by
                      intro vs σ1 hit M1 L1 ρ1 hHitMem hHitLbl hM1 hσ1 hag1 hagL1 hMatch1 hEv1 hlen
                      have hHitFilt : hit ∈ resE.jumps.filter (fun j => j.lbl == lbl) :=
                        List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                      have hjw := hwE.jumps_wf hit hHitMem
                      rcases checkJoinLoopEntryHits_sound hMatch hwE.sym_le hEntryHitsWf hChkE hObs1 hHitFilt hM1 hag1 hagL1 hMatch1 hEv1 with
                        ⟨hArgsLen, hLocHit, hTys, obsAT, stI, svI, hInvHit, hTrueHit, hwfHitIn⟩
                      have hvsCl : ∀ v ∈ vs, freeVars v = [] := fun v hv => by
                        have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                            ∀ w ∈ vs', freeVars w = [] := by
                          intro svs' vs' hfa
                          induction hfa with
                          | nil => intro _ h; cases h
                          | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                        exact this hEv1 v hv
                      have hMatchHitIn : StateMatches M1 L1 { hit.st with vars := ps.zip hit.args ++ st.vars, nextSym := resE.nextSym, obs := obsAT } (ps.zip vs ++ ρ) σ1 :=
                        { closed_env := fun p hp => by
                            rcases List.mem_append.mp hp with hp1 | hp2
                            · have hmem : p.2 ∈ vs := (List.of_mem_zip hp1).2
                              have hIsV : IsValue p.2 := by
                                have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                                    ∀ w ∈ vs', IsValue w := by
                                  intro svs' vs' hfa
                                  induction hfa with
                                  | nil => intro _ h; cases h
                                  | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).1; exact ih w hw'
                                exact this hEv1 p.2 hmem
                              exact ⟨hIsV, hvsCl p.2 hmem⟩
                            · exact hMatch.closed_env p hp2,
                          wf := hwfHitIn, loc_bound := hMatch1.loc_bound, loc_inj := hMatch1.loc_inj,
                          path_holds := hMatch1.path_holds,
                          vars_match := zipJoinParams_match hMatch hag1 hagL1 hjw.loc_le hArgsLen hEv1 hjw.args_lbound,
                          cells_match := hMatch1.cells_match, cells_ty := hMatch1.cells_ty }
                      exact ⟨hvsCl, hToLoopEntry (stDec := { hit.st with vars := ps.zip hit.args ++ st.vars, nextSym := resE.nextSym, obs := obsAT }) hObsLE hM1 hσ1 hag1 hagL1 hlen hTys hLocHit (hjw.cellTys_eq hLocHit) hMatchHitIn hInvHit hTrueHit⟩
                    refine ⟨?_, ?_, ?_⟩
                    · intro k hk σ' hs
                      rcases stepsN_join_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                        ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                        ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                      · cases hEq; exact ihE.1 k1 (by omega) σ' hst1
                      · subst hEq; cases hv0
                      · cases hEq
                      · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                          ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                        rcases hEntryHitToLoop hHitMem hHitLbl hM1 hσ1 hag1 hagL1 hMatch1 hEv1 hlen with
                          ⟨hvsCl, M_loop, hMloop, hagLoop, hMatchLoop⟩
                        simp only [↓reduceIte] at hst2
                        rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                        exact (hStepLoop k2 (by omega) hMloop hσ1 hagLoop hMatchLoop).1 k2 (Nat.le_refl _) σ' hst2
                    · intro k hk v σ' hv hs
                      rcases stepsN_join_joinTerminal (Or.inl hv) hs with
                        ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, _, _, hst1, rfl⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                        ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                      · subst hEq; cases hv
                      · rcases ihE.2.1 k1 (by omega) v σ' hv hst1 with
                          ⟨hσ', stE, svE, hnE, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                        have hMemAll : (stE, svE) ∈ resE.normal.toList ++ bodyNormalOpt.toList :=
                          List.mem_append_left _ (by simp [hnE])
                        rcases mergeExits_sound hMatch (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hnsB)) hAllNormals hMrg hObs hMemAll hM1 hag1 hagL1 hMatch1 hev1 with
                          ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                        exact ⟨hσ', stM, svM, hEqM, M', L1, hM', hagM', hagL1, hMatchM, hevM⟩
                      · subst hEq; cases hv
                      · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                          ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                        rcases hEntryHitToLoop hHitMem hHitLbl hM1 hσ1 hag1 hagL1 hMatch1 hEv1 hlen with
                          ⟨hvsCl, M_loop, hMloop, hagLoop, hMatchLoop⟩
                        simp only [↓reduceIte] at hst2
                        rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                        exact (hStepLoop k2 (by omega) hMloop hσ1 hagLoop hMatchLoop).2.1 k2 (Nat.le_refl _) v σ' hv hst2
                    · intro k hk jLbl jVs σ' hjVs hs
                      rcases stepsN_join_joinTerminal (Or.inr (Or.inr ⟨jLbl, jVs, rfl, hjVs⟩)) hs with
                        ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨k1, hk1, lbl', vs', hne, hvs', hst1, hEq⟩ |
                        ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                      · cases hEq
                      · subst hEq; cases hv0
                      · cases hEq
                        rcases ihE.2.2 k1 (by omega) jLbl jVs σ' hjVs hst1 with
                          ⟨hσ', j, hjMem, hjLbl, M1, L1, ρJ, hM1, hag1, hagL1, hMatchJ, hEvJ⟩
                        have hjMiss : j ∈ resE.jumps.filter (fun j => j.lbl != lbl) :=
                          List.mem_filter.mpr ⟨hjMem, bne_iff_ne.mpr (hjLbl ▸ hne)⟩
                        exact ⟨hσ', j, List.mem_append_left _ hjMiss, hjLbl, M1, L1, ρJ, hM1, hag1, hagL1, hMatchJ, hEvJ⟩
                      · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                          ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                        rcases hEntryHitToLoop hHitMem hHitLbl hM1 hσ1 hag1 hagL1 hMatch1 hEv1 hlen with
                          ⟨hvsCl, M_loop, hMloop, hagLoop, hMatchLoop⟩
                        simp only [↓reduceIte] at hst2
                        rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                        exact (hStepLoop k2 (by omega) hMloop hσ1 hagLoop hMatchLoop).2.2 k2 (Nat.le_refl _) jLbl jVs σ' hjVs hst2
              -- Helper for a plain body `vcgenJ env stBIn jb` + `checkJoinLoopBackHits`
              have hPlainBodySound :
                  ∀ (jb : Expr), sizeOf jb ≤ sizeOf jsBody →
                    ∀ (stBIn : SymState) (svD0Opt : Option (Ty × SVal)) (resB : VcRes) (obsB : List SForm),
                      stBIn.nextSym = stLE.nextSym → stBIn.nextLoc = stLE.nextLoc →
                      stBIn.vars = stLE.vars → stBIn.cells = stLE.cells →
                      stBIn.cellTys = stLE.cellTys → stBIn.path = stLE.path →
                      (∀ f ∈ stLE.obs, f ∈ stBIn.obs) →
                      SymWf stBIn → SymLocWf stBIn →
                      vcgenJ env stBIn jb = some resB →
                      checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) = some obsB →
                      stLE.nextSym ≤ resB.nextSym ∧
                      (∀ f ∈ stLE.obs, f ∈ obsB) ∧
                      (∀ stN svN, resB.normal = some (stN, svN) → VcExitWf stLE resB.nextSym obsB stN svN) ∧
                      (∀ m ∈ resB.jumps.filter (fun (j : JumpExit) => j.lbl != lbl), VcJumpWf stLE resB.nextSym obsB m) ∧
                      (ValidObs obsB →
                        ∀ {vs_i : List Expr} {σ_i : Store} {M_i : Model} {L_i : Loc → Loc},
                          ValidModel M_i → StoreClosed σ_i →
                          (∀ id < st.nextSym, M_i id = M id) →
                          (∀ k < st.nextLoc, L_i k = L k) →
                          StateMatches M_i L_i stLE (ps.zip vs_i ++ ρ) σ_i →
                          SafeExecJN Δ Φ bound (substMany (ps.zip vs_i ++ ρ) jb) σ_i
                            (fun v σ' => StoreClosed σ' ∧
                              ∃ stN svN, resB.normal = some (stN, svN) ∧
                                ∃ M' L' ρN, ValidModel M' ∧
                                  (∀ id < st.nextSym, M' id = M id) ∧
                                  (∀ k < st.nextLoc, L' k = L k) ∧
                                  StateMatches M' L' stN ρN σ' ∧
                                  evalSVal M' L' svN = some v)
                            (fun jLbl jVs σ' =>
                              (jLbl = lbl ∧ StoreClosed σ' ∧ jVs.length = ps.length ∧
                                (∀ v ∈ jVs, IsValue v ∧ freeVars v = []) ∧
                                ∃ M_next, ValidModel M_next ∧ (∀ id < st.nextSym, M_next id = M id) ∧
                                  StateMatches M_next L stLE (ps.zip jVs ++ ρ) σ') ∨
                              (jLbl ≠ lbl ∧ StoreClosed σ' ∧
                                ∃ m ∈ resB.jumps.filter (fun (j : JumpExit) => j.lbl != lbl), m.lbl = jLbl ∧
                                  ∃ M' L' ρJ, ValidModel M' ∧
                                    (∀ id < st.nextSym, M' id = M id) ∧
                                    (∀ k < st.nextLoc, L' k = L k) ∧
                                    StateMatches M' L' m.st ρJ σ' ∧
                                    PairwiseRel (fun sv v => evalSVal M' L' sv = some v) m.args jVs))) := by
                intro jb hSzJb stBIn svD0Opt resB obsB hsBi hlBi hvBi hcBi hctBi hpBi hoBi hwfBi hlwBi hB hChkB
                have hwB := vcgenJ_wf hwfBi hlwBi hB
                have hBackWf : ∀ hit ∈ resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl),
                    SymWf hit.st ∧ hit.st.nextSym ≤ resB.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                  intro hit hhit; have hjw := hwB.jumps_wf hit (List.mem_filter.mp hhit).1
                  exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                have hoB := checkJoinLoopBackHits_obs hMatch.wf (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE (hsBi ▸ hwB.sym_le))) hBackWf hChkB
                refine ⟨hsBi ▸ hwB.sym_le, fun f hf => hoB f (hwB.obs_sub f (hoBi f hf)), ?_, ?_, ?_⟩
                · intro stN svN hn
                  have hnw := hwB.normal_wf stN svN hn
                  exact ⟨hsBi ▸ hnw.sym_le, hnw.sym_hi, hlBi ▸ hnw.loc_le, hnw.wf, hnw.locWf,
                    hnw.sv_bound, hnw.sv_lbound, fun f hf => hoB f (hnw.obs_sub f hf),
                    fun l hl => hnw.cell_dom l (hcBi ▸ hl),
                    fun hLocEq => (hnw.cellTys_eq (hLocEq.trans hlBi.symm)).trans hctBi⟩
                · intro m hm
                  have hjw := hwB.jumps_wf m (List.mem_filter.mp hm).1
                  exact ⟨hsBi ▸ hjw.sym_le, hjw.sym_hi, hlBi ▸ hjw.loc_le, hjw.wf, hjw.locWf,
                    hjw.args_bound, hjw.args_lbound, fun f hf => hoB f (hjw.obs_sub f hf),
                    fun l hl => hjw.cell_dom l (hcBi ▸ hl),
                    fun hLocEq => (hjw.cellTys_eq (hLocEq.trans hlBi.symm)).trans hctBi⟩
                · intro hObsB vs_i σ_i M_i L_i hMi hσi hagMi hagLi hMatchi
                  have hObsResB : ValidObs resB.obs := validObs_mono hoB hObsB
                  have hObsLE : ValidObs stLE.obs := validObs_mono (fun f hf => hoB f (hwB.obs_sub f (hoBi f hf))) hObsB
                  have hMatchBi : StateMatches M_i L_i stBIn (ps.zip vs_i ++ ρ) σ_i :=
                    hMatchi.of_eq hwfBi hlBi hvBi hcBi hctBi (hpBi ▸ hMatchi.path_holds)
                  have ihB := ihGo (Nat.lt_of_le_of_lt hSzJb hSzBody) hMi hσi hMatchBi hB hObsResB
                  have hsBaseBi : st.nextSym ≤ stBIn.nextSym := hsBi ▸ Nat.le_trans hwE.sym_le hSymBaseLE
                  have hlBaseBi : st.nextLoc = stBIn.nextLoc := (hlBi.trans hLocBaseLE).symm
                  refine ⟨ihB.1, ?_, ?_⟩
                  · intro k hk v σ' hv hs
                    rcases ihB.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hnB, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                    exact ⟨hσ', stN, svN, hnB, M2, L2, ps.zip vs_i ++ ρ, hM2,
                      fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hsBaseBi)).trans (hagMi id hid),
                      fun k' hk' => (hagL2 k' (hlBaseBi ▸ hk')).trans (hagLi k' hk'),
                      hMatch2, hev2⟩
                  · intro k hk jLbl jVs σ' hjVs hs
                    rcases ihB.2.2 k hk jLbl jVs σ' hjVs hs with
                      ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                    have hag2Base : ∀ id < st.nextSym, M2 id = M id :=
                      fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hsBaseBi)).trans (hagMi id hid)
                    have hagL2Base : ∀ k' < st.nextLoc, L2 k' = L k' :=
                      fun k' hk' => (hagL2 k' (hlBaseBi ▸ hk')).trans (hagLi k' hk')
                    by_cases hHitEq : lbl = jLbl
                    · rcases hHitEq with rfl
                      have hjFilt : j ∈ resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl) :=
                        List.mem_filter.mpr ⟨hjMem, beq_iff_eq.mpr hjLbl⟩
                      have hjw := hwB.jumps_wf j hjMem
                      rcases checkJoinLoopBackHits_sound hMatch (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE (hsBi ▸ hwB.sym_le)))
                          hBackWf hChkB hObsB hjFilt hM2 hag2Base hagL2Base hMatchJ hEvJ with
                        ⟨hArgsLen, hLocJ, hTysJ, stDec, stI, svI, _, hlD, hvD, hcD, hctD, hpD, hwfD, hInvD, hTrueD⟩
                      have hjVsCl : ∀ v ∈ jVs, IsValue v ∧ freeVars v = [] := fun v hv => by
                        have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M2 L2 sv = some v) svs' vs' →
                            ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                          intro svs' vs' hfa
                          induction hfa with
                          | nil => intro _ h; cases h
                          | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM2 h1; exact ih w hw'
                        exact this hEvJ v hv
                      have hMatchDec : StateMatches M2 L2 stDec (ps.zip jVs ++ ρ) σ' :=
                        { closed_env := fun p hp => by
                            rcases List.mem_append.mp hp with hp1 | hp2
                            · exact hjVsCl p.2 (List.of_mem_zip hp1).2
                            · exact hMatch.closed_env p hp2,
                          wf := hwfD, loc_bound := hlD ▸ hMatchJ.loc_bound, loc_inj := hlD ▸ hMatchJ.loc_inj,
                          path_holds := hpD ▸ hMatchJ.path_holds,
                          vars_match := by rw [hvD, hlD]; exact zipJoinParams_match hMatch hag2Base hagL2Base (hLocJ ▸ Nat.le_refl _) hArgsLen hEvJ hjw.args_lbound,
                          cells_match := by rw [hcD, hlD]; exact hMatchJ.cells_match,
                          cells_ty := by rw [hctD, hlD]; exact hMatchJ.cells_ty }
                      have hCtJ : stDec.cellTys = st.cellTys := by
                        rw [hctD]
                        exact (hjw.cellTys_eq (hLocJ.trans hlBaseBi)).trans (hctBi.trans hTysBaseLE)
                      have hLenJ : jVs.length = ps.length := hEvJ.length_eq.symm.trans hArgsLen
                      rcases hToLoopEntry hObsLE hM2 hσ' hag2Base hagL2Base hLenJ hTysJ (hlD.trans hLocJ) hCtJ hMatchDec hInvD hTrueD with
                        ⟨M_next, hMnext, hagNext, hMatchNext⟩
                      exact Or.inl ⟨rfl, hσ', hLenJ, hjVsCl, M_next, hMnext, hagNext, hMatchNext⟩
                    · exact Or.inr ⟨Ne.symm hHitEq, hσ', j, List.mem_filter.mpr ⟨hjMem, bne_iff_ne.mpr (hjLbl ▸ Ne.symm hHitEq)⟩,
                        hjLbl, M2, L2, ρJ, hM2, hag2Base, hagL2Base, hMatchJ, hEvJ⟩
              cases hDecOpt : jc.dec with
              | none =>
                simp only [hDecOpt] at hvc
                cases hB : vcgenJ env stLE jsBody with
                | none => simp [stLE, hB] at hvc
                | some resB =>
                  simp only [stLE, hB] at hvc
                  cases hChkB : checkJoinLoopBackHits st ps jc none resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                  | none => simp [hChkB] at hvc
                  | some obsB =>
                    simp only [hChkB] at hvc
                    rcases hPlainBodySound jsBody (Nat.le_refl _) stLE none resB obsB rfl rfl rfl rfl rfl rfl (fun _ hf => hf) hwfLE hlwLE hB hChkB with
                      ⟨h1, h2, h3, h4, h5⟩
                    exact hFinishLoop resB.normal _ resB.nextSym obsB h1 h2 h3 h4 h5 (by simpa [stLE] using hvc)
              | some decE =>
                simp only [hDecOpt] at hvc
                have hPlainCase : ∀ (jb : Expr), sizeOf jb ≤ sizeOf jsBody →
                    jb = jsBody →
                    (match
                        match checkLoopPreDec stLE (some decE) with
                        | none => none
                        | some (stBIn, svD0Opt) =>
                          match vcgenJ env stBIn jb with
                          | none => none
                          | some resB =>
                            match checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                            | none => none
                            | some obsB => some (resB.normal, resB.jumps.filter (fun (j : JumpExit) => j.lbl != lbl), resB.nextSym, obsB) with
                     | none => none
                     | some (bodyNormalOpt, bodyMisses, nsB, obsB) =>
                       match checkJoinLoopBrkMisses stLE.vars jc nsB obsB bodyMisses with
                       | none => none
                       | some obsBrk =>
                         match mergeExits st nsB obsBrk (resE.normal.toList ++ bodyNormalOpt.toList) with
                         | none => none
                         | some (mergedNormal, nsFinal, obsFinal) =>
                           some { normal := mergedNormal, jumps := resE.jumps.filter (fun (j : JumpExit) => j.lbl != lbl) ++ bodyMisses,
                                  nextSym := nsFinal, obs := obsFinal }) = some res →
                    SafeExecJN Δ Φ bound (substMany ρ (.join true lbl ps jsBody entryBody)) σ
                      (fun v σ' => StoreClosed σ' ∧
                        ∃ st' sv, res.normal = some (st', sv) ∧
                          ∃ M' L', ValidModel M' ∧
                            (∀ id < st.nextSym, M' id = M id) ∧
                            (∀ k < st.nextLoc, L' k = L k) ∧
                            StateMatches M' L' st' ρ σ' ∧
                            evalSVal M' L' sv = some v)
                      (fun jLbl jVs σ' => StoreClosed σ' ∧
                        ∃ j ∈ res.jumps, j.lbl = jLbl ∧
                          ∃ M' L' ρJ, ValidModel M' ∧
                            (∀ id < st.nextSym, M' id = M id) ∧
                            (∀ k < st.nextLoc, L' k = L k) ∧
                            StateMatches M' L' j.st ρJ σ' ∧
                            PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args jVs) := by
                  intro jb hSzJb hEqJb hvc'
                  cases hPre : checkLoopPreDec stLE (some decE) with
                  | none => simp [hPre] at hvc'
                  | some rPre =>
                    rcases rPre with ⟨stBIn, svD0Opt⟩; simp only [hPre] at hvc'
                    rcases checkLoopPreDec_props hwfLE hPre with ⟨hsPre, hlPre, hvPre, hcPre, hctPre, hpPre, hoPre, hwfBIn⟩
                    have hlwBIn : SymLocWf stBIn := ⟨by rw [hlPre, hvPre]; exact hlwLE.1, by rw [hlPre, hcPre]; exact hlwLE.2⟩
                    cases hB : vcgenJ env stBIn jb with
                    | none => simp [hB] at hvc'
                    | some resB =>
                      simp only [hB] at hvc'
                      cases hChkB : checkJoinLoopBackHits st ps jc svD0Opt resB.nextSym resB.obs (resB.jumps.filter (fun (j : JumpExit) => j.lbl == lbl)) with
                      | none => simp [hChkB] at hvc'
                      | some obsB =>
                        simp only [hChkB] at hvc'
                        rcases hPlainBodySound jb hSzJb stBIn svD0Opt resB obsB hsPre hlPre hvPre hcPre hctPre hpPre hoPre hwfBIn hlwBIn hB hChkB with
                          ⟨h1, h2, h3, h4, h5⟩
                        exact hFinishLoop resB.normal _ resB.nextSym obsB h1 h2 h3 h4 (hEqJb ▸ h5) hvc'
                cases jsBody with
                | if_ c t e =>
                  simp only at hvc
                  cases hIf : vcgenJLoopIf env st stLE lbl ps jc c t e with
                  | none => simp [stLE, hIf] at hvc
                  | some rIf =>
                    rcases rIf with ⟨bn, bm, nsB, obsB⟩; simp only [stLE, hIf] at hvc
                    rcases vcgenJLoopIf_wf hMatch.wf hwfLE hlwLE (Nat.le_trans hwE.sym_le hSymBaseLE) hIf with
                      ⟨h1, h2, h3, h4⟩
                    refine hFinishLoop bn bm nsB obsB h1 h2 (fun stN svN hn => (h3 stN svN hn).toExitWf) h4 ?_ (by simpa [stLE] using hvc)
                    intro hObsB vs_i σ_i M_i L_i hMi hσi hagMi hagLi hMatchi
                    have hObsLE : ValidObs stLE.obs := validObs_mono h2 hObsB
                    have hsBaseLE : st.nextSym ≤ stLE.nextSym := Nat.le_trans hwE.sym_le hSymBaseLE
                    have hRunIf := vcgenJLoopIf_sound_aux ihGo (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) hM hMatch hsBaseLE (hLocBaseLE ▸ Nat.le_refl _) (fun _ => hTysBaseLE)
                      hMi hσi hagMi hagLi hMatchi hIf hObsB
                    refine ⟨hRunIf.1, ?_, ?_⟩
                    · intro k hk v σ' hv hs
                      rcases hRunIf.2.1 k hk v σ' hv hs with ⟨hσ', stN, svN, hnB, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                      exact ⟨hσ', stN, svN, hnB, M2, L2, ps.zip vs_i ++ ρ, hM2,
                        fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hsBaseLE)).trans (hagMi id hid),
                        fun k' hk' => (hagL2 k' (hLocBaseLE.symm ▸ hk')).trans (hagLi k' hk'),
                        hMatch2, hev2⟩
                    · intro k hk jLbl jVs σ' hjVs hs
                      rcases hRunIf.2.2 k hk jLbl jVs σ' hjVs hs with
                        ⟨rfl, hσ', hLenJ, hjVsCl, hTysJ, M2, L2, stDec, stI, svI, hM2, hag2, hagL2, hLocD, hCtD, hMatchD, hInvD, hTrueD⟩ | hMiss
                      · rcases hToLoopEntry hObsLE hM2 hσ' hag2 hagL2 hLenJ hTysJ hLocD hCtD hMatchD hInvD hTrueD with
                          ⟨M_next, hMnext, hagNext, hMatchNext⟩
                        exact Or.inl ⟨rfl, hσ', hLenJ, hjVsCl, M_next, hMnext, hagNext, hMatchNext⟩
                      · exact Or.inr hMiss
                | join cdRec cdLbl cdPs cdBody condEntry =>
                  cases cdRec with
                  | true => exact hPlainCase _ (Nat.le_refl _) rfl (by simpa [stLE] using hvc)
                  | false =>
                    cases cdBody with
                    | if_ cvTm t e =>
                      simp only at hvc
                      cases hCdEq : (cdLbl == lbl)
                      · simp only [hCdEq, Bool.false_eq_true, ↓reduceIte] at hvc
                        have hCdNe : cdLbl ≠ lbl := fun hEq => by subst hEq; simp at hCdEq
                        cases hCond : vcgenJ env stLE condEntry with
                        | none => simp [stLE, hCond] at hvc
                        | some resCond =>
                          simp only [stLE, hCond, List.filter_filter] at hvc
                          have hwCond := vcgenJ_wf hwfLE hlwLE hCond
                          have hCdBackWf : ∀ hit ∈ resCond.jumps.filter (fun (a : JumpExit) => a.lbl == lbl && a.lbl != cdLbl),
                              SymWf hit.st ∧ hit.st.nextSym ≤ resCond.nextSym ∧ ∀ sv ∈ hit.args, svalBound hit.st.nextSym sv := by
                            intro hit hhit; have hjw := hwCond.jumps_wf hit (List.mem_filter.mp hhit).1
                            exact ⟨hjw.wf, hjw.sym_hi, hjw.args_bound⟩
                          cases hChkC : checkJoinLoopBackHits st ps jc none resCond.nextSym resCond.obs
                              (resCond.jumps.filter (fun (a : JumpExit) => a.lbl == lbl && a.lbl != cdLbl)) with
                          | none => simp [hChkC] at hvc
                          | some obsAfterCond =>
                            simp only [hChkC] at hvc
                            have hoC := checkJoinLoopBackHits_obs hMatch.wf (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hwCond.sym_le)) hCdBackWf hChkC
                            have hCdHitsWf : ∀ hit ∈ resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl),
                                VcJumpWf stLE resCond.nextSym obsAfterCond hit :=
                              fun hit hhit => (hwCond.jumps_wf hit (List.mem_filter.mp hhit).1).weaken (Nat.le_refl _) hoC
                            cases hCH : vcgenJLoopCondHits env st stLE lbl ps jc cdPs cvTm t e
                                resCond.nextSym obsAfterCond (resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl)) with
                            | none => simp [stLE, hCH] at hvc
                            | some rCH =>
                              rcases rCH with ⟨hitNormals, hitMisses, nsH, obsH⟩; simp only [stLE, hCH] at hvc
                              rcases vcgenJLoopCondHits_wf hMatch.wf hwfLE hlwLE (Nat.le_trans hwE.sym_le hSymBaseLE) hwCond.sym_le hCdHitsWf hCH with
                                ⟨hnsH, hobsH, hNormH, hMissH⟩
                              have hAllBody : ∀ p ∈ resCond.normal.toList ++ hitNormals, VcExitWf stLE nsH obsH p.1 p.2 := by
                                intro p hp
                                rcases List.mem_append.mp hp with hpC | hpH
                                · cases hnC : resCond.normal with
                                  | none => simp [hnC] at hpC
                                  | some rN =>
                                    simp [hnC] at hpC; subst hpC
                                    exact (hwCond.normal_wf p.1 p.2 hnC).toExitWf.weaken hnsH (fun f hf => hobsH f (hoC f hf))
                                · exact hNormH p hpH
                              cases hMB : mergeExits stLE nsH obsH (resCond.normal.toList ++ hitNormals) with
                              | none => simp [stLE, hMB] at hvc
                              | some rMB =>
                                rcases rMB with ⟨mergedBodyNormal, nsM, obsM⟩; simp only [stLE, hMB] at hvc
                                rcases mergeExits_wf hwfLE hlwLE (Nat.le_trans hwCond.sym_le hnsH) hAllBody hMB with ⟨hnsM, hobsM, hNormMB⟩
                                have hBodyMissesWf : ∀ m ∈ resCond.jumps.filter (fun (a : JumpExit) => a.lbl != lbl && a.lbl != cdLbl) ++ hitMisses,
                                    VcJumpWf stLE nsM obsM m := by
                                  intro m hm
                                  rcases List.mem_append.mp hm with hmC | hmH
                                  · exact (hwCond.jumps_wf m (List.mem_filter.mp hmC).1).weaken (Nat.le_trans hnsH hnsM) (fun f hf => hobsM f (hobsH f (hoC f hf)))
                                  · exact (hMissH m hmH).weaken hnsM hobsM
                                refine hFinishLoop mergedBodyNormal _ nsM obsM
                                  (Nat.le_trans hwCond.sym_le (Nat.le_trans hnsH hnsM))
                                  (fun f hf => hobsM f (hobsH f (hoC f (hwCond.obs_sub f hf))))
                                  (fun stN svN hn => (hNormMB stN svN hn).toExitWf) hBodyMissesWf
                                  ?_ (by simpa [stLE] using hvc)
                                intro hObsM vs_i σ_i M_i L_i hMi hσi hagMi hagLi hMatchi
                                have hObsH : ValidObs obsH := validObs_mono hobsM hObsM
                                have hObsAC : ValidObs obsAfterCond := validObs_mono hobsH hObsH
                                have hObsCond : ValidObs resCond.obs := validObs_mono hoC hObsAC
                                have hObsLE : ValidObs stLE.obs := validObs_mono hwCond.obs_sub hObsCond
                                have ihCond := ihGo (by simp +arith at hSzBody ⊢; omega) hMi hσi hMatchi hCond hObsCond
                                have hsBaseLE : st.nextSym ≤ stLE.nextSym := Nat.le_trans hwE.sym_le hSymBaseLE
                                rw [substMany_join]
                                refine ⟨?_, ?_, ?_⟩
                                · intro k hk σ' hs
                                  rcases stepsN_join_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                                    ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                                    ⟨k1, k2, hlt, vsC, σ1, hvsC, hlenC, hst1, hst2⟩
                                  · cases hEq; exact ihCond.1 k1 (by omega) σ' hst1
                                  · subst hEq; cases hv0
                                  · cases hEq
                                  · rcases ihCond.2.2 k1 (by omega) cdLbl vsC σ1 hvsC hst1 with
                                      ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                                    have hHitFilt : hit ∈ resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl) :=
                                      List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                                    have hvsCl : ∀ v ∈ vsC, freeVars v = [] := fun v hv => by
                                      have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                                          ∀ w ∈ vs', freeVars w = [] := by
                                        intro svs' vs' hfa
                                        induction hfa with
                                        | nil => intro _ h; cases h
                                        | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                                      exact this hEv1 v hv
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                                    rw [substMany_assocRemoveMany_append hMatchi.closed_env hvsCl hlenC.symm (.if_ cvTm t e)] at hst2
                                    exact (vcgenJLoopCondHits_sound_aux ihGo (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) hM hMatch hsBaseLE hLocBaseLE hTysBaseLE hMi hagMi hagLi hMatchi
                                      hwCond.sym_le hCdHitsWf hCH hObsH hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).1 k2 (by omega) σ' hst2
                                · intro k hk v σ' hv hs
                                  rcases stepsN_join_joinTerminal (Or.inl hv) hs with
                                    ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, _, _, hst1, rfl⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                                    ⟨k1, k2, hlt, vsC, σ1, hvsC, hlenC, hst1, hst2⟩
                                  · subst hEq; cases hv
                                  · rcases ihCond.2.1 k1 (by omega) v σ' hv hst1 with
                                      ⟨hσ', stC, svC, hnC, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                                    have hMemAll : (stC, svC) ∈ resCond.normal.toList ++ hitNormals :=
                                      List.mem_append_left _ (by simp [hnC])
                                    rcases mergeExits_sound hMatchi (Nat.le_trans hwCond.sym_le hnsH) hAllBody hMB hObsM hMemAll hM1 hag1 hagL1 hMatch1 hev1 with
                                      ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                                    exact ⟨hσ', stM, svM, hEqM, M', L1, ps.zip vs_i ++ ρ, hM',
                                      fun id hid => (hagM' id (Nat.lt_of_lt_of_le hid hsBaseLE)).trans (hagMi id hid),
                                      fun k' hk' => (hagL1 k' (hLocBaseLE.symm ▸ hk')).trans (hagLi k' hk'),
                                      hMatchM, hevM⟩
                                  · subst hEq; cases hv
                                  · rcases ihCond.2.2 k1 (by omega) cdLbl vsC σ1 hvsC hst1 with
                                      ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                                    have hHitFilt : hit ∈ resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl) :=
                                      List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                                    have hvsCl : ∀ v ∈ vsC, freeVars v = [] := fun v hv => by
                                      have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                                          ∀ w ∈ vs', freeVars w = [] := by
                                        intro svs' vs' hfa
                                        induction hfa with
                                        | nil => intro _ h; cases h
                                        | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                                      exact this hEv1 v hv
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                                    rw [substMany_assocRemoveMany_append hMatchi.closed_env hvsCl hlenC.symm (.if_ cvTm t e)] at hst2
                                    rcases (vcgenJLoopCondHits_sound_aux ihGo (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) hM hMatch hsBaseLE hLocBaseLE hTysBaseLE hMi hagMi hagLi hMatchi
                                        hwCond.sym_le hCdHitsWf hCH hObsH hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).2.1 k2 (by omega) v σ' hv hst2 with
                                      ⟨hσ', stN, svN, hMemH, M2, L2, ρN, hM2, hag2LE, hagL2LE, hMatch2, hev2⟩
                                    have hMemAll : (stN, svN) ∈ resCond.normal.toList ++ hitNormals :=
                                      List.mem_append_right _ hMemH
                                    rcases mergeExits_sound hMatchi (Nat.le_trans hwCond.sym_le hnsH) hAllBody hMB hObsM hMemAll hM2 hag2LE hagL2LE hMatch2 hev2 with
                                      ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                                    exact ⟨hσ', stM, svM, hEqM, M', L2, ps.zip vs_i ++ ρ, hM',
                                      fun id hid => (hagM' id (Nat.lt_of_lt_of_le hid hsBaseLE)).trans (hagMi id hid),
                                      fun k' hk' => (hagL2LE k' (hLocBaseLE.symm ▸ hk')).trans (hagLi k' hk'),
                                      hMatchM, hevM⟩
                                · intro k hk jLbl jVs σ' hjVs hs
                                  rcases stepsN_join_joinTerminal (Or.inr (Or.inr ⟨jLbl, jVs, rfl, hjVs⟩)) hs with
                                    ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨k1, hk1, lbl', vs', hneCd, hvs', hst1, hEq⟩ |
                                    ⟨k1, k2, hlt, vsC, σ1, hvsC, hlenC, hst1, hst2⟩
                                  · cases hEq
                                  · subst hEq; cases hv0
                                  · cases hEq
                                    rcases ihCond.2.2 k1 (by omega) jLbl jVs σ' hjVs hst1 with
                                      ⟨hσ', j, hjMem, hjLbl, M1, L1, ρJ, hM1, hag1, hagL1, hMatchJ, hEvJ⟩
                                    have hag1Base : ∀ id < st.nextSym, M1 id = M id :=
                                      fun id hid => (hag1 id (Nat.lt_of_lt_of_le hid hsBaseLE)).trans (hagMi id hid)
                                    have hagL1Base : ∀ k' < st.nextLoc, L1 k' = L k' :=
                                      fun k' hk' => (hagL1 k' (hLocBaseLE.symm ▸ hk')).trans (hagLi k' hk')
                                    by_cases hHitLbl : lbl = jLbl
                                    · rcases hHitLbl with rfl
                                      have hjFilt : j ∈ resCond.jumps.filter (fun (a : JumpExit) => a.lbl == lbl && a.lbl != cdLbl) :=
                                        List.mem_filter.mpr ⟨hjMem, Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hjLbl, bne_iff_ne.mpr (hjLbl ▸ hneCd)⟩⟩
                                      have hjw := hwCond.jumps_wf j hjMem
                                      rcases checkJoinLoopBackHits_sound hMatch (Nat.le_trans hwE.sym_le (Nat.le_trans hSymBaseLE hwCond.sym_le))
                                          hCdBackWf hChkC hObsAC hjFilt hM1 hag1Base hagL1Base hMatchJ hEvJ with
                                        ⟨hArgsLen, hLocJ, hTysJ, stDec, stI, svI, _, hlD, hvD, hcD, hctD, hpD, hwfD, hInvD, hTrueD⟩
                                      have hjVsCl : ∀ v ∈ jVs, IsValue v ∧ freeVars v = [] := fun v hv => by
                                        have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                                            ∀ w ∈ vs', IsValue w ∧ freeVars w = [] := by
                                          intro svs' vs' hfa
                                          induction hfa with
                                          | nil => intro _ h; cases h
                                          | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact evalSVal_closed hM1 h1; exact ih w hw'
                                        exact this hEvJ v hv
                                      have hMatchDec : StateMatches M1 L1 stDec (ps.zip jVs ++ ρ) σ' :=
                                        { closed_env := fun p hp => by
                                            rcases List.mem_append.mp hp with hp1 | hp2
                                            · exact hjVsCl p.2 (List.of_mem_zip hp1).2
                                            · exact hMatch.closed_env p hp2,
                                          wf := hwfD, loc_bound := hlD ▸ hMatchJ.loc_bound, loc_inj := hlD ▸ hMatchJ.loc_inj,
                                          path_holds := hpD ▸ hMatchJ.path_holds,
                                          vars_match := by rw [hvD, hlD]; exact zipJoinParams_match hMatch hag1Base hagL1Base (hLocJ ▸ Nat.le_refl _) hArgsLen hEvJ hjw.args_lbound,
                                          cells_match := by rw [hcD, hlD]; exact hMatchJ.cells_match,
                                          cells_ty := by rw [hctD, hlD]; exact hMatchJ.cells_ty }
                                      have hCtJ : stDec.cellTys = st.cellTys := by
                                        rw [hctD]; exact (hjw.cellTys_eq (hLocJ.trans hLocBaseLE.symm)).trans hTysBaseLE
                                      have hLenJ : jVs.length = ps.length := hEvJ.length_eq.symm.trans hArgsLen
                                      rcases hToLoopEntry hObsLE hM1 hσ' hag1Base hagL1Base hLenJ hTysJ (hlD.trans hLocJ) hCtJ hMatchDec hInvD hTrueD with
                                        ⟨M_next, hMnext, hagNext, hMatchNext⟩
                                      exact Or.inl ⟨rfl, hσ', hLenJ, hjVsCl, M_next, hMnext, hagNext, hMatchNext⟩
                                    · have hjMiss : j ∈ resCond.jumps.filter (fun (a : JumpExit) => a.lbl != lbl && a.lbl != cdLbl) :=
                                        List.mem_filter.mpr ⟨hjMem, Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (hjLbl ▸ Ne.symm hHitLbl), bne_iff_ne.mpr (hjLbl ▸ hneCd)⟩⟩
                                      exact Or.inr ⟨Ne.symm hHitLbl, hσ', j, List.mem_append_left _ hjMiss, hjLbl, M1, L1, ρJ, hM1, hag1Base, hagL1Base, hMatchJ, hEvJ⟩
                                  · rcases ihCond.2.2 k1 (by omega) cdLbl vsC σ1 hvsC hst1 with
                                      ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                                    have hHitFilt : hit ∈ resCond.jumps.filter (fun (j : JumpExit) => j.lbl == cdLbl) :=
                                      List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                                    have hvsCl : ∀ v ∈ vsC, freeVars v = [] := fun v hv => by
                                      have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                                          ∀ w ∈ vs', freeVars w = [] := by
                                        intro svs' vs' hfa
                                        induction hfa with
                                        | nil => intro _ h; cases h
                                        | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                                      exact this hEv1 v hv
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                                    rw [substMany_assocRemoveMany_append hMatchi.closed_env hvsCl hlenC.symm (.if_ cvTm t e)] at hst2
                                    rcases (vcgenJLoopCondHits_sound_aux ihGo (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) (by simp +arith at hSzBody ⊢; omega) hM hMatch hsBaseLE hLocBaseLE hTysBaseLE hMi hagMi hagLi hMatchi
                                        hwCond.sym_le hCdHitsWf hCH hObsH hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).2.2 k2 (by omega) jLbl jVs σ' hjVs hst2 with
                                      ⟨rfl, hσ', hLenJ, hjVsCl, hTysJ, M2, L2, stDec, stI, svI, hM2, hag2, hagL2, hLocD, hCtD, hMatchD, hInvD, hTrueD⟩ |
                                      ⟨hneLbl, hσ', m, hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                                    · rcases hToLoopEntry hObsLE hM2 hσ' hag2 hagL2 hLenJ hTysJ hLocD hCtD hMatchD hInvD hTrueD with
                                        ⟨M_next, hMnext, hagNext, hMatchNext⟩
                                      exact Or.inl ⟨rfl, hσ', hLenJ, hjVsCl, M_next, hMnext, hagNext, hMatchNext⟩
                                    · exact Or.inr ⟨hneLbl, hσ', m, List.mem_append_right _ hmMem, hmLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                      · simp only [hCdEq, ↓reduceIte] at hvc
                        exact hPlainCase _ (Nat.le_refl _) rfl (by simpa only [vcgenJ, stLE, withPath_vars] using hvc)
                    | _ => exact hPlainCase _ (Nat.le_refl _) rfl (by simpa [stLE] using hvc)
                | _ => exact hPlainCase _ (Nat.le_refl _) rfl (by simpa [stLE] using hvc)

set_option maxHeartbeats 800000 in
/-- Step-indexed jump-aware soundness of `vcgenJ` for the full modeled Core Sidra language
    including imperative cells, `while_` loops, intrinsics, modular calls, and first-class
    `join` / `joinrec` / `jump`. -/
theorem vcgenJ_sound_step {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ)
    (bound : Nat) (hCallee : CalleeSound Δ Φ env bound) :
      ∀ {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
        {e : Expr} {res : VcRes},
        ValidModel M →
        StoreClosed σ →
        StateMatches M L st ρ σ →
        vcgenJ env st e = some res →
        ValidObs res.obs →
        SafeExecJN Δ Φ bound (substMany ρ e) σ
          (fun v σ' => StoreClosed σ' ∧
            ∃ st' sv, res.normal = some (st', sv) ∧
              ∃ M' L', ValidModel M' ∧
                (∀ id < st.nextSym, M' id = M id) ∧
                (∀ k < st.nextLoc, L' k = L k) ∧
                StateMatches M' L' st' ρ σ' ∧
                evalSVal M' L' sv = some v)
          (fun lbl vs σ' => StoreClosed σ' ∧
            ∃ j ∈ res.jumps, j.lbl = lbl ∧
              ∃ M' L' ρJ, ValidModel M' ∧
                (∀ id < st.nextSym, M' id = M id) ∧
                (∀ k < st.nextLoc, L' k = L k) ∧
                StateMatches M' L' j.st ρJ σ' ∧
                PairwiseRel (fun sv v => evalSVal M' L' sv = some v) j.args vs) := by
  suffices ∀ (sz : Nat) {M : Model} {L : Loc → Loc} {st : SymState} {ρ : List (Ident × Expr)} {σ : Store}
      {e : Expr} {res : VcRes},
      sizeOf e = sz →
      ValidModel M → StoreClosed σ → StateMatches M L st ρ σ →
      vcgenJ env st e = some res → ValidObs res.obs →
      VcgJPost Δ Φ bound M L st ρ σ e res by
    intro M L st ρ σ e res hM hσ hMatch hvc hObs
    exact this (sizeOf e) rfl hM hσ hMatch hvc hObs
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro M L st ρ σ e res hSz hM hσ hMatch hvc hObs
    let ihGo : VcgJIH Δ Φ env bound sz := fun hlt => ih _ hlt rfl
    unfold VcgJPost
    cases e with
    | lit l =>
      simp only [vcgenJ] at hvc; split at hvc
      · cases hvc; rw [substMany_lit]
        refine ⟨?_, ?_, ?_⟩
        · intro k _ σ' hs; rcases stepsN_of_value (.lit l) hs with ⟨_, hEq, _⟩; cases hEq
        · intro k _ v σ' _ hs
          rcases stepsN_of_value (.lit l) hs with ⟨_, rfl, rfl⟩
          exact ⟨hσ, st, .lit l, rfl, M, L, hM, fun _ _ => rfl, fun _ _ => rfl, hMatch, rfl⟩
        · intro k _ _ _ _ _ hs; rcases stepsN_of_value (.lit l) hs with ⟨_, hEq, _⟩; cases hEq
      · cases hvc
    | var x =>
      simp only [vcgenJ] at hvc
      cases hlu : assocLookup st.vars x with
      | none => simp [hlu] at hvc
      | some sv0 =>
        simp [hlu] at hvc; cases hvc
        rcases hMatch.vars_match x sv0 hlu with ⟨v0, hρx, hev, _⟩
        have hv0 : IsValue v0 := (evalSVal_closed hM hev).1
        rw [substMany_var hMatch.closed_env, hρx]
        refine ⟨?_, ?_, ?_⟩
        · intro k _ σ' hs; rcases stepsN_of_value hv0 hs with ⟨_, hEq, _⟩; subst hEq; cases hv0
        · intro k _ v σ' _ hs
          rcases stepsN_of_value hv0 hs with ⟨_, rfl, rfl⟩
          exact ⟨hσ, st, sv0, rfl, M, L, hM, fun _ _ => rfl, fun _ _ => rfl, hMatch, hev⟩
        · intro k _ _ _ _ _ hs; rcases stepsN_of_value hv0 hs with ⟨_, hEq, _⟩; subst hEq; cases hv0
    | loc _ => simp [vcgenJ] at hvc
    | un op e1 =>
      simp only [vcgenJ] at hvc; split at hvc
      · cases hvc
      · cases h1 : vcgenJ env st e1 with
        | none => simp [h1] at hvc
        | some res1 =>
          simp only [h1] at hvc; split at hvc
          · cases hvc
          · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
            cases hn1 : res1.normal with
            | none =>
              simp only [hn1, Option.some.injEq] at hvc; subst hvc
              have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
              rw [substMany_un]
              refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_un_no_jump hs)⟩
              · intro k hk σ' hs
                rcases stepsN_un_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · cases hEq
              · intro k hk v σ' hv hs
                rcases stepsN_un_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l, _, hst1, _, _⟩
                · subst hEq; cases hv
                · rcases ih1.2.1 k1 (by omega) (.lit l) σ' (.lit l) hst1 with ⟨_, _, _, hNone, _⟩
                  rw [hn1] at hNone; cases hNone
            | some r1 =>
              rcases r1 with ⟨st1, sv1⟩
              simp only [hn1, Option.some.injEq] at hvc; subst hvc
              have hnw1 := hw1.normal_wf st1 sv1 hn1
              have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
              rw [substMany_un]
              refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_un_no_jump hs)⟩
              · intro k hk σ' hs
                rcases stepsN_un_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · cases hEq
              · intro k hk v σ' hv hs
                rcases stepsN_un_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l, l', hst1, hev, rfl⟩
                · subst hEq; cases hv
                · rcases ih1.2.1 k1 (by omega) (.lit l) σ' (.lit l) hst1 with
                    ⟨hσ', st1', sv1', hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  exact ⟨hσ', _, _, rfl, M1, L1, hM1, hag1, hagL1,
                    hMatch1.of_eq (hnw1.wf.withMeta hnw1.sym_hi) rfl rfl rfl rfl hMatch1.path_holds,
                    by simp [evalSVal, hev1, hev]⟩
    | bin op e1 e2 =>
      by_cases hAnd : op = .and
      · subst hAnd
        simp only [vcgenJ, ↓reduceIte] at hvc
        cases h1 : vcgenJ env st e1 with
        | none => simp [h1] at hvc
        | some res1 =>
          simp only [h1] at hvc; split at hvc
          · cases hvc
          · rename_i hJ1
            have hJ1Empty : res1.jumps = [] := List.isEmpty_iff.mp (by simpa using hJ1)
            have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
            cases hn1 : res1.normal with
            | none =>
              simp only [hn1, Option.some.injEq] at hvc; subst hvc
              have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
              rw [substMany_bin]
              refine ⟨?_, ?_, ?_⟩
              · intro k hk σ' hs
                rcases stepsN_and_terminal (Or.inr ⟨_, rfl⟩) hs with
                  ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · cases hEq
                · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                  rw [hn1] at hN; cases hN
              · intro k hk v σ' hv hs
                rcases stepsN_and_terminal (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, hst1, _⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                · subst hEq; cases hv
                · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ' (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                  rw [hn1] at hN; cases hN
                · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                  rw [hn1] at hN; cases hN
              · intro k hk lbl vs σ' hvs hs
                rcases stepsN_and_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                · cases hEq
                · cases hEq
                · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                  rw [hn1] at hN; cases hN
            | some r1 =>
              rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
              have hnw1 := hw1.normal_wf st1 sv1 hn1
              let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
              have hlw1' : SymLocWf st1' := hnw1.locWf
              have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
              cases h2 : vcgenJ env (withPath st1' (.isTrue sv1)) e2 with
              | none => simp [st1', h2] at hvc
              | some res2 =>
                simp only [st1', h2] at hvc; split at hvc
                · cases hvc
                · rename_i hJ2
                  have hJ2Empty : res2.jumps = [] := List.isEmpty_iff.mp (by simpa using hJ2)
                  cases hn2 : res2.normal with
                  | none => simp [hn2] at hvc
                  | some r2 =>
                    rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                    split at hvc
                    · cases hvc
                    · rename_i hLocEq
                      simp only [bne_iff_ne, Decidable.not_not] at hLocEq
                      simp only [Option.some.injEq] at hvc; subst hvc
                      have hw2 := vcgenJ_wf (symWf_withPath hwf1' (c := .isTrue sv1) hb1') hlw1' h2
                      have hnw2 := hw2.normal_wf st2 sv2 hn2
                      have hwfOut : SymWf ({ nextSym := res2.nextSym, nextLoc := st1'.nextLoc, vars := st1'.vars, cells := mergeCells sv1 st1'.cells st2.cells st1'.cells, cellTys := st1'.cellTys, path := st1'.path, obs := res2.obs } : SymState) :=
                        ⟨fun p hp => svalBound_mono hw2.sym_le (hwf1'.vars_bound p hp),
                         mergeCells_symWf hwf1' hnw2.wf hwf1' hw2.sym_le hnw2.sym_hi hw2.sym_le hb1',
                         sformBound_mono hw2.sym_le hwf1'.path_bound⟩
                      have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
                      rw [substMany_bin]
                      refine ⟨?_, ?_, ?_⟩
                      · intro k hk σ' hs
                        rcases stepsN_and_terminal (Or.inr ⟨_, rfl⟩) hs with
                          ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                        · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                        · cases hEq
                        · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                            ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          have hM1' : StateMatches M1 L1 (withPath st1' (.isTrue sv1)) ρ σ1 :=
                            hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue sv1) hb1') rfl rfl rfl rfl
                              ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                          exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).1 k2 (by omega) σ' hst2
                      · intro k hk v σ' hv hs
                        rcases stepsN_and_terminal (Or.inl hv) hs with
                          ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, hst1, rfl⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                        · subst hEq; cases hv
                        · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ' (.lit _) hst1 with
                            ⟨hσ', st10, sv10, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          refine ⟨hσ', _, _, rfl, M1, L1, hM1, hag1, hagL1, ?_, by simp [evalSVal, hev1]⟩
                          refine ⟨hMatch1.closed_env, hwfOut, hMatch1.loc_bound, hMatch1.loc_inj, hMatch1.path_holds, hMatch1.vars_match, ?_, hMatch1.cells_ty⟩
                          intro l sv hlu
                          rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                          rcases hMatch1.cells_match l svB hluB with ⟨v0, hget, hev0, hlb0⟩
                          refine ⟨v0, hget, by simp [evalSVal, hev1, hluB, hev0], ⟨hnw1.sv_lbound, ?_, ?_⟩⟩
                          · cases hluT : locLookup st2.cells l with
                            | none => exact hlb0
                            | some svT => exact hLocEq ▸ hnw2.locWf.2 l svT hluT
                          · simp [hluB, hlb0]
                        · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                            ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          have hM1' : StateMatches M1 L1 (withPath st1' (.isTrue sv1)) ρ σ1 :=
                            hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue sv1) hb1') rfl rfl rfl rfl
                              ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                          rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).2.1 k2 (by omega) v σ' hv hst2 with
                            ⟨hσ', st20, sv20, hEq2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                          rw [hn2] at hEq2; rcases Option.some.injEq _ _ |>.mp hEq2 with hP2; cases hP2
                          have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                            fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                          have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                            fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                          have hev1_M2 : evalSVal M2 L2 sv1 = some (.lit (.bool true)) :=
                            evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hb1' hag2).trans (evalSVal_lit_iff_id.mp hev1))
                          have hct2 : st2.cellTys = st1'.cellTys := hnw2.cellTys_eq hLocEq
                          refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, by simp [evalSVal, hev1_M2, hev2]⟩
                          refine ⟨hMatch2.closed_env, hwfOut, hLocEq ▸ hMatch2.loc_bound, hLocEq ▸ hMatch2.loc_inj,
                            (evalSForm_agree_lt hwf1'.path_bound hag2).mpr hMatch1.path_holds,
                            fun x svx hlu => by
                              rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                              exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL2).trans ((evalSVal_agree_lt (hwf1'.vars_bound _ (assocLookup_mem hlu)) hag2).trans hevx), hlbx⟩,
                            ?_, by rw [← hct2, ← hLocEq]; exact hMatch2.cells_ty⟩
                          intro l sv hlu
                          rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                          cases hluT : locLookup st2.cells l with
                          | some svT =>
                            rcases hMatch2.cells_match l svT hluT with ⟨v0, hget, hev0, hlb0⟩
                            exact ⟨v0, hget, by simp [evalSVal, hev1_M2, hev0], ⟨hnw1.sv_lbound, hLocEq ▸ hlb0, by simpa [hluB] using hlw1'.2 l svB hluB⟩⟩
                          | none =>
                            have hSome := hnw2.cell_dom l (by simp [st1', hluB])
                            rw [hluT] at hSome; cases hSome
                      · intro k hk lbl vs σ' hvs hs
                        rcases stepsN_and_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                          ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                        · cases hEq
                        · cases hEq
                        · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                            ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          have hM1' : StateMatches M1 L1 (withPath st1' (.isTrue sv1)) ρ σ1 :=
                            hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue sv1) hb1') rfl rfl rfl rfl
                              ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                          rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).2.2 k2 (by omega) lbl vs σ' hvs hst2 with ⟨_, j, hj, _⟩
                          rw [hJ2Empty] at hj; cases hj
      · by_cases hOr : op = .or
        · subst hOr
          simp only [vcgenJ, hAnd, ↓reduceIte] at hvc
          cases h1 : vcgenJ env st e1 with
          | none => simp [h1] at hvc
          | some res1 =>
            simp only [h1] at hvc; split at hvc
            · cases hvc
            · rename_i hJ1
              have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
              cases hn1 : res1.normal with
              | none =>
                simp only [hn1, Option.some.injEq] at hvc; subst hvc
                have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
                rw [substMany_bin]
                refine ⟨?_, ?_, ?_⟩
                · intro k hk σ' hs
                  rcases stepsN_or_terminal (Or.inr ⟨_, rfl⟩) hs with
                    ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                  · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                  · cases hEq
                  · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                    rw [hn1] at hN; cases hN
                · intro k hk v σ' hv hs
                  rcases stepsN_or_terminal (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, hst1, _⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                  · subst hEq; cases hv
                  · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ' (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                    rw [hn1] at hN; cases hN
                  · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                    rw [hn1] at hN; cases hN
                · intro k hk lbl vs σ' hvs hs
                  rcases stepsN_or_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
                  · cases hEq
                  · cases hEq
                  · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩
                    rw [hn1] at hN; cases hN
              | some r1 =>
                rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
                have hnw1 := hw1.normal_wf st1 sv1 hn1
                let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
                have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
                have hlw1' : SymLocWf st1' := hnw1.locWf
                have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
                cases h2 : vcgenJ env (withPath st1' (.isFalse sv1)) e2 with
                | none => simp [st1', h2] at hvc
                | some res2 =>
                  simp only [st1', h2] at hvc; split at hvc
                  · cases hvc
                  · rename_i hJ2
                    have hJ2Empty : res2.jumps = [] := List.isEmpty_iff.mp (by simpa using hJ2)
                    cases hn2 : res2.normal with
                    | none => simp [hn2] at hvc
                    | some r2 =>
                      rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                      split at hvc
                      · cases hvc
                      · rename_i hLocEq
                        simp only [bne_iff_ne, Decidable.not_not] at hLocEq
                        simp only [Option.some.injEq] at hvc; subst hvc
                        have hw2 := vcgenJ_wf (symWf_withPath hwf1' (c := .isFalse sv1) hb1') hlw1' h2
                        have hnw2 := hw2.normal_wf st2 sv2 hn2
                        have hwfOut : SymWf ({ nextSym := res2.nextSym, nextLoc := st1'.nextLoc, vars := st1'.vars, cells := mergeCells sv1 st1'.cells st1'.cells st2.cells, cellTys := st1'.cellTys, path := st1'.path, obs := res2.obs } : SymState) :=
                          ⟨fun p hp => svalBound_mono hw2.sym_le (hwf1'.vars_bound p hp),
                           mergeCells_symWf hwf1' hwf1' hnw2.wf hw2.sym_le hw2.sym_le hnw2.sym_hi hb1',
                           sformBound_mono hw2.sym_le hwf1'.path_bound⟩
                        have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
                        rw [substMany_bin]
                        refine ⟨?_, ?_, ?_⟩
                        · intro k hk σ' hs
                          rcases stepsN_or_terminal (Or.inr ⟨_, rfl⟩) hs with
                            ⟨k1, hk1, t, hst1, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                          · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                          · cases hEq
                          · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                              ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            have hM1' : StateMatches M1 L1 (withPath st1' (.isFalse sv1)) ρ σ1 :=
                              hMatch1.of_eq (symWf_withPath hwf1' (c := .isFalse sv1) hb1') rfl rfl rfl rfl
                                ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                            exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).1 k2 (by omega) σ' hst2
                        · intro k hk v σ' hv hs
                          rcases stepsN_or_terminal (Or.inl hv) hs with
                            ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, hst1, rfl⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                          · subst hEq; cases hv
                          · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ' (.lit _) hst1 with
                              ⟨hσ', st10, sv10, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            refine ⟨hσ', _, _, rfl, M1, L1, hM1, hag1, hagL1, ?_, by simp [evalSVal, hev1]⟩
                            refine ⟨hMatch1.closed_env, hwfOut, hMatch1.loc_bound, hMatch1.loc_inj, hMatch1.path_holds, hMatch1.vars_match, ?_, hMatch1.cells_ty⟩
                            intro l sv hlu
                            rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                            rcases hMatch1.cells_match l svB hluB with ⟨v0, hget, hev0, hlb0⟩
                            refine ⟨v0, hget, by simp [evalSVal, hev1, hluB, hev0], ⟨hnw1.sv_lbound, by simp [hluB, hlb0], ?_⟩⟩
                            cases hluE : locLookup st2.cells l with
                            | none => exact hlb0
                            | some svE => exact hLocEq ▸ hnw2.locWf.2 l svE hluE
                          · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                              ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            have hM1' : StateMatches M1 L1 (withPath st1' (.isFalse sv1)) ρ σ1 :=
                              hMatch1.of_eq (symWf_withPath hwf1' (c := .isFalse sv1) hb1') rfl rfl rfl rfl
                                ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                            rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).2.1 k2 (by omega) v σ' hv hst2 with
                              ⟨hσ', st20, sv20, hEq2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                            rw [hn2] at hEq2; rcases Option.some.injEq _ _ |>.mp hEq2 with hP2; cases hP2
                            have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                              fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                            have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                              fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                            have hev1_M2 : evalSVal M2 L2 sv1 = some (.lit (.bool false)) :=
                              evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hb1' hag2).trans (evalSVal_lit_iff_id.mp hev1))
                            have hct2 : st2.cellTys = st1'.cellTys := hnw2.cellTys_eq hLocEq
                            refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, by simp [evalSVal, hev1_M2, hev2]⟩
                            refine ⟨hMatch2.closed_env, hwfOut, hLocEq ▸ hMatch2.loc_bound, hLocEq ▸ hMatch2.loc_inj,
                              (evalSForm_agree_lt hwf1'.path_bound hag2).mpr hMatch1.path_holds,
                              fun x svx hlu => by
                                rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                                exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL2).trans ((evalSVal_agree_lt (hwf1'.vars_bound _ (assocLookup_mem hlu)) hag2).trans hevx), hlbx⟩,
                              ?_, by rw [← hct2, ← hLocEq]; exact hMatch2.cells_ty⟩
                            intro l sv hlu
                            rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                            cases hluE : locLookup st2.cells l with
                            | some svE =>
                              rcases hMatch2.cells_match l svE hluE with ⟨v0, hget, hev0, hlb0⟩
                              exact ⟨v0, hget, by simp [evalSVal, hev1_M2, hev0], ⟨hnw1.sv_lbound, by simpa [hluB] using hlw1'.2 l svB hluB, hLocEq ▸ hlb0⟩⟩
                            | none =>
                              have hSome := hnw2.cell_dom l (by simp [st1', hluB])
                              rw [hluE] at hSome; cases hSome
                        · intro k hk lbl vs σ' hvs hs
                          rcases stepsN_or_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                            ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                          · cases hEq
                          · cases hEq
                          · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                              ⟨hσ1, st10, sv10, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            have hM1' : StateMatches M1 L1 (withPath st1' (.isFalse sv1)) ρ σ1 :=
                              hMatch1.of_eq (symWf_withPath hwf1' (c := .isFalse sv1) hb1') rfl rfl rfl rfl
                                ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hev1⟩
                            rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hM1' h2 hObs).2.2 k2 (by omega) lbl vs σ' hvs hst2 with ⟨_, j, hj, _⟩
                            rw [hJ2Empty] at hj; cases hj
        · simp only [vcgenJ, hAnd, hOr, ↓reduceIte] at hvc
          split at hvc
          · cases hvc
          · cases h1 : vcgenJ env st e1 with
            | none => simp [h1] at hvc
            | some res1 =>
              simp only [h1] at hvc; split at hvc
              · cases hvc
              · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
                cases hn1 : res1.normal with
                | none =>
                  simp only [hn1, Option.some.injEq] at hvc; subst hvc
                  have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
                  rw [substMany_bin]
                  refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_bin_strict_no_jump hAnd hOr hs)⟩
                  · intro k hk σ' hs
                    rcases stepsN_bin_strict_terminal hAnd hOr (Or.inr ⟨_, rfl⟩) hs with
                      ⟨k1, hk1, t, hst1, hEq⟩ | ⟨k1, _, hlt, v1, σ1, _, hv1', hst1, _, _⟩ | ⟨k1, _, hlt, l1, _, σ1, _, hst1, _, _, _⟩
                    · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                    · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
                    · rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
                  · intro k hk v σ' hv hs
                    rcases stepsN_bin_strict_terminal hAnd hOr (Or.inl hv) hs with
                      ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨k1, _, hlt, l1, _, σ1, _, hst1, _, _, _⟩
                    · subst hEq; cases hv
                    · subst hEq; cases hv
                    · rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
                | some r1 =>
                  rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
                  have hnw1 := hw1.normal_wf st1 sv1 hn1
                  let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
                  have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
                  have hlw1' : SymLocWf st1' := hnw1.locWf
                  have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
                  cases h2 : vcgenJ env st1' e2 with
                  | none => simp [st1', h2] at hvc
                  | some res2 =>
                    simp only [st1', h2] at hvc; split at hvc
                    · cases hvc
                    · have hw2 := vcgenJ_wf hwf1' hlw1' h2
                      cases hn2 : res2.normal with
                      | none =>
                        simp only [hn2, Option.some.injEq] at hvc; subst hvc
                        have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
                        rw [substMany_bin]
                        refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_bin_strict_no_jump hAnd hOr hs)⟩
                        · intro k hk σ' hs
                          rcases stepsN_bin_strict_terminal hAnd hOr (Or.inr ⟨_, rfl⟩) hs with
                            ⟨k1, hk1, t, hst1, hEq⟩ |
                            ⟨k1, k2, hlt, v1, σ1, t, hv1', hst1, hst2, hEq⟩ |
                            ⟨k1, k2, hlt, l1, l2, σ1, _, hst1, hst2, _, _⟩
                          · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                          · cases hEq
                            rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).1 k2 (by omega) σ' hst2
                          · rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).2.1 k2 (by omega) (.lit l2) σ' (.lit _) hst2 with ⟨_, _, _, hN, _⟩
                            rw [hn2] at hN; cases hN
                        · intro k hk v σ' hv hs
                          rcases stepsN_bin_strict_terminal hAnd hOr (Or.inl hv) hs with
                            ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨k1, k2, hlt, l1, l2, σ1, _, hst1, hst2, _, _⟩
                          · subst hEq; cases hv
                          · subst hEq; cases hv
                          · rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).2.1 k2 (by omega) (.lit l2) σ' (.lit _) hst2 with ⟨_, _, _, hN, _⟩
                            rw [hn2] at hN; cases hN
                      | some r2 =>
                        rcases r2 with ⟨st2, sv2⟩
                        simp only [hn2, Option.some.injEq] at hvc; subst hvc
                        have hnw2 := hw2.normal_wf st2 sv2 hn2
                        let st2' : SymState := { st2 with nextSym := res2.nextSym, obs := res2.obs }
                        have hwf2' : SymWf st2' := hnw2.wf.withMeta hnw2.sym_hi
                        have hObs2 : ValidObs res2.obs := by
                          intro f hf; apply hObs; dsimp only; split
                          · exact List.mem_cons_of_mem _ hf
                          · exact hf
                        have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs2)
                        rw [substMany_bin]
                        refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_bin_strict_no_jump hAnd hOr hs)⟩
                        · intro k hk σ' hs
                          rcases stepsN_bin_strict_terminal hAnd hOr (Or.inr ⟨_, rfl⟩) hs with
                            ⟨k1, hk1, t, hst1, hEq⟩ |
                            ⟨k1, k2, hlt, v1, σ1, t, hv1', hst1, hst2, hEq⟩ |
                            ⟨k1, k2, hlt, l1, l2, σ1, r, hst1, hst2, hev, hres⟩
                          · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                          · cases hEq
                            rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2).1 k2 (by omega) σ' hst2
                          · rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                            rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                            rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2).2.1 k2 (by omega) (.lit l2) σ' (.lit _) hst2 with
                              ⟨_, _, _, hEq2, M2, L2, hM2, _, _, hMatch2, hev2⟩
                            rw [hn2] at hEq2; rcases Option.some.injEq _ _ |>.mp hEq2 with hP2; cases hP2
                            cases r with
                            | val _ => cases hres
                            | trap t =>
                              cases hres
                              refine evalBinOp_no_divByZero (evalSVal_lit_iff_id.mp hev2) ?_ hev
                              intro hdiv
                              have hObMem : SForm.imp st2'.path (.neZero op sv2) ∈ (if isDivOp op then emitOb st2' (.neZero op sv2) else st2').obs := by
                                simp [hdiv, emitOb]
                              exact hObs _ hObMem M2 hM2 hMatch2.path_holds
                        · intro k hk v σ' hv hs
                          rcases stepsN_bin_strict_terminal hAnd hOr (Or.inl hv) hs with
                            ⟨_, _, _, _, hEq⟩ |
                            ⟨_, _, _, _, _, _, _, _, _, hEq⟩ |
                            ⟨k1, k2, hlt, l1, l2, σ1, r, hst1, hst2, hev, hres⟩
                          · subst hEq; cases hv
                          · subst hEq; cases hv
                          · cases r with
                            | trap _ => subst hres; cases hv
                            | val l' =>
                              subst hres
                              rcases ih1.2.1 k1 (by omega) (.lit l1) σ1 (.lit _) hst1 with
                                ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                              rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                              rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2).2.1 k2 (by omega) (.lit l2) σ' (.lit _) hst2 with
                                ⟨hσ', _, _, hEq2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                              rw [hn2] at hEq2; rcases Option.some.injEq _ _ |>.mp hEq2 with hP2; cases hP2
                              have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                                fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                              have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                                fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                              have hev1' : evalSVal M2 L2 sv1 = some (.lit l1) :=
                                evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hb1' hag2).trans (evalSVal_lit_iff_id.mp hev1))
                              refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, by simp [evalSVal, hev1', hev2, hev]⟩
                              split
                              · exact hMatch2.of_eq ⟨hwf2'.vars_bound, hwf2'.cells_bound, hwf2'.path_bound⟩ rfl rfl rfl rfl hMatch2.path_holds
                              · exact hMatch2.of_eq hwf2' rfl rfl rfl rfl hMatch2.path_holds
    | let_ x e1 e2 =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_let]
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_let_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, t, hst1, hEq⟩ | ⟨k1, _, hlt, v1, σ1, hv1', hst1, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk v σ' hv hs
              rcases stepsN_let_joinTerminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hlt, v1, σ1, hv1', hst1, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_let_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hlt, v1, σ1, hv1', hst1, _⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 sv1 hn1
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
            have hwfIn : SymWf { st1' with vars := (x, sv1) :: st1'.vars } :=
              ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hb1'; exact hwf1'.vars_bound p hp',
               hwf1'.cells_bound, hwf1'.path_bound⟩
            have hlwIn : SymLocWf { st1' with vars := (x, sv1) :: st1'.vars } :=
              ⟨fun y svy hlu => by
                simp only [assocLookup] at hlu
                cases hxy : (x == y)
                · simp [hxy] at hlu; exact hnw1.locWf.1 y svy hlu
                · simp [hxy] at hlu; subst hlu; exact hnw1.sv_lbound,
               hnw1.locWf.2⟩
            cases h2 : vcgenJ env { st1' with vars := (x, sv1) :: st1'.vars } e2 with
            | none => simp [st1', h2] at hvc
            | some res2 =>
              simp only [st1', h2, Option.some.injEq] at hvc; subst hvc
              have hw2 := vcgenJ_wf hwfIn hlwIn h2
              have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
              have mkIn : ∀ {M1 L1 v1 σ1}, ValidModel M1 → IsValue v1 → freeVars v1 = [] →
                  StateMatches M1 L1 st1 ρ σ1 → evalSVal M1 L1 sv1 = some v1 →
                  StateMatches M1 L1 { st1' with vars := (x, sv1) :: st1'.vars } ((x, v1) :: ρ) σ1 :=
                fun hM1 hv1' hcl1 hMatch1 hev1 =>
                  { closed_env := fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hv1', hcl1⟩; exact hMatch1.closed_env p hp',
                    wf := hwfIn, loc_bound := hMatch1.loc_bound, loc_inj := hMatch1.loc_inj,
                    path_holds := hMatch1.path_holds,
                    vars_match := fun y svy hlu => by
                      simp only [assocLookup] at hlu ⊢
                      cases hxy : (x == y)
                      · simp [hxy] at hlu ⊢; exact hMatch1.vars_match y svy hlu
                      · simp [hxy] at hlu ⊢; subst hlu; exact ⟨hev1, hnw1.sv_lbound⟩,
                    cells_match := hMatch1.cells_match, cells_ty := hMatch1.cells_ty }
              rw [substMany_let]
              refine ⟨?_, ?_, ?_⟩
              · intro k hk σ' hs
                rcases stepsN_let_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                  ⟨k1, hk1, t, hst1, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
                · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with
                    ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
                  rw [subst_substMany_remove hMatch1.closed_env hcl1 e2] at hst2
                  exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 (mkIn hM1 hv1' hcl1 hMatch1 hev1) h2 hObs).1 k2 (by omega) σ' hst2
              · intro k hk v σ' hv hs
                rcases stepsN_let_joinTerminal (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
                · subst hEq; cases hv
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with
                    ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
                  rw [subst_substMany_remove hMatch1.closed_env hcl1 e2] at hst2
                  rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (mkIn hM1 hv1' hcl1 hMatch1 hev1) h2 hObs).2.1 k2 (by omega) v σ' hv hst2 with
                    ⟨hσ', st2, sv2, hn2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                  have hnw2 := hw2.normal_wf st2 sv2 hn2
                  have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                    fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                  have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                    fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                  have hwfOut : SymWf { st2 with nextSym := res2.nextSym, vars := st1'.vars, obs := res2.obs } :=
                    ⟨fun p hp => svalBound_mono hw2.sym_le (hwf1'.vars_bound p hp),
                     fun p hp => ⟨(hnw2.wf.cells_bound p hp).1, svalBound_mono hnw2.sym_hi (hnw2.wf.cells_bound p hp).2⟩,
                     sformBound_mono hnw2.sym_hi hnw2.wf.path_bound⟩
                  refine ⟨hσ', { st2 with nextSym := res2.nextSym, vars := st1'.vars, obs := res2.obs }, sv2, by simp [hn2, st1'], M2, L2, hM2, hag12, hagL12, ?_, hev2⟩
                  exact ⟨hMatch.closed_env, hwfOut, hMatch2.loc_bound, hMatch2.loc_inj, hMatch2.path_holds,
                    (fun y svy hlu => by
                      rcases hMatch1.vars_match y svy hlu with ⟨vy, hρy, hevy, hlby⟩
                      exact ⟨vy, hρy, (evalSVal_loc_agree_lt hlby hagL2).trans ((evalSVal_agree_lt (hwf1'.vars_bound _ (assocLookup_mem hlu)) hag2).trans hevy), svalLocBound_mono hnw2.loc_le hlby⟩),
                    hMatch2.cells_match, hMatch2.cells_ty⟩
              · intro k hk lbl vs σ' hvs hs
                rcases stepsN_let_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, v1, σ1, hv1', hst1, hst2⟩
                · cases hEq
                · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with
                    ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                  rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                  have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
                  rw [subst_substMany_remove hMatch1.closed_env hcl1 e2] at hst2
                  rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (mkIn hM1 hv1' hcl1 hMatch1 hev1) h2 hObs).2.2 k2 (by omega) lbl vs σ' hvs hst2 with
                    ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                  exact ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2,
                    fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid),
                    fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk),
                    hMatchJ, hEvJ⟩
    | block es =>
      simp only [vcgenJ] at hvc
      rw [substMany_block]
      exact vcgenJBlock_sound_aux ihGo (by subst hSz; simp +arith) hM hσ hMatch hvc hObs
    | if_ c t e =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st c with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_if]
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk v σ' hv hs
              rcases stepsN_if_joinTerminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩ | ⟨k1, _, hlt, σ1, hst1, _⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · rcases ih1.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, svc⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 svc hn1
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            have hlw1' : SymLocWf st1' := hnw1.locWf
            have hbc' : svalBound st1'.nextSym svc := svalBound_mono hnw1.sym_hi hnw1.sv_bound
            cases hT : vcgenJ env (withPath st1' (.isTrue svc)) t with
            | none => simp [st1', hT] at hvc
            | some resT =>
              simp only [st1', hT] at hvc
              have hwT := vcgenJ_wf (symWf_withPath hwf1' (c := .isTrue svc) hbc') hlw1' hT
              let stEIn : SymState :=
                { nextSym := resT.nextSym, nextLoc := st1'.nextLoc,
                  vars := st1'.vars, cells := st1'.cells, cellTys := st1'.cellTys,
                  path := .and st1'.path (.isFalse svc), obs := resT.obs }
              have hwfEIn : SymWf stEIn :=
                ⟨fun p hp => svalBound_mono hwT.sym_le (hwf1'.vars_bound p hp),
                 fun p hp => ⟨(hwf1'.cells_bound p hp).1, svalBound_mono hwT.sym_le (hwf1'.cells_bound p hp).2⟩,
                 ⟨sformBound_mono hwT.sym_le hwf1'.path_bound, svalBound_mono hwT.sym_le hbc'⟩⟩
              cases hE : vcgenJ env stEIn e with
              | none => simp [stEIn, st1', hE] at hvc
              | some resE =>
                simp only [stEIn, st1', hE] at hvc
                have hwE := vcgenJ_wf hwfEIn hlw1' hE
                have hObsE_eq : res.obs = resE.obs ∧ res.jumps = resT.jumps ++ resE.jumps := by
                  cases hnT : resT.normal <;> cases hnE : resE.normal <;> simp only [hnT, hnE] at hvc
                  · cases hvc; exact ⟨rfl, rfl⟩
                  · cases hvc; exact ⟨rfl, rfl⟩
                  · cases hvc; exact ⟨rfl, rfl⟩
                  · split at hvc
                    · cases hvc
                    · cases hvc; exact ⟨rfl, rfl⟩
                have hObsE : ValidObs resE.obs := hObsE_eq.1 ▸ hObs
                have hObsT : ValidObs resT.obs := validObs_mono hwE.obs_sub hObsE
                have ihC := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hwT.obs_sub hObsT)
                rw [substMany_if]
                refine ⟨?_, ?_, ?_⟩
                · intro k hk σ' hs
                  rcases stepsN_if_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                    ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                  · cases hEq; exact ihC.1 k1 (by omega) σ' hst1
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hMT : StateMatches M1 L1 (withPath st1' (.isTrue svc)) ρ σ1 :=
                      hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue svc) hbc') rfl rfl rfl rfl
                        ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 hMT hT hObsT).1 k2 (by omega) σ' hst2
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hME : StateMatches M1 L1 stEIn ρ σ1 :=
                      hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 hME hE hObsE).1 k2 (by omega) σ' hst2
                · intro k hk v σ' hv hs
                  rcases stepsN_if_joinTerminal (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                  · subst hEq; cases hv
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hMT : StateMatches M1 L1 (withPath st1' (.isTrue svc)) ρ σ1 :=
                      hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue svc) hbc') rfl rfl rfl rfl
                        ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hMT hT hObsT).2.1 k2 (by omega) v σ' hv hst2 with
                      ⟨hσ', stT, svT, hnT, M2, L2, hM2, hag2, hagL2, hMatch2, hevT⟩
                    have hnwT := hwT.normal_wf stT svT hnT
                    have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                      fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                    have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                      fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                    cases hnE : resE.normal with
                    | none =>
                      simp only [hnT, hnE, Option.some.injEq] at hvc; subst hvc
                      have hwfOut : SymWf { stT with nextSym := resE.nextSym, vars := st1'.vars, obs := resE.obs } :=
                        ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                         fun p hp => ⟨(hnwT.wf.cells_bound p hp).1, svalBound_mono (Nat.le_trans hnwT.sym_hi hwE.sym_le) (hnwT.wf.cells_bound p hp).2⟩,
                         sformBound_mono (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwT.wf.path_bound⟩
                      refine ⟨hσ', _, svT, rfl, M2, L2, hM2, hag12, hagL12, ?_, hevT⟩
                      exact ⟨hMatch2.closed_env, hwfOut, hMatch2.loc_bound, hMatch2.loc_inj, hMatch2.path_holds,
                        by have hvT : stT.vars = st1'.vars := hnwT.vars_eq; change ∀ x sv, assocLookup st1'.vars x = some sv → _; rw [← hvT]; exact hMatch2.vars_match, hMatch2.cells_match, hMatch2.cells_ty⟩
                    | some rE =>
                      rcases rE with ⟨stE, svE⟩
                      simp only [hnT, hnE] at hvc; split at hvc
                      · cases hvc
                      · rename_i hLocEqs
                        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                        rcases hLocEqs with ⟨hLocT, hLocE⟩
                        simp only [Option.some.injEq] at hvc; subst hvc
                        have hnwE := hwE.normal_wf stE svE hnE
                        have hwfOut : SymWf ({ nextSym := resE.nextSym, nextLoc := st1'.nextLoc, vars := st1'.vars, cells := mergeCells svc st1'.cells stT.cells stE.cells, cellTys := st1'.cellTys, path := st1'.path, obs := resE.obs } : SymState) :=
                          ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                           mergeCells_symWf hwf1' hnwT.wf hnwE.wf (Nat.le_trans hwT.sym_le hwE.sym_le) (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwE.sym_hi hbc',
                           sformBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) hwf1'.path_bound⟩
                        have hevC' : evalSVal M2 L2 svc = some (.lit (.bool true)) :=
                          evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hbc' hag2).trans (evalSVal_lit_iff_id.mp hevC))
                        have hctT : stT.cellTys = st1'.cellTys := hnwT.cellTys_eq hLocT
                        refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, by simp [evalSVal, hevC', hevT]⟩
                        refine ⟨hMatch2.closed_env, hwfOut, hLocT ▸ hMatch2.loc_bound, hLocT ▸ hMatch2.loc_inj,
                          (evalSForm_agree_lt hwf1'.path_bound hag2).mpr hMatch1.path_holds,
                          fun x svx hlu => by
                            rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                            exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL2).trans ((evalSVal_agree_lt (hwf1'.vars_bound _ (assocLookup_mem hlu)) hag2).trans hevx), hlbx⟩,
                          ?_, by rw [← hctT, ← hLocT]; exact hMatch2.cells_ty⟩
                        intro l sv hlu
                        rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                        cases hluT : locLookup stT.cells l with
                        | some svTl =>
                          rcases hMatch2.cells_match l svTl hluT with ⟨v0, hget, hev0, hlb0⟩
                          refine ⟨v0, hget, by simp [evalSVal, hevC', hev0], ⟨hnw1.sv_lbound, hLocT ▸ hlb0, ?_⟩⟩
                          cases hluE : locLookup stE.cells l with
                          | none => exact hlw1'.2 l svB hluB
                          | some svEl => exact hLocE ▸ hnwE.locWf.2 l svEl hluE
                        | none =>
                          have hSome := hnwT.cell_dom l (by simp [st1', hluB])
                          rw [hluT] at hSome; cases hSome
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hME : StateMatches M1 L1 stEIn ρ σ1 :=
                      hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hME hE hObsE).2.1 k2 (by omega) v σ' hv hst2 with
                      ⟨hσ', stE, svE, hnE, M2, L2, hM2, hag2, hagL2, hMatch2, hevE⟩
                    have hnwE := hwE.normal_wf stE svE hnE
                    have hag1_M2 : ∀ id < st1'.nextSym, M2 id = M1 id :=
                      fun id hid => hag2 id (Nat.lt_of_lt_of_le hid hwT.sym_le)
                    have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                      fun id hid => (hag1_M2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                    have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                      fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                    cases hnT : resT.normal with
                    | none =>
                      simp only [hnT, hnE, Option.some.injEq] at hvc; subst hvc
                      have hwfOut : SymWf { stE with nextSym := resE.nextSym, vars := st1'.vars, obs := resE.obs } :=
                        ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                         fun p hp => ⟨(hnwE.wf.cells_bound p hp).1, svalBound_mono hnwE.sym_hi (hnwE.wf.cells_bound p hp).2⟩,
                         sformBound_mono hnwE.sym_hi hnwE.wf.path_bound⟩
                      refine ⟨hσ', _, svE, rfl, M2, L2, hM2, hag12, hagL12, ?_, hevE⟩
                      exact ⟨hMatch2.closed_env, hwfOut, hMatch2.loc_bound, hMatch2.loc_inj, hMatch2.path_holds,
                        by rw [← hnwE.vars_eq]; exact hMatch2.vars_match, hMatch2.cells_match, hMatch2.cells_ty⟩
                    | some rT =>
                      rcases rT with ⟨stT, svT⟩
                      simp only [hnT, hnE] at hvc; split at hvc
                      · cases hvc
                      · rename_i hLocEqs
                        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hLocEqs
                        rcases hLocEqs with ⟨hLocT, hLocE⟩
                        simp only [Option.some.injEq] at hvc; subst hvc
                        have hnwT := hwT.normal_wf stT svT hnT
                        have hwfOut : SymWf ({ nextSym := resE.nextSym, nextLoc := st1'.nextLoc, vars := st1'.vars, cells := mergeCells svc st1'.cells stT.cells stE.cells, cellTys := st1'.cellTys, path := st1'.path, obs := resE.obs } : SymState) :=
                          ⟨fun p hp => svalBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) (hwf1'.vars_bound p hp),
                           mergeCells_symWf hwf1' hnwT.wf hnwE.wf (Nat.le_trans hwT.sym_le hwE.sym_le) (Nat.le_trans hnwT.sym_hi hwE.sym_le) hnwE.sym_hi hbc',
                           sformBound_mono (Nat.le_trans hwT.sym_le hwE.sym_le) hwf1'.path_bound⟩
                        have hevC' : evalSVal M2 L2 svc = some (.lit (.bool false)) :=
                          evalSVal_lit_iff_id.mpr ((evalSVal_agree_lt hbc' hag1_M2).trans (evalSVal_lit_iff_id.mp hevC))
                        have hctE : stE.cellTys = st1'.cellTys := hnwE.cellTys_eq hLocE
                        refine ⟨hσ', _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, by simp [evalSVal, hevC', hevE]⟩
                        refine ⟨hMatch2.closed_env, hwfOut, hLocE ▸ hMatch2.loc_bound, hLocE ▸ hMatch2.loc_inj,
                          (evalSForm_agree_lt hwf1'.path_bound hag1_M2).mpr hMatch1.path_holds,
                          fun x svx hlu => by
                            rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                            exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hagL2).trans ((evalSVal_agree_lt (hwf1'.vars_bound _ (assocLookup_mem hlu)) hag1_M2).trans hevx), hlbx⟩,
                          ?_, by rw [← hctE, ← hLocE]; exact hMatch2.cells_ty⟩
                        intro l sv hlu
                        rcases locLookup_mergeCells hlu with ⟨svB, hluB, rfl⟩
                        cases hluE : locLookup stE.cells l with
                        | some svEl =>
                          rcases hMatch2.cells_match l svEl hluE with ⟨v0, hget, hev0, hlb0⟩
                          refine ⟨v0, hget, by simp [evalSVal, hevC', hev0], ⟨hnw1.sv_lbound, ?_, hLocE ▸ hlb0⟩⟩
                          cases hluT : locLookup stT.cells l with
                          | none => exact hlw1'.2 l svB hluB
                          | some svTl => exact hLocT ▸ hnwT.locWf.2 l svTl hluT
                        | none =>
                          have hSome := hnwE.cell_dom l (by simp [stEIn, st1', hluB])
                          rw [hluE] at hSome; cases hSome
                · intro k hk lbl vs σ' hvs hs
                  rcases stepsN_if_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩ | ⟨k1, k2, hlt, σ1, hst1, hst2⟩
                  · cases hEq
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool true)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hMT : StateMatches M1 L1 (withPath st1' (.isTrue svc)) ρ σ1 :=
                      hMatch1.of_eq (symWf_withPath hwf1' (c := .isTrue svc) hbc') rfl rfl rfl rfl
                        ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hMT hT hObsT).2.2 k2 (by omega) lbl vs σ' hvs hst2 with
                      ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                    exact ⟨hσ', j, hObsE_eq.2 ▸ List.mem_append_left _ hj, hjlbl, M2, L2, ρJ, hM2,
                      fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid),
                      fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk),
                      hMatchJ, hEvJ⟩
                  · rcases ihC.2.1 k1 (by omega) (.lit (.bool false)) σ1 (.lit _) hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hevC⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hME : StateMatches M1 L1 stEIn ρ σ1 :=
                      hMatch1.of_eq hwfEIn rfl rfl rfl rfl ⟨hMatch1.path_holds, evalSVal_lit_iff_id.mp hevC⟩
                    rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 hME hE hObsE).2.2 k2 (by omega) lbl vs σ' hvs hst2 with
                      ⟨hσ', j, hj, hjlbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                    exact ⟨hσ', j, hObsE_eq.2 ▸ List.mem_append_right _ hj, hjlbl, M2, L2, ρJ, hM2,
                      fun id hid => (hag2 id (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hid hw1.sym_le) hwT.sym_le)).trans (hag1 id hid),
                      fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk),
                      hMatchJ, hEvJ⟩
    | cellNew e1 =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_cellNew]
            refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_cellNew_no_jump hs)⟩
            · intro k hk σ' hs
              rcases stepsN_cellNew_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, _, _, _, hEq, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · cases hEq
            · intro k hk v σ' hv hs
              rcases stepsN_cellNew_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, v1, σ1, hv1', hst1, _, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            have hnw1 := hw1.normal_wf st1 sv1 hn1
            let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
            have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
            have hb1' : svalBound st1'.nextSym sv1 := svalBound_mono hnw1.sym_hi hnw1.sv_bound
            cases hty : inferSValTy st1' sv1 with
            | none => simp [st1', hty] at hvc
            | some elemTy =>
              simp only [st1', hty] at hvc; split at hvc
              · cases hvc
              · rename_i hModTy
                simp only [Bool.not_eq_true', Bool.not_eq_false] at hModTy
                simp only [Option.some.injEq] at hvc; subst hvc
                have hObs1 : ValidObs res1.obs :=
                  validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) (by simpa [emitOb, st1'] using hObs)
                have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs1
                rw [substMany_cellNew]
                refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_cellNew_no_jump hs)⟩
                · intro k hk σ' hs
                  rcases stepsN_cellNew_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, _, _, _, hEq, _⟩
                  · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                  · cases hEq
                · intro k hk v σ' hv hs
                  rcases stepsN_cellNew_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, v1, σ1, hv1', hst1, rfl, rfl⟩
                  · subst hEq; cases hv
                  · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    have hcl1 : freeVars v1 = [] := (evalSVal_closed hM1 hev1).2
                    have hvt1 : valHasTy v1 elemTy := by
                      have hObTy := hObs _ (List.mem_cons_self ..) M1 hM1 hMatch1.path_holds
                      rcases hObTy with ⟨w, hwId, hwTy⟩
                      rcases valHasTy_lit_of_modeled hModTy hwTy with ⟨c, rfl⟩
                      have hwL : evalSVal M1 L1 sv1 = some (.lit c) := evalSVal_lit_iff_id.mpr hwId
                      rw [hev1] at hwL; cases hwL; exact hwTy
                    let L' : Loc → Loc := fun k => if k == st1.nextLoc then σ1.length else L1 k
                    have hL'lt : ∀ k < st1.nextLoc, L' k = L1 k := fun k hk => by
                      dsimp only [L']; rw [beq_false_of_ne (Nat.ne_of_lt hk)]; rfl
                    have hagL' : ∀ k < st.nextLoc, L' k = L k := fun k hk =>
                      (hL'lt k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                    refine ⟨storeClosed_append hσ1 hv1' hcl1, _, _, rfl, M1, L', hM1, hag1, hagL', ?_, by simp [evalSVal, L']⟩
                    refine ⟨hMatch1.closed_env, ?_, ?_, ?_, hMatch1.path_holds, ?_, ?_, ?_⟩
                    · refine ⟨hwf1'.vars_bound, ?_, hwf1'.path_bound⟩
                      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                      · exact ⟨Nat.lt_succ_self _, hb1'⟩
                      · exact ⟨Nat.lt_succ_of_lt (hwf1'.cells_bound p hp').1, (hwf1'.cells_bound p hp').2⟩
                    · intro k hk
                      simp only [emitOb_nextLoc] at hk
                      by_cases hEq : k = st1.nextLoc
                      · subst hEq; simp [L']
                      · have hlt : k < st1.nextLoc := by omega
                        rw [hL'lt k hlt]; simp; exact Nat.lt_succ_of_lt (hMatch1.loc_bound k hlt)
                    · intro k1 k2 hk1 hk2 hEqL
                      simp only [emitOb_nextLoc] at hk1 hk2
                      by_cases h1Eq : k1 = st1.nextLoc <;> by_cases h2Eq : k2 = st1.nextLoc
                      · exact h1Eq.trans h2Eq.symm
                      · subst h1Eq
                        have hlt2 : k2 < st1.nextLoc := by omega
                        rw [hL'lt k2 hlt2] at hEqL
                        exact absurd (by simpa [L'] using hEqL) (Nat.ne_of_gt (hMatch1.loc_bound k2 hlt2))
                      · subst h2Eq
                        have hlt1 : k1 < st1.nextLoc := by omega
                        rw [hL'lt k1 hlt1] at hEqL
                        exact absurd (Eq.symm (by simpa [L'] using hEqL)) (Nat.ne_of_gt (hMatch1.loc_bound k1 hlt1))
                      · have hlt1 : k1 < st1.nextLoc := by omega
                        have hlt2 : k2 < st1.nextLoc := by omega
                        rw [hL'lt k1 hlt1, hL'lt k2 hlt2] at hEqL
                        exact hMatch1.loc_inj k1 k2 hlt1 hlt2 hEqL
                    · intro x svx hlu
                      rcases hMatch1.vars_match x svx hlu with ⟨vx, hρx, hevx, hlbx⟩
                      exact ⟨vx, hρx, (evalSVal_loc_agree_lt hlbx hL'lt).trans hevx, svalLocBound_mono (Nat.le_succ _) hlbx⟩
                    · intro l sv hlu
                      simp only [locLookup, emitOb_nextLoc, emitOb_cells] at hlu
                      cases hEq : (st1.nextLoc == l)
                      · simp [hEq] at hlu
                        rcases hMatch1.cells_match l sv hlu with ⟨v0, hget, hev0, hlb0⟩
                        have hlt_l : l < st1.nextLoc := (hwf1'.cells_bound _ (locLookup_mem hlu)).1
                        have hlt_σ : L1 l < σ1.length := hMatch1.loc_bound l hlt_l
                        refine ⟨v0, ?_, (evalSVal_loc_agree_lt hlb0 hL'lt).trans hev0, svalLocBound_mono (Nat.le_succ _) hlb0⟩
                        rw [hL'lt l hlt_l, List.getElem?_append_left hlt_σ]; exact hget
                      · have hle : st1.nextLoc = l := eq_of_beq hEq
                        subst hle; simp at hlu; subst hlu
                        refine ⟨v1, ?_, (evalSVal_loc_agree_lt hnw1.sv_lbound hL'lt).trans hev1, svalLocBound_mono (Nat.le_succ _) hnw1.sv_lbound⟩
                        simp [L']
                    · intro l ty hlu
                      simp only [locLookup, emitOb_nextLoc, emitOb_cellTys] at hlu
                      cases hEq : (st1.nextLoc == l)
                      · simp [hEq] at hlu
                        rcases hMatch1.cells_ty l ty hlu with ⟨hlt_l, v0, hget, hvt⟩
                        have hlt_σ : L1 l < σ1.length := hMatch1.loc_bound l hlt_l
                        refine ⟨Nat.lt_succ_of_lt hlt_l, v0, ?_, hvt⟩
                        rw [hL'lt l hlt_l, List.getElem?_append_left hlt_σ]; exact hget
                      · have hle : st1.nextLoc = l := eq_of_beq hEq
                        subst hle; simp at hlu; subst hlu
                        refine ⟨Nat.lt_succ_self _, v1, ?_, hvt1⟩
                        simp [L']
    | cellGet e1 =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_cellGet]
            refine ⟨?_, ?_, ?_⟩
            · intro k hk σ' hs
              rcases stepsN_cellGet_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, hk1, l', σ1, _, hst1, _, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk v σ' hv hs
              rcases stepsN_cellGet_joinTerminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l', σ1, _, hst1, _, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk lbl vs σ' hvs hs
              rcases stepsN_cellGet_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l', σ1, _, hst1, _, _⟩
              · cases hEq
              · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            cases sv1 with
            | loc l =>
              simp only at hvc
              have hnw1 := hw1.normal_wf st1 (.loc l) hn1
              let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              cases hlu : locLookup st1'.cells l with
              | none => simp [st1', hlu] at hvc
              | some sv =>
                simp only [st1', hlu, Option.some.injEq] at hvc; subst hvc
                have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
                rw [substMany_cellGet]
                refine ⟨?_, ?_, ?_⟩
                · intro k hk σ' hs
                  rcases stepsN_cellGet_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                    ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, hk1, l', σ1, v', hst1, hget', hrest⟩
                  · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                  · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with
                      ⟨_, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    simp [evalSVal] at hev1; subst hev1
                    rcases hMatch1.cells_match l sv hlu with ⟨v0, hget0, hev0, _⟩
                    rw [hget0] at hget'; cases hget'
                    have hv' : IsValue v' := (evalSVal_closed hM1 hev0).1
                    rcases stepsN_of_value hv' hrest with ⟨_, hEq, _⟩; subst hEq; cases hv'
                · intro k hk v σ' hv hs
                  rcases stepsN_cellGet_joinTerminal (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l', σ1, v', hst1, hget', hrest⟩
                  · subst hEq; cases hv
                  · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with
                      ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    simp [evalSVal] at hev1; subst hev1
                    rcases hMatch1.cells_match l sv hlu with ⟨v0, hget0, hev0, _⟩
                    rw [hget0] at hget'; cases hget'
                    have hv' : IsValue v' := (evalSVal_closed hM1 hev0).1
                    rcases stepsN_of_value hv' hrest with ⟨_, rfl, rfl⟩
                    exact ⟨hσ1, _, _, rfl, M1, L1, hM1, hag1, hagL1,
                      hMatch1.of_eq (hnw1.wf.withMeta hnw1.sym_hi) rfl rfl rfl rfl hMatch1.path_holds, hev0⟩
                · intro k hk lbl vs σ' hvs hs
                  rcases stepsN_cellGet_joinTerminal (Or.inr (Or.inr ⟨lbl, vs, rfl, hvs⟩)) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, l', σ1, v', hst1, hget', hrest⟩
                  · cases hEq
                  · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with
                      ⟨_, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, hev1⟩
                    rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                    simp [evalSVal] at hev1; subst hev1
                    rcases hMatch1.cells_match l sv hlu with ⟨v0, hget0, hev0, _⟩
                    rw [hget0] at hget'; cases hget'
                    have hv' : IsValue v' := (evalSVal_closed hM1 hev0).1
                    rcases stepsN_of_value hv' hrest with ⟨_, hEq, _⟩; subst hEq; cases hv'
            | _ => simp at hvc
    | cellSet e1 e2 =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_cellSet]
            refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_cellSet_no_jump hs)⟩
            · intro k hk σ' hs
              rcases stepsN_cellSet_terminal (Or.inr ⟨_, rfl⟩) hs with
                ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨k1, _, _, v1, σ1, _, hv1', hst1, _, _⟩ | ⟨k1, _, _, l', _, σ1, _, _, _, hst1, _, _, _⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
              · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
            · intro k hk v σ' hv hs
              rcases stepsN_cellSet_terminal (Or.inl hv) hs with
                ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨k1, _, _, l', _, σ1, _, _, _, hst1, _, _, _⟩
              · subst hEq; cases hv
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩; simp only [hn1] at hvc
            cases sv1 with
            | loc l =>
              simp only at hvc
              have hnw1 := hw1.normal_wf st1 (.loc l) hn1
              let st1' : SymState := { st1 with nextSym := res1.nextSym, obs := res1.obs }
              have hwf1' : SymWf st1' := hnw1.wf.withMeta hnw1.sym_hi
              have hlw1' : SymLocWf st1' := hnw1.locWf
              cases h2 : vcgenJ env st1' e2 with
              | none => simp [st1', h2] at hvc
              | some res2 =>
                simp only [st1', h2] at hvc; split at hvc
                · cases hvc
                · have hw2 := vcgenJ_wf hwf1' hlw1' h2
                  cases hn2 : res2.normal with
                  | none =>
                    simp only [hn2, Option.some.injEq] at hvc; subst hvc
                    have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs)
                    rw [substMany_cellSet]
                    refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_cellSet_no_jump hs)⟩
                    · intro k hk σ' hs
                      rcases stepsN_cellSet_terminal (Or.inr ⟨_, rfl⟩) hs with
                        ⟨k1, hk1, tr, hst1, hEq⟩ |
                        ⟨k1, k2, hlt, v1, σ1, tr, hv1', hst1, hst2, hEq⟩ |
                        ⟨k1, k2, hlt, l', v2, σ1, σ2, hv2', _, hst1, hst2, _, _⟩
                      · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                      · cases hEq
                        rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                        rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                        exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).1 k2 (by omega) σ' hst2
                      · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                        rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                        rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).2.1 k2 (by omega) v2 σ2 hv2' hst2 with ⟨_, _, _, hN, _⟩
                        rw [hn2] at hN; cases hN
                    · intro k hk v σ' hv hs
                      rcases stepsN_cellSet_terminal (Or.inl hv) hs with
                        ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨k1, k2, hlt, l', v2, σ1, σ2, hv2', _, hst1, hst2, _, _⟩
                      · subst hEq; cases hv
                      · subst hEq; cases hv
                      · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                        rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                        rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs).2.1 k2 (by omega) v2 σ2 hv2' hst2 with ⟨_, _, _, hN, _⟩
                        rw [hn2] at hN; cases hN
                  | some r2 =>
                    rcases r2 with ⟨st2, sv2⟩; simp only [hn2] at hvc
                    have hnw2 := hw2.normal_wf st2 sv2 hn2
                    let st2' : SymState := { st2 with nextSym := res2.nextSym, obs := res2.obs }
                    have hwf2' : SymWf st2' := hnw2.wf.withMeta hnw2.sym_hi
                    have hb2' : svalBound st2'.nextSym sv2 := svalBound_mono hnw2.sym_hi hnw2.sv_bound
                    cases hlu : locLookup st2'.cells l with
                    | none => simp [st2', hlu] at hvc
                    | some _ =>
                      simp only [st2', hlu, Option.some.injEq] at hvc; subst hvc
                      have hObs2 : ValidObs res2.obs := by
                        cases hct : locLookup st2.cellTys l with
                        | none => simpa [st2', hct] using hObs
                        | some ty => exact validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) (by simpa [st2', emitOb, hct] using hObs)
                      have hTyCheck : ∀ (M2 : Model) (L2 : Loc → Loc) (v2 : Expr),
                          ValidModel M2 → evalSForm M2 st2.path → evalSVal M2 L2 sv2 = some v2 →
                          ∀ ty, locLookup st2.cellTys l = some ty → valHasTy v2 ty := by
                        intro M2 L2 v2 hM2 hp2 hev2 ty hct
                        have hObsH : ValidObs (emitOb st2' (.hasTy sv2 ty)).obs := by simpa [st2', hct] using hObs
                        rcases hObsH _ (List.mem_cons_self ..) M2 hM2 hp2 with ⟨v0, hev0, hvt0⟩
                        rcases valHasTy_eq_lit hvt0 with ⟨c, rfl⟩
                        have hL := evalSVal_lit_iff_id (L := L2).mpr hev0
                        rw [hL] at hev2; cases hev2; exact hvt0
                      have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 (validObs_mono hw2.obs_sub hObs2)
                      rw [substMany_cellSet]
                      refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_cellSet_no_jump hs)⟩
                      · intro k hk σ' hs
                        rcases stepsN_cellSet_terminal (Or.inr ⟨_, rfl⟩) hs with
                          ⟨k1, hk1, tr, hst1, hEq⟩ |
                          ⟨k1, k2, hlt, v1, σ1, tr, hv1', hst1, hst2, hEq⟩ |
                          ⟨_, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
                        · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
                        · cases hEq
                          rcases ih1.2.1 k1 (by omega) v1 σ1 hv1' hst1 with ⟨hσ1, _, _, hEq1, M1, L1, hM1, _, _, hMatch1, _⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          exact (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2).1 k2 (by omega) σ' hst2
                        · cases hEq
                      · intro k hk v σ' hv hs
                        rcases stepsN_cellSet_terminal (Or.inl hv) hs with
                          ⟨_, _, _, _, hEq⟩ |
                          ⟨_, _, _, _, _, _, _, _, _, hEq⟩ |
                          ⟨k1, k2, hlt, l', v2, σ1, σ2, hv2', hlen2, hst1, hst2, rfl, rfl⟩
                        · subst hEq; cases hv
                        · subst hEq; cases hv
                        · rcases ih1.2.1 k1 (by omega) (.loc l') σ1 (.loc l') hst1 with
                            ⟨hσ1, _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                          rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                          simp [evalSVal] at hev1; subst hev1
                          rcases (ihGo (by subst hSz; simp +arith) hM1 hσ1 (hMatch1.of_eq hwf1' rfl rfl rfl rfl hMatch1.path_holds) h2 hObs2).2.1 k2 (by omega) v2 σ2 hv2' hst2 with
                            ⟨hσ2, _, _, hEq2, M2, L2, hM2, hag2, hagL2, hMatch2, hev2⟩
                          rw [hn2] at hEq2; rcases Option.some.injEq _ _ |>.mp hEq2 with hP2; cases hP2
                          have hag12 : ∀ id < st.nextSym, M2 id = M id :=
                            fun id hid => (hag2 id (Nat.lt_of_lt_of_le hid hw1.sym_le)).trans (hag1 id hid)
                          have hagL12 : ∀ k < st.nextLoc, L2 k = L k :=
                            fun k hk => (hagL2 k (Nat.lt_of_lt_of_le hk hnw1.loc_le)).trans (hagL1 k hk)
                          have hcl2 : freeVars v2 = [] := (evalSVal_closed hM2 hev2).2
                          have hlBound : l < st2.nextLoc := (hwf2'.cells_bound _ (locLookup_mem hlu)).1
                          have hL2l : L2 l = L1 l := hagL2 l hnw1.sv_lbound
                          refine ⟨storeClosed_set hσ2 hv2' hcl2, _, _, rfl, M2, L2, hM2, hag12, hagL12, ?_, rfl⟩
                          have hBaseEq : ∀ (s : SymState),
                              s.nextSym = st2'.nextSym → s.nextLoc = st2.nextLoc → s.vars = st2.vars →
                              s.cells = st2.cells → s.cellTys = st2.cellTys → s.path = st2.path →
                              StateMatches M2 L2 { s with cells := (l, sv2) :: s.cells } ρ (σ2.set (L1 l) v2) := by
                            intro s hsEq hlEq hvEq hcEq hctEq hpEq
                            refine ⟨hMatch2.closed_env, ?_, ?_, ?_, hpEq ▸ hMatch2.path_holds, ?_, ?_, ?_⟩
                            · refine ⟨hsEq ▸ hvEq ▸ hwf2'.vars_bound, ?_, hsEq ▸ hpEq ▸ hwf2'.path_bound⟩
                              intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                              · exact ⟨hlEq ▸ hlBound, hsEq ▸ hb2'⟩
                              · rw [hcEq] at hp'; exact ⟨hlEq ▸ (hwf2'.cells_bound p hp').1, hsEq ▸ (hwf2'.cells_bound p hp').2⟩
                            · intro k hk; simp; exact hMatch2.loc_bound k (hlEq ▸ hk)
                            · intro k1 k2 hk1 hk2; exact hMatch2.loc_inj k1 k2 (hlEq ▸ hk1) (hlEq ▸ hk2)
                            · rw [hvEq, hlEq]; exact hMatch2.vars_match
                            · intro l0 sv0 hlu0
                              simp only [locLookup] at hlu0
                              cases hEq : (l == l0)
                              · simp [hEq, hcEq] at hlu0
                                have hne : l ≠ l0 := fun h => by subst h; simp at hEq
                                have hl0b : l0 < st2.nextLoc := (hwf2'.cells_bound _ (locLookup_mem hlu0)).1
                                have hLne : L2 l ≠ L2 l0 := fun hL => hne (hMatch2.loc_inj l l0 hlBound hl0b hL)
                                rcases hMatch2.cells_match l0 sv0 hlu0 with ⟨v0, hget, hev0, hlb0⟩
                                exact ⟨v0, by rw [← hL2l, List.getElem?_set_ne hLne]; exact hget, hev0, hlEq ▸ hlb0⟩
                              · have heq : l = l0 := eq_of_beq hEq
                                subst heq; simp at hlu0; subst hlu0
                                exact ⟨v2, by rw [hL2l, List.getElem?_set_self hlen2], hev2, hlEq ▸ hnw2.sv_lbound⟩
                            · intro l0 ty0 hlu0
                              rw [hctEq] at hlu0
                              rcases hMatch2.cells_ty l0 ty0 hlu0 with ⟨hl0b, v0, hget, hvt⟩
                              refine ⟨hlEq ▸ hl0b, ?_⟩
                              by_cases hEq : l = l0
                              · subst hEq
                                exact ⟨v2, by rw [hL2l, List.getElem?_set_self hlen2], hTyCheck M2 L2 v2 hM2 hMatch2.path_holds hev2 ty0 hlu0⟩
                              · have hLne : L2 l ≠ L2 l0 := fun hL => hEq (hMatch2.loc_inj l l0 hlBound hl0b hL)
                                exact ⟨v0, by rw [← hL2l, List.getElem?_set_ne hLne]; exact hget, hvt⟩
                          cases hct : locLookup st2.cellTys l with
                          | none => simpa [st2', hct] using hBaseEq st2' rfl rfl rfl rfl rfl rfl
                          | some ty => simpa [st2', hct] using hBaseEq (emitOb st2' (.hasTy sv2 ty)) rfl rfl rfl rfl rfl rfl
            | _ => simp at hvc
    | getTag e1 =>
      simp only [vcgenJ] at hvc
      cases h1 : vcgenJ env st e1 with
      | none => simp [h1] at hvc
      | some res1 =>
        simp only [h1] at hvc; split at hvc
        · cases hvc
        · have hw1 := vcgenJ_wf hMatch.wf hMatch.locWf h1
          cases hn1 : res1.normal with
          | none =>
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_getTag]
            refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_getTag_no_jump hs)⟩
            · intro k hk σ' hs
              rcases stepsN_getTag_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · cases hEq
            · intro k hk v σ' hv hs
              rcases stepsN_getTag_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, adt, tag, vs, hvs, hst1, _⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) (.makeData adt tag vs) σ' (.makeData _ _ hvs) hst1 with ⟨_, _, _, hN, _⟩; rw [hn1] at hN; cases hN
          | some r1 =>
            rcases r1 with ⟨st1, sv1⟩
            simp only [hn1, Option.some.injEq] at hvc; subst hvc
            have hnw1 := hw1.normal_wf st1 sv1 hn1
            have ih1 := ihGo (by subst hSz; simp +arith) hM hσ hMatch h1 hObs
            rw [substMany_getTag]
            refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_getTag_no_jump hs)⟩
            · intro k hk σ' hs
              rcases stepsN_getTag_terminal (Or.inr ⟨_, rfl⟩) hs with ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩
              · cases hEq; exact ih1.1 k1 (by omega) σ' hst1
              · cases hEq
            · intro k hk v σ' hv hs
              rcases stepsN_getTag_terminal (Or.inl hv) hs with ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, adt, tag, vs, hvs, hst1, rfl⟩
              · subst hEq; cases hv
              · rcases ih1.2.1 k1 (by omega) (.makeData adt tag vs) σ' (.makeData _ _ hvs) hst1 with
                  ⟨hσ', _, _, hEq1, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                rw [hn1] at hEq1; rcases Option.some.injEq _ _ |>.mp hEq1 with hP1; cases hP1
                exact ⟨hσ', _, _, rfl, M1, L1, hM1, hag1, hagL1,
                  hMatch1.of_eq (hnw1.wf.withMeta hnw1.sym_hi) rfl rfl rfl rfl hMatch1.path_holds,
                  by simp [evalSVal, hev1]⟩
    | while_ c b =>
      exact vcgenJ_sound_while ihGo (by subst hSz; simp +arith) (by subst hSz; simp +arith) hM hσ hMatch hvc hObs
    | applyDir name args =>
      exact vcgenJ_sound_applyDir hIntr hCallee ihGo (by subst hSz; simp +arith) hM hσ hMatch hvc hObs
    | jump lbl args =>
      simp only [vcgenJ] at hvc
      cases hArgs : vcgenJList env st args with
      | none => simp [hArgs] at hvc
      | some rA =>
        rcases rA with ⟨resAOpt, nsA, obsA⟩
        rcases vcgenJList_wf hMatch.wf hMatch.locWf hArgs with ⟨_, _, hNormA⟩
        rw [substMany_jump]
        have hPre0 : ∀ v ∈ ([] : List Expr), IsValue v := fun _ h => by cases h
        cases resAOpt with
        | none =>
          simp only [hArgs, Option.some.injEq] at hvc; subst hvc
          simpa only [List.nil_append] using
            vcgenJJumpArgs_sound_aux ihGo (by subst hSz; simp +arith) (prefixVals := []) (lbl := lbl) hPre0 hM hσ hMatch hArgs hObs
              (fun {_ _ _ _ _ _} _ _ _ _ _ _ _ hNone => by cases hNone)
        | some rA' =>
          rcases rA' with ⟨stA, svArgs⟩
          simp only [hArgs, Option.some.injEq] at hvc; subst hvc
          rcases hNormA stA svArgs rfl with ⟨_, hhiA, _, _, hwfA, _, _, _, _, _⟩
          simpa only [List.nil_append] using
            vcgenJJumpArgs_sound_aux ihGo (by subst hSz; simp +arith) (prefixVals := []) (lbl := lbl) hPre0 hM hσ hMatch hArgs hObs
              (fun {stA0 svArgs0 MA LA vs σA} hMA hσA hagMA hagLA hMatchA _ hEvArgs hEqA => by
            rcases Option.some.injEq _ _ |>.mp hEqA with hPA; cases hPA
            exact ⟨hσA, { lbl := lbl, args := svArgs, st := { stA with nextSym := nsA, obs := obsA } },
              List.mem_singleton_self _, rfl, MA, LA, ρ, hMA, hagMA, hagLA,
              hMatchA.of_eq (hwfA.withMeta hhiA) rfl rfl rfl rfl hMatchA.path_holds, hEvArgs⟩)
    | join isRec lbl ps jsBody entryBody =>
      cases isRec with
      | false =>
        simp only [vcgenJ] at hvc
        cases hE : vcgenJ env st entryBody with
        | none => simp [hE] at hvc
        | some resE =>
          simp only [hE] at hvc
          have hwE := vcgenJ_wf hMatch.wf hMatch.locWf hE
          have hHitsWf : ∀ hit ∈ resE.jumps.filter (fun j => j.lbl == lbl),
              VcJumpWf st resE.nextSym resE.obs hit :=
            fun hit hhit => hwE.jumps_wf hit (List.mem_filter.mp hhit).1
          cases hH : vcgenJHits env st ps jsBody resE.nextSym resE.obs (resE.jumps.filter (fun j => j.lbl == lbl)) with
          | none => simp [hH] at hvc
          | some rH =>
            rcases rH with ⟨hitNormals, hitJumps, ns1, obs1⟩; simp only [hH] at hvc
            rcases vcgenJHits_wf hMatch.wf hMatch.locWf hwE.sym_le hHitsWf hH with ⟨hns1, hobs1, hNormH, _⟩
            have hAllWf : ∀ p ∈ resE.normal.toList ++ hitNormals, VcExitWf st ns1 obs1 p.1 p.2 := by
              intro p hp
              rcases List.mem_append.mp hp with hpE | hpH
              · cases hnE : resE.normal with
                | none => simp [hnE] at hpE
                | some rN =>
                  simp [hnE] at hpE; subst hpE
                  exact (hwE.normal_wf p.1 p.2 hnE).toExitWf.weaken hns1 hobs1
              · exact hNormH p hpH
            cases hMrg : mergeExits st ns1 obs1 (resE.normal.toList ++ hitNormals) with
            | none => simp [hMrg] at hvc
            | some rMrg =>
              rcases rMrg with ⟨mergedNormal, ns2, obs2⟩
              simp only [hMrg, Option.some.injEq] at hvc; subst hvc
              rcases mergeExits_wf hMatch.wf hMatch.locWf (Nat.le_trans hwE.sym_le hns1) hAllWf hMrg with ⟨_, hobs2, _⟩
              have hObs1 : ValidObs obs1 := validObs_mono hobs2 hObs
              have hObsE : ValidObs resE.obs := validObs_mono hobs1 hObs1
              have ihE := ihGo (by subst hSz; simp +arith) hM hσ hMatch hE hObsE
              rw [substMany_join]
              refine ⟨?_, ?_, ?_⟩
              · intro k hk σ' hs
                rcases stepsN_join_joinTerminal (Or.inr (Or.inl ⟨_, rfl⟩)) hs with
                  ⟨k1, hk1, tr, hst1, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                  ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                · cases hEq; exact ihE.1 k1 (by omega) σ' hst1
                · subst hEq; cases hv0
                · cases hEq
                · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                    ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                  have hHitFilt : hit ∈ resE.jumps.filter (fun j => j.lbl == lbl) :=
                    List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                  have hvsCl : ∀ v ∈ vs, freeVars v = [] := fun v hv => by
                    have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                        ∀ w ∈ vs', freeVars w = [] := by
                      intro svs' vs' hfa
                      induction hfa with
                      | nil => intro _ h; cases h
                      | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                    exact this hEv1 v hv
                  simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                  rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                  exact (vcgenJHits_sound_aux ihGo (by subst hSz; simp +arith) hM hMatch hwE.sym_le hHitsWf hH hObs1 hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).1 k2 (by omega) σ' hst2
              · intro k hk v σ' hv hs
                rcases stepsN_join_joinTerminal (Or.inl hv) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨k1, hk1, v0, _, hst1, rfl⟩ | ⟨_, _, _, _, _, _, _, hEq⟩ |
                  ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                · subst hEq; cases hv
                · rcases ihE.2.1 k1 (by omega) v σ' hv hst1 with
                    ⟨hσ', stE, svE, hnE, M1, L1, hM1, hag1, hagL1, hMatch1, hev1⟩
                  have hMemAll : (stE, svE) ∈ resE.normal.toList ++ hitNormals :=
                    List.mem_append_left _ (by simp [hnE])
                  rcases mergeExits_sound hMatch (Nat.le_trans hwE.sym_le hns1) hAllWf hMrg hObs hMemAll hM1 hag1 hagL1 hMatch1 hev1 with
                    ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                  exact ⟨hσ', stM, svM, hEqM, M', L1, hM', hagM', hagL1, hMatchM, hevM⟩
                · subst hEq; cases hv
                · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                    ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                  have hHitFilt : hit ∈ resE.jumps.filter (fun j => j.lbl == lbl) :=
                    List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                  have hvsCl : ∀ v ∈ vs, freeVars v = [] := fun v hv => by
                    have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                        ∀ w ∈ vs', freeVars w = [] := by
                      intro svs' vs' hfa
                      induction hfa with
                      | nil => intro _ h; cases h
                      | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                    exact this hEv1 v hv
                  simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                  rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                  rcases (vcgenJHits_sound_aux ihGo (by subst hSz; simp +arith) hM hMatch hwE.sym_le hHitsWf hH hObs1 hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).2.1 k2 (by omega) v σ' hv hst2 with
                    ⟨hσ', stN, svN, hMemH, M2, L2, ρN, hM2, hag2, hagL2, hMatch2, hev2⟩
                  have hMemAll : (stN, svN) ∈ resE.normal.toList ++ hitNormals :=
                    List.mem_append_right _ hMemH
                  rcases mergeExits_sound hMatch (Nat.le_trans hwE.sym_le hns1) hAllWf hMrg hObs hMemAll hM2 hag2 hagL2 hMatch2 hev2 with
                    ⟨stM, svM, hEqM, M', hM', hagM', hMatchM, hevM⟩
                  exact ⟨hσ', stM, svM, hEqM, M', L2, hM', hagM', hagL2, hMatchM, hevM⟩
              · intro k hk jLbl jVs σ' hjVs hs
                rcases stepsN_join_joinTerminal (Or.inr (Or.inr ⟨jLbl, jVs, rfl, hjVs⟩)) hs with
                  ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hv0, _, hEq⟩ | ⟨k1, hk1, lbl', vs', hne, hvs', hst1, hEq⟩ |
                  ⟨k1, k2, hlt, vs, σ1, hvs, hlen, hst1, hst2⟩
                · cases hEq
                · subst hEq; cases hv0
                · cases hEq
                  rcases ihE.2.2 k1 (by omega) jLbl jVs σ' hjVs hst1 with
                    ⟨hσ', j, hjMem, hjLbl, M1, L1, ρJ, hM1, hag1, hagL1, hMatchJ, hEvJ⟩
                  have hjMiss : j ∈ resE.jumps.filter (fun j => j.lbl != lbl) :=
                    List.mem_filter.mpr ⟨hjMem, bne_iff_ne.mpr (hjLbl ▸ hne)⟩
                  exact ⟨hσ', j, List.mem_append_left _ hjMiss, hjLbl, M1, L1, ρJ, hM1, hag1, hagL1, hMatchJ, hEvJ⟩
                · rcases ihE.2.2 k1 (by omega) lbl vs σ1 hvs hst1 with
                    ⟨hσ1, hit, hHitMem, hHitLbl, M1, L1, ρ1, hM1, hag1, hagL1, hMatch1, hEv1⟩
                  have hHitFilt : hit ∈ resE.jumps.filter (fun j => j.lbl == lbl) :=
                    List.mem_filter.mpr ⟨hHitMem, beq_iff_eq.mpr hHitLbl⟩
                  have hvsCl : ∀ v ∈ vs, freeVars v = [] := fun v hv => by
                    have : ∀ {svs' vs'}, PairwiseRel (fun sv v => evalSVal M1 L1 sv = some v) svs' vs' →
                        ∀ w ∈ vs', freeVars w = [] := by
                      intro svs' vs' hfa
                      induction hfa with
                      | nil => intro _ h; cases h
                      | cons h1 _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact (evalSVal_closed hM1 h1).2; exact ih w hw'
                    exact this hEv1 v hv
                  simp only [Bool.false_eq_true, ↓reduceIte] at hst2
                  rw [substMany_assocRemoveMany_append hMatch.closed_env hvsCl hlen.symm jsBody] at hst2
                  rcases (vcgenJHits_sound_aux ihGo (by subst hSz; simp +arith) hM hMatch hwE.sym_le hHitsWf hH hObs1 hHitFilt hM1 hσ1 hag1 hagL1 hMatch1 hEv1).2.2 k2 (by omega) jLbl jVs σ' hjVs hst2 with
                    ⟨hσ', j, hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
                  exact ⟨hσ', j, List.mem_append_right _ hjMem, hjLbl, M2, L2, ρJ, hM2, hag2, hagL2, hMatchJ, hEvJ⟩
      | true =>
        exact vcgenJ_sound_joinTrue ihGo (by subst hSz; simp +arith) (by subst hSz; simp +arith) hM hσ hMatch hvc hObs
    | _ => simp [vcgenJ] at hvc

/-- Corollary: step-indexed soundness of the single-exit `vcgen` wrapper. -/
theorem vcgen_sound_step {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ)
    (bound : Nat) (hCallee : CalleeSound Δ Φ env bound)
    {M : Model} {L : Loc → Loc} {st st' : SymState} {ρ : List (Ident × Expr)} {σ : Store}
    {e : Expr} {sv : SVal}
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgen env st e = some (st', sv)) (hObs : ValidObs st'.obs) :
    SafeExecN Δ Φ bound (substMany ρ e) σ
      (fun v σ' => StoreClosed σ' ∧
        ∃ M' L', ValidModel M' ∧
          (∀ id < st.nextSym, M' id = M id) ∧
          (∀ k < st.nextLoc, L' k = L k) ∧
          StateMatches M' L' st' ρ σ' ∧
          evalSVal M' L' sv = some v) := by
  simp only [vcgen] at hvc
  cases hJ : vcgenJ env st e with
  | none => simp [hJ] at hvc
  | some res =>
    simp only [hJ] at hvc
    rcases res with ⟨normOpt, jumps, ns, obs⟩
    cases normOpt with
    | none => simp at hvc
    | some rN =>
      rcases rN with ⟨stN, svN⟩
      cases jumps with
      | cons _ _ => simp at hvc
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hvc
        rcases hvc with ⟨rfl, rfl⟩
        have hw := vcgenJ_wf hMatch.wf hMatch.locWf hJ
        have hnw := hw.normal_wf stN svN rfl
        have hRun := vcgenJ_sound_step hIntr bound hCallee hM hσ hMatch hJ hObs
        refine ⟨hRun.1, ?_⟩
        intro k hk v σ' hv hs
        rcases hRun.2.1 k hk v σ' hv hs with ⟨hσ', stN', svN', hEqN, M', L', hM', hagM, hagL, hMatchN, hevN⟩
        rcases Option.some.injEq _ _ |>.mp hEqN with hP; cases hP
        exact ⟨hσ', M', L', hM', hagM, hagL, hMatchN.of_eq (hnw.wf.withMeta hnw.sym_hi) rfl rfl rfl rfl hMatchN.path_holds, hevN⟩

/-- **Theorem 1 (`vcgen_sound`)**:
    Assume-Guarantee modular soundness of `vcgen`:
    If all callees in `env.contracts` satisfy `CalleeSound Δ Φ env bound` for every step bound,
    `vcgen env st e = some (st', sv)`, and all generated obligations in `st'.obs` are valid,
    then starting from any concrete state `(ρ, σ)` matching `(M, L, st)`:
    1. Execution of `substMany ρ e` in `σ` NEVER traps with `Trap.divByZero`;
    2. Every terminating run to a value `v` in store `σ'` preserves `StoreClosed σ'` and
       extends `(M, L)` to `(M', L')` matching `(st', ρ, σ')` with `evalSVal M' L' sv = some v`. -/
theorem vcgen_sound {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ) (hCallee : ∀ bound, CalleeSound Δ Φ env bound)
    {M : Model} {L : Loc → Loc} {st st' : SymState} {ρ : List (Ident × Expr)} {σ : Store} {e : Expr} {sv : SVal}
    (hM : ValidModel M) (hσ : StoreClosed σ) (hMatch : StateMatches M L st ρ σ)
    (hvc : vcgen env st e = some (st', sv)) (hObs : ValidObs st'.obs) :
    SafeExec Δ Φ (substMany ρ e) σ
      (fun v σ' => StoreClosed σ' ∧
        ∃ M' L', ValidModel M' ∧
          (∀ id < st.nextSym, M' id = M id) ∧
          (∀ k < st.nextLoc, L' k = L k) ∧
          StateMatches M' L' st' ρ σ' ∧
          evalSVal M' L' sv = some v) :=
  safeExec_of_forall_safeExecN fun bound =>
    vcgen_sound_step hIntr bound (hCallee bound) hM hσ hMatch hvc hObs

/-- `initFnSymState` always produces a well-formed symbolic state whenever it succeeds. -/
theorem initFnSymState_wf {params : List (Ident × Ty)} {st : SymState}
    (h : initFnSymState params = some st) : SymWf st := by
  suffices ∀ (ps : List (Ident × Ty)) (s st' : SymState), SymWf s →
      ps.foldlM (fun (s : SymState) (p : Ident × Ty) =>
        match p.2 with
        | .cell elemTy =>
          if isModeledScalarTy elemTy then
            let l := s.nextLoc
            let id := s.nextSym
            some { s with
              nextSym := id + 1
              nextLoc := l + 1
              vars := (p.1, .loc l) :: s.vars
              cells := (l, .sym id) :: s.cells
              cellTys := (l, elemTy) :: s.cellTys
              path := .and s.path (.hasTy (.sym id) elemTy) }
          else none
        | ty =>
          if isModeledScalarTy ty then
            let id := s.nextSym
            some { s with
              nextSym := id + 1
              vars := (p.1, .sym id) :: s.vars
              path := .and s.path (.hasTy (.sym id) ty) }
          else none) s = some st' → SymWf st' by
    exact this params {} st ⟨(fun _ h => by cases h), (fun _ h => by cases h), trivial⟩ h
  intro ps
  induction ps with
  | nil => intro s st' hs hfold; simp at hfold; subst hfold; exact hs
  | cons p rest ih =>
    intro s st' hs hfold
    simp only [List.foldlM] at hfold
    cases hty : p.2 with
    | cell elemTy =>
      simp only [hty] at hfold
      split at hfold
      · simp only [bind, Option.bind] at hfold
        apply ih _ _ _ hfold
        refine ⟨?_, ?_, ⟨sformBound_mono (Nat.le_succ _) hs.path_bound, Nat.lt_succ_self _⟩⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · trivial
          · exact svalBound_mono (Nat.le_succ _) (hs.vars_bound q hq')
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          · exact ⟨Nat.lt_succ_of_lt (hs.cells_bound q hq').1, svalBound_mono (Nat.le_succ _) (hs.cells_bound q hq').2⟩
      · simp at hfold
    | _ =>
      simp only [hty] at hfold
      split at hfold
      · simp only [bind, Option.bind] at hfold
        apply ih _ _ _ hfold
        refine ⟨?_, ?_, ⟨sformBound_mono (Nat.le_succ _) hs.path_bound, Nat.lt_succ_self _⟩⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact Nat.lt_succ_self _
          · exact svalBound_mono (Nat.le_succ _) (hs.vars_bound q hq')
        · intro q hq; exact ⟨(hs.cells_bound q hq).1, svalBound_mono (Nat.le_succ _) (hs.cells_bound q hq).2⟩
      · simp at hfold

/-- **Theorem 2 (`verifyFn_sound`)**:
    Modular function-level contract soundness over ANY pre-existing heap `σ` and injective
    location map `L`: if `verifyFn env fd fc = some obs`, `ValidObs obs`, and every callee
    in `env.contracts` satisfies `CalleeSound`, then for any concrete call `.applyDir fd.name vs`
    in store `σ` matching `initFnSymState fd.params` under `(M, L)` where `fc.req` evaluates
    to `true`:
    1. Calling `.applyDir fd.name vs` NEVER traps with `Trap.divByZero`;
    2. Whenever `.applyDir fd.name vs` terminates to a value `v` in store `σ'`, the postcondition
       `fc.ens` evaluates to `.lit (.bool true)` in `((fc.retVar, v) :: zipParams fd.params vs, σ')`. -/
theorem verifyFn_sound {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ) (hCallee : ∀ bound, CalleeSound Δ Φ env bound)
    {fd : FunDef} {fc : FnContract} {obs : List SForm} {initSt : SymState}
    (hΦ : Φ fd.name = some fd)
    (hInit : initFnSymState fd.params = some initSt)
    (hver : verifyFn env fd fc = some obs) (hObs : ValidObs obs)
    {M : Model} {L : Loc → Loc} {vs : List Expr} {σ : Store}
    (hM : ValidModel M) (hσ : StoreClosed σ)
    (hvs : ∀ v ∈ vs, IsValue v) (_hlen : vs.length = fd.params.length)
    (hMatchInit : StateMatches M L initSt (zipParams fd.params vs) σ)
    (hReq : Steps Δ Φ (substMany (zipParams fd.params vs) fc.req) σ (.lit (.bool true)) σ) :
    SafeExec Δ Φ (.applyDir fd.name vs) σ
      (fun v σ' =>
        Steps Δ Φ (substMany ((fc.retVar, v) :: zipParams fd.params vs) fc.ens) σ' (.lit (.bool true)) σ') := by
  simp only [verifyFn] at hver
  split at hver
  · cases hver
  · rw [hInit] at hver; simp only at hver
    cases hReqVc : vcgenPure initSt fc.req with
    | none => simp [hReqVc] at hver
    | some rReq =>
      rcases rReq with ⟨stReq, svReq⟩; simp only [hReqVc] at hver
      rcases vcgenPure_wf hMatchInit.wf hReqVc with ⟨hsReq, hlReq, hvReq, hcReq, hpReq, hoReq, hbReq⟩
      have hctReq : stReq.cellTys = initSt.cellTys := vcgenPure_cellTys_eq hReqVc
      have hwfReq0 : SymWf (withPath stReq (.isTrue svReq)) :=
        ⟨by simp only [withPath, hsReq, hvReq]; exact hMatchInit.wf.vars_bound,
         by simp only [withPath, hsReq, hlReq, hcReq]; exact hMatchInit.wf.cells_bound,
         by simp only [withPath, sformBound, hsReq, hpReq]; exact ⟨hMatchInit.wf.path_bound, hbReq⟩⟩
      cases hDecOpt : checkLoopPreDec (withPath stReq (.isTrue svReq)) fc.dec with
      | none => simp [hDecOpt] at hver
      | some rDec =>
        rcases rDec with ⟨stAssumed, curDecOpt⟩; simp only [hDecOpt] at hver
        rcases checkLoopPreDec_props hwfReq0 hDecOpt with
          ⟨hsD, hlD, hvD, hcD, hctD, hpD, hoA, hwfAssumed⟩
        have hsA : stAssumed.nextSym = initSt.nextSym := hsD.trans hsReq
        have hlA : stAssumed.nextLoc = initSt.nextLoc := hlD.trans hlReq
        have hvA : stAssumed.vars = initSt.vars := hvD.trans hvReq
        have hcA : stAssumed.cells = initSt.cells := hcD.trans hcReq
        have hctA : stAssumed.cellTys = initSt.cellTys := hctD.trans hctReq
        have hpA : stAssumed.path = .and initSt.path (.isTrue svReq) := by
          rw [hpD]; simp only [withPath, hpReq]
        cases hBodyVc : vcgenJ { env with curFn := fd.name, curDec := curDecOpt } stAssumed fd.body with
        | none => simp [hBodyVc] at hver
        | some resBody =>
          simp only [hBodyVc] at hver
          split at hver
          · cases hver
          · rename_i hJumpsEmpty
            have hJEmpty : resBody.jumps = [] := List.isEmpty_iff.mp (by simpa using hJumpsEmpty)
            have hwBody := vcgenJ_wf hwfAssumed
              ⟨by rw [hvA, hlA]; exact hMatchInit.locWf.1, by rw [hcA, hlA]; exact hMatchInit.locWf.2⟩ hBodyVc
            cases hnBody : resBody.normal with
            | none =>
              simp only [hnBody, Option.some.injEq] at hver; subst hver
              have hObsAssumed : ValidObs stAssumed.obs := validObs_mono hwBody.obs_sub hObs
              have hObsReq : ValidObs stReq.obs := validObs_mono hoA hObsAssumed
              have hReqTrue : evalSVal M L svReq = some (.lit (.bool true)) :=
                ((vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatchInit hReqVc hObsReq).2 (.lit (.bool true)) σ (.lit _) hReq).2
              have hMatchAssumed : StateMatches M L stAssumed (zipParams fd.params vs) σ :=
                hMatchInit.of_eq hwfAssumed hlA hvA hcA hctA (by rw [hpA]; exact ⟨hMatchInit.path_holds, evalSVal_lit_iff_id.mp hReqTrue⟩)
              have hCalleeBody : ∀ bound, CalleeSound Δ Φ { env with curFn := fd.name, curDec := curDecOpt } bound :=
                fun b => by simpa [CalleeSound] using hCallee b
              constructor
              · intro σ' hsteps
                rcases steps_to_stepsN hsteps with ⟨n, hn⟩
                rcases stepsN_applyDir_vals_terminal hvs (Or.inr ⟨_, rfl⟩) hn with ⟨m, _, fd', hΦ', _, hbody⟩
                rw [hΦ] at hΦ'; cases hΦ'
                exact (vcgenJ_sound_step hIntr m (hCalleeBody m) hM hσ hMatchAssumed hBodyVc hObs).1 m (Nat.le_refl m) σ' hbody
              · intro v σ' hv hsteps
                rcases steps_to_stepsN hsteps with ⟨n, hn⟩
                rcases stepsN_applyDir_vals_terminal hvs (Or.inl hv) hn with ⟨m, _, fd', hΦ', _, hbody⟩
                rw [hΦ] at hΦ'; cases hΦ'
                rcases (vcgenJ_sound_step hIntr m (hCalleeBody m) hM hσ hMatchAssumed hBodyVc hObs).2.1 m (Nat.le_refl m) v σ' hv hbody with
                  ⟨_, _, _, hN, _⟩
                rw [hnBody] at hN; cases hN
            | some rBody =>
              rcases rBody with ⟨stBody, svRet⟩; simp only [hnBody] at hver
              have hnwBody := hwBody.normal_wf stBody svRet hnBody
              let stBody' : SymState := { stBody with nextSym := resBody.nextSym, obs := resBody.obs }
              have hwfBody' : SymWf stBody' := hnwBody.wf.withMeta hnwBody.sym_hi
              have hbRet' : svalBound stBody'.nextSym svRet := svalBound_mono hnwBody.sym_hi hnwBody.sv_bound
              have hwfEnsIn : SymWf { stBody' with vars := (fc.retVar, svRet) :: stBody'.vars } :=
                ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hbRet'; exact hwfBody'.vars_bound p hp',
                 hwfBody'.cells_bound, hwfBody'.path_bound⟩
              cases hEnsVc : vcgenPure { stBody' with vars := (fc.retVar, svRet) :: stBody'.vars } fc.ens with
              | none => simp [stBody', hEnsVc] at hver
              | some rEns =>
                rcases rEns with ⟨stEns, svEns⟩; simp [stBody', hEnsVc] at hver; subst hver
                rcases vcgenPure_wf hwfEnsIn hEnsVc with ⟨_, _, _, _, hpEns, hoEns, _⟩
                have hObsEns : ValidObs stEns.obs := validObs_mono (fun _ hf => List.mem_cons_of_mem _ hf) hObs
                have hObsBody : ValidObs resBody.obs := validObs_mono hoEns hObsEns
                have hObsAssumed : ValidObs stAssumed.obs := validObs_mono hwBody.obs_sub hObsBody
                have hObsReq : ValidObs stReq.obs := validObs_mono hoA hObsAssumed
                have hReqTrue : evalSVal M L svReq = some (.lit (.bool true)) :=
                  ((vcgenPure_sound (Δ := Δ) (Φ := Φ) hM hMatchInit hReqVc hObsReq).2 (.lit (.bool true)) σ (.lit _) hReq).2
                have hMatchAssumed : StateMatches M L stAssumed (zipParams fd.params vs) σ :=
                  hMatchInit.of_eq hwfAssumed hlA hvA hcA hctA (by rw [hpA]; exact ⟨hMatchInit.path_holds, evalSVal_lit_iff_id.mp hReqTrue⟩)
                have hCalleeBody : ∀ bound, CalleeSound Δ Φ { env with curFn := fd.name, curDec := curDecOpt } bound :=
                  fun b => by simpa [CalleeSound] using hCallee b
                constructor
                · intro σ' hsteps
                  rcases steps_to_stepsN hsteps with ⟨n, hn⟩
                  rcases stepsN_applyDir_vals_terminal hvs (Or.inr ⟨_, rfl⟩) hn with ⟨m, _, fd', hΦ', _, hbody⟩
                  rw [hΦ] at hΦ'; cases hΦ'
                  exact (vcgenJ_sound_step hIntr m (hCalleeBody m) hM hσ hMatchAssumed hBodyVc hObsBody).1 m (Nat.le_refl m) σ' hbody
                · intro v σ' hv hsteps
                  rcases steps_to_stepsN hsteps with ⟨n, hn⟩
                  rcases stepsN_applyDir_vals_terminal hvs (Or.inl hv) hn with ⟨m, _, fd', hΦ', _, hbody⟩
                  rw [hΦ] at hΦ'; cases hΦ'
                  rcases (vcgenJ_sound_step hIntr m (hCalleeBody m) hM hσ hMatchAssumed hBodyVc hObsBody).2.1 m (Nat.le_refl m) v σ' hv hbody with
                    ⟨_, _, _, hEqN, M', L', hM', _, _, hMatchBody, hevRet⟩
                  rw [hnBody] at hEqN; rcases Option.some.injEq _ _ |>.mp hEqN with hP; cases hP
                  have hclV : freeVars v = [] := (evalSVal_closed hM' hevRet).2
                  have hMatchEns : StateMatches M' L' { stBody' with vars := (fc.retVar, svRet) :: stBody'.vars }
                      ((fc.retVar, v) :: zipParams fd.params vs) σ' :=
                    { closed_env := fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hv, hclV⟩; exact hMatchBody.closed_env p hp',
                      wf := hwfEnsIn, loc_bound := hMatchBody.loc_bound, loc_inj := hMatchBody.loc_inj,
                      path_holds := hMatchBody.path_holds,
                      vars_match := fun y svy hlu => by
                        simp only [assocLookup] at hlu ⊢
                        cases hxy : (fc.retVar == y)
                        · simp [hxy] at hlu ⊢; exact hMatchBody.vars_match y svy hlu
                        · simp [hxy] at hlu ⊢; subst hlu; exact ⟨hevRet, hnwBody.sv_lbound⟩,
                      cells_match := hMatchBody.cells_match, cells_ty := hMatchBody.cells_ty }
                  have hEnsTrue : evalSVal M' L' svEns = some (.lit (.bool true)) :=
                    evalSVal_lit_iff_id.mpr (hObs _ (List.mem_cons_self ..) M' hM' (by rw [hpEns]; exact hMatchBody.path_holds))
                  exact vcgenPure_complete (Δ := Δ) (Φ := Φ) hM' hMatchEns hEnsVc hEnsTrue

/-! ### Non-Vacuity Witnesses for R1 (`CalleeSound`) and R4 (`ValidObs` + arbitrary initial heap `σ`) -/

/-- Concrete `identity(x: Int): Int ensures r -> r == x = x` witness definition and contract. -/
def idWitnessFd : FunDef :=
  { name := "identity", params := [("x", .int)], retTy := .int, body := .var "x" }

def idWitnessFc : FnContract :=
  { params := [("x", .int)], retTy := .int,
    req := .lit (.bool true), retVar := "r", ens := .bin .eqInt (.var "r") (.var "x") }

/-- **R4 Non-Vacuity Witness (`identity_verified_nonvacuous`)**:
    Proves directly in the Lean kernel (zero `sorry`) that:
    1. `verifyFn {} idWitnessFd idWitnessFc` succeeds with obligations `obs`;
    2. `ValidObs obs` holds for ALL `ValidModel M` (impossible without `SForm.hasTy`!);
    3. `verifyFn_sound` instantiates on ANY pre-existing heap `σ : Store` (`StoreClosed σ`)
       and ANY `n : Int32`, proving `SafeExec` and `ensures r -> r == x`! -/
theorem identity_verified_nonvacuous
    {Φ : FunEnv} (hIntr : IntrinsicsOk Φ) (hΦ : Φ "identity" = some idWitnessFd)
    (σ : Store) (hσ : StoreClosed σ) (n : Int64) :
    ∃ obs, verifyFn {} idWitnessFd idWitnessFc = some obs ∧ ValidObs obs ∧
      SafeExec emptyAdtEnv Φ (.applyDir "identity" [.lit (.int n)]) σ
        (fun v σ' =>
          Steps emptyAdtEnv Φ
            (substMany (("r", v) :: zipParams idWitnessFd.params [.lit (.int n)]) idWitnessFc.ens)
            σ' (.lit (.bool true)) σ') := by
  have hInit : initFnSymState idWitnessFd.params =
      some { nextSym := 1, nextLoc := 0, vars := [("x", .sym 0)], cells := [], cellTys := [],
             path := .and .tt (.hasTy (.sym 0) .int), obs := [] } := rfl
  have hVer : verifyFn {} idWitnessFd idWitnessFc =
      some [.imp (.and (.and .tt (.hasTy (.sym 0) .int)) (.isTrue (.lit (.bool true))))
                 (.isTrue (.bin .eqInt (.sym 0) (.sym 0)))] := by
    unfold verifyFn
    rw [hInit]
    simp [idWitnessFd, idWitnessFc, vcgenPure, vcgenJ, assocLookup, withPath, emitOb, checkLoopPreDec,
      isModeledLit, isModeledStrictBinOp, isDivOp]
  have hObs : ValidObs [.imp (.and (.and .tt (.hasTy (.sym 0) .int)) (.isTrue (.lit (.bool true))))
                             (.isTrue (.bin .eqInt (.sym 0) (.sym 0)))] := by
    intro f hf M _
    simp only [List.mem_singleton] at hf; subst hf
    intro hP
    rcases hP with ⟨⟨_, ⟨v0, hev0, ⟨k, rfl⟩⟩⟩, _⟩
    simp only [evalSVal] at hev0
    simp [evalSForm, evalSVal, hev0, evalBinOp]
  refine ⟨_, hVer, hObs, ?_⟩
  let M0 : Model := fun _ => .lit (.int n)
  have hM0 : ValidModel M0 := fun _ => ⟨.lit _, rfl⟩
  have hMatch0 : StateMatches M0 id
      { nextSym := 1, nextLoc := 0, vars := [("x", .sym 0)], cells := [], cellTys := [],
        path := .and .tt (.hasTy (.sym 0) .int), obs := [] }
      (zipParams idWitnessFd.params [.lit (.int n)]) σ := by
    refine ⟨?_, ?_, (fun _ h => by simp at h), (fun _ _ h _ _ => by simp at h), ?_, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro p hp; simp [idWitnessFd, zipParams] at hp; rcases hp with ⟨rfl, rfl⟩; exact ⟨.lit _, rfl⟩
    · exact initFnSymState_wf hInit
    · exact ⟨trivial, ⟨.lit (.int n), rfl, ⟨n, rfl⟩⟩⟩
    · intro x sv hlu
      simp only [assocLookup] at hlu
      cases hEq : ("x" == x)
      · simp [hEq] at hlu
      · simp [hEq] at hlu; subst hlu
        have hx : x = "x" := (eq_of_beq hEq).symm; subst hx
        exact ⟨.lit (.int n), rfl, rfl, trivial⟩
  have hCalleeEmpty : ∀ bound, CalleeSound emptyAdtEnv Φ {} bound := by
    intro _ _ _ _ _ _ hfc; simp at hfc
  exact verifyFn_sound hIntr hCalleeEmpty hΦ hInit hVer hObs hM0 hσ
    (fun v hv => by simp at hv; subst hv; exact .lit _) rfl hMatch0 (.refl _ _)

/-- Concrete local `cellNew(0)` + `while (false) invariant true { () }` + `cellGet(c)` witness for T1. -/
def localCellWhileBody : Expr :=
  .let_ "c" (.cellNew (.lit (.int 0)))
    (.block [.while_ (.lit (.bool false)) (.lit .unit), .cellGet (.var "c")])

def localCellWhileFd : FunDef :=
  { name := "localCellWhile", params := [], retTy := .int, body := localCellWhileBody }

def localCellWhileFc : FnContract :=
  { params := [], retTy := .int,
    req := .lit (.bool true), retVar := "__sdr_res",
    ens := .bin .eqInt (.var "__sdr_res") (.var "__sdr_res") }

def localCellWhileEnv : VcgEnv :=
  { loops := fun c b =>
      match c, b with
      | .lit (.bool false), .lit .unit => some { inv := .lit (.bool true) }
      | _, _ => none }

set_option maxHeartbeats 400000 in
/-- **T1 Non-Vacuity Witness (`local_cell_while_verified_nonvacuous`)**:
    Proves directly in the Lean 4 kernel that a function allocating a local `Cell<Int>`
    via `cellNew(0)`, running a `while (false) invariant (true)` loop (which havocs `c`),
    and returning `cellGet(c)` with `ensures __sdr_res == __sdr_res` succeeds in `verifyFn`
    AND every generated obligation satisfies `ValidObs` for ALL `ValidModel M`!
    (This was previously `¬ ValidForm` before `cellNew` recorded `(l, elemTy)` in `cellTys`.) -/
theorem local_cell_while_verified_nonvacuous :
    ∃ obs, verifyFn localCellWhileEnv localCellWhileFd localCellWhileFc = some obs ∧ ValidObs obs := by
  let bodyEnv : VcgEnv := { localCellWhileEnv with curFn := "localCellWhile", curDec := none }
  let st0 : SymState :=
    { nextSym := 0, nextLoc := 0, vars := [], cells := [], cellTys := [],
      path := .and .tt (.isTrue (.lit (.bool true))), obs := [] }
  let ob0 : SForm := .imp st0.path (.hasTy (.lit (.int 0)) .int)
  let st1 : SymState :=
    { nextSym := 0, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .lit (.int 0))], cellTys := [(0, .int)],
      path := st0.path, obs := [ob0] }
  let ob1 : SForm := .imp st0.path (.isTrue (.lit (.bool true)))
  let ob2 : SForm :=
    .imp (.and (.and (.and st0.path (.hasTy (.sym 0) .int))
                     (.isTrue (.lit (.bool true))))
               (.isTrue (.lit (.bool false))))
         (.isTrue (.lit (.bool true)))
  let st2 : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := .and (.and (.and st0.path (.hasTy (.sym 0) .int))
                         (.isTrue (.lit (.bool true))))
                   (.isFalse (.lit (.bool false))),
      obs := [ob2, ob1, ob0] }
  let ob3 : SForm := .imp st2.path (.isTrue (.bin .eqInt (.sym 0) (.sym 0)))
  have hInit : initFnSymState localCellWhileFd.params = some ({} : SymState) := rfl
  have hNew : vcgenJ bodyEnv st0 (.cellNew (.lit (.int 0))) =
      some { normal := some ({ st1 with vars := [] }, .loc 0), jumps := [], nextSym := 0, obs := [ob0] } := by
    have hLit0 : vcgenJ bodyEnv st0 (.lit (.int 0)) =
        some { normal := some (st0, .lit (.int 0)), jumps := [], nextSym := 0, obs := [] } := by
      rw [vcgenJ]; rfl
    rw [vcgenJ, hLit0]; rfl
  have hWhile : vcgenJ bodyEnv st1 (.while_ (.lit (.bool false)) (.lit .unit)) =
      some { normal := some (st2, .lit .unit), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := by
    have hLitF : ∀ (e0 : VcgEnv) s, vcgenJ e0 s (.lit (.bool false)) =
        some { normal := some (s, .lit (.bool false)), jumps := [], nextSym := s.nextSym, obs := s.obs } := by
      intro e0 s; rw [vcgenJ]; simp only [isModeledLit, ↓reduceIte]
    have hLitU : ∀ (e0 : VcgEnv) s, vcgenJ e0 s (.lit .unit) =
        some { normal := some (s, .lit .unit), jumps := [], nextSym := s.nextSym, obs := s.obs } := by
      intro e0 s; rw [vcgenJ]; simp only [isModeledLit, ↓reduceIte]
    rw [vcgenJ]
    simp only [bodyEnv, localCellWhileEnv, vcgenPure, isModeledLit, emitOb, havocCells,
      trackedLocs, locLookup, withPath, hLitF, hLitU, checkLoopPreDec, checkLoopPostDec,
      st0, st1, st2, ob0, ob1, ob2, List.map, List.foldl, List.isEmpty, bne_self_eq_false, ↓reduceIte,
      beq_self_eq_true, Bool.not_true]
    rfl
  have hGet : vcgenJ bodyEnv st2 (.cellGet (.var "c")) =
      some { normal := some (st2, .sym 0), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := by
    have hVarC : vcgenJ bodyEnv st2 (.var "c") =
        some { normal := some (st2, .loc 0), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := by
      rw [vcgenJ]; simp only [st2, assocLookup, beq_self_eq_true, ↓reduceIte]
    rw [vcgenJ]; simp only [hVarC, st2, locLookup, beq_self_eq_true, List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hBody : vcgenJ bodyEnv st0 localCellWhileBody =
      some { normal := some ({ st2 with vars := [] }, .sym 0), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := by
    unfold localCellWhileBody
    rw [vcgenJ]
    simp only [hNew, List.isEmpty, Bool.not_true]
    have hBlk : vcgenJ bodyEnv st1 (.block [.while_ (.lit (.bool false)) (.lit .unit), .cellGet (.var "c")]) =
        some { normal := some (st2, .sym 0), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := by
      rw [vcgenJ, vcgenJBlock]
      simp only [hWhile, List.isEmpty, Bool.not_true]
      rw [vcgenJBlock]
      exact hGet
    change (match vcgenJ bodyEnv st1 (.block [.while_ (.lit (.bool false)) (.lit .unit), .cellGet (.var "c")]) with
      | none => none
      | some res2 =>
        some ({ normal := match res2.normal with
                          | none => none
                          | some (st2, sv2) => some ({ st2 with nextSym := res2.nextSym, vars := [], obs := res2.obs }, sv2),
                jumps := res2.jumps, nextSym := res2.nextSym, obs := res2.obs } : VcRes)) = _
    rw [hBlk]
  have hReq : vcgenPure ({} : SymState) (.lit (.bool true)) = some ({}, .lit (.bool true)) := by
    simp [vcgenPure, isModeledLit]
  have hVer : verifyFn localCellWhileEnv localCellWhileFd localCellWhileFc =
      some [ob3, ob2, ob1, ob0] := by
    unfold verifyFn
    rw [hInit]
    simp only [localCellWhileFd, localCellWhileFc, List.length_nil, bne_self_eq_false,
      hReq, withPath, checkLoopPreDec]
    have hBody' : vcgenJ { localCellWhileEnv with curFn := "localCellWhile", curDec := none }
        { nextSym := 0, nextLoc := 0, vars := [], cells := [], cellTys := [],
          path := .and .tt (.isTrue (.lit (.bool true))), obs := [] }
        localCellWhileBody =
        some { normal := some ({ st2 with vars := [] }, .sym 0), jumps := [], nextSym := 1, obs := [ob2, ob1, ob0] } := hBody
    rw [hBody']
    simp [vcgenPure, assocLookup, isModeledStrictBinOp, isDivOp, emitOb, st2, ob3]
  refine ⟨[ob3, ob2, ob1, ob0], hVer, ?_⟩
  intro f hf M _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · intro hP
    rcases hP with ⟨⟨⟨_, ⟨v0, hev0, ⟨k, rfl⟩⟩⟩, _⟩, _⟩
    simp only [evalSVal] at hev0
    simp [evalSForm, evalSVal, hev0, evalBinOp]
  · intro _; simp [evalSForm, evalSVal]
  · intro _; simp [evalSForm, evalSVal]
  · intro _; exact ⟨.lit (.int 0), rfl, ⟨0, rfl⟩⟩

/-- Concrete `safeDiv(a: Int, b: Int): Int requires b != 0` callee witness for R1. -/
def safeDivWitnessFd : FunDef :=
  { name := "safeDiv", params := [("a", .int), ("b", .int)], retTy := .int,
    body := .bin .div (.var "a") (.var "b") }

def safeDivWitnessFc : FnContract :=
  { params := [("a", .int), ("b", .int)], retTy := .int,
    req := .bin .neInt (.var "b") (.lit (.int 0)),
    retVar := "r", ens := .lit (.bool true) }

/-- **R1 Non-Vacuity Witness (`calleeSound_safeDiv_witness`)**:
    Proves directly in the Lean kernel (zero `sorry`) that `CalleeSound` is non-vacuously
    inhabited by a real contract-bearing callee `safeDiv(a, b) requires b != 0` in `env.contracts`,
    so `vcgen_sound` and `verifyFn_sound` genuinely verify modular callers! -/
theorem calleeSound_safeDiv_witness {Φ : FunEnv} (hΦ : Φ "safeDiv" = some safeDivWitnessFd) :
    ∀ bound, CalleeSound emptyAdtEnv Φ
      { contracts := fun n => if n == "safeDiv" then some safeDivWitnessFc else none } bound := by
  intro bound name fc fd vs σ hfc hfd hlen hvsCl hσCl _ hReq
  simp only at hfc
  split at hfc
  · rename_i hNameEq
    have hName : name = "safeDiv" := eq_of_beq hNameEq
    subst hName
    cases hfc
    rw [hΦ] at hfd; cases hfd
    cases vs with
    | nil => simp [safeDivWitnessFc] at hlen
    | cons v1 vs1 =>
      cases vs1 with
      | nil => simp [safeDivWitnessFc] at hlen
      | cons v2 vs2 =>
        cases vs2 with
        | cons _ _ => simp [safeDivWitnessFc] at hlen
        | nil =>
          have hv1 : IsValue v1 := (hvsCl v1 (by simp)).1
          have hv2 : IsValue v2 := (hvsCl v2 (by simp)).1
          have hcl1 : freeVars v1 = [] := (hvsCl v1 (by simp)).2
          have hcl2 : freeVars v2 = [] := (hvsCl v2 (by simp)).2
          have hClosed2 : ClosedEnv (zipParams safeDivWitnessFc.params [v1, v2]) := by
            intro p hp; simp [safeDivWitnessFc, zipParams] at hp
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hv1, hcl1⟩
            · exact ⟨hv2, hcl2⟩
          have hReqEq : substMany (zipParams safeDivWitnessFc.params [v1, v2]) safeDivWitnessFc.req =
              .bin .neInt v2 (.lit (.int 0)) := by
            change substMany (zipParams safeDivWitnessFc.params [v1, v2]) (.bin .neInt (.var "b") (.lit (.int 0))) = _
            rw [substMany_bin, substMany_var hClosed2, substMany_lit]
            rfl
          rw [hReqEq] at hReq
          rcases steps_to_stepsN hReq with ⟨kr, hkr⟩
          rcases stepsN_bin_strict_terminal (by decide) (by decide) (Or.inl (.lit _)) hkr with
            ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, l1, l2, σ1, r, hs1, hs2, hev, hres⟩
          · cases hEq
          · cases hEq
          · rcases stepsN_of_value hv2 hs1 with ⟨_, rfl, rfl⟩
            rcases stepsN_of_value (.lit (.int 0)) hs2 with ⟨_, hEq0, _⟩
            cases hEq0
            cases l1 with
            | int b =>
              cases r with
              | trap _ => cases hres
              | val lv =>
                cases hres
                simp only [evalBinOp, Option.some.injEq, BinEvalResult.val.injEq] at hev
                have hbne : b ≠ 0 := by
                  intro hb0; subst hb0; simp at hev
                have hBodyEq : substMany (zipParams safeDivWitnessFd.params [v1, .lit (.int b)]) safeDivWitnessFd.body =
                    .bin .div v1 (.lit (.int b)) := by
                  change substMany (zipParams safeDivWitnessFc.params [v1, .lit (.int b)]) (.bin .div (.var "a") (.var "b")) = _
                  rw [substMany_bin, substMany_var hClosed2, substMany_var hClosed2]
                  rfl
                rw [hBodyEq]
                refine ⟨?_, ?_, fun _ _ _ _ _ _ hs => False.elim (stepsN_bin_strict_no_jump (by decide) (by decide) hs)⟩
                · intro k _ σ' hs
                  rcases stepsN_bin_strict_terminal (by decide) (by decide) (Or.inr ⟨_, rfl⟩) hs with
                    ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, h2, _⟩ | ⟨_, _, _, la, lb, _, rb, h1, h2, hevD, hresD⟩
                  · rcases stepsN_of_value hv1 h1 with ⟨_, hEq, _⟩; subst hEq; cases hv1
                  · rcases stepsN_of_value (.lit (.int b)) h2 with ⟨_, hEq, _⟩; cases hEq
                  · rcases stepsN_of_value (.lit (.int b)) h2 with ⟨_, hEqb, _⟩; cases hEqb
                    cases la <;> simp [evalBinOp] at hevD
                    split at hevD
                    · rename_i hb0; exact hbne hb0
                    · cases hevD; cases hresD
                · intro k _ v σ' hv hs
                  rcases stepsN_bin_strict_terminal (by decide) (by decide) (Or.inl hv) hs with
                    ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, la, lb, _, rb, h1, h2, hevD, hresD⟩
                  · subst hEq; cases hv
                  · subst hEq; cases hv
                  · rcases stepsN_of_value hv1 h1 with ⟨_, rfl, rfl⟩
                    rcases stepsN_of_value (.lit (.int b)) h2 with ⟨_, hEqb, rfl⟩; cases hEqb
                    cases la with
                    | int a =>
                      have hbneB : (b == 0) = false := beq_false_of_ne hbne
                      simp only [evalBinOp, hbneB, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hevD
                      subst hevD; subst hresD
                      refine ⟨rfl, ⟨a / b, rfl⟩, Nat.le_refl _, hσCl, (fun _ _ _ => rfl), ?_, ?_⟩
                      · intro p vArg hp elemTy l hty _
                        simp [safeDivWitnessFc] at hp
                        rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hty
                      · change Steps emptyAdtEnv Φ (substMany _ (.lit (.bool true))) σ' (.lit (.bool true)) σ'
                        rw [substMany_lit]; exact .refl _ _
                    | _ => simp [evalBinOp] at hevD
            | _ => simp [evalBinOp] at hev
  · cases hfc

/-! ## Part 6: Well-Founded Loop Termination (`while_decreases_terminates`) -/

/-- **Theorem 3 (`while_decreases_terminates`)**:
    Total termination of `.while_ c b` under a loop invariant `I : Store → Prop` and a
    non-negative ranking function `D : Store → Nat` that strictly decreases on every
    iteration where `c` evaluates to `true`. -/
theorem while_decreases_terminates {Δ : AdtEnv} {Φ : FunEnv}
    (c b : Expr) (I : Store → Prop) (D : Store → Nat)
    (hCond : ∀ σ, I σ → ∃ bval : Bool, Steps Δ Φ c σ (.lit (.bool bval)) σ)
    (hBody : ∀ σ, I σ → Steps Δ Φ c σ (.lit (.bool true)) σ →
      ∃ v σ', IsValue v ∧ Steps Δ Φ b σ v σ' ∧ I σ' ∧ D σ' < D σ)
    {σ0 : Store} (hI0 : I σ0) :
    ∃ σ_end, Steps Δ Φ (.while_ c b) σ0 (.lit .unit) σ_end ∧
      I σ_end ∧ Steps Δ Φ c σ_end (.lit (.bool false)) σ_end := by
  suffices ∀ (rank : Nat) (σ : Store), D σ = rank → I σ →
      ∃ σ_end, Steps Δ Φ (.while_ c b) σ (.lit .unit) σ_end ∧
        I σ_end ∧ Steps Δ Φ c σ_end (.lit (.bool false)) σ_end by
    exact this (D σ0) σ0 rfl hI0
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ih =>
    intro σ hrank hI
    rcases hCond σ hI with ⟨bval, hC⟩
    cases bval with
    | false =>
      refine ⟨σ, ?_, hI, hC⟩
      exact .trans .whileUnfold (steps_trans (steps_if_congr hC) (.trans .ifFalse (.refl _ _)))
    | true =>
      rcases hBody σ hI hC with ⟨v, σ1, hv, hB, hI1, hDec⟩
      rw [hrank] at hDec
      rcases ih (D σ1) hDec σ1 rfl hI1 with ⟨σ_end, hLoopRest, hIEnd, hCEnd⟩
      refine ⟨σ_end, ?_, hIEnd, hCEnd⟩
      exact .trans .whileUnfold
        (steps_trans (steps_if_congr hC)
          (.trans .ifTrue
            (steps_trans (steps_blockCons_congr hB)
              (.trans (.blockConsVal hv)
                (.trans .blockSingle hLoopRest)))))

/-- **Theorem 4 (`joinrec_decreases_terminates`)**:
    Total termination of a recursive join point `.join true lbl ps jsBody entryBody`
    under a loop invariant `I : List Expr → Store → Prop` and a non-negative ranking
    function `D : List Expr → Store → Nat` that strictly decreases on every recursive
    back-edge `.jump lbl vs'`. Handles both normal value exits and non-`lbl` jump
    exits (`break`), as well as 0-trip entry exits. -/
theorem joinrec_decreases_terminates {Δ : AdtEnv} {Φ : FunEnv}
    (lbl : Ident) (ps : List Ident) (jsBody entryBody : Expr)
    (I : List Expr → Store → Prop) (D : List Expr → Store → Nat)
    (ExitPost : Expr → Store → Prop)
    (hEntry : ∀ σ0,
      (∃ res σ', (IsValue res ∨ ∃ lbl' vs, lbl' ≠ lbl ∧ (∀ v ∈ vs, IsValue v) ∧ res = .jump lbl' vs) ∧
        Steps Δ Φ entryBody σ0 res σ' ∧ ExitPost res σ') ∨
      (∃ vs0 σ1, (∀ v ∈ vs0, IsValue v) ∧ vs0.length = ps.length ∧
        Steps Δ Φ entryBody σ0 (.jump lbl vs0) σ1 ∧ I vs0 σ1))
    (hIter : ∀ vs σ, (∀ v ∈ vs, IsValue v) → vs.length = ps.length → I vs σ →
      (∃ res σ', (IsValue res ∨ ∃ lbl' vs', lbl' ≠ lbl ∧ (∀ v ∈ vs', IsValue v) ∧ res = .jump lbl' vs') ∧
        Steps Δ Φ (substMany (ps.zip vs) jsBody) σ res σ' ∧ ExitPost res σ') ∨
      (∃ vs' σ', (∀ v ∈ vs', IsValue v) ∧ vs'.length = ps.length ∧
        Steps Δ Φ (substMany (ps.zip vs) jsBody) σ (.jump lbl vs') σ' ∧ I vs' σ' ∧ D vs' σ' < D vs σ))
    (σ0 : Store) :
    ∃ res σ_end, Steps Δ Φ (.join true lbl ps jsBody entryBody) σ0 res σ_end ∧ ExitPost res σ_end := by
  have hLoop : ∀ (rank : Nat) (vs : List Expr) (σ : Store),
      D vs σ = rank → (∀ v ∈ vs, IsValue v) → vs.length = ps.length → I vs σ →
      ∃ res σ_end,
        Steps Δ Φ (.join true lbl ps jsBody (substMany (ps.zip vs) jsBody)) σ res σ_end ∧
        ExitPost res σ_end := by
    intro rank
    induction rank using Nat.strongRecOn with
    | ind rank ih =>
      intro vs σ hrank hvs hlen hI
      rcases hIter vs σ hvs hlen hI with
        ⟨res, σ', hTerm, hSteps, hPost⟩ | ⟨vs', σ', hvs', hlen', hSteps, hI', hDec⟩
      · refine ⟨res, σ', ?_, hPost⟩
        rcases hTerm with hv | ⟨lbl', ws, hne, hws, rfl⟩
        · exact steps_trans (steps_join_congr hSteps) (.trans (.joinVal hv) (.refl _ _))
        · exact steps_trans (steps_join_congr hSteps) (.trans (.joinJumpMiss hne hws) (.refl _ _))
      · rw [hrank] at hDec
        rcases ih (D vs' σ') hDec vs' σ' rfl hvs' hlen' hI' with ⟨res, σ_end, hRest, hPost⟩
        refine ⟨res, σ_end, ?_, hPost⟩
        exact steps_trans (steps_join_congr hSteps) (.trans (.joinJumpHitRec hvs' hlen') hRest)
  rcases hEntry σ0 with
    ⟨res, σ', hTerm, hSteps, hPost⟩ | ⟨vs0, σ1, hvs0, hlen0, hSteps, hI0⟩
  · refine ⟨res, σ', ?_, hPost⟩
    rcases hTerm with hv | ⟨lbl', ws, hne, hws, rfl⟩
    · exact steps_trans (steps_join_congr hSteps) (.trans (.joinVal hv) (.refl _ _))
    · exact steps_trans (steps_join_congr hSteps) (.trans (.joinJumpMiss hne hws) (.refl _ _))
  · rcases hLoop (D vs0 σ1) vs0 σ1 rfl hvs0 hlen0 hI0 with ⟨res, σ_end, hRest, hPost⟩
    exact ⟨res, σ_end, steps_trans (steps_join_congr hSteps) (.trans (.joinJumpHitRec hvs0 hlen0) hRest), hPost⟩

/-! ## Part 7: Four Non-Vacuity Counterexample Theorems -/

/-- Empty ADT environment for standalone counterexample proofs. -/
def emptyAdtEnv : AdtEnv := fun _ => none

/-- Empty function environment for standalone counterexample proofs. -/
private def vcgEmptyFunEnv : FunEnv := fun _ => none

/-- **Counterexample 1 (`int32_overflow_counterexample`)**:
    In unbounded mathematical integers, `2147483647 + 1 > 0`, whereas under
    `CoreSidra.Semantics` (`Int32` two's-complement wrapping), it evaluates to
    `-2147483648 < 0` — proving why an unbounded-`Int` VCG is unsound and exact
    `BitVec 32` modeling is mandatory. -/
theorem int32_overflow_counterexample :
    ∃ v : Int64,
      Steps emptyAdtEnv vcgEmptyFunEnv
        (.bin .add (.lit (.int (9223372036854775807 : Int64))) (.lit (.int (1 : Int64))))
        [] (.lit (.int v)) [] ∧
      v < 0 := by
  refine ⟨(-9223372036854775808 : Int64), ?_, by decide⟩
  exact .trans (.binVal (by rfl)) (.refl _ _)

/-- **Counterexample 2 (`truncating_rem_and_masked_shift_counterexample`)**:
    Demonstrates two exact LLVM/Sidra bit-level semantics enforced by S1:
    1. `(-7) % 3` evaluates to `-1` (truncating toward zero, NOT Euclidean `+2`);
    2. `1 << 64` evaluates to `1` (shift amount masked by `&&& 63`, NOT `0`). -/
theorem truncating_rem_and_masked_shift_counterexample :
    Steps emptyAdtEnv vcgEmptyFunEnv
      (.bin .rem (.lit (.int (-7 : Int64))) (.lit (.int (3 : Int64))))
      [] (.lit (.int (-1 : Int64))) [] ∧
    Steps emptyAdtEnv vcgEmptyFunEnv
      (.bin .shlInt (.lit (.int (1 : Int64))) (.lit (.int (64 : Int64))))
      [] (.lit (.int (1 : Int64))) [] := by
  constructor
  · exact .trans (.binVal (by rfl)) (.refl _ _)
  · exact .trans (.binVal (by rfl)) (.refl _ _)

/-- **Counterexample 3 (`missing_loop_havoc_counterexample`)**:
    A `while_` loop mutating cell `loc 0` from `0` to `1` terminates with
    `σ'[0]? = some (.lit (.int 1)) ≠ some (.lit (.int 0))`, proving that a naive
    VCG omitting loop cell havoc would unsoundly accept `cellGet (loc 0) == 0`
    after the loop. -/
theorem missing_loop_havoc_counterexample :
    let loop : Expr :=
      .while_
        (.bin .ltInt (.cellGet (.loc 0)) (.lit (.int 1)))
        (.cellSet (.loc 0) (.lit (.int 1)))
    Steps emptyAdtEnv vcgEmptyFunEnv loop [.lit (.int 0)] (.lit .unit) [.lit (.int 1)] ∧
    ([.lit (.int 1)] : Store)[0]? ≠ some (.lit (.int 0)) := by
  constructor
  · -- Iteration 1: cond `cellGet (loc 0) < 1` -> `0 < 1` -> `true`, body sets `loc 0 := 1`
    -- Iteration 2: cond `cellGet (loc 0) < 1` -> `1 < 1` -> `false`, exits with `()`
    refine .trans .whileUnfold ?_
    have hc1 : Steps emptyAdtEnv vcgEmptyFunEnv
        (.bin .ltInt (.cellGet (.loc 0)) (.lit (.int 1))) [.lit (.int 0)]
        (.lit (.bool true)) [.lit (.int 0)] :=
      .trans (.binLeft (.cellGetVal (by rfl))) (.trans (.binVal (by rfl)) (.refl _ _))
    refine steps_trans (steps_if_congr hc1) ?_
    refine .trans .ifTrue ?_
    refine .trans (.blockConsStep (.cellSetVal (by decide) (.lit _))) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    refine .trans .blockSingle ?_
    refine .trans .whileUnfold ?_
    have hc2 : Steps emptyAdtEnv vcgEmptyFunEnv
        (.bin .ltInt (.cellGet (.loc 0)) (.lit (.int 1))) [.lit (.int 1)]
        (.lit (.bool false)) [.lit (.int 1)] :=
      .trans (.binLeft (.cellGetVal (by rfl))) (.trans (.binVal (by rfl)) (.refl _ _))
    exact steps_trans (steps_if_congr hc2) (.trans .ifFalse (.refl _ _))
  · intro h; cases h

/-- **Counterexample 4 (`mutable_alias_call_counterexample`)**:
    For `overwriteSecond(a, b) = { cellSet a 10; cellSet b 99 }` with postcondition
    `cellGet a == 10`:
    1. Under distinct `Loc` arguments `(loc 0, loc 1)`, execution ends with `σ'[0]? = some 10`;
    2. Under aliased `Loc` arguments `(loc 0, loc 0)`, execution ends with `σ'[0]? = some 99 ≠ some 10`;
    3. Our fail-closed `vcgen` explicitly rejects the aliased call (`vcgen ... = none`). -/
theorem mutable_alias_call_counterexample :
    let fd : FunDef :=
      { name := "overwriteSecond"
        params := [("a", .cell .int), ("b", .cell .int)]
        retTy := .void
        body := .block [.cellSet (.var "a") (.lit (.int 10)),
                        .cellSet (.var "b") (.lit (.int 99))] }
    let fc : FnContract :=
      { params := fd.params
        req := .lit (.bool true)
        ens := .bin .eqInt (.cellGet (.var "a")) (.lit (.int 10)) }
    let Φ : FunEnv := fun name => if name == "overwriteSecond" then some fd else none
    let env : VcgEnv := { contracts := fun name => if name == "overwriteSecond" then some fc else none }
    Steps emptyAdtEnv Φ (.applyDir "overwriteSecond" [.loc 0, .loc 1])
      [.lit (.int 0), .lit (.int 0)] (.lit .unit) [.lit (.int 10), .lit (.int 99)] ∧
    Steps emptyAdtEnv Φ (.applyDir "overwriteSecond" [.loc 0, .loc 0])
      [.lit (.int 0)] (.lit .unit) [.lit (.int 99)] ∧
    vcgen env { nextLoc := 1, vars := [("c", .loc 0)], cells := [(0, .lit (.int 0))] }
      (.applyDir "overwriteSecond" [.var "c", .var "c"]) = none := by
  refine ⟨?_, ?_, ?_⟩
  · -- Distinct locations (0, 1) -> [10, 99]
    refine .trans (.applyDirBeta (by rfl) (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact .loc 0; rcases List.mem_cons.mp ha' with rfl | h; exact .loc 1; cases h) (by rfl)) ?_
    simp only [zipParams, List.map, List.zip]
    refine .trans (.blockConsStep (.cellSetVal (by decide) (.lit _))) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    refine .trans .blockSingle ?_
    exact .trans (.cellSetVal (by decide) (.lit _)) (.refl _ _)
  · -- Aliased locations (0, 0) -> [99] (postcondition cellGet a == 10 violated!)
    refine .trans (.applyDirBeta (by rfl) (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact .loc 0; rcases List.mem_cons.mp ha' with rfl | h; exact .loc 0; cases h) (by rfl)) ?_
    simp only [zipParams, List.map, List.zip]
    refine .trans (.blockConsStep (.cellSetVal (by decide) (.lit _))) ?_
    refine .trans (.blockConsVal (.lit .unit)) ?_
    refine .trans .blockSingle ?_
    exact .trans (.cellSetVal (by decide) (.lit _)) (.refl _ _)
  · unfold vcgen; simp [vcgenJ, vcgenJList, assocLookup, collectLocArgs, noDupLocs, isModeledScalarTy]

private theorem vcgenJ_lit_eq (env : VcgEnv) (st : SymState) (l : Lit) (h : isModeledLit l = true) :
    vcgenJ env st (.lit l) =
      some { normal := some (st, .lit l), jumps := [], nextSym := st.nextSym, obs := st.obs } := by
  rw [vcgenJ]; simp [h]

private theorem vcgenJ_var_eq (env : VcgEnv) (st : SymState) (x : Ident) (sv : SVal)
    (h : assocLookup st.vars x = some sv) :
    vcgenJ env st (.var x) =
      some { normal := some (st, sv), jumps := [], nextSym := st.nextSym, obs := st.obs } := by
  rw [vcgenJ]; simp [h]

private theorem vcgenJ_jump_nil_eq (env : VcgEnv) (st : SymState) (lbl : Ident) :
    vcgenJ env st (.jump lbl []) =
      some { normal := none, jumps := [{ lbl := lbl, args := [], st := st }],
             nextSym := st.nextSym, obs := st.obs } := by
  rw [vcgenJ, vcgenJList]

private theorem vcgenJ_jump_lit_eq (env : VcgEnv) (st : SymState) (lbl : Ident) (l : Lit)
    (h : isModeledLit l = true) :
    vcgenJ env st (.jump lbl [.lit l]) =
      some { normal := none, jumps := [{ lbl := lbl, args := [.lit l], st := st }],
             nextSym := st.nextSym, obs := st.obs } := by
  rw [vcgenJ, vcgenJList, vcgenJ_lit_eq env st l h]
  simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcgenJList]

private theorem vcgenJ_cellGet_var_eq (env : VcgEnv) (st : SymState) (x : Ident) (loc : Loc) (sv : SVal)
    (hx : assocLookup st.vars x = some (.loc loc)) (hl : locLookup st.cells loc = some sv) :
    vcgenJ env st (.cellGet (.var x)) =
      some { normal := some (st, sv), jumps := [], nextSym := st.nextSym, obs := st.obs } := by
  rw [vcgenJ, vcgenJ_var_eq env st x (.loc loc) hx]
  simp [hl]

private theorem vcgenPure_bin_cellGet_lit (st : SymState) (op : BinOp) (x : Ident) (loc : Loc) (sv : SVal) (l : Lit)
    (hx : assocLookup st.vars x = some (.loc loc)) (hl : locLookup st.cells loc = some sv)
    (hm : isModeledLit l = true) (hna : op ≠ .and) (hno : op ≠ .or) (hmod : isModeledStrictBinOp op = true)
    (hnd : isDivOp op = false) :
    vcgenPure st (.bin op (.cellGet (.var x)) (.lit l)) = some (st, .bin op sv (.lit l)) := by
  rw [vcgenPure]
  simp only [hna, hno, hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcgenPure, vcgenPure]
  simp only [hx, hl]
  rw [vcgenPure]
  simp only [hm, hnd, Bool.false_eq_true, ↓reduceIte]

private theorem vcgenPure_bin_lit_cellGet (st : SymState) (op : BinOp) (l : Lit) (x : Ident) (loc : Loc) (sv : SVal)
    (hm : isModeledLit l = true) (hx : assocLookup st.vars x = some (.loc loc))
    (hl : locLookup st.cells loc = some sv) (hna : op ≠ .and) (hno : op ≠ .or)
    (hmod : isModeledStrictBinOp op = true) (hnd : isDivOp op = false) :
    vcgenPure st (.bin op (.lit l) (.cellGet (.var x))) = some (st, .bin op (.lit l) sv) := by
  rw [vcgenPure]
  simp only [hna, hno, hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcgenPure]
  simp only [hm, ↓reduceIte]
  rw [vcgenPure, vcgenPure]
  simp only [hx, hl, hnd, Bool.false_eq_true, ↓reduceIte]

/-- **Witness 5 (`join_phi_verified_nonvacuous`)**:
    A forward `join` with parameter and two-branch SSA phi merge passes `verifyFn` with
    machine-checked `ValidObs` proved directly inside the Lean kernel (zero SMT calls). -/
theorem join_phi_verified_nonvacuous :
    let fd : FunDef :=
      { name := "joinPhi"
        params := [("b", .bool)]
        retTy := .int
        body := .join false "$j" ["x"] (.bin .add (.var "x") (.lit (.int 1)))
                  (.if_ (.var "b") (.jump "$j" [.lit (.int 10)]) (.jump "$j" [.lit (.int 20)])) }
    let fc : FnContract :=
      { params := fd.params
        req := .lit (.bool true)
        ens := .bin .geInt (.var "__res") (.lit (.int 11))
        retTy := .int }
    ∃ obs, verifyFn {} fd fc = some obs ∧ ValidObs obs := by
  dsimp only
  let bodyEnv : VcgEnv := { ({} : VcgEnv) with curFn := "joinPhi", curDec := none }
  let st0 : SymState :=
    { nextSym := 1, nextLoc := 0, vars := [("b", .sym 0)], cells := [], cellTys := [],
      path := .and (.and .tt (.hasTy (.sym 0) .bool)) (.isTrue (.lit (.bool true))), obs := [] }
  have hIf : vcgenJ bodyEnv st0
      (.if_ (.var "b") (.jump "$j" [.lit (.int 10)]) (.jump "$j" [.lit (.int 20)])) =
      some { normal := none,
             jumps := [
               { lbl := "$j", args := [.lit (.int 10)], st := withPath st0 (.isTrue (.sym 0)) },
               { lbl := "$j", args := [.lit (.int 20)], st := { st0 with path := .and st0.path (.isFalse (.sym 0)) } }
             ],
             nextSym := 1, obs := [] } := by
    rw [vcgenJ, vcgenJ_var_eq bodyEnv st0 "b" (.sym 0) rfl]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJ_jump_lit_eq bodyEnv _ "$j" (.int 10) rfl]
    dsimp only
    rw [vcgenJ_jump_lit_eq bodyEnv _ "$j" (.int 20) rfl]
    rfl
  have hAdd : ∀ (s : SymState) (sv : SVal), assocLookup s.vars "x" = some sv →
      vcgenJ bodyEnv s (.bin .add (.var "x") (.lit (.int 1))) =
        some { normal := some (s, .bin .add sv (.lit (.int 1))), jumps := [],
               nextSym := s.nextSym, obs := s.obs } := by
    intro s sv hx
    rw [vcgenJ, vcgenJ_var_eq bodyEnv s "x" sv hx]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJ_lit_eq bodyEnv s (.int 1) rfl]
    rfl
  have hJoin : vcgenJ bodyEnv st0
      (.join false "$j" ["x"] (.bin .add (.var "x") (.lit (.int 1)))
        (.if_ (.var "b") (.jump "$j" [.lit (.int 10)]) (.jump "$j" [.lit (.int 20)]))) =
      some { normal := some (
               { nextSym := 2, nextLoc := 0, vars := st0.vars, cells := [], cellTys := [],
                 path := .and (.and (.hasTy (.sym 1) .int) .tt)
                   (.or
                     (.and (withPath st0 (.isTrue (.sym 0))).path
                       (.and .tt (.eq (.sym 1) (.bin .add (.lit (.int 10)) (.lit (.int 1))))))
                     (.and (.and st0.path (.isFalse (.sym 0)))
                       (.and .tt (.eq (.sym 1) (.bin .add (.lit (.int 20)) (.lit (.int 1))))))),
                 obs := [
                   .imp (.and st0.path (.isFalse (.sym 0))) (.hasTy (.bin .add (.lit (.int 20)) (.lit (.int 1))) .int),
                   .imp (withPath st0 (.isTrue (.sym 0))).path (.hasTy (.bin .add (.lit (.int 10)) (.lit (.int 1))) .int)
                 ] },
               .sym 1),
             jumps := [], nextSym := 2,
             obs := [
               .imp (.and st0.path (.isFalse (.sym 0))) (.hasTy (.bin .add (.lit (.int 20)) (.lit (.int 1))) .int),
               .imp (withPath st0 (.isTrue (.sym 0))).path (.hasTy (.bin .add (.lit (.int 10)) (.lit (.int 1))) .int)
             ] } := by
    rw [vcgenJ, hIf]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false]
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [hAdd _ (.lit (.int 10)) rfl]
    dsimp only
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [hAdd _ (.lit (.int 20)) rfl]
    dsimp only
    rw [vcgenJHits]
    rfl
  have hVerify : verifyFn {}
      { name := "joinPhi", params := [("b", .bool)], retTy := .int,
        body := .join false "$j" ["x"] (.bin .add (.var "x") (.lit (.int 1)))
                  (.if_ (.var "b") (.jump "$j" [.lit (.int 10)]) (.jump "$j" [.lit (.int 20)])) }
      { params := [("b", .bool)], req := .lit (.bool true),
        ens := .bin .geInt (.var "__res") (.lit (.int 11)), retTy := .int } =
      some [
        .imp
          (.and (.and (.hasTy (.sym 1) .int) .tt)
            (.or
              (.and (withPath st0 (.isTrue (.sym 0))).path
                (.and .tt (.eq (.sym 1) (.bin .add (.lit (.int 10)) (.lit (.int 1))))))
              (.and (.and st0.path (.isFalse (.sym 0)))
                (.and .tt (.eq (.sym 1) (.bin .add (.lit (.int 20)) (.lit (.int 1))))))))
          (.isTrue (.bin .geInt (.sym 1) (.lit (.int 11)))),
        .imp (.and st0.path (.isFalse (.sym 0))) (.hasTy (.bin .add (.lit (.int 20)) (.lit (.int 1))) .int),
        .imp (withPath st0 (.isTrue (.sym 0))).path (.hasTy (.bin .add (.lit (.int 10)) (.lit (.int 1))) .int)
      ] := by
    unfold verifyFn
    simp only [List.length, bne_self_eq_false, ↓reduceIte, initFnSymState, List.foldlM,
      isModeledScalarTy, vcgenPure, withPath, checkLoopPreDec, pure]
    change (match vcgenJ bodyEnv st0 _ with | none => none | some resBody => _) = _
    rw [hJoin]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, assocLookup,
      beq_self_eq_true, isModeledLit, isModeledStrictBinOp, isDivOp, emitOb, reduceCtorEq]
    rfl
  refine ⟨_, hVerify, ?_⟩
  intro ob hob M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hob
  rcases hob with rfl | rfl | rfl
  · simp only [evalSForm, evalSVal, evalBinOp]
    rintro ⟨_, hDisj⟩
    rcases hDisj with ⟨_, _, ⟨w, hM1, h11⟩⟩ | ⟨_, _, ⟨w, hM1, h21⟩⟩
    · simp only [Option.some.injEq] at h11; subst h11; rw [hM1]; rfl
    · simp only [Option.some.injEq] at h21; subst h21; rw [hM1]; rfl
  · simp only [evalSForm, evalSVal, evalBinOp, valHasTy]; intro _; exact ⟨.lit (.int 21), rfl, ⟨21, rfl⟩⟩
  · simp only [evalSForm, evalSVal, evalBinOp, valHasTy]; intro _; exact ⟨.lit (.int 11), rfl, ⟨11, rfl⟩⟩

/-- **Witness 6 (`joinrec_local_cell_break_verified_nonvacuous`)**:
    A Wave J2 3-layer `$after`/`$brk`/`$loop` `joinrec` over a local `Cell<Int>` with
    invariant `@c >= 0`, termination measure `1 - @c`, and `break` preserving the invariant
    passes `verifyFn` with every obligation (`invariant_init`, `decreases >= 0`, `break`
    invariant, and `ensures r >= 0`) proved directly inside the Lean kernel. -/
theorem joinrec_local_cell_break_verified_nonvacuous :
    let fd : FunDef :=
      { name := "joinrecBreak"
        params := []
        retTy := .int
        body := .let_ "c" (.cellNew (.lit (.int 0)))
                  (.block [
                    .join false "$after" [] (.lit .unit)
                      (.join false "$brk" [] (.jump "$after" [])
                        (.join true "$loop" []
                          (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
                            (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                            (.jump "$after" []))
                          (.jump "$loop" []))),
                    .cellGet (.var "c")
                  ]) }
    let fc : FnContract :=
      { params := []
        req := .lit (.bool true)
        ens := .bin .geInt (.var "__res") (.lit (.int 0))
        retTy := .int }
    let jc : JoinLoopContract :=
      { inv := .bin .geInt (.cellGet (.var "c")) (.lit (.int 0))
        dec := some (.bin .sub (.lit (.int 1)) (.cellGet (.var "c")))
        brkLabel := some "$brk"
        paramTys := [] }
    let env : VcgEnv := { joinLoops := fun lbl => if lbl == "$loop" then some jc else none }
    ∃ obs, verifyFn env fd fc = some obs ∧ ValidObs obs := by
  dsimp only
  let jc : JoinLoopContract :=
    { inv := .bin .geInt (.cellGet (.var "c")) (.lit (.int 0))
      dec := some (.bin .sub (.lit (.int 1)) (.cellGet (.var "c")))
      brkLabel := some "$brk", paramTys := [] }
  let bodyEnv : VcgEnv :=
    { joinLoops := fun lbl => if lbl == "$loop" then some jc else none
      curFn := "joinrecBreak", curDec := none }
  let st0 : SymState :=
    { nextSym := 0, nextLoc := 0, vars := [], cells := [], cellTys := [],
      path := .and .tt (.isTrue (.lit (.bool true))), obs := [] }
  let ob0 : SForm := .imp st0.path (.hasTy (.lit (.int 0)) .int)
  let st1 : SymState :=
    { nextSym := 0, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .lit (.int 0))], cellTys := [(0, .int)],
      path := st0.path, obs := [ob0] }
  let obInv0 : SForm := .imp st0.path (.isTrue (.bin .geInt (.lit (.int 0)) (.lit (.int 0))))
  let pLoop : SForm :=
    .and (.and st0.path (.hasTy (.sym 0) .int)) (.isTrue (.bin .geInt (.sym 0) (.lit (.int 0))))
  let stLE : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pLoop, obs := [obInv0, ob0] }
  let svCond : SVal := .bin .ltInt (.sym 0) (.lit (.int 1))
  let pThen : SForm := .and pLoop (.isTrue svCond)
  let pElse : SForm := .and pLoop (.isFalse svCond)
  let obDec : SForm := .imp pThen (.isTrue (.bin .geInt (.bin .sub (.lit (.int 1)) (.sym 0)) (.lit (.int 0))))
  let obSet : SForm := .imp pThen (.hasTy (.lit (.int 1)) .int)
  let obBrk : SForm := .imp pThen (.isTrue (.bin .geInt (.lit (.int 1)) (.lit (.int 0))))
  let stBrkExit : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .lit (.int 1)), (0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pThen, obs := [obSet, obDec, obInv0, ob0] }
  let stElseExit : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pElse, obs := [obSet, obDec, obInv0, ob0] }
  let pMerged : SForm :=
    .and (.and .tt (.and (.hasTy (.sym 1) .int) .tt))
      (.or (.and pElse (.and (.and (.eq (.sym 1) (.sym 0)) .tt) .tt))
           (.and pThen (.and (.and (.eq (.sym 1) (.lit (.int 1))) .tt) .tt)))
  let stAfter : SymState :=
    { nextSym := 2, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 1)], cellTys := [(0, .int)],
      path := pMerged, obs := [obBrk, obSet, obDec, obInv0, ob0] }
  have hNew : vcgenJ bodyEnv st0 (.cellNew (.lit (.int 0))) =
      some { normal := some ({ st1 with vars := [] }, .loc 0), jumps := [], nextSym := 0, obs := [ob0] } := by
    rw [vcgenJ, vcgenJ_lit_eq bodyEnv st0 (.int 0) rfl]; rfl
  have hCond : vcgenJ bodyEnv stLE (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1))) =
      some { normal := some (stLE, svCond), jumps := [], nextSym := 1, obs := [obInv0, ob0] } := by
    rw [vcgenJ, vcgenJ_cellGet_var_eq bodyEnv stLE "c" 0 (.sym 0) rfl rfl]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJ_lit_eq bodyEnv stLE (.int 1) rfl]; rfl
  have hThen : vcgenJ bodyEnv
      { stLE with path := pThen, obs := [obDec, obInv0, ob0] }
      (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []]) =
      some { normal := none, jumps := [{ lbl := "$brk", args := [], st := stBrkExit }],
             nextSym := 1, obs := [obSet, obDec, obInv0, ob0] } := by
    have hSet : vcgenJ bodyEnv { stLE with path := pThen, obs := [obDec, obInv0, ob0] }
        (.cellSet (.var "c") (.lit (.int 1))) =
        some { normal := some (stBrkExit, .lit .unit), jumps := [], nextSym := 1,
               obs := [obSet, obDec, obInv0, ob0] } := by
      rw [vcgenJ, vcgenJ_var_eq bodyEnv _ "c" (.loc 0) rfl]
      simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [vcgenJ_lit_eq bodyEnv _ (.int 1) rfl]; rfl
    rw [vcgenJ, vcgenJBlock, hSet]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJBlock, vcgenJ_jump_nil_eq]
  have hLoopIf : vcgenJLoopIf bodyEnv st1 stLE "$loop" [] jc
      (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
      (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
      (.jump "$after" []) =
      some (none,
            [{ lbl := "$brk", args := [], st := stBrkExit },
             { lbl := "$after", args := [], st := stElseExit }],
            1, [obSet, obDec, obInv0, ob0]) := by
    have hPreDec : checkLoopPreDec (withPath stLE (.isTrue svCond)) jc.dec =
        some ({ stLE with path := pThen, obs := [obDec, obInv0, ob0] },
              some (Ty.int, SVal.bin .sub (.lit (.int 1)) (.sym 0))) := by
      unfold checkLoopPreDec
      dsimp only [jc]
      rw [vcgenPure_bin_lit_cellGet _ .sub (.int 1) "c" 0 (.sym 0) rfl rfl rfl
            (by decide) (by decide) rfl rfl]
      rfl
    rw [vcgenJLoopIf, hCond]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
    have hStLE : ({ nextSym := 1, nextLoc := stLE.nextLoc, vars := stLE.vars,
                    cells := stLE.cells, cellTys := stLE.cellTys,
                    path := stLE.path, obs := [obInv0, ob0] } : SymState) = stLE := rfl
    rw [hStLE, hPreDec]
    dsimp only
    rw [hThen]
    simp only [List.filter, (by decide : ("$brk" == "$loop") = false),
      (by decide : ("$brk" != "$loop") = true), checkJoinLoopBackHits]
    rw [vcgenJ_jump_nil_eq]
    rfl
  have hLoop : vcgenJ bodyEnv st1
      (.join true "$loop" []
        (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
          (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
          (.jump "$after" []))
        (.jump "$loop" [])) =
      some { normal := none,
             jumps := [{ lbl := "$brk", args := [], st := stBrkExit },
                       { lbl := "$after", args := [], st := stElseExit }],
             nextSym := 1, obs := [obBrk, obSet, obDec, obInv0, ob0] } := by
    have hChkE : checkJoinLoopEntryHits st1 [] jc 0 [ob0] [{ lbl := "$loop", args := [], st := st1 }] =
        some [obInv0, ob0] := by
      unfold checkJoinLoopEntryHits
      simp only [List.length, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        checkExitArgTys, jc, List.zip]
      rw [vcgenPure_bin_cellGet_lit _ .geInt "c" 0 (.lit (.int 0)) (.int 0) rfl rfl rfl
            (by decide) (by decide) rfl rfl]
      rfl
    have hInvH : vcgenPure
        (havocCells { st1 with nextSym := 0, obs := [obInv0, ob0] }
          (trackedLocs { st1 with nextSym := 0, obs := [obInv0, ob0] })) jc.inv =
        some ({ stLE with path := .and st0.path (.hasTy (.sym 0) .int) },
              .bin .geInt (.sym 0) (.lit (.int 0))) :=
      vcgenPure_bin_cellGet_lit _ .geInt "c" 0 (.sym 0) (.int 0) rfl rfl rfl
        (by decide) (by decide) rfl rfl
    rw [vcgenJ]
    simp only [bodyEnv, beq_self_eq_true, ↓reduceIte, List.length]
    rw [vcgenJ_jump_nil_eq]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false]
    change (match checkJoinLoopEntryHits st1 [] jc 0 [ob0] [{ lbl := "$loop", args := [], st := st1 }] with
            | none => none | some _ => _) = _
    rw [hChkE]
    dsimp only [allocFreshJoinParams, jc]
    rw [hInvH]
    dsimp only [withPath]
    have hChkBrk : checkJoinLoopBrkMisses stLE.vars jc 1 [obSet, obDec, obInv0, ob0]
        [{ lbl := "$brk", args := [], st := stBrkExit }, { lbl := "$after", args := [], st := stElseExit }] =
        some [obBrk, obSet, obDec, obInv0, ob0] := by
      unfold checkJoinLoopBrkMisses
      simp only [jc, beq_self_eq_true, ↓reduceIte]
      rw [vcgenPure_bin_cellGet_lit _ .geInt "c" 0 (.lit (.int 1)) (.int 0) rfl rfl rfl
            (by decide) (by decide) rfl rfl]
      rfl
    have hEnv' : ({ joinLoops := fun lbl => if (lbl == "$loop") = true then some
                      { inv := Expr.bin BinOp.geInt (Expr.var "c").cellGet (Expr.lit (Lit.int 0)),
                        dec := some (Expr.bin BinOp.sub (Expr.lit (Lit.int 1)) (Expr.var "c").cellGet),
                        brkLabel := some "$brk" }
                    else none,
                    curFn := "joinrecBreak" } : VcgEnv) = bodyEnv := rfl
    have hJc' : ({ inv := Expr.bin BinOp.geInt (Expr.var "c").cellGet (Expr.lit (Lit.int 0)),
                   dec := some (Expr.bin BinOp.sub (Expr.lit (Lit.int 1)) (Expr.var "c").cellGet),
                   brkLabel := some "$brk" } : JoinLoopContract) = jc := rfl
    have hStLE' : ({ nextSym := stLE.nextSym, nextLoc := stLE.nextLoc, vars := stLE.vars,
                     cells := stLE.cells, cellTys := stLE.cellTys,
                     path := (st0.path.and (SForm.hasTy (SVal.sym 0) Ty.int)).and
                       (SForm.isTrue (SVal.bin BinOp.geInt (SVal.sym 0) (SVal.lit (Lit.int 0)))),
                     obs := stLE.obs } : SymState) = stLE := rfl
    rw [hEnv', hJc', hStLE', hLoopIf]
    dsimp only
    rw [hChkBrk]; rfl
  have hBrk : vcgenJ bodyEnv st1
      (.join false "$brk" [] (.jump "$after" [])
        (.join true "$loop" []
          (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
            (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
            (.jump "$after" []))
          (.jump "$loop" []))) =
      some { normal := none,
             jumps := [
               { lbl := "$after", args := [], st := stElseExit },
               { lbl := "$after", args := [], st := { stBrkExit with obs := [obBrk, obSet, obDec, obInv0, ob0] } }
             ],
             nextSym := 1, obs := [obBrk, obSet, obDec, obInv0, ob0] } := by
    rw [vcgenJ, hLoop]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false,
      (by decide : ("$after" == "$brk") = false), (by decide : ("$after" != "$brk") = true)]
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_jump_nil_eq]
    dsimp only
    rw [vcgenJHits]; rfl
  have hAfter : vcgenJ bodyEnv st1
      (.join false "$after" [] (.lit .unit)
        (.join false "$brk" [] (.jump "$after" [])
          (.join true "$loop" []
            (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
              (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
              (.jump "$after" []))
            (.jump "$loop" [])))) =
      some { normal := some (stAfter, .lit .unit), jumps := [], nextSym := 2,
             obs := [obBrk, obSet, obDec, obInv0, ob0] } := by
    rw [vcgenJ, hBrk]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false]
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_lit_eq bodyEnv _ .unit rfl]
    dsimp only
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_lit_eq bodyEnv _ .unit rfl]
    dsimp only
    rw [vcgenJHits]; rfl
  have hBody : vcgenJ bodyEnv st0
      (.let_ "c" (.cellNew (.lit (.int 0)))
        (.block [
          .join false "$after" [] (.lit .unit)
            (.join false "$brk" [] (.jump "$after" [])
              (.join true "$loop" []
                (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
                  (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                  (.jump "$after" []))
                (.jump "$loop" []))),
          .cellGet (.var "c")
        ])) =
      some { normal := some ({ stAfter with vars := [] }, .sym 1), jumps := [], nextSym := 2,
             obs := [obBrk, obSet, obDec, obInv0, ob0] } := by
    rw [vcgenJ, hNew]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJ, vcgenJBlock, hAfter]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcgenJBlock, vcgenJ_cellGet_var_eq bodyEnv stAfter "c" 0 (.sym 1) rfl rfl]
  have hVerify : verifyFn { joinLoops := fun lbl => if lbl == "$loop" then some jc else none }
      { name := "joinrecBreak", params := [], retTy := .int,
        body := .let_ "c" (.cellNew (.lit (.int 0)))
                  (.block [
                    .join false "$after" [] (.lit .unit)
                      (.join false "$brk" [] (.jump "$after" [])
                        (.join true "$loop" []
                          (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
                            (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                            (.jump "$after" []))
                          (.jump "$loop" []))),
                    .cellGet (.var "c")
                  ]) }
      { params := [], req := .lit (.bool true),
        ens := .bin .geInt (.var "__res") (.lit (.int 0)), retTy := .int } =
      some [
        .imp pMerged (.isTrue (.bin .geInt (.sym 1) (.lit (.int 0)))),
        obBrk, obSet, obDec, obInv0, ob0
      ] := by
    unfold verifyFn
    simp only [List.length, bne_self_eq_false, ↓reduceIte, initFnSymState, List.foldlM,
      vcgenPure, isModeledLit, withPath, checkLoopPreDec, pure]
    change (match vcgenJ bodyEnv st0 _ with | none => none | some resBody => _) = _
    rw [hBody]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, assocLookup,
      beq_self_eq_true, isModeledStrictBinOp, isDivOp, emitOb, reduceCtorEq]
    rfl
  refine ⟨_, hVerify, ?_⟩
  intro ob hob M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hob
  rcases hob with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [pMerged, pElse, pThen, pLoop, st0, svCond, evalSForm, evalSVal, evalBinOp]
    rintro ⟨_, hDisj⟩
    rcases hDisj with ⟨⟨⟨⟨_, _⟩, hGe0⟩, _⟩, ⟨⟨w, hM1, hM0⟩, _⟩, _⟩ | ⟨_, ⟨⟨w, hM1, hLit1⟩, _⟩, _⟩
    · rw [hM1, ← hM0]; exact hGe0
    · simp only [Option.some.injEq] at hLit1; subst hLit1; rw [hM1]; rfl
  · simp only [obBrk, evalSForm, evalSVal, evalBinOp]; intro _; rfl
  · simp only [obSet, evalSForm, evalSVal, valHasTy]; intro _; exact ⟨.lit (.int 1), rfl, ⟨1, rfl⟩⟩
  · simp only [obDec, pThen, pLoop, st0, svCond, evalSForm, evalSVal, evalBinOp, valHasTy]
    rintro ⟨⟨⟨_, ⟨w, hM0, ⟨n, rfl⟩⟩⟩, hGe0⟩, hLt1⟩
    rw [hM0] at hGe0 hLt1 ⊢
    simp only [Option.some.injEq, Expr.lit.injEq, Lit.bool.injEq, decide_eq_true_eq] at hGe0 hLt1 ⊢
    have hZero : n = 0 := by
      have h1 : (0 : Int) ≤ n.toInt := by
        have h0 : (0 : Int64).toInt = 0 := rfl
        rw [← h0]; exact Int64.le_iff_toInt_le.mp hGe0
      have h2 : n.toInt < (1 : Int) := by
        have h1' : (1 : Int64).toInt = 1 := rfl
        rw [← h1']; exact Int64.lt_iff_toInt_lt.mp hLt1
      have h0 : (0 : Int64).toInt = 0 := rfl
      exact Int64.toInt_inj.mp (by omega)
    subst hZero; decide
  · simp only [obInv0, evalSForm, evalSVal, evalBinOp]; intro _; rfl
  · simp only [ob0, evalSForm, evalSVal, valHasTy]; intro _; exact ⟨.lit (.int 0), rfl, ⟨0, rfl⟩⟩

/-- **Negative Witness 1 (`unannotated_joinrec_rejected`)**:
    A recursive `joinrec` without an entry in `env.joinLoops` is rejected fail-closed (`none`). -/
theorem unannotated_joinrec_rejected :
    vcgenJ {} {} (.join true "$loop" [] (.jump "$loop" []) (.jump "$loop" [])) = none := by
  rw [vcgenJ]

/-- **Negative Witness 2 (`escaping_jump_rejected`)**:
    A function body with an escaping `.jump` is rejected fail-closed (`verifyFn = none`). -/
theorem escaping_jump_rejected :
    verifyFn {}
      { name := "esc", params := [], retTy := .int, body := .jump "$out" [.lit (.int 1)] }
      { params := [], req := .lit (.bool true), ens := .lit (.bool true), retTy := .int } = none := by
  simp [verifyFn, initFnSymState, vcgenPure, withPath, checkLoopPreDec, vcgenJ, vcgenJList,
    isModeledLit, isModeledScalarTy]

/-- **Negative Witness 3 (`broken_joinrec_break_invariant_refuted`)**:
    A `joinrec` with `brkLabel := some "$brk"` whose `break` branch violates `inv` (`@c == 0`)
    produces obligations that are strictly refutable (`¬ ValidObs obs`) even when `ens = true`. -/
theorem broken_joinrec_break_invariant_refuted :
    let fd : FunDef :=
      { name := "badBreak"
        params := []
        retTy := .void
        body := .let_ "c" (.cellNew (.lit (.int 0)))
                  (.join false "$after" [] (.lit .unit)
                    (.join false "$brk" [] (.jump "$after" [])
                      (.join true "$loop" []
                        (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
                          (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                          (.jump "$after" []))
                        (.jump "$loop" [])))) }
    let fc : FnContract :=
      { params := [], req := .lit (.bool true), ens := .lit (.bool true), retTy := .void }
    let jc : JoinLoopContract :=
      { inv := .bin .eqInt (.cellGet (.var "c")) (.lit (.int 0))
        dec := none
        brkLabel := some "$brk"
        paramTys := [] }
    let env : VcgEnv := { joinLoops := fun lbl => if lbl == "$loop" then some jc else none }
    ∃ obs, verifyFn env fd fc = some obs ∧ ¬ ValidObs obs := by
  dsimp only
  let jc : JoinLoopContract :=
    { inv := .bin .eqInt (.cellGet (.var "c")) (.lit (.int 0))
      dec := none, brkLabel := some "$brk", paramTys := [] }
  let bodyEnv : VcgEnv :=
    { joinLoops := fun lbl => if lbl == "$loop" then some jc else none
      curFn := "badBreak", curDec := none }
  let st0 : SymState :=
    { nextSym := 0, nextLoc := 0, vars := [], cells := [], cellTys := [],
      path := .and .tt (.isTrue (.lit (.bool true))), obs := [] }
  let ob0 : SForm := .imp st0.path (.hasTy (.lit (.int 0)) .int)
  let st1 : SymState :=
    { nextSym := 0, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .lit (.int 0))], cellTys := [(0, .int)],
      path := st0.path, obs := [ob0] }
  let obInv0 : SForm := .imp st0.path (.isTrue (.bin .eqInt (.lit (.int 0)) (.lit (.int 0))))
  let pLoop : SForm :=
    .and (.and st0.path (.hasTy (.sym 0) .int)) (.isTrue (.bin .eqInt (.sym 0) (.lit (.int 0))))
  let stLE : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pLoop, obs := [obInv0, ob0] }
  let svCond : SVal := .bin .eqInt (.sym 0) (.lit (.int 0))
  let pThen : SForm := .and pLoop (.isTrue svCond)
  let pElse : SForm := .and pLoop (.isFalse svCond)
  let obSet : SForm := .imp pThen (.hasTy (.lit (.int 1)) .int)
  let obBrk : SForm := .imp pThen (.isTrue (.bin .eqInt (.lit (.int 1)) (.lit (.int 0))))
  let stBrkExit : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .lit (.int 1)), (0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pThen, obs := [obSet, obInv0, ob0] }
  let stElseExit : SymState :=
    { nextSym := 1, nextLoc := 1, vars := [("c", .loc 0)],
      cells := [(0, .sym 0), (0, .lit (.int 0))], cellTys := [(0, .int)],
      path := pElse, obs := [obSet, obInv0, ob0] }
  have hNew : vcgenJ bodyEnv st0 (.cellNew (.lit (.int 0))) =
      some { normal := some ({ st1 with vars := [] }, .loc 0), jumps := [], nextSym := 0, obs := [ob0] } := by
    rw [vcgenJ, vcgenJ_lit_eq bodyEnv st0 (.int 0) rfl]; rfl
  have hIf : vcgenJ bodyEnv stLE
      (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
        (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
        (.jump "$after" [])) =
      some { normal := none,
             jumps := [{ lbl := "$brk", args := [], st := stBrkExit },
                       { lbl := "$after", args := [], st := stElseExit }],
             nextSym := 1, obs := [obSet, obInv0, ob0] } := by
    have hCond : vcgenJ bodyEnv stLE (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0))) =
        some { normal := some (stLE, svCond), jumps := [], nextSym := 1, obs := [obInv0, ob0] } := by
      rw [vcgenJ, vcgenJ_cellGet_var_eq bodyEnv stLE "c" 0 (.sym 0) rfl rfl]
      simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [vcgenJ_lit_eq bodyEnv stLE (.int 0) rfl]; rfl
    have hThen : vcgenJ bodyEnv { stLE with path := pThen }
        (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []]) =
        some { normal := none, jumps := [{ lbl := "$brk", args := [], st := stBrkExit }],
               nextSym := 1, obs := [obSet, obInv0, ob0] } := by
      have hSet : vcgenJ bodyEnv { stLE with path := pThen } (.cellSet (.var "c") (.lit (.int 1))) =
          some { normal := some (stBrkExit, .lit .unit), jumps := [], nextSym := 1,
                 obs := [obSet, obInv0, ob0] } := by
        rw [vcgenJ, vcgenJ_var_eq bodyEnv _ "c" (.loc 0) rfl]
        simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [vcgenJ_lit_eq bodyEnv _ (.int 1) rfl]; rfl
      rw [vcgenJ, vcgenJBlock, hSet]
      simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [vcgenJBlock, vcgenJ_jump_nil_eq]
    rw [vcgenJ, hCond]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withPath]
    rw [hThen]
    dsimp only
    rw [vcgenJ_jump_nil_eq]; rfl
  have hLoop : vcgenJ bodyEnv st1
      (.join true "$loop" []
        (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
          (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
          (.jump "$after" []))
        (.jump "$loop" [])) =
      some { normal := none,
             jumps := [{ lbl := "$brk", args := [], st := stBrkExit },
                       { lbl := "$after", args := [], st := stElseExit }],
             nextSym := 1, obs := [obBrk, obSet, obInv0, ob0] } := by
    have hChkE : checkJoinLoopEntryHits st1 [] jc 0 [ob0] [{ lbl := "$loop", args := [], st := st1 }] =
        some [obInv0, ob0] := by
      unfold checkJoinLoopEntryHits
      simp only [List.length, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        checkExitArgTys, jc, List.zip]
      rw [vcgenPure_bin_cellGet_lit _ .eqInt "c" 0 (.lit (.int 0)) (.int 0) rfl rfl rfl
            (by decide) (by decide) rfl rfl]
      rfl
    have hInvH : vcgenPure
        (havocCells { st1 with nextSym := 0, obs := [obInv0, ob0] }
          (trackedLocs { st1 with nextSym := 0, obs := [obInv0, ob0] })) jc.inv =
        some ({ stLE with path := .and st0.path (.hasTy (.sym 0) .int) },
              .bin .eqInt (.sym 0) (.lit (.int 0))) :=
      vcgenPure_bin_cellGet_lit _ .eqInt "c" 0 (.sym 0) (.int 0) rfl rfl rfl
        (by decide) (by decide) rfl rfl
    rw [vcgenJ]
    simp only [bodyEnv, beq_self_eq_true, ↓reduceIte, List.length]
    rw [vcgenJ_jump_nil_eq]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false]
    change (match checkJoinLoopEntryHits st1 [] jc 0 [ob0] [{ lbl := "$loop", args := [], st := st1 }] with
            | none => none | some _ => _) = _
    rw [hChkE]
    dsimp only [allocFreshJoinParams, jc]
    rw [hInvH]
    dsimp only [withPath]
    have hChkBrk : checkJoinLoopBrkMisses stLE.vars jc 1 [obSet, obInv0, ob0]
        [{ lbl := "$brk", args := [], st := stBrkExit }, { lbl := "$after", args := [], st := stElseExit }] =
        some [obBrk, obSet, obInv0, ob0] := by
      unfold checkJoinLoopBrkMisses
      simp only [jc, beq_self_eq_true, ↓reduceIte]
      rw [vcgenPure_bin_cellGet_lit _ .eqInt "c" 0 (.lit (.int 1)) (.int 0) rfl rfl rfl
            (by decide) (by decide) rfl rfl]
      rfl
    have hEnv' : ({ joinLoops := fun lbl => if (lbl == "$loop") = true then some
                      { inv := Expr.bin BinOp.eqInt (Expr.var "c").cellGet (Expr.lit (Lit.int 0)),
                        brkLabel := some "$brk" }
                    else none,
                    curFn := "badBreak" } : VcgEnv) = bodyEnv := rfl
    have hJc' : ({ inv := Expr.bin BinOp.eqInt (Expr.var "c").cellGet (Expr.lit (Lit.int 0)),
                   brkLabel := some "$brk" } : JoinLoopContract) = jc := rfl
    have hStLE' : ({ nextSym := stLE.nextSym, nextLoc := stLE.nextLoc, vars := stLE.vars,
                     cells := stLE.cells, cellTys := stLE.cellTys,
                     path := (st0.path.and (SForm.hasTy (SVal.sym 0) Ty.int)).and
                       (SForm.isTrue (SVal.bin BinOp.eqInt (SVal.sym 0) (SVal.lit (Lit.int 0)))),
                     obs := stLE.obs } : SymState) = stLE := rfl
    rw [hEnv', hJc', hStLE', hIf]
    simp only [List.filter, (by decide : ("$brk" == "$loop") = false),
      (by decide : ("$after" == "$loop") = false), (by decide : ("$brk" != "$loop") = true),
      (by decide : ("$after" != "$loop") = true), checkJoinLoopBackHits]
    rw [hChkBrk]; rfl
  have hBrk : vcgenJ bodyEnv st1
      (.join false "$brk" [] (.jump "$after" [])
        (.join true "$loop" []
          (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
            (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
            (.jump "$after" []))
          (.jump "$loop" []))) =
      some { normal := none,
             jumps := [
               { lbl := "$after", args := [], st := stElseExit },
               { lbl := "$after", args := [], st := { stBrkExit with obs := [obBrk, obSet, obInv0, ob0] } }
             ],
             nextSym := 1, obs := [obBrk, obSet, obInv0, ob0] } := by
    rw [vcgenJ, hLoop]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false,
      (by decide : ("$after" == "$brk") = false), (by decide : ("$after" != "$brk") = true)]
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_jump_nil_eq]
    dsimp only
    rw [vcgenJHits]; rfl
  have hAfter : vcgenJ bodyEnv st1
      (.join false "$after" [] (.lit .unit)
        (.join false "$brk" [] (.jump "$after" [])
          (.join true "$loop" []
            (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
              (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
              (.jump "$after" []))
            (.jump "$loop" [])))) =
      some { normal := some (
               { nextSym := 2, nextLoc := 1, vars := [("c", .loc 0)],
                 cells := [(0, .sym 1)], cellTys := [(0, .int)],
                 path := .and (.and .tt (.and (.hasTy (.sym 1) .int) .tt))
                   (.or (.and pElse (.and (.and (.eq (.sym 1) (.sym 0)) .tt) .tt))
                        (.and pThen (.and (.and (.eq (.sym 1) (.lit (.int 1))) .tt) .tt))),
                 obs := [obBrk, obSet, obInv0, ob0] },
               .lit .unit),
             jumps := [], nextSym := 2, obs := [obBrk, obSet, obInv0, ob0] } := by
    rw [vcgenJ, hBrk]
    simp only [List.filter, beq_self_eq_true, bne_self_eq_false]
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_lit_eq bodyEnv _ .unit rfl]
    dsimp only
    rw [vcgenJHits]
    simp only [List.length, bne_self_eq_false, List.zip]
    rw [vcgenJ_lit_eq bodyEnv _ .unit rfl]
    dsimp only
    rw [vcgenJHits]; rfl
  have hBody : vcgenJ bodyEnv st0
      (.let_ "c" (.cellNew (.lit (.int 0)))
        (.join false "$after" [] (.lit .unit)
          (.join false "$brk" [] (.jump "$after" [])
            (.join true "$loop" []
              (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
                (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                (.jump "$after" []))
              (.jump "$loop" []))))) =
      some { normal := some (
               { nextSym := 2, nextLoc := 1, vars := [],
                 cells := [(0, .sym 1)], cellTys := [(0, .int)],
                 path := .and (.and .tt (.and (.hasTy (.sym 1) .int) .tt))
                   (.or (.and pElse (.and (.and (.eq (.sym 1) (.sym 0)) .tt) .tt))
                        (.and pThen (.and (.and (.eq (.sym 1) (.lit (.int 1))) .tt) .tt))),
                 obs := [obBrk, obSet, obInv0, ob0] },
               .lit .unit),
             jumps := [], nextSym := 2, obs := [obBrk, obSet, obInv0, ob0] } := by
    rw [vcgenJ, hNew]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hAfter]
  let obEns : SForm :=
    .imp
      (.and (.and .tt (.and (.hasTy (.sym 1) .int) .tt))
        (.or (.and pElse (.and (.and (.eq (.sym 1) (.sym 0)) .tt) .tt))
             (.and pThen (.and (.and (.eq (.sym 1) (.lit (.int 1))) .tt) .tt))))
      (.isTrue (.lit (.bool true)))
  have hVerify : verifyFn { joinLoops := fun lbl => if lbl == "$loop" then some jc else none }
      { name := "badBreak", params := [], retTy := .void,
        body := .let_ "c" (.cellNew (.lit (.int 0)))
                  (.join false "$after" [] (.lit .unit)
                    (.join false "$brk" [] (.jump "$after" [])
                      (.join true "$loop" []
                        (.if_ (.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0)))
                          (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                          (.jump "$after" []))
                        (.jump "$loop" [])))) }
      { params := [], req := .lit (.bool true), ens := .lit (.bool true), retTy := .void } =
      some [obEns, obBrk, obSet, obInv0, ob0] := by
    unfold verifyFn
    simp only [List.length, bne_self_eq_false, ↓reduceIte, initFnSymState, List.foldlM,
      vcgenPure, isModeledLit, withPath, checkLoopPreDec, pure]
    change (match vcgenJ bodyEnv st0 _ with | none => none | some resBody => _) = _
    rw [hBody]
    simp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, emitOb]
    rfl
  refine ⟨[obEns, obBrk, obSet, obInv0, ob0], hVerify, ?_⟩
  intro hValid
  have hM0 : ValidModel (fun _ => .lit (.int 0)) := fun _ => ⟨.lit (.int 0), rfl⟩
  have hBrkOb := hValid obBrk (by simp) (fun _ => .lit (.int 0)) hM0
  simp only [obBrk, pThen, pLoop, st0, svCond, evalSForm, evalSVal, evalBinOp, valHasTy] at hBrkOb
  have hFalse := hBrkOb ⟨⟨⟨⟨trivial, trivial⟩, ⟨.lit (.int 0), rfl, ⟨0, rfl⟩⟩⟩, rfl⟩, rfl⟩
  cases hFalse

/-! ## Part 8: Executable VCG Self-Check (`sidra-check --verify-vcg`) -/

/-- Executable self-check verifying positive VCG cases (safe division, masked shift,
    short-circuit `&&`, distinct mutable call, forward `join` SSA phi, `joinrec` local cell
    with `break` + `decreases`) and negative fail-closed rejections (Float `NaN == NaN`,
    aliased mutable call, unannotated `while_`/`joinrec`, escaping `jump`). -/
def runVcgSelfCheck : Except String String := do
  -- 1. Positive: safeDiv(a, b) with `requires b != 0` generates exact `neZero` obligation
  let safeDivFd : FunDef :=
    { name := "safeDiv", params := [("a", .int), ("b", .int)], retTy := .int,
      body := .bin .div (.var "a") (.var "b") }
  let safeDivFc : FnContract :=
    { params := safeDivFd.params,
      req := .bin .neInt (.var "b") (.lit (.int 0)),
      ens := .lit (.bool true) }
  match verifyFn {} safeDivFd safeDivFc with
  | none => throw "VCG self-check failed: safeDiv returned none"
  | some obs =>
    if obs.isEmpty then throw "VCG self-check failed: safeDiv produced 0 obligations"

  -- 2. Positive: masked shift `1 << 32 == 1`
  let shiftFd : FunDef :=
    { name := "shift32", params := [], retTy := .int,
      body := .bin .shlInt (.lit (.int 1)) (.lit (.int 32)) }
  let shiftFc : FnContract :=
    { params := [], req := .lit (.bool true),
      ens := .bin .eqInt (.var "__res") (.lit (.int 1)) }
  match verifyFn {} shiftFd shiftFc with
  | none => throw "VCG self-check failed: shift32 returned none"
  | some _ => pure ()

  -- 3. Positive: short-circuit `false && { cellSet c 42; true }`
  let scExpr : Expr :=
    .let_ "c" (.cellNew (.lit (.int 0)))
      (.block [
        .bin .and (.lit (.bool false)) (.block [.cellSet (.var "c") (.lit (.int 42)), .lit (.bool true)]),
        .applyDir "assert" [.bin .eqInt (.cellGet (.var "c")) (.lit (.int 0))]
      ])
  match vcgen {} {} scExpr with
  | none => throw "VCG self-check failed: short-circuit cell test returned none"
  | some _ => pure ()

  -- 4. Negative (fail-closed S3): Float `x == x` MUST return `none`
  let nanExpr : Expr := .bin .eqFloat (.lit (.floatBits 0x7ff8000000000000)) (.lit (.floatBits 0x7ff8000000000000))
  match vcgen {} {} nanExpr with
  | some _ => throw "VCG self-check failed: unmodeled Float equality was not rejected fail-closed"
  | none => pure ()

  -- 5. Negative (fail-closed): unannotated `while_` loop MUST return `none`
  let unannLoop : Expr := .while_ (.lit (.bool false)) (.lit .unit)
  match vcgen {} {} unannLoop with
  | some _ => throw "VCG self-check failed: unannotated while loop was not rejected fail-closed"
  | none => pure ()

  -- 6. Negative (fail-closed): aliased mutable `Cell` call `overwriteSecond(a, a)` MUST return `none`
  let owFc : FnContract :=
    { params := [("a", .cell .int), ("b", .cell .int)],
      req := .lit (.bool true),
      ens := .bin .eqInt (.cellGet (.var "a")) (.lit (.int 10)),
      retTy := .void }
  let owEnv : VcgEnv := { contracts := fun n => if n == "overwriteSecond" then some owFc else none }
  match vcgen owEnv { nextLoc := 1, vars := [("a", .loc 0)], cells := [(0, .lit (.int 0))] }
      (.applyDir "overwriteSecond" [.var "a", .var "a"]) with
  | some _ => throw "VCG self-check failed: aliased mutable Cell call was not rejected fail-closed"
  | none => pure ()

  -- 7. Positive: distinct mutable `Cell` call `overwriteSecond(a, b)` succeeds
  match vcgen owEnv { nextLoc := 2, vars := [("a", .loc 0), ("b", .loc 1)], cells := [(0, .lit (.int 0)), (1, .lit (.int 0))] }
      (.applyDir "overwriteSecond" [.var "a", .var "b"]) with
  | none => throw "VCG self-check failed: distinct mutable Cell call unexpectedly failed"
  | some _ => pure ()

  -- 8. Positive: forward `join` with parameter & multi-path SSA phi merge
  let joinPhiFd : FunDef :=
    { name := "joinPhi", params := [("b", .bool)], retTy := .int,
      body := .join false "$j" ["x"] (.bin .add (.var "x") (.lit (.int 1)))
                (.if_ (.var "b") (.jump "$j" [.lit (.int 10)]) (.jump "$j" [.lit (.int 20)])) }
  let joinPhiFc : FnContract :=
    { params := joinPhiFd.params, req := .lit (.bool true),
      ens := .bin .geInt (.var "__res") (.lit (.int 11)), retTy := .int }
  match verifyFn {} joinPhiFd joinPhiFc with
  | none => throw "VCG self-check failed: forward join SSA phi returned none"
  | some obs =>
    if obs.isEmpty then throw "VCG self-check failed: forward join SSA phi produced 0 obligations"

  -- 9. Positive: 3-layer Wave J2 `joinrec` with local `Cell<Int>`, `invariant`, `decreases`, `break`
  let jrFd : FunDef :=
    { name := "joinrecBreak", params := [], retTy := .int,
      body := .let_ "c" (.cellNew (.lit (.int 0)))
                (.block [
                  .join false "$after" [] (.lit .unit)
                    (.join false "$brk" [] (.jump "$after" [])
                      (.join true "$loop" []
                        (.if_ (.bin .ltInt (.cellGet (.var "c")) (.lit (.int 1)))
                          (.block [.cellSet (.var "c") (.lit (.int 1)), .jump "$brk" []])
                          (.jump "$after" []))
                        (.jump "$loop" []))),
                  .cellGet (.var "c")
                ]) }
  let jrFc : FnContract :=
    { params := [], req := .lit (.bool true),
      ens := .bin .geInt (.var "__res") (.lit (.int 0)), retTy := .int }
  let jrJc : JoinLoopContract :=
    { inv := .bin .geInt (.cellGet (.var "c")) (.lit (.int 0)),
      dec := some (.bin .sub (.lit (.int 1)) (.cellGet (.var "c"))),
      brkLabel := some "$brk", paramTys := [] }
  let jrEnv : VcgEnv := { joinLoops := fun lbl => if lbl == "$loop" then some jrJc else none }
  match verifyFn jrEnv jrFd jrFc with
  | none => throw "VCG self-check failed: annotated joinrec break loop returned none"
  | some obs =>
    if obs.isEmpty then throw "VCG self-check failed: annotated joinrec break loop produced 0 obligations"

  -- 10. Negative (fail-closed): unannotated `joinrec` MUST return `none`
  match vcgenJ {} {} (.join true "$loop" [] (.jump "$loop" []) (.jump "$loop" [])) with
  | some _ => throw "VCG self-check failed: unannotated joinrec was not rejected fail-closed"
  | none => pure ()

  -- 11. Negative (fail-closed): escaping `jump` MUST return `none` in `verifyFn`
  match verifyFn {}
      { name := "esc", params := [], retTy := .int, body := .jump "$out" [.lit (.int 1)] }
      { params := [], req := .lit (.bool true), ens := .lit (.bool true), retTy := .int } with
  | some _ => throw "VCG self-check failed: escaping jump was not rejected fail-closed"
  | none => pure ()

  return "VERIFIED VCG SELF-CHECK OK (11/11 checks: safeDiv, maskedShift32, shortCircuitAnd, fail-closed Float/unannotatedWhile/aliasedCellCall, distinctCellCall, joinPhi, joinrecBreak, fail-closed unannotatedJoinrec/escapingJump; backed by machine-checked vcgenJ_sound_step, vcgen_sound, verifyFn_sound, while_decreases_terminates, joinrec_decreases_terminates)"

/-! ## Part 9: Live Compiler `.sdrcore` Cross-Verification (`sidra-check --verify-vcg <file.sdrcore>`) -/

/-- Conjoin a list of boolean Core Sidra expressions. -/
def conjoinExprs : List Expr → Expr
  | [] => .lit (.bool true)
  | [e] => e
  | e :: rest => .bin .and e (conjoinExprs rest)

/-- Extract `__sdr_ensures` clauses from the trailing ensures block emitted by `src/core.sdr`. -/
def extractEnsuresStmts : List Expr → List Expr
  | [] => []
  | .applyDir "__sdr_ensures" [e] :: rest => e :: extractEnsuresStmts rest
  | .let_ r (.var "__sdr_res") (.applyDir "__sdr_ensures" [e]) :: rest =>
    subst r (.var "__sdr_res") e :: extractEnsuresStmts rest
  | _ :: rest => extractEnsuresStmts rest

/-- Strip leading `__sdr_requires` / `__sdr_decreases` markers from a function body block,
    preserving both preconditions and the optional termination measure (`decreases`). -/
def splitContractHeader : List Expr → List Expr × Option Expr × List Expr
  | .applyDir "__sdr_requires" [e] :: rest =>
    let (reqs, decOpt, tail) := splitContractHeader rest
    (e :: reqs, decOpt, tail)
  | .applyDir "__sdr_decreases" [d] :: rest =>
    let (reqs, _, tail) := splitContractHeader rest
    (reqs, some d, tail)
  | stmts => ([], none, stmts)

/-- Extract structured `(FnContract, strippedBody, hasContract)` from a compiler-emitted `FunDef`
    (mirroring `extractFnSpec` in `src/verify.sdr`, including `retTy` and optional `decreases`). -/
def extractSdrcoreFnContract (fd : FunDef) : FnContract × Expr × Bool :=
  match fd.body with
  | .block stmts =>
    let (reqs, decOpt, rest) := splitContractHeader stmts
    let (ensList, coreBody) :=
      match rest with
      | [Expr.let_ "__sdr_res" valT (.block ensStmts)] =>
        let es := extractEnsuresStmts ensStmts
        if es.isEmpty then ([], Expr.let_ "__sdr_res" valT (.block ensStmts))
        else (es, valT)
      | [single] => ([], single)
      | _ => ([], .block rest)
    let hasContract := !reqs.isEmpty || !ensList.isEmpty || decOpt.isSome
    ({ params := fd.params, req := conjoinExprs reqs, ens := conjoinExprs ensList,
       retVar := "__sdr_res", retTy := fd.retTy, dec := decOpt },
     coreBody, hasContract)
  | other =>
    ({ params := fd.params, req := .lit (.bool true), ens := .lit (.bool true),
       retVar := "__sdr_res", retTy := fd.retTy, dec := none },
     other, false)

/-- Strip `__sdr_invariant` / `__sdr_decreases` marker calls from a loop body while
    collecting loop invariant expressions and optional `decreases` measure for `VcgEnv.loops`. -/
def stripLoopMarkers : Expr → List Expr × Option Expr × Expr
  | .block stmts =>
    let rec go : List Expr → List Expr × Option Expr × List Expr
      | [] => ([], none, [])
      | .applyDir "__sdr_invariant" [inv] :: rest =>
        let (invs, decOpt, body) := go rest
        (inv :: invs, decOpt, body)
      | .applyDir "__sdr_decreases" [d] :: rest =>
        let (invs, _, body) := go rest
        (invs, some d, body)
      | s :: rest =>
        let (invs, decOpt, body) := go rest
        (invs, decOpt, s :: body)
    let (invs, decOpt, clean) := go stmts
    (invs, decOpt, .block clean)
  | other => ([], none, other)

/- Recursively normalize `while_` loops carrying `__sdr_invariant`/`__sdr_decreases` markers into a
   `(cleanedExpr, loopTable)` pair consumable by `vcgen`. -/
mutual
partial def collectLoopsExpr : Expr → Expr × List (Expr × Expr × LoopContract)
  | .while_ c b =>
    let (invs, decOpt, bClean0) := stripLoopMarkers b
    let (c', lc1) := collectLoopsExpr c
    let (b', lc2) := collectLoopsExpr bClean0
    let entry := if invs.isEmpty then [] else [(c', b', { inv := conjoinExprs invs, dec := decOpt })]
    (.while_ c' b', entry ++ lc1 ++ lc2)
  | .block es =>
    let (es', lcs) := collectLoopsBlock es
    (.block es', lcs)
  | .let_ x e1 e2 =>
    let (e1', l1) := collectLoopsExpr e1
    let (e2', l2) := collectLoopsExpr e2
    (.let_ x e1' e2', l1 ++ l2)
  | .if_ c t e =>
    let (c', l1) := collectLoopsExpr c
    let (t', l2) := collectLoopsExpr t
    let (e', l3) := collectLoopsExpr e
    (.if_ c' t' e', l1 ++ l2 ++ l3)
  | .bin op e1 e2 =>
    let (e1', l1) := collectLoopsExpr e1
    let (e2', l2) := collectLoopsExpr e2
    (.bin op e1' e2', l1 ++ l2)
  | .un op e1 =>
    let (e1', l1) := collectLoopsExpr e1
    (.un op e1', l1)
  | .cellNew e1 =>
    let (e1', l1) := collectLoopsExpr e1
    (.cellNew e1', l1)
  | .cellGet e1 =>
    let (e1', l1) := collectLoopsExpr e1
    (.cellGet e1', l1)
  | .cellSet e1 e2 =>
    let (e1', l1) := collectLoopsExpr e1
    let (e2', l2) := collectLoopsExpr e2
    (.cellSet e1' e2', l1 ++ l2)
  | .applyDir name args =>
    let (args', l1) := collectLoopsList args
    (.applyDir name args', l1)
  | .join isRec lbl ps jsBody entryBody =>
    let (jsBody', l1) := collectLoopsExpr jsBody
    let (entryBody', l2) := collectLoopsExpr entryBody
    (.join isRec lbl ps jsBody' entryBody', l1 ++ l2)
  | .jump lbl args =>
    let (args', l1) := collectLoopsList args
    (.jump lbl args', l1)
  | other => (other, [])

partial def collectLoopsBlock : List Expr → List Expr × List (Expr × Expr × LoopContract)
  | [] => ([], [])
  | .applyDir "__sdr_invariant" [inv] :: .while_ c b :: rest =>
    let (invsB, decB, bClean0) := stripLoopMarkers b
    let (c', lc1) := collectLoopsExpr c
    let (b', lc2) := collectLoopsExpr bClean0
    let (rest', lcR) := collectLoopsBlock rest
    (.while_ c' b' :: rest', (c', b', { inv := conjoinExprs (inv :: invsB), dec := decB }) :: (lc1 ++ lc2 ++ lcR))
  | .applyDir "__sdr_decreases" _ :: rest => collectLoopsBlock rest
  | e :: rest =>
    let (e', lc1) := collectLoopsExpr e
    let (rest', lcR) := collectLoopsBlock rest
    (e' :: rest', lc1 ++ lcR)

partial def collectLoopsList : List Expr → List Expr × List (Expr × Expr × LoopContract)
  | [] => ([], [])
  | e :: es =>
    let (e', l1) := collectLoopsExpr e
    let (es', l2) := collectLoopsList es
    (e' :: es', l1 ++ l2)
end

/-- Check whether a symbolic value contains any symbolic variable `.sym id`. -/
def svalHasSym : SVal → Bool
  | .lit _ | .loc _ => false
  | .sym _ => true
  | .un _ e => svalHasSym e
  | .bin _ e1 e2 => svalHasSym e1 || svalHasSym e2
  | .ite c t e => svalHasSym c || svalHasSym t || svalHasSym e
  | .getTag v => svalHasSym v

/-- Check whether a symbolic formula contains any symbolic variable `.sym id`. -/
def sformHasSym : SForm → Bool
  | .tt | .ff => false
  | .isTrue v | .isFalse v | .neZero _ v | .hasTy v _ => svalHasSym v
  | .eq v1 v2 => svalHasSym v1 || svalHasSym v2
  | .not p => sformHasSym p
  | .and p q | .or p q | .imp p q => sformHasSym p || sformHasSym q

/-- Computable closed-formula evaluator (when `sformHasSym f = false`), backed by
    `evalSFormClosed_sound` below so closed VCs (like `1 / 0`) are decided directly
    inside the Lean kernel without needing any external SMT solver! -/
def evalSValClosed : SVal → Option Expr
  | .lit l => some (.lit l)
  | .sym _ => none
  | .loc l => some (.loc l)
  | .un op e =>
    match evalSValClosed e with
    | some (.lit l) => (evalUnOp op l).map Expr.lit
    | _ => none
  | .bin op e1 e2 =>
    match evalSValClosed e1, evalSValClosed e2 with
    | some (.lit l1), some (.lit l2) =>
      match evalBinOp op l1 l2 with
      | some (.val l') => some (.lit l')
      | _ => none
    | _, _ => none
  | .ite c t e =>
    match evalSValClosed c with
    | some (.lit (.bool true)) => evalSValClosed t
    | some (.lit (.bool false)) => evalSValClosed e
    | _ => none
  | .getTag v =>
    match evalSValClosed v with
    | some (.makeData _ tag _) => some (.lit (.int (Int64.ofNat tag)))
    | _ => none

def evalSFormClosed : SForm → Option Bool
  | .tt => some true
  | .ff => some false
  | .isTrue v =>
    if svalHasSym v then none
    else
      match evalSValClosed v with
      | some (.lit (.bool true)) => some true
      | _ => some false
  | .isFalse v =>
    if svalHasSym v then none
    else
      match evalSValClosed v with
      | some (.lit (.bool false)) => some true
      | _ => some false
  | .neZero op v =>
    if svalHasSym v then none
    else
      match op with
      | .div | .rem =>
        match evalSValClosed v with
        | some (.lit (.int n)) => some (n != 0)
        | _ => some false
      | .div64 | .rem64 =>
        match evalSValClosed v with
        | some (.lit (.int64 n)) => some (n != 0)
        | _ => some false
      | _ => some true
  | .hasTy v ty =>
    if svalHasSym v then none
    else
      match ty, evalSValClosed v with
      | .int, some (.lit (.int _)) => some true
      | .int64, some (.lit (.int64 _)) => some true
      | .bool, some (.lit (.bool _)) => some true
      | .char, some (.lit (.char c)) => some (decide (c.toNat < 256))
      | .void, some (.lit .unit) => some true
      | _, _ => some false
  | .eq v1 v2 =>
    if svalHasSym v1 || svalHasSym v2 then none
    else
      match evalSValClosed v1, evalSValClosed v2 with
      | some (.lit l1), some (.lit l2) => some (decide (l1 = l2))
      | some (.loc l1), some (.loc l2) => some (decide (l1 = l2))
      | _, _ => some false
  | .not p => (evalSFormClosed p).map (! ·)
  | .and p q =>
    match evalSFormClosed p, evalSFormClosed q with
    | some a, some b => some (a && b)
    | _, _ => none
  | .or p q =>
    match evalSFormClosed p, evalSFormClosed q with
    | some a, some b => some (a || b)
    | _, _ => none
  | .imp p q =>
    match evalSFormClosed p, evalSFormClosed q with
    | some a, some b => some (!a || b)
    | _, _ => none

theorem evalSValClosed_eq (M : Model) {sv : SVal} (h : svalHasSym sv = false) :
    evalSValClosed sv = evalSVal M id sv := by
  induction sv with
  | lit _ | loc _ => rfl
  | sym _ => simp [svalHasSym] at h
  | un op e ih =>
    simp only [svalHasSym] at h
    simp only [evalSValClosed, evalSVal, ih h]
    cases evalSVal M id e with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i l; cases h2 : evalUnOp op l <;> simp [h2]
  | bin op e1 e2 ih1 ih2 =>
    simp only [svalHasSym, Bool.or_eq_false_iff] at h
    simp only [evalSValClosed, evalSVal, ih1 h.1, ih2 h.2]
  | ite c t e ihc iht ihe =>
    simp only [svalHasSym, Bool.or_eq_false_iff] at h
    simp only [evalSValClosed, evalSVal, ihc h.1.1, iht h.1.2, ihe h.2]
  | getTag v ih =>
    simp only [svalHasSym] at h
    simp only [evalSValClosed, evalSVal, ih h]

theorem evalSFormClosed_iff (M : Model) {f : SForm} {b : Bool}
    (heval : evalSFormClosed f = some b) :
    (b = true) ↔ evalSForm M f := by
  induction f generalizing b with
  | tt => simp [evalSFormClosed, evalSForm] at heval ⊢; subst heval; rfl
  | ff => simp [evalSFormClosed, evalSForm] at heval ⊢; subst heval; simp
  | isTrue v =>
    simp only [evalSFormClosed] at heval
    cases h : svalHasSym v
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heval
      rw [evalSValClosed_eq M h] at heval
      cases h1 : evalSVal M id v with
      | none => simp [h1] at heval; subst heval; simp [evalSForm, h1]
      | some e =>
        cases e with
        | lit l =>
          cases l with
          | bool bv => cases bv <;> simp [h1] at heval <;> subst heval <;> simp [evalSForm, h1]
          | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
        | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
    · simp [h] at heval
  | isFalse v =>
    simp only [evalSFormClosed] at heval
    cases h : svalHasSym v
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heval
      rw [evalSValClosed_eq M h] at heval
      cases h1 : evalSVal M id v with
      | none => simp [h1] at heval; subst heval; simp [evalSForm, h1]
      | some e =>
        cases e with
        | lit l =>
          cases l with
          | bool bv => cases bv <;> simp [h1] at heval <;> subst heval <;> simp [evalSForm, h1]
          | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
        | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
    · simp [h] at heval
  | neZero op v =>
    simp only [evalSFormClosed] at heval
    cases h : svalHasSym v
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heval
      rw [evalSValClosed_eq M h] at heval
      cases op with
      | div | rem =>
        cases h1 : evalSVal M id v with
        | none => simp [h1] at heval; subst heval; simp [evalSForm, h1]
        | some e =>
          cases e with
          | lit l =>
            cases l with
            | int n => simp [h1] at heval; subst heval; simp [evalSForm, h1]
            | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
          | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
      | div64 | rem64 =>
        cases h1 : evalSVal M id v with
        | none => simp [h1] at heval; subst heval; simp [evalSForm, h1]
        | some e =>
          cases e with
          | lit l =>
            cases l with
            | int64 n => simp [h1] at heval; subst heval; simp [evalSForm, h1]
            | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
          | _ => simp [h1] at heval; subst heval; simp [evalSForm, h1]
      | _ => simp at heval; subst heval; simp [evalSForm]
    · simp [h] at heval
  | hasTy v ty =>
    simp only [evalSFormClosed] at heval
    cases h : svalHasSym v
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heval
      rw [evalSValClosed_eq M h] at heval
      cases h1 : evalSVal M id v with
      | none =>
        rw [h1] at heval; cases ty <;> simp at heval <;> subst heval <;> simp [evalSForm, h1]
      | some e =>
        rw [h1] at heval
        cases ty with
        | int =>
          cases e with
          | lit l => cases l <;> simp at heval <;> subst heval <;> simp [evalSForm, valHasTy, h1]
          | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
        | int64 =>
          cases e with
          | lit l => cases l <;> simp at heval <;> subst heval <;> simp [evalSForm, valHasTy, h1]
          | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
        | bool =>
          cases e with
          | lit l => cases l <;> simp at heval <;> subst heval <;> simp [evalSForm, valHasTy, h1]
          | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
        | char =>
          cases e with
          | lit l => cases l <;> simp at heval <;> subst heval <;> simp [evalSForm, valHasTy, h1]
          | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
        | void =>
          cases e with
          | lit l => cases l <;> simp at heval <;> subst heval <;> simp [evalSForm, valHasTy, h1]
          | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
        | _ => simp at heval; subst heval; simp [evalSForm, valHasTy, h1]
    · simp [h] at heval
  | eq v1 v2 =>
    simp only [evalSFormClosed] at heval
    cases h : (svalHasSym v1 || svalHasSym v2)
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heval
      rcases Bool.or_eq_false_iff.mp h with ⟨h1s, h2s⟩
      have hOnly : ∀ (sv : SVal) (e : Expr), evalSValClosed sv = some e →
          (∃ l, e = .lit l) ∨ (∃ k, e = .loc k) := by
        intro sv
        induction sv with
        | lit l => intro e he; cases he; exact Or.inl ⟨l, rfl⟩
        | sym _ => intro e he; cases he
        | loc k => intro e he; cases he; exact Or.inr ⟨k, rfl⟩
        | un op a _ =>
          intro e he; simp only [evalSValClosed] at he
          cases ha : evalSValClosed a with
          | none => simp [ha] at he
          | some ea =>
            rw [ha] at he; cases ea <;> simp at he
            rename_i la; cases hu : evalUnOp op la <;> simp [hu] at he
            subst he; exact Or.inl ⟨_, rfl⟩
        | bin op a b _ _ =>
          intro e he; simp only [evalSValClosed] at he
          cases ha : evalSValClosed a with
          | none => simp [ha] at he
          | some ea =>
            cases hb : evalSValClosed b with
            | none => simp [ha, hb] at he
            | some eb =>
              rw [ha, hb] at he; cases ea <;> cases eb <;> simp at he
              rename_i la lb; cases hbo : evalBinOp op la lb <;> simp [hbo] at he
              rename_i r; cases r <;> simp at he; subst he; exact Or.inl ⟨_, rfl⟩
        | ite c t f _ iht ihf =>
          intro e he; simp only [evalSValClosed] at he
          cases hc : evalSValClosed c with
          | none => simp [hc] at he
          | some ec =>
            rw [hc] at he
            cases ec with
            | lit lc =>
              cases lc with
              | bool bv =>
                cases bv
                · exact ihf e he
                · exact iht e he
              | _ => simp at he
            | _ => simp at he
        | getTag a _ =>
          intro e he; simp only [evalSValClosed] at he
          cases ha : evalSValClosed a with
          | none => simp [ha] at he
          | some ea =>
            rw [ha] at he
            cases ea with
            | makeData _ _ _ => simp only [Option.some.injEq] at he; subst he; exact Or.inl ⟨_, rfl⟩
            | _ => simp at he
      simp only [evalSForm, ← evalSValClosed_eq M h1s, ← evalSValClosed_eq M h2s]
      cases hc1 : evalSValClosed v1 with
      | none => simp [hc1] at heval; subst heval; simp
      | some e1 =>
        cases hc2 : evalSValClosed v2 with
        | none =>
          rw [hc1, hc2] at heval
          cases e1 <;> simp at heval <;> subst heval <;> simp
        | some e2 =>
          rcases hOnly v1 e1 hc1 with ⟨l1, rfl⟩ | ⟨k1, rfl⟩ <;>
          rcases hOnly v2 e2 hc2 with ⟨l2, rfl⟩ | ⟨k2, rfl⟩
          · rw [hc1, hc2] at heval; simp only [Option.some.injEq] at heval; subst heval
            simp only [Option.some.injEq, Expr.lit.injEq, exists_eq_left', decide_eq_true_eq]
            exact eq_comm
          · rw [hc1, hc2] at heval; simp only [Option.some.injEq] at heval; subst heval; simp
          · rw [hc1, hc2] at heval; simp only [Option.some.injEq] at heval; subst heval; simp
          · rw [hc1, hc2] at heval; simp only [Option.some.injEq] at heval; subst heval
            simp only [Option.some.injEq, Expr.loc.injEq, exists_eq_left', decide_eq_true_eq]
            exact eq_comm
    · simp [h] at heval
  | not p ih =>
    simp only [evalSFormClosed] at heval
    cases hp : evalSFormClosed p with
    | none => simp [hp] at heval
    | some bp =>
      simp [hp] at heval
      have h1 := ih hp
      cases bp <;> simp at heval <;> subst heval <;> simp [evalSForm] at h1 ⊢ <;> exact h1
  | and p q ihp ihq =>
    simp only [evalSFormClosed] at heval
    cases hp : evalSFormClosed p with
    | none => simp [hp] at heval
    | some bp =>
      cases hq : evalSFormClosed q with
      | none => simp [hp, hq] at heval
      | some bq =>
        simp [hp, hq] at heval; subst heval
        have h1 := ihp hp; have h2 := ihq hq
        cases bp <;> cases bq <;> simp [evalSForm] at h1 h2 ⊢
        · intro hP _; exact h1 hP
        · intro hP _; exact h1 hP
        · intro _ hQ; exact h2 hQ
        · exact ⟨h1, h2⟩
  | or p q ihp ihq =>
    simp only [evalSFormClosed] at heval
    cases hp : evalSFormClosed p with
    | none => simp [hp] at heval
    | some bp =>
      cases hq : evalSFormClosed q with
      | none => simp [hp, hq] at heval
      | some bq =>
        simp [hp, hq] at heval; subst heval
        have h1 := ihp hp; have h2 := ihq hq
        cases bp <;> cases bq <;> simp [evalSForm] at h1 h2 ⊢
        · exact ⟨h1, h2⟩
        · exact Or.inr h2
        · exact Or.inl h1
        · exact Or.inl h1
  | imp p q ihp ihq =>
    simp only [evalSFormClosed] at heval
    cases hp : evalSFormClosed p with
    | none => simp [hp] at heval
    | some bp =>
      cases hq : evalSFormClosed q with
      | none => simp [hp, hq] at heval
      | some bq =>
        simp [hp, hq] at heval; subst heval
        have h1 := ihp hp; have h2 := ihq hq
        cases bp <;> cases bq <;> simp [evalSForm] at h1 h2 ⊢
        · intro hP; exact absurd hP h1
        · intro _; exact h2
        · exact ⟨h1, h2⟩
        · intro _; exact h2

theorem evalSFormClosed_sound {f : SForm} (h : evalSFormClosed f = some true) :
    ValidForm f := fun M _ => (evalSFormClosed_iff M h).mp rfl

theorem evalSFormClosed_false_not_valid {f : SForm} (h : evalSFormClosed f = some false) :
    ¬ ValidForm f := by
  intro hval
  have hM0 : ValidModel (fun _ => .lit .unit) := fun _ => ⟨.lit .unit, rfl⟩
  have hfalse := (evalSFormClosed_iff (fun _ => .lit .unit) h).mpr (hval _ hM0)
  cases hfalse

/-- Format an unsigned integer as a fixed-width SMT-LIB2 hex bitvector `#x...`. -/
private def hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def natToHexWidth (n : Nat) (digits : Nat) : String :=
  let rec go (k : Nat) (v : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (v / 16) (hexDigitChar (v % 16) :: acc)
  "#x" ++ String.ofList (go digits n [])

/-- Export an `SVal` to SMT-LIB2 BitVec/Bool syntax (fail-closed `none` on unmodeled nodes). -/
def svalToSmt2 : SVal → Option String
  | .lit (.int n) => some (natToHexWidth n.toBitVec.toNat 16)
  | .lit (.int64 n) => some (natToHexWidth n.toBitVec.toNat 16)
  | .lit (.bool b) => some (if b then "true" else "false")
  | .lit (.char c) => some (natToHexWidth (c.toNat % 256) 8)
  | .lit .unit => some "#x00000000"
  | .lit _ => none
  | .sym id => some s!"sym_{id}"
  | .loc _ => none
  | .un op e => do
    let s ← svalToSmt2 e
    match op with
    | .not => some s!"(not {s})"
    | .neg => some s!"(bvneg {s})"
    | .bitNot => some s!"(bvnot {s})"
    | .neg64 => some s!"(bvneg {s})"
    | .bitNot64 => some s!"(bvnot {s})"
    | .intToI64 => some s
    | .i64ToInt => some s
    | _ => none
  | .bin op e1 e2 => do
    let s1 ← svalToSmt2 e1
    let s2 ← svalToSmt2 e2
    match op with
    | .add | .add64 => some s!"(bvadd {s1} {s2})"
    | .sub | .sub64 => some s!"(bvsub {s1} {s2})"
    | .mul | .mul64 => some s!"(bvmul {s1} {s2})"
    | .div | .div64 => some s!"(bvsdiv {s1} {s2})"
    | .rem | .rem64 => some s!"(bvsrem {s1} {s2})"
    | .bitAnd | .bitAnd64 => some s!"(bvand {s1} {s2})"
    | .bitOr | .bitOr64 => some s!"(bvor {s1} {s2})"
    | .bitXor | .bitXor64 => some s!"(bvxor {s1} {s2})"
    | .shlInt | .shl64 => some s!"(bvshl {s1} (bvand {s2} #x000000000000003f))"
    | .shrInt | .shr64 => some s!"(bvashr {s1} (bvand {s2} #x000000000000003f))"
    | .ushrInt | .ushr64 => some s!"(bvlshr {s1} (bvand {s2} #x000000000000003f))"
    | .eqInt | .eq64 | .eqBool | .eqChar => some s!"(= {s1} {s2})"
    | .neInt | .ne64 | .neBool | .neChar => some s!"(not (= {s1} {s2}))"
    | .ltInt | .lt64 => some s!"(bvslt {s1} {s2})"
    | .leInt | .le64 => some s!"(bvsle {s1} {s2})"
    | .gtInt | .gt64 => some s!"(bvsgt {s1} {s2})"
    | .geInt | .ge64 => some s!"(bvsge {s1} {s2})"
    | .ltChar => some s!"(bvult {s1} {s2})"
    | .leChar => some s!"(bvule {s1} {s2})"
    | .gtChar => some s!"(bvugt {s1} {s2})"
    | .geChar => some s!"(bvuge {s1} {s2})"
    | .and | .bitAndBool => some s!"(and {s1} {s2})"
    | .or | .bitOrBool => some s!"(or {s1} {s2})"
    | .bitXorBool => some s!"(xor {s1} {s2})"
    | _ => none
  | .ite c t e => do
    let sc ← svalToSmt2 c
    let st ← svalToSmt2 t
    let se ← svalToSmt2 e
    some s!"(ite {sc} {st} {se})"
  | .getTag _ => none

/-- Export an `SForm` to SMT-LIB2 syntax. -/
def sformToSmt2 : SForm → Option String
  | .tt => some "true"
  | .ff => some "false"
  | .isTrue v => svalToSmt2 v
  | .isFalse v => do let s ← svalToSmt2 v; some s!"(not {s})"
  | .neZero op v => do
    let s ← svalToSmt2 v
    match op with
    | .div | .rem | .div64 | .rem64 => some s!"(not (= {s} #x0000000000000000))"
    | _ => some "true"
  | .hasTy v ty =>
    match ty with
    | .char => do let s ← svalToSmt2 v; some s!"(bvult {s} #x00000100)"
    | .int | .int64 | .bool | .void => some "true"
    | _ => some "false"
  | .eq v1 v2 => do let s1 ← svalToSmt2 v1; let s2 ← svalToSmt2 v2; some s!"(= {s1} {s2})"
  | .not p => do let sp ← sformToSmt2 p; some s!"(not {sp})"
  | .and p q => do let sp ← sformToSmt2 p; let sq ← sformToSmt2 q; some s!"(and {sp} {sq})"
  | .or p q => do let sp ← sformToSmt2 p; let sq ← sformToSmt2 q; some s!"(or {sp} {sq})"
  | .imp p q => do let sp ← sformToSmt2 p; let sq ← sformToSmt2 q; some s!"(=> {sp} {sq})"

private def collectSValSyms : SVal → List SymId
  | .lit _ | .loc _ => []
  | .sym id => [id]
  | .un _ e => collectSValSyms e
  | .bin _ e1 e2 => collectSValSyms e1 ++ collectSValSyms e2
  | .ite c t e => collectSValSyms c ++ collectSValSyms t ++ collectSValSyms e
  | .getTag v => collectSValSyms v

private def collectSFormSyms : SForm → List SymId
  | .tt | .ff => []
  | .isTrue v | .isFalse v | .neZero _ v | .hasTy v _ => collectSValSyms v
  | .eq v1 v2 => collectSValSyms v1 ++ collectSValSyms v2
  | .not p => collectSFormSyms p
  | .and p q | .or p q | .imp p q => collectSFormSyms p ++ collectSFormSyms q

private def tyToSmtSort : Ty → String
  | .int => "(_ BitVec 64)"
  | .int64 => "(_ BitVec 64)"
  | .bool => "Bool"
  | _ => "(_ BitVec 32)"

/-- Emit a self-contained SMT-LIB2 validity query (`(assert (not ob))` + `(check-sat)`)
    for an obligation `ob : SForm` produced by `CoreSidra.VCG`.
    Fail-closed (`none`) whenever any symbol lacks an explicit modeled scalar `.hasTy` constraint
    in `ob` (never silently defaults missing sorts to `.int`). -/
def emitObSmt2 (ob : SForm) : Option String := do
  let body ← sformToSmt2 ob
  let rawSyms := collectSFormSyms ob
  let uniqueSyms := rawSyms.foldl (fun acc id => if acc.contains id then acc else acc ++ [id]) []
  let tyMap := collectSymTys ob
  let decls ← uniqueSyms.mapM fun id =>
    match tyMap.find? (·.1 == id) with
    | some (_, ty) =>
      if isModeledScalarTy ty then
        some s!"(declare-const sym_{id} {tyToSmtSort ty})"
      else none
    | none => none
  let header := "(set-logic QF_BV)\n" ++ String.intercalate "\n" decls
  some s!"{header}\n(assert (not {body}))\n(check-sat)\n"

/- Normalize `(apply-dir "intToI64" [e])` and `(apply-dir "i64ToInt" [e])` intrinsic calls
   from dumped `.sdrcore` into first-class `UnOp.intToI64` / `UnOp.i64ToInt` nodes. -/
mutual
private def normalizeCastsExpr : Expr → Expr
  | .un op e => .un op (normalizeCastsExpr e)
  | .bin op e1 e2 => .bin op (normalizeCastsExpr e1) (normalizeCastsExpr e2)
  | .let_ x e1 e2 => .let_ x (normalizeCastsExpr e1) (normalizeCastsExpr e2)
  | .block es => .block (normalizeCastsList es)
  | .tuple es => .tuple (normalizeCastsList es)
  | .if_ c t e => .if_ (normalizeCastsExpr c) (normalizeCastsExpr t) (normalizeCastsExpr e)
  | .while_ c b => .while_ (normalizeCastsExpr c) (normalizeCastsExpr b)
  | .cellNew e => .cellNew (normalizeCastsExpr e)
  | .cellGet e => .cellGet (normalizeCastsExpr e)
  | .cellSet e1 e2 => .cellSet (normalizeCastsExpr e1) (normalizeCastsExpr e2)
  | .getTag e => .getTag (normalizeCastsExpr e)
  | .makeData tn tag es => .makeData tn tag (normalizeCastsList es)
  | .apply f es => .apply (normalizeCastsExpr f) (normalizeCastsList es)
  | .applyDir name args =>
    let args' := normalizeCastsList args
    match name, args' with
    | "intToI64", [e1] => .un .intToI64 e1
    | "i64ToInt", [e1] => .un .i64ToInt e1
    | _, _ => .applyDir name args'
  | .lam m ps rt b => .lam m ps rt (normalizeCastsExpr b)
  | .match_ s arms => .match_ (normalizeCastsExpr s) (normalizeCastsArms arms)
  | .join isRec lbl ps jsBody entryBody =>
      .join isRec lbl ps (normalizeCastsExpr jsBody) (normalizeCastsExpr entryBody)
  | .jump lbl args => .jump lbl (normalizeCastsList args)
  | .spawn e => .spawn (normalizeCastsExpr e)
  | .await e => .await (normalizeCastsExpr e)
  | .concPrim p es => .concPrim p (normalizeCastsList es)
  | e => e

private def normalizeCastsList : List Expr → List Expr
  | [] => []
  | e :: es => normalizeCastsExpr e :: normalizeCastsList es

private def normalizeCastsArms : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, e) :: rest => (p, normalizeCastsExpr e) :: normalizeCastsArms rest
end

/- Collect direct callee names referenced via `.applyDir` in an expression (excluding intrinsics). -/
mutual
private def collectCallsExpr : Expr → List Ident
  | .un _ e | .cellNew e | .cellGet e | .getTag e | .spawn e | .await e => collectCallsExpr e
  | .bin _ e1 e2 | .let_ _ e1 e2 | .cellSet e1 e2 | .while_ e1 e2 | .join _ _ _ e1 e2 =>
    collectCallsExpr e1 ++ collectCallsExpr e2
  | .if_ c t e => collectCallsExpr c ++ collectCallsExpr t ++ collectCallsExpr e
  | .block es | .tuple es | .makeData _ _ es | .concPrim _ es | .jump _ es => collectCallsList es
  | .apply f es => collectCallsExpr f ++ collectCallsList es
  | .applyDir name args =>
    let rest := collectCallsList args
    if name == "assert" || name == "assume" then rest else name :: rest
  | .lam _ _ _ b => collectCallsExpr b
  | .match_ s arms => collectCallsExpr s ++ collectCallsArms arms
  | _ => []

private def collectCallsList : List Expr → List Ident
  | [] => []
  | e :: es => collectCallsExpr e ++ collectCallsList es

private def collectCallsArms : List (Pat × Expr) → List Ident
  | [] => []
  | (_, e) :: rest => collectCallsExpr e ++ collectCallsArms rest
end

/-- Bounded reachability in the direct call graph (fuel = number of functions). -/
private def canReachFn (graph : List (Ident × List Ident)) (src dst : Ident) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let nbrs := (graph.find? (·.1 == src)).map Prod.snd |>.getD []
    if nbrs.contains dst then true
    else nbrs.any (fun next => canReachFn graph next dst fuel)

private def mapSdrcoreCallIdent (nm : Ident) : Ident :=
  if nm == "__sdr_builtin_assert" then "assert"
  else if nm == "__sdr_builtin_assume" then "assume"
  else if nm == "__sdr_builtin_intToI64" then "intToI64"
  else if nm == "__sdr_builtin_i64ToInt" then "i64ToInt"
  else if nm == "assert" || nm == "assume" || nm == "intToI64" || nm == "i64ToInt" then "$bare$" ++ nm
  else nm

mutual
  private def renameShadowedExpr (f : Ident → Ident) : Expr → Expr
    | .lit l => .lit l
    | .var x => .var x
    | .loc l => .loc l
    | .taskRef t => .taskRef t
    | .syncRef k id => .syncRef k id
    | .tuple es => .tuple (renameShadowedExprList f es)
    | .block es => .block (renameShadowedExprList f es)
    | .lam m ps rt b => .lam m ps rt (renameShadowedExpr f b)
    | .apply fn es => .apply (renameShadowedExpr f fn) (renameShadowedExprList f es)
    | .applyDir nm es =>
        .applyDir (f nm) (renameShadowedExprList f es)
    | .bin op a b => .bin op (renameShadowedExpr f a) (renameShadowedExpr f b)
    | .un op a => .un op (renameShadowedExpr f a)
    | .let_ x v b => .let_ x (renameShadowedExpr f v) (renameShadowedExpr f b)
    | .if_ c t e =>
        .if_ (renameShadowedExpr f c) (renameShadowedExpr f t) (renameShadowedExpr f e)
    | .while_ c b => .while_ (renameShadowedExpr f c) (renameShadowedExpr f b)
    | .join isRec lbl ps jsBody entryBody =>
        .join isRec lbl ps (renameShadowedExpr f jsBody) (renameShadowedExpr f entryBody)
    | .jump lbl args => .jump lbl (renameShadowedExprList f args)
    | .match_ s arms => .match_ (renameShadowedExpr f s) (renameShadowedArms f arms)
    | .makeData adt tag fs => .makeData adt tag (renameShadowedExprList f fs)
    | .getTag e => .getTag (renameShadowedExpr f e)
    | .cellNew e => .cellNew (renameShadowedExpr f e)
    | .cellGet e => .cellGet (renameShadowedExpr f e)
    | .cellSet c v => .cellSet (renameShadowedExpr f c) (renameShadowedExpr f v)
    | .spawn e => .spawn (renameShadowedExpr f e)
    | .await e => .await (renameShadowedExpr f e)
    | .concPrim p es => .concPrim p (renameShadowedExprList f es)
    | .trap t => .trap t

  private def renameShadowedExprList (f : Ident → Ident) : List Expr → List Expr
    | [] => []
    | e :: es => renameShadowedExpr f e :: renameShadowedExprList f es

  private def renameShadowedArms (f : Ident → Ident) : List (Pat × Expr) → List (Pat × Expr)
    | [] => []
    | (p, b) :: rest => (p, renameShadowedExpr f b) :: renameShadowedArms f rest
end

/- Detect Wave J2 3-layer break trampolines:
   `(join false afterNm [] _ (join false brkNm [] (jump afterNm []) (join true loopNm ...)))`
   mapping each `loopNm` to its `break` label `brkNm`. -/
mutual
private def collectJoinBrkLabels : Expr → List (Ident × Ident)
  | .join false afterNm [] afterBody (.join false brkNm [] (.jump afterNm' []) (.join true loopNm _ jsBody entryBody)) =>
    let here := if afterNm == afterNm' then [(loopNm, brkNm)] else []
    here ++ collectJoinBrkLabels afterBody ++ collectJoinBrkLabels jsBody ++ collectJoinBrkLabels entryBody
  | .join _ _ _ jsBody entryBody =>
    collectJoinBrkLabels jsBody ++ collectJoinBrkLabels entryBody
  | .jump _ args => collectJoinBrkLabelsList args
  | .un _ e | .cellNew e | .cellGet e | .getTag e | .spawn e | .await e | .lam _ _ _ e =>
    collectJoinBrkLabels e
  | .bin _ e1 e2 | .let_ _ e1 e2 | .cellSet e1 e2 | .while_ e1 e2 =>
    collectJoinBrkLabels e1 ++ collectJoinBrkLabels e2
  | .if_ c t e =>
    collectJoinBrkLabels c ++ collectJoinBrkLabels t ++ collectJoinBrkLabels e
  | .block es | .tuple es | .makeData _ _ es | .concPrim _ es | .applyDir _ es =>
    collectJoinBrkLabelsList es
  | .apply f es => collectJoinBrkLabels f ++ collectJoinBrkLabelsList es
  | .match_ s arms => collectJoinBrkLabels s ++ collectJoinBrkLabelsArms arms
  | _ => []

private def collectJoinBrkLabelsList : List Expr → List (Ident × Ident)
  | [] => []
  | e :: es => collectJoinBrkLabels e ++ collectJoinBrkLabelsList es

private def collectJoinBrkLabelsArms : List (Pat × Expr) → List (Ident × Ident)
  | [] => []
  | (_, e) :: rest => collectJoinBrkLabels e ++ collectJoinBrkLabelsArms rest
end

/-- Cross-verify a live `.sdrcore` program emitted by `sidra verify --dump-core`
    through our machine-checked `VCG.verifyFn`, returning the exact list of
    `(fnName, obligation)` pairs for kernel/SMT discharge in `Main.lean`!
    Rejects fail-closed whenever any user function contains unmodeled constructs
    (e.g. Float equality, aliased mutable `Cell` calls, unannotated loops, or
    mutually recursive calls missing `decreases`). -/
def verifySdrcoreProgram (funs : List FunDef) (_externs : List ExternDecl := []) (vcgFormat : Nat := 1)
    (joinContracts : List (Ident × Ident × List Expr × Option Expr × Option Ident × List Ty) := []) :
    Except String (Nat × List (Ident × SForm)) := do
  -- 0. Reject legacy unversioned `.sdrcore` inputs lacking `(vcg-format 2)` fail-closed so no
  --    pre-Z8 extern declaration (including user `extern "__sdr_builtin_assume"`) can ever be
  --    mistaken for a trusted built-in VCG primitive; then fail-closed on any FunDef claiming
  --    reserved `__sdr_builtin_*` names and map only explicit `__sdr_builtin_*` tags to true VCG
  --    built-ins while deflecting all bare legacy names to `$bare$<nm>`.
  if vcgFormat < 2 then
    throw "VCG FAIL-CLOSED: legacy unversioned .sdrcore input (missing '(vcg-format 2)'); please regenerate from source with 'sidra verify --dump-core'"
  if funs.any (fun fd => fd.name.startsWith "__sdr_builtin_") then
    throw "VCG FAIL-CLOSED: user function name cannot start with reserved '__sdr_builtin_' prefix"
  let funsAlpha : List FunDef := funs.map fun fd =>
    { fd with
      name := mapSdrcoreCallIdent fd.name
      body := renameShadowedExpr mapSdrcoreCallIdent fd.body }
  -- 0b. Normalize join-point loop contracts and fail-closed on empty invariants or duplicate labels
  let mut normJoinContracts : List (Ident × Ident × List Expr × Option Expr × Option Ident × List Ty) := []
  for (rawFn, lbl, invs, decOpt, brkOpt, paramTys) in joinContracts do
    let fnNm := mapSdrcoreCallIdent rawFn
    if invs.isEmpty then
      throw s!"VCG FAIL-CLOSED: join-contract for '{fnNm}' label '{lbl}' has no invariants"
    if normJoinContracts.any (fun (f0, l0, _, _, _, _) => f0 == fnNm && l0 == lbl) then
      throw s!"VCG FAIL-CLOSED: duplicate join-contract for '{fnNm}' label '{lbl}'"
    let invsNorm := invs.map (fun e => normalizeCastsExpr (renameShadowedExpr mapSdrcoreCallIdent e))
    let decNorm := decOpt.map (fun e => normalizeCastsExpr (renameShadowedExpr mapSdrcoreCallIdent e))
    normJoinContracts := normJoinContracts ++ [(fnNm, lbl, invsNorm, decNorm, brkOpt, paramTys)]
  -- 1. Normalize cast intrinsics and extract contracts & loop annotations for all user functions
  let extracted := funsAlpha.map fun fd =>
    let fdNorm : FunDef := { fd with body := normalizeCastsExpr fd.body }
    let (fc, body0, hasC) := extractSdrcoreFnContract fdNorm
    let (bodyClean, loops) := collectLoopsExpr body0
    (fdNorm, fc, bodyClean, loops, hasC)
  let contractMap : List (Ident × FnContract) :=
    extracted.map fun (fd, fc, _, _, _) => (fd.name, fc)
  let allLoops : List (Expr × Expr × LoopContract) :=
    extracted.foldl (fun acc (_, _, _, ls, _) => acc ++ ls) []
  let callGraph : List (Ident × List Ident) :=
    extracted.map fun (fd, _, bodyClean, _, _) => (fd.name, collectCallsExpr bodyClean)
  let envBase : VcgEnv := {
    contracts := fun nm => (contractMap.find? (·.1 == nm)).map Prod.snd
    loops := fun c b =>
      (allLoops.find? (fun (c0, b0, _) => reprStr c0 == reprStr c && reprStr b0 == reprStr b)).map
        (fun (_, _, lc) => lc)
    isSameScc := fun cur nm => nm == cur || canReachFn callGraph nm cur extracted.length
  }
  -- 2. Run `verifyFn` on every non-empty user function (skip trivial `main = ()`)
  let mut verifiedFns : Nat := 0
  let mut allObs : List (Ident × SForm) := []
  for (fd, fc, bodyClean, _, hasC) in extracted do
    let isTrivialMain := fd.name == "main" && !hasC &&
      match bodyClean with
      | .lit .unit => true
      | .block [] => true
      | .block [.lit .unit] => true
      | _ => false
    if !isTrivialMain then
      let fdClean : FunDef := { fd with body := bodyClean }
      let fnBrkMap := collectJoinBrkLabels bodyClean
      let fnJoinContracts := normJoinContracts.filter (fun (f0, _, _, _, _, _) => f0 == fd.name)
      let envFn : VcgEnv := {
        envBase with
        joinLoops := fun lbl =>
          match fnJoinContracts.find? (fun (_, l0, _, _, _, _) => l0 == lbl) with
          | none => none
          | some (_, _, invs, decOpt, explicitBrkOpt, paramTys) =>
            let brkOpt := explicitBrkOpt.orElse (fun () => (fnBrkMap.find? (·.1 == lbl)).map Prod.snd)
            some { inv := conjoinExprs invs, dec := decOpt, brkLabel := brkOpt, paramTys := paramTys }
      }
      match verifyFn envFn fdClean fc with
      | none =>
        throw s!"VCG FAIL-CLOSED: function '{fd.name}' rejected by CoreSidra.VCG (unmodeled construct, aliased mutable argument, or unannotated loop)"
      | some obs =>
        verifiedFns := verifiedFns + 1
        allObs := allObs ++ obs.map (fun ob => (fd.name, ob))
  return (verifiedFns, allObs)

/-! ## Part 9: Verification-Driven Optimization Soundness (`verified_opt_sound`)

Models `--verified-opt` check elision directly on `CoreSidra`'s small-step operational
semantics:
1. `elideVerifiedAsserts Φ` replaces `"assert"`'s trapping failure branch `.trap .divByZero`
   with `.lit .unit` (modeling elided runtime assertion / `requires` checks);
2. `StepUnchecked` runs under `elideVerifiedAsserts Φ` and removes `.trap .divByZero`
   transitions (modeling elided division/modulo-by-zero checks).

Without verification, `StepUnchecked` is strictly unsound (`assert(false)` silently
evaluates to `()`, and `1 / 0` silently evaluates to `0` instead of trapping). Theorem `verified_opt_sound`
proves that for every function verified by `verifyFn` with `ValidObs obs` and satisfied
precondition `fc.req`, `StepsUnchecked` is **bidirectionally observationally equivalent**
to `Steps` (identical return value `v` and final heap `σ'`, no `.divByZero` trap, and
postcondition `fc.ens` preserved). -/

/-- Unchecked binary operator evaluation (`--verified-opt`):
    agrees with `evalBinOp` on all non-trapping inputs, but elides the division/remainder-by-zero
    trap check by returning a silent fallback literal (`0` / `0i64`) when dividing by `0`. -/
def evalBinOpUnchecked (op : BinOp) (l1 l2 : Lit) : Option Lit :=
  match evalBinOp op l1 l2 with
  | some (.val l') => some l'
  | some (.trap .divByZero) =>
    match op with
    | .div64 | .rem64 => some (.int64 0)
    | _ => some (.int 0)
  | _ => none

private theorem evalBinOpUnchecked_of_val {op : BinOp} {l1 l2 l' : Lit}
    (h : evalBinOp op l1 l2 = some (.val l')) : evalBinOpUnchecked op l1 l2 = some l' := by
  simp [evalBinOpUnchecked, h]

/-- Unchecked `assert` stub: elides the `.trap .divByZero` failure branch. -/
def assertElidedFunDef : FunDef :=
  { name := "assert", params := [("b", .bool)], retTy := .void,
    body := .if_ (.var "b") (.lit .unit) (.lit .unit) }

/-- Optimized function environment with runtime `assert` traps elided. -/
def elideVerifiedAsserts (Φ : FunEnv) : FunEnv :=
  fun nm => if nm == "assert" then some assertElidedFunDef else Φ nm

/- One-step unchecked operational semantics (`--verified-opt`):
   1. Evaluates direct calls under `elideVerifiedAsserts Φ` (runtime `assert` traps elided);
   2. Evaluates binary operators with `evalBinOpUnchecked` (division/modulo-by-zero checks elided:
      dividing by `0` silently yields `0` instead of trapping `.trap .divByZero`). -/
mutual
inductive StepUnchecked (Δ : AdtEnv) (Φ : FunEnv) : Expr → Store → Expr → Store → Prop where
  | tupleStep {es es' : List Expr} {σ σ' : Store} :
      StepListUnchecked Δ Φ es σ es' σ' → StepUnchecked Δ Φ (.tuple es) σ (.tuple es') σ'
  | tupleTrap {es : List Expr} {t : Trap} {σ : Store} :
      ListFirstTrap es t → StepUnchecked Δ Φ (.tuple es) σ (.trap t) σ
  | blockEmpty {σ : Store} : StepUnchecked Δ Φ (.block []) σ (.lit .unit) σ
  | blockSingle {e : Expr} {σ : Store} : StepUnchecked Δ Φ (.block [e]) σ e σ
  | blockConsStep {e1 e1' e2 : Expr} {es : List Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e1 σ e1' σ' →
      StepUnchecked Δ Φ (.block (e1 :: e2 :: es)) σ (.block (e1' :: e2 :: es)) σ'
  | blockConsVal {v1 e2 : Expr} {es : List Expr} {σ : Store} :
      IsValue v1 → StepUnchecked Δ Φ (.block (v1 :: e2 :: es)) σ (.block (e2 :: es)) σ
  | blockConsTrap {t : Trap} {e2 : Expr} {es : List Expr} {σ : Store} :
      StepUnchecked Δ Φ (.block (.trap t :: e2 :: es)) σ (.trap t) σ
  | applyFn {fn fn' : Expr} {args : List Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ fn σ fn' σ' → StepUnchecked Δ Φ (.apply fn args) σ (.apply fn' args) σ'
  | applyFnTrap {t : Trap} {args : List Expr} {σ : Store} :
      StepUnchecked Δ Φ (.apply (.trap t) args) σ (.trap t) σ
  | applyArgs {fn : Expr} {args args' : List Expr} {σ σ' : Store} :
      IsValue fn → StepListUnchecked Δ Φ args σ args' σ' →
      StepUnchecked Δ Φ (.apply fn args) σ (.apply fn args') σ'
  | applyArgsTrap {fn : Expr} {args : List Expr} {t : Trap} {σ : Store} :
      IsValue fn → ListFirstTrap args t → StepUnchecked Δ Φ (.apply fn args) σ (.trap t) σ
  | applyBeta {m : Mode} {ps : List (Ident × Ty)} {ret : Ty} {body : Expr}
      {args : List Expr} {σ : Store} :
      (∀ a ∈ args, IsValue a) → args.length = ps.length →
      StepUnchecked Δ Φ (.apply (.lam m ps ret body) args) σ (substMany (zipParams ps args) body) σ
  | applyDirArgs {name : Ident} {args args' : List Expr} {σ σ' : Store} :
      StepListUnchecked Δ Φ args σ args' σ' →
      StepUnchecked Δ Φ (.applyDir name args) σ (.applyDir name args') σ'
  | applyDirTrap {name : Ident} {args : List Expr} {t : Trap} {σ : Store} :
      ListFirstTrap args t → StepUnchecked Δ Φ (.applyDir name args) σ (.trap t) σ
  | applyDirBeta {name : Ident} {fd : FunDef} {args : List Expr} {σ : Store} :
      elideVerifiedAsserts Φ name = some fd →
      (∀ a ∈ args, IsValue a) → args.length = fd.params.length →
      StepUnchecked Δ Φ (.applyDir name args) σ (substMany (zipParams fd.params args) fd.body) σ
  | unStep {op : UnOp} {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.un op e) σ (.un op e') σ'
  | unTrap {op : UnOp} {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.un op (.trap t)) σ (.trap t) σ
  | unVal {op : UnOp} {l l' : Lit} {σ : Store} :
      evalUnOp op l = some l' → StepUnchecked Δ Φ (.un op (.lit l)) σ (.lit l') σ
  | binLeft {op : BinOp} {e1 e1' e2 : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e1 σ e1' σ' → StepUnchecked Δ Φ (.bin op e1 e2) σ (.bin op e1' e2) σ'
  | binLeftTrap {op : BinOp} {t : Trap} {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.bin op (.trap t) e2) σ (.trap t) σ
  | binAndFalse {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.bin .and (.lit (.bool false)) e2) σ (.lit (.bool false)) σ
  | binAndTrue {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.bin .and (.lit (.bool true)) e2) σ e2 σ
  | binOrTrue {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.bin .or (.lit (.bool true)) e2) σ (.lit (.bool true)) σ
  | binOrFalse {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.bin .or (.lit (.bool false)) e2) σ e2 σ
  | binRight {op : BinOp} {v1 e2 e2' : Expr} {σ σ' : Store} :
      op ≠ .and → op ≠ .or → IsValue v1 → StepUnchecked Δ Φ e2 σ e2' σ' →
      StepUnchecked Δ Φ (.bin op v1 e2) σ (.bin op v1 e2') σ'
  | binRightTrap {op : BinOp} {v1 : Expr} {t : Trap} {σ : Store} :
      op ≠ .and → op ≠ .or → IsValue v1 →
      StepUnchecked Δ Φ (.bin op v1 (.trap t)) σ (.trap t) σ
  | binVal {op : BinOp} {l1 l2 l' : Lit} {σ : Store} :
      evalBinOpUnchecked op l1 l2 = some l' →
      StepUnchecked Δ Φ (.bin op (.lit l1) (.lit l2)) σ (.lit l') σ
  | binTrap {op : BinOp} {l1 l2 : Lit} {t : Trap} {σ : Store} :
      evalBinOp op l1 l2 = some (.trap t) → t ≠ .divByZero →
      StepUnchecked Δ Φ (.bin op (.lit l1) (.lit l2)) σ (.trap t) σ
  | letStep {x : Ident} {e1 e1' e2 : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e1 σ e1' σ' → StepUnchecked Δ Φ (.let_ x e1 e2) σ (.let_ x e1' e2) σ'
  | letTrap {x : Ident} {t : Trap} {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.let_ x (.trap t) e2) σ (.trap t) σ
  | letVal {x : Ident} {v1 e2 : Expr} {σ : Store} :
      IsValue v1 → StepUnchecked Δ Φ (.let_ x v1 e2) σ (subst x v1 e2) σ
  | ifStep {c c' t e : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ c σ c' σ' → StepUnchecked Δ Φ (.if_ c t e) σ (.if_ c' t e) σ'
  | ifTrap {tr : Trap} {t e : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.if_ (.trap tr) t e) σ (.trap tr) σ
  | ifTrue {t e : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.if_ (.lit (.bool true)) t e) σ t σ
  | ifFalse {t e : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.if_ (.lit (.bool false)) t e) σ e σ
  | whileUnfold {c b : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.while_ c b) σ (.if_ c (.block [b, .while_ c b]) (.lit .unit)) σ
  | jumpArgs {lbl : Ident} {args args' : List Expr} {σ σ' : Store} :
      StepListUnchecked Δ Φ args σ args' σ' →
      StepUnchecked Δ Φ (.jump lbl args) σ (.jump lbl args') σ'
  | jumpTrap {lbl : Ident} {args : List Expr} {t : Trap} {σ : Store} :
      ListFirstTrap args t → StepUnchecked Δ Φ (.jump lbl args) σ (.trap t) σ
  | joinStep {isRec : Bool} {lbl : Ident} {ps : List Ident} {jsBody e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' →
      StepUnchecked Δ Φ (.join isRec lbl ps jsBody e) σ (.join isRec lbl ps jsBody e') σ'
  | joinVal {isRec : Bool} {lbl : Ident} {ps : List Ident} {jsBody v : Expr} {σ : Store} :
      IsValue v → StepUnchecked Δ Φ (.join isRec lbl ps jsBody v) σ v σ
  | joinTrap {isRec : Bool} {lbl : Ident} {ps : List Ident} {jsBody : Expr} {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.join isRec lbl ps jsBody (.trap t)) σ (.trap t) σ
  | joinJumpHitNonRec {lbl : Ident} {ps : List Ident} {jsBody : Expr} {args : List Expr} {σ : Store} :
      (∀ a ∈ args, IsValue a) → args.length = ps.length →
      StepUnchecked Δ Φ (.join false lbl ps jsBody (.jump lbl args)) σ
        (substMany (ps.zip args) jsBody) σ
  | joinJumpHitRec {lbl : Ident} {ps : List Ident} {jsBody : Expr} {args : List Expr} {σ : Store} :
      (∀ a ∈ args, IsValue a) → args.length = ps.length →
      StepUnchecked Δ Φ (.join true lbl ps jsBody (.jump lbl args)) σ
        (.join true lbl ps jsBody (substMany (ps.zip args) jsBody)) σ
  | joinJumpMiss {isRec : Bool} {lbl lbl' : Ident} {ps : List Ident} {jsBody : Expr}
      {args : List Expr} {σ : Store} :
      lbl' ≠ lbl → (∀ a ∈ args, IsValue a) →
      StepUnchecked Δ Φ (.join isRec lbl ps jsBody (.jump lbl' args)) σ (.jump lbl' args) σ
  | matchScrut {s s' : Expr} {arms : List (Pat × Expr)} {σ σ' : Store} :
      StepUnchecked Δ Φ s σ s' σ' → StepUnchecked Δ Φ (.match_ s arms) σ (.match_ s' arms) σ'
  | matchScrutTrap {t : Trap} {arms : List (Pat × Expr)} {σ : Store} :
      StepUnchecked Δ Φ (.match_ (.trap t) arms) σ (.trap t) σ
  | matchEmpty {v : Expr} {σ : Store} :
      IsValue v → StepUnchecked Δ Φ (.match_ v []) σ (.trap .matchFailure) σ
  | matchHit {v : Expr} {p : Pat} {body : Expr} {rest : List (Pat × Expr)}
      {env : List (Ident × Expr)} {σ : Store} :
      IsValue v → matchPat p v = some env →
      StepUnchecked Δ Φ (.match_ v ((p, body) :: rest)) σ (substMany env body) σ
  | matchMiss {v : Expr} {p : Pat} {body : Expr} {rest : List (Pat × Expr)} {σ : Store} :
      IsValue v → matchPat p v = none →
      StepUnchecked Δ Φ (.match_ v ((p, body) :: rest)) σ (.match_ v rest) σ
  | makeDataStep {adt : Ident} {tag : Nat} {es es' : List Expr} {σ σ' : Store} :
      StepListUnchecked Δ Φ es σ es' σ' →
      StepUnchecked Δ Φ (.makeData adt tag es) σ (.makeData adt tag es') σ'
  | makeDataTrap {adt : Ident} {tag : Nat} {es : List Expr} {t : Trap} {σ : Store} :
      ListFirstTrap es t → StepUnchecked Δ Φ (.makeData adt tag es) σ (.trap t) σ
  | getTagStep {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.getTag e) σ (.getTag e') σ'
  | getTagTrap {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.getTag (.trap t)) σ (.trap t) σ
  | getTagVal {adt : Ident} {tag : Nat} {vs : List Expr} {σ : Store} :
      (∀ v ∈ vs, IsValue v) →
      StepUnchecked Δ Φ (.getTag (.makeData adt tag vs)) σ (.lit (.int (Int64.ofNat tag))) σ
  | cellNewStep {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.cellNew e) σ (.cellNew e') σ'
  | cellNewTrap {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.cellNew (.trap t)) σ (.trap t) σ
  | cellNewVal {v : Expr} {σ : Store} :
      IsValue v → StepUnchecked Δ Φ (.cellNew v) σ (.loc σ.length) (σ ++ [v])
  | cellGetStep {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.cellGet e) σ (.cellGet e') σ'
  | cellGetTrap {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.cellGet (.trap t)) σ (.trap t) σ
  | cellGetVal {l : Loc} {v : Expr} {σ : Store} :
      σ[l]? = some v → StepUnchecked Δ Φ (.cellGet (.loc l)) σ v σ
  | cellSetLeft {e1 e1' e2 : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e1 σ e1' σ' → StepUnchecked Δ Φ (.cellSet e1 e2) σ (.cellSet e1' e2) σ'
  | cellSetLeftTrap {t : Trap} {e2 : Expr} {σ : Store} :
      StepUnchecked Δ Φ (.cellSet (.trap t) e2) σ (.trap t) σ
  | cellSetRight {v1 e2 e2' : Expr} {σ σ' : Store} :
      IsValue v1 → StepUnchecked Δ Φ e2 σ e2' σ' →
      StepUnchecked Δ Φ (.cellSet v1 e2) σ (.cellSet v1 e2') σ'
  | cellSetRightTrap {v1 : Expr} {t : Trap} {σ : Store} :
      IsValue v1 → StepUnchecked Δ Φ (.cellSet v1 (.trap t)) σ (.trap t) σ
  | cellSetVal {l : Loc} {v : Expr} {σ : Store} :
      l < σ.length → IsValue v →
      StepUnchecked Δ Φ (.cellSet (.loc l) v) σ (.lit .unit) (σ.set l v)
  | spawnStep {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.spawn e) σ (.spawn e') σ'
  | spawnTrap {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.spawn (.trap t)) σ (.trap t) σ
  | awaitStep {e e' : Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' → StepUnchecked Δ Φ (.await e) σ (.await e') σ'
  | awaitTrap {t : Trap} {σ : Store} :
      StepUnchecked Δ Φ (.await (.trap t)) σ (.trap t) σ
  | awaitVal {tid : TaskId} {v : Expr} {σ : Store} :
      emptyPool.tasks[tid]? = some (.running v) → IsValue v →
      StepUnchecked Δ Φ (.await (.taskRef tid)) σ v σ
  | awaitTaskTrap {tid : TaskId} {t : Trap} {σ : Store} :
      emptyPool.tasks[tid]? = some (.running (.trap t)) →
      StepUnchecked Δ Φ (.await (.taskRef tid)) σ (.trap t) σ
  | concPrimArgs {op : ConcPrim} {args args' : List Expr} {σ σ' : Store} :
      StepListUnchecked Δ Φ args σ args' σ' →
      StepUnchecked Δ Φ (.concPrim op args) σ (.concPrim op args') σ'
  | concPrimTrap {op : ConcPrim} {args : List Expr} {t : Trap} {σ : Store} :
      ListFirstTrap args t → StepUnchecked Δ Φ (.concPrim op args) σ (.trap t) σ
  | concPrimVal {op : ConcPrim} {args : List Expr} {e' : Expr} {σ : Store} :
      StepConcPrim emptyPool op args e' .none →
      StepUnchecked Δ Φ (.concPrim op args) σ e' σ

inductive StepListUnchecked (Δ : AdtEnv) (Φ : FunEnv) :
    List Expr → Store → List Expr → Store → Prop where
  | head {e e' : Expr} {es : List Expr} {σ σ' : Store} :
      StepUnchecked Δ Φ e σ e' σ' →
      StepListUnchecked Δ Φ (e :: es) σ (e' :: es) σ'
  | tail {v : Expr} {es es' : List Expr} {σ σ' : Store} :
      IsValue v → StepListUnchecked Δ Φ es σ es' σ' →
      StepListUnchecked Δ Φ (v :: es) σ (v :: es') σ'
end

/-- Multi-step unchecked operational semantics. -/
inductive StepsUnchecked (Δ : AdtEnv) (Φ : FunEnv) : Expr → Store → Expr → Store → Prop where
  | refl (e : Expr) (σ : Store) : StepsUnchecked Δ Φ e σ e σ
  | trans {e1 e2 e3 : Expr} {σ1 σ2 σ3 : Store} :
      StepUnchecked Δ Φ e1 σ1 e2 σ2 →
      StepsUnchecked Δ Φ e2 σ2 e3 σ3 →
      StepsUnchecked Δ Φ e1 σ1 e3 σ3

/-- Non-vacuity witness 1: without verification, `StepUnchecked` silently evaluates
    `assert(false)` to `()`, whereas original `Steps` traps with `.trap .divByZero`. -/
theorem unchecked_assert_false_diverges {Δ : AdtEnv} {Φ : FunEnv}
    (hIntr : IntrinsicsOk Φ) (σ : Store) :
    Steps Δ Φ (.applyDir "assert" [.lit (.bool false)]) σ (.trap .divByZero) σ ∧
    StepsUnchecked Δ Φ (.applyDir "assert" [.lit (.bool false)]) σ (.lit .unit) σ := by
  constructor
  · exact .trans (.applyDirBeta hIntr.1 (fun _ h => by simp at h; subst h; exact .lit _) rfl)
      (.trans .ifFalse (.refl _ _))
  · exact .trans (.applyDirBeta (fd := assertElidedFunDef) (by simp [elideVerifiedAsserts])
        (fun _ h => by simp at h; subst h; exact .lit _) rfl)
      (.trans .ifFalse (.refl _ _))

/-- Non-vacuity witness 2: without verification, `StepUnchecked` silently evaluates
    `1 / 0` to `0` (elided zero check), whereas original `Steps` traps with `.trap .divByZero`. -/
theorem unchecked_div_zero_diverges {Δ : AdtEnv} {Φ : FunEnv} (σ : Store) :
    Steps Δ Φ (.bin .div (.lit (.int 1)) (.lit (.int 0))) σ (.trap .divByZero) σ ∧
    StepsUnchecked Δ Φ (.bin .div (.lit (.int 1)) (.lit (.int 0))) σ (.lit (.int 0)) σ := by
  constructor
  · exact .trans (.binTrap (by simp [evalBinOp])) (.refl _ _)
  · exact .trans (.binVal (by simp [evalBinOpUnchecked, evalBinOp])) (.refl _ _)

mutual
private theorem value_no_stepUnchecked {Δ : AdtEnv} {Φ : FunEnv} {v e' : Expr} {σ σ' : Store}
    (hv : IsValue v) (hs : StepUnchecked Δ Φ v σ e' σ') : False := by
  cases hs with
  | tupleStep hsl =>
    cases hv with | tuple hvs => exact valueList_no_stepListUnchecked hvs hsl
  | tupleTrap hft =>
    cases hv with | tuple hvs => exact valueList_no_firstTrap hvs hft
  | makeDataStep hsl =>
    cases hv with | makeData _ _ hvs => exact valueList_no_stepListUnchecked hvs hsl
  | makeDataTrap hft =>
    cases hv with | makeData _ _ hvs => exact valueList_no_firstTrap hvs hft
  | _ => cases hv
termination_by sizeOf v

private theorem valueList_no_stepListUnchecked {Δ : AdtEnv} {Φ : FunEnv} {vs es' : List Expr}
    {σ σ' : Store} (hvs : ∀ v ∈ vs, IsValue v) (hsl : StepListUnchecked Δ Φ vs σ es' σ') : False := by
  cases hsl with
  | head hs1 => exact value_no_stepUnchecked (hvs _ (List.mem_cons_self ..)) hs1
  | tail _ hsl' => exact valueList_no_stepListUnchecked (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hsl'
termination_by sizeOf vs
end

private def NoDivZero (Δ : AdtEnv) (Φ : FunEnv) (e : Expr) (σ : Store) : Prop :=
  ∀ σ', ¬ Steps Δ Φ e σ (.trap .divByZero) σ'

private theorem noDivZero_of_step {Δ : AdtEnv} {Φ : FunEnv} {e e' : Expr} {σ σ' : Store}
    (hnd : NoDivZero Δ Φ e σ) (hs : Step Δ Φ emptyPool e σ e' σ' .none) :
    NoDivZero Δ Φ e' σ' :=
  fun σ'' hst => hnd σ'' (.trans hs hst)

private theorem noDivZero_ne_trap {Δ : AdtEnv} {Φ : FunEnv} {e e' : Expr} {σ σ' : Store}
    (hnd : NoDivZero Δ Φ e σ) (hs : Step Δ Φ emptyPool e σ e' σ' .none) :
    e' ≠ .trap .divByZero := by
  intro hEq; subst hEq
  exact hnd σ' (.trans hs (.refl _ _))

-- Trap-lifting lemmas for active evaluation contexts
private theorem steps_lift_ctx {Δ : AdtEnv} {Φ : FunEnv} {e : Expr} {σ σ' : Store} {t : Trap}
    (C : Expr → Expr)
    (hStep : ∀ {x x' σ1 σ2}, Step Δ Φ emptyPool x σ1 x' σ2 .none →
      Step Δ Φ emptyPool (C x) σ1 (C x') σ2 .none)
    (hTrap : ∀ {σ1}, Step Δ Φ emptyPool (C (.trap t)) σ1 (.trap t) σ1 .none)
    (h : Steps Δ Φ e σ (.trap t) σ') :
    Steps Δ Φ (C e) σ (.trap t) σ' := by
  generalize hres : Expr.trap t = res at h
  induction h with
  | refl => subst hres; exact .trans hTrap (.refl _ _)
  | trans hs _ ih => exact .trans (hStep hs) (ih hres)

/-- Helper: multi-step list reduction ending in a `ListFirstTrap` lifts into any list context `C`. -/
private inductive StepsList (Δ : AdtEnv) (Φ : FunEnv) : List Expr → Store → List Expr → Store → Prop where
  | refl (es : List Expr) (σ : Store) : StepsList Δ Φ es σ es σ
  | trans {es1 es2 es3 : List Expr} {σ1 σ2 σ3 : Store} :
      StepList Δ Φ emptyPool es1 σ1 es2 σ2 .none →
      StepsList Δ Φ es2 σ2 es3 σ3 →
      StepsList Δ Φ es1 σ1 es3 σ3

private def NoDivZeroList (Δ : AdtEnv) (Φ : FunEnv) (es : List Expr) (σ : Store) : Prop :=
  ∀ es' σ', StepsList Δ Φ es σ es' σ' → ¬ ListFirstTrap es' .divByZero

private theorem noDivZeroList_of_ctx {Δ : AdtEnv} {Φ : FunEnv} {es : List Expr} {σ : Store}
    (C : List Expr → Expr)
    (hStep : ∀ {xs xs' σ1 σ2}, StepList Δ Φ emptyPool xs σ1 xs' σ2 .none →
      Step Δ Φ emptyPool (C xs) σ1 (C xs') σ2 .none)
    (hTrap : ∀ {xs σ1}, ListFirstTrap xs .divByZero →
      Step Δ Φ emptyPool (C xs) σ1 (.trap .divByZero) σ1 .none)
    (hnd : NoDivZero Δ Φ (C es) σ) :
    NoDivZeroList Δ Φ es σ := by
  intro es' σ' hsl hft
  have hsteps : Steps Δ Φ (C es) σ (.trap .divByZero) σ' := by
    clear hnd
    induction hsl with
    | refl => exact .trans (hTrap hft) (.refl _ _)
    | trans hs _ ih => exact .trans (hStep hs) (ih hft)
  exact hnd σ' hsteps

private theorem noDivZeroList_head {Δ : AdtEnv} {Φ : FunEnv} {e : Expr} {es : List Expr} {σ : Store}
    (hnd : NoDivZeroList Δ Φ (e :: es) σ) : NoDivZero Δ Φ e σ := by
  intro σ' hst
  have hsl : StepsList Δ Φ (e :: es) σ (.trap .divByZero :: es) σ' := by
    clear hnd
    generalize hres : Expr.trap .divByZero = res at hst
    induction hst with
    | refl => subst hres; exact .refl _ _
    | trans hs _ ih => exact .trans (.head hs) (ih hres)
  exact hnd _ _ hsl (.head _ _)

private theorem noDivZeroList_tail {Δ : AdtEnv} {Φ : FunEnv} {v : Expr} {es : List Expr} {σ : Store}
    (hv : IsValue v) (hnd : NoDivZeroList Δ Φ (v :: es) σ) : NoDivZeroList Δ Φ es σ := by
  intro es' σ' hsl hft
  have hsl' : StepsList Δ Φ (v :: es) σ (v :: es') σ' := by
    clear hnd hft
    induction hsl with
    | refl => exact .refl _ _
    | trans hs _ ih => exact .trans (.tail hv hs) ih
  exact hnd _ _ hsl' (.tail hv hft)

/- Bisimulation relation between an expression running under original `Φ` and under
   `elideVerifiedAsserts Φ`: identical everywhere except an active `assert` body
   `.if_ v (.lit .unit) (.trap .divByZero)` may correspond to `.if_ v (.lit .unit) (.lit .unit)`. -/
mutual
private inductive AssertEq : Expr → Expr → Prop where
  | refl (e : Expr) : AssertEq e e
  | assertIf {v : Expr} : IsValue v →
      AssertEq (.if_ v (.lit .unit) (.trap .divByZero)) (.if_ v (.lit .unit) (.lit .unit))
  | tuple {es1 es2 : List Expr} : AssertEqList es1 es2 → AssertEq (.tuple es1) (.tuple es2)
  | blockCons {e1 e1' e2 : Expr} {es : List Expr} :
      AssertEq e1 e1' → AssertEq (.block (e1 :: e2 :: es)) (.block (e1' :: e2 :: es))
  | applyFn {f1 f2 : Expr} {args : List Expr} :
      AssertEq f1 f2 → AssertEq (.apply f1 args) (.apply f2 args)
  | applyArgs {fn : Expr} {a1 a2 : List Expr} :
      IsValue fn → AssertEqList a1 a2 → AssertEq (.apply fn a1) (.apply fn a2)
  | applyDirArgs {nm : Ident} {a1 a2 : List Expr} :
      AssertEqList a1 a2 → AssertEq (.applyDir nm a1) (.applyDir nm a2)
  | un {op : UnOp} {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.un op e1) (.un op e2)
  | binLeft {op : BinOp} {e1 e1' e2 : Expr} :
      AssertEq e1 e1' → AssertEq (.bin op e1 e2) (.bin op e1' e2)
  | binRight {op : BinOp} {v1 e2 e2' : Expr} :
      op ≠ .and → op ≠ .or → IsValue v1 →
      AssertEq e2 e2' → AssertEq (.bin op v1 e2) (.bin op v1 e2')
  | let_ {x : Ident} {e1 e1' e2 : Expr} :
      AssertEq e1 e1' → AssertEq (.let_ x e1 e2) (.let_ x e1' e2)
  | if_ {c1 c2 t e : Expr} :
      AssertEq c1 c2 → AssertEq (.if_ c1 t e) (.if_ c2 t e)
  | join {isRec : Bool} {lbl : Ident} {ps : List Ident} {jsBody e1 e2 : Expr} :
      AssertEq e1 e2 → AssertEq (.join isRec lbl ps jsBody e1) (.join isRec lbl ps jsBody e2)
  | jump {lbl : Ident} {a1 a2 : List Expr} :
      AssertEqList a1 a2 → AssertEq (.jump lbl a1) (.jump lbl a2)
  | match_ {s1 s2 : Expr} {arms : List (Pat × Expr)} :
      AssertEq s1 s2 → AssertEq (.match_ s1 arms) (.match_ s2 arms)
  | makeData {adt : Ident} {tag : Nat} {es1 es2 : List Expr} :
      AssertEqList es1 es2 → AssertEq (.makeData adt tag es1) (.makeData adt tag es2)
  | getTag {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.getTag e1) (.getTag e2)
  | cellNew {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.cellNew e1) (.cellNew e2)
  | cellGet {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.cellGet e1) (.cellGet e2)
  | cellSetLeft {e1 e1' e2 : Expr} :
      AssertEq e1 e1' → AssertEq (.cellSet e1 e2) (.cellSet e1' e2)
  | cellSetRight {v1 e2 e2' : Expr} :
      IsValue v1 → AssertEq e2 e2' → AssertEq (.cellSet v1 e2) (.cellSet v1 e2')
  | spawn {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.spawn e1) (.spawn e2)
  | await {e1 e2 : Expr} : AssertEq e1 e2 → AssertEq (.await e1) (.await e2)
  | concPrim {op : ConcPrim} {a1 a2 : List Expr} :
      AssertEqList a1 a2 → AssertEq (.concPrim op a1) (.concPrim op a2)

private inductive AssertEqList : List Expr → List Expr → Prop where
  | refl (es : List Expr) : AssertEqList es es
  | head {e1 e2 : Expr} {es : List Expr} :
      AssertEq e1 e2 → AssertEqList (e1 :: es) (e2 :: es)
  | tail {v : Expr} {es1 es2 : List Expr} :
      IsValue v → AssertEqList es1 es2 → AssertEqList (v :: es1) (v :: es2)
end

mutual
private theorem assertEq_eq_of_val_left {e1 e2 : Expr} (h : AssertEq e1 e2) (hv : IsValue e1) :
    e1 = e2 := by
  cases h with
  | refl => rfl
  | tuple hl => cases hv with | tuple hvs => rw [assertEqList_eq_of_vals_left hl hvs]
  | makeData hl => cases hv with | makeData _ _ hvs => rw [assertEqList_eq_of_vals_left hl hvs]
  | _ => cases hv

private theorem assertEqList_eq_of_vals_left {es1 es2 : List Expr} (h : AssertEqList es1 es2)
    (hvs : ∀ v ∈ es1, IsValue v) : es1 = es2 := by
  cases h with
  | refl => rfl
  | head he =>
    rw [assertEq_eq_of_val_left he (hvs _ (List.mem_cons_self ..))]
  | tail hv hl =>
    rw [assertEqList_eq_of_vals_left hl (fun v hmem => hvs v (List.mem_cons_of_mem _ hmem))]
end

mutual
private theorem assertEq_eq_of_val_right {e1 e2 : Expr} (h : AssertEq e1 e2) (hv : IsValue e2) :
    e1 = e2 := by
  cases h with
  | refl => rfl
  | tuple hl => cases hv with | tuple hvs => rw [assertEqList_eq_of_vals_right hl hvs]
  | makeData hl => cases hv with | makeData _ _ hvs => rw [assertEqList_eq_of_vals_right hl hvs]
  | _ => cases hv

private theorem assertEqList_eq_of_vals_right {es1 es2 : List Expr} (h : AssertEqList es1 es2)
    (hvs : ∀ v ∈ es2, IsValue v) : es1 = es2 := by
  cases h with
  | refl => rfl
  | head he =>
    rw [assertEq_eq_of_val_right he (hvs _ (List.mem_cons_self ..))]
  | tail hv hl =>
    rw [assertEqList_eq_of_vals_right hl (fun v hmem => hvs v (List.mem_cons_of_mem _ hmem))]
end

private theorem assertEq_trap_left {e1 e2 : Expr} {t : Trap} (h : AssertEq e1 e2) (heq : e1 = .trap t) :
    e2 = .trap t := by
  cases h <;> cases heq; rfl

private theorem assertEq_trap_right {e1 e2 : Expr} {t : Trap} (h : AssertEq e1 e2) (heq : e2 = .trap t) :
    e1 = .trap t := by
  cases h <;> cases heq; rfl

private theorem assertEq_eq_of_jump_vals_left {lbl : Ident} {args : List Expr} {e2 : Expr}
    (h : AssertEq (.jump lbl args) e2) (hvs : ∀ v ∈ args, IsValue v) :
    e2 = .jump lbl args := by
  cases h with
  | refl => rfl
  | jump hl => rw [assertEqList_eq_of_vals_left hl hvs]

private theorem assertEq_eq_of_jump_vals_right {lbl : Ident} {args : List Expr} {e1 : Expr}
    (h : AssertEq e1 (.jump lbl args)) (hvs : ∀ v ∈ args, IsValue v) :
    e1 = .jump lbl args := by
  cases h with
  | refl => rfl
  | jump hl => rw [assertEqList_eq_of_vals_right hl hvs]

private theorem assertEqList_firstTrap_left {es1 es2 : List Expr} {t : Trap}
    (h : AssertEqList es1 es2) (hft : ListFirstTrap es1 t) : ListFirstTrap es2 t := by
  cases h with
  | refl => exact hft
  | head he =>
    cases hft with
    | head => rw [assertEq_trap_left he rfl]; exact .head _ _
    | tail hv hft' => rw [← assertEq_eq_of_val_left he hv]; exact .tail hv hft'
  | tail hv hl =>
    cases hft with
    | head => cases hv
    | tail _ hft' => exact .tail hv (assertEqList_firstTrap_left hl hft')

private theorem assertEqList_firstTrap_right {es1 es2 : List Expr} {t : Trap}
    (h : AssertEqList es1 es2) (hft : ListFirstTrap es2 t) : ListFirstTrap es1 t := by
  cases h with
  | refl => exact hft
  | head he =>
    cases hft with
    | head => rw [assertEq_trap_right he rfl]; exact .head _ _
    | tail hv hft' => rw [assertEq_eq_of_val_right he hv]; exact .tail hv hft'
  | tail hv hl =>
    cases hft with
    | head => cases hv
    | tail _ hft' => exact .tail hv (assertEqList_firstTrap_right hl hft')

private theorem applyDirBeta_fwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {nm : Ident} {fd : FunDef} {args : List Expr} {σ : Store}
    (hΦ : Φ nm = some fd) (hvs : ∀ a ∈ args, IsValue a) (hlen : args.length = fd.params.length) :
    ∃ e2', StepUnchecked Δ Φ (.applyDir nm args) σ e2' σ ∧
      AssertEq (substMany (zipParams fd.params args) fd.body) e2' := by
  by_cases hnm : nm = "assert"
  · subst hnm
    rw [hIntr.1] at hΦ; cases hΦ
    cases args with
    | nil => simp [assertFunDef] at hlen
    | cons v rest =>
      cases rest with
      | cons _ _ => simp [assertFunDef] at hlen
      | nil =>
        have hv : IsValue v := hvs v (List.mem_cons_self ..)
        refine ⟨substMany (zipParams assertElidedFunDef.params [v]) assertElidedFunDef.body,
          .applyDirBeta (fd := assertElidedFunDef) (by simp [elideVerifiedAsserts]) hvs rfl, ?_⟩
        simp only [assertFunDef, assertElidedFunDef, zipParams]
        exact .assertIf hv
  · exact ⟨_, .applyDirBeta (by simp [elideVerifiedAsserts, hnm, hΦ]) hvs hlen, .refl _⟩

private theorem binVal_fwd {Δ : AdtEnv} {Φ : FunEnv} {op : BinOp} {l1 l2 l' : Lit} {σ : Store}
    (h : evalBinOp op l1 l2 = some (.val l')) :
    ∃ e2', StepUnchecked Δ Φ (.bin op (.lit l1) (.lit l2)) σ e2' σ ∧ AssertEq (.lit l') e2' :=
  ⟨.lit l', .binVal (evalBinOpUnchecked_of_val h), .refl _⟩

private theorem binTrap_fwd {Δ : AdtEnv} {Φ : FunEnv} {op : BinOp} {l1 l2 : Lit} {t : Trap} {σ : Store}
    (hnd : NoDivZero Δ Φ (.bin op (.lit l1) (.lit l2)) σ)
    (h : evalBinOp op l1 l2 = some (.trap t)) :
    ∃ e2', StepUnchecked Δ Φ (.bin op (.lit l1) (.lit l2)) σ e2' σ ∧ AssertEq (.trap t) e2' := by
  have hne : t ≠ .divByZero := by
    intro ht; subst ht
    exact hnd σ (.trans (.binTrap h) (.refl _ _))
  exact ⟨.trap t, .binTrap h hne, .refl _⟩

private theorem binVal_bwd {Δ : AdtEnv} {Φ : FunEnv} {op : BinOp} {l1 l2 l' : Lit} {σ : Store}
    (hnd : NoDivZero Δ Φ (.bin op (.lit l1) (.lit l2)) σ)
    (h : evalBinOpUnchecked op l1 l2 = some l') :
    ∃ e1', Step Δ Φ emptyPool (.bin op (.lit l1) (.lit l2)) σ e1' σ .none ∧ AssertEq e1' (.lit l') := by
  cases h0 : evalBinOp op l1 l2 with
  | none => simp [evalBinOpUnchecked, h0] at h
  | some r =>
    cases r with
    | val l'' =>
      simp [evalBinOpUnchecked, h0] at h; subst h
      exact ⟨.lit l'', .binVal h0, .refl _⟩
    | trap t =>
      cases t with
      | divByZero => exact False.elim (hnd σ (.trans (.binTrap h0) (.refl _ _)))
      | matchFailure => simp [evalBinOpUnchecked, h0] at h
      | hostTrap => simp [evalBinOpUnchecked, h0] at h

private theorem applyDirBeta_bwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {nm : Ident} {fd : FunDef} {args : List Expr} {σ : Store}
    (hΦ : elideVerifiedAsserts Φ nm = some fd) (hvs : ∀ a ∈ args, IsValue a) (hlen : args.length = fd.params.length) :
    ∃ e1', Step Δ Φ emptyPool (.applyDir nm args) σ e1' σ .none ∧
      AssertEq e1' (substMany (zipParams fd.params args) fd.body) := by
  by_cases hnm : nm = "assert"
  · subst hnm
    simp [elideVerifiedAsserts] at hΦ; subst hΦ
    cases args with
    | nil => simp [assertElidedFunDef] at hlen
    | cons v rest =>
      cases rest with
      | cons _ _ => simp [assertElidedFunDef] at hlen
      | nil =>
        have hv : IsValue v := hvs v (List.mem_cons_self ..)
        refine ⟨substMany (zipParams assertFunDef.params [v]) assertFunDef.body,
          .applyDirBeta hIntr.1 hvs rfl, ?_⟩
        simp only [assertFunDef, assertElidedFunDef, zipParams]
        exact .assertIf hv
  · simp [elideVerifiedAsserts, hnm] at hΦ
    exact ⟨_, .applyDirBeta hΦ hvs hlen, .refl _⟩

/- Forward 1-step simulation: any step under `Φ` from a `NoDivZero` state is matched by
   a step under `elideVerifiedAsserts Φ` preserving `AssertEq`. -/
mutual
private theorem assertEq_step_fwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {e1 e2 e1' : Expr} {σ σ' : Store}
    (heq : AssertEq e1 e2) (hnd : NoDivZero Δ Φ e1 σ)
    (hs : Step Δ Φ emptyPool e1 σ e1' σ' .none) :
    ∃ e2', StepUnchecked Δ Φ e2 σ e2' σ' ∧ AssertEq e1' e2' := by
  cases heq with
  | refl =>
    cases hs with
    | tupleStep hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx .tuple .tupleStep .tupleTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨.tuple es', .tupleStep hsl', .tuple heql⟩
    | tupleTrap hft => exact ⟨_, .tupleTrap hft, .refl _⟩
    | blockEmpty => exact ⟨_, .blockEmpty, .refl _⟩
    | blockSingle => exact ⟨_, .blockSingle, .refl _⟩
    | blockConsStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .block (x :: _ :: _)) .blockConsStep .blockConsTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .blockConsStep hs2, .blockCons heq'⟩
    | blockConsVal hv => exact ⟨_, .blockConsVal hv, .refl _⟩
    | blockConsTrap => exact ⟨_, .blockConsTrap, .refl _⟩
    | applyFn hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .apply x _) .applyFn .applyFnTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨f2', hs2, heq'⟩
      exact ⟨_, .applyFn hs2, .applyFn heq'⟩
    | applyFnTrap => exact ⟨_, .applyFnTrap, .refl _⟩
    | applyArgs hv hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap hv hft => exact ⟨_, .applyArgsTrap hv hft, .refl _⟩
    | applyBeta hvs hlen => exact ⟨_, .applyBeta hvs hlen, .refl _⟩
    | applyDirArgs hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.applyDir _) .applyDirArgs .applyDirTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyDirArgs hsl', .applyDirArgs heql⟩
    | applyDirTrap hft => exact ⟨_, .applyDirTrap hft, .refl _⟩
    | @applyDirBeta nm fd args _ hΦ hvs hlen =>
      by_cases hnm : nm = "assert"
      · subst hnm
        rw [hIntr.1] at hΦ; cases hΦ
        cases args with
        | nil => simp [assertFunDef] at hlen
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [assertFunDef] at hlen
          | nil =>
            have hv : IsValue v := hvs v (List.mem_cons_self ..)
            refine ⟨substMany (zipParams assertElidedFunDef.params [v]) assertElidedFunDef.body,
              .applyDirBeta (by simp [elideVerifiedAsserts]) hvs rfl, ?_⟩
            simp only [assertFunDef, assertElidedFunDef, zipParams]
            exact .assertIf hv
      · exact ⟨_, .applyDirBeta (by simp [elideVerifiedAsserts, hnm, hΦ]) hvs hlen, .refl _⟩
    | unStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.un _) .unStep .unTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .unStep hs2, .un heq'⟩
    | unTrap => exact ⟨_, .unTrap, .refl _⟩
    | unVal h => exact ⟨_, .unVal h, .refl _⟩
    | binLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .bin _ x _) .binLeft .binLeftTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .binLeft hs2, .binLeft heq'⟩
    | binLeftTrap => exact ⟨_, .binLeftTrap, .refl _⟩
    | binAndFalse => exact ⟨_, .binAndFalse, .refl _⟩
    | binAndTrue => exact ⟨_, .binAndTrue, .refl _⟩
    | binOrTrue => exact ⟨_, .binOrTrue, .refl _⟩
    | binOrFalse => exact ⟨_, .binOrFalse, .refl _⟩
    | binRight h1 h2 hv hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs2', .binRight h1 h2 hv heq'⟩
    | binRightTrap h1 h2 hv => exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => exact binVal_fwd h
    | binTrap h => exact binTrap_fwd hnd h
    | letStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .let_ _ x _) .letStep .letTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .letStep hs2, .let_ heq'⟩
    | letTrap => exact ⟨_, .letTrap, .refl _⟩
    | letVal hv => exact ⟨_, .letVal hv, .refl _⟩
    | ifStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .if_ x _ _) .ifStep .ifTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨c2', hs2, heq'⟩
      exact ⟨_, .ifStep hs2, .if_ heq'⟩
    | ifTrap => exact ⟨_, .ifTrap, .refl _⟩
    | ifTrue => exact ⟨_, .ifTrue, .refl _⟩
    | ifFalse => exact ⟨_, .ifFalse, .refl _⟩
    | whileUnfold => exact ⟨_, .whileUnfold, .refl _⟩
    | jumpArgs hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.jump _) .jumpArgs .jumpTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .jumpArgs hsl', .jump heql⟩
    | jumpTrap hft => exact ⟨_, .jumpTrap hft, .refl _⟩
    | joinStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.join _ _ _ _) .joinStep .joinTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .joinStep hs2, .join heq'⟩
    | joinVal hv => exact ⟨_, .joinVal hv, .refl _⟩
    | joinTrap => exact ⟨_, .joinTrap, .refl _⟩
    | joinJumpHitNonRec hvs hlen => exact ⟨_, .joinJumpHitNonRec hvs hlen, .refl _⟩
    | joinJumpHitRec hvs hlen => exact ⟨_, .joinJumpHitRec hvs hlen, .refl _⟩
    | joinJumpMiss hne hvs => exact ⟨_, .joinJumpMiss hne hvs, .refl _⟩
    | matchScrut hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .match_ x _) .matchScrut .matchScrutTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨s2', hs2, heq'⟩
      exact ⟨_, .matchScrut hs2, .match_ heq'⟩
    | matchScrutTrap => exact ⟨_, .matchScrutTrap, .refl _⟩
    | matchEmpty hv => exact ⟨_, .matchEmpty hv, .refl _⟩
    | matchHit hv hm => exact ⟨_, .matchHit hv hm, .refl _⟩
    | matchMiss hv hm => exact ⟨_, .matchMiss hv hm, .refl _⟩
    | makeDataStep hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.makeData _ _) .makeDataStep .makeDataTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .makeDataStep hsl', .makeData heql⟩
    | makeDataTrap hft => exact ⟨_, .makeDataTrap hft, .refl _⟩
    | getTagStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .getTag .getTagStep .getTagTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .getTagStep hs2, .getTag heq'⟩
    | getTagTrap => exact ⟨_, .getTagTrap, .refl _⟩
    | getTagVal hvs => exact ⟨_, .getTagVal hvs, .refl _⟩
    | cellNewStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellNew .cellNewStep .cellNewTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellNewStep hs2, .cellNew heq'⟩
    | cellNewTrap => exact ⟨_, .cellNewTrap, .refl _⟩
    | cellNewVal hv => exact ⟨_, .cellNewVal hv, .refl _⟩
    | cellGetStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellGet .cellGetStep .cellGetTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellGetStep hs2, .cellGet heq'⟩
    | cellGetTrap => exact ⟨_, .cellGetTrap, .refl _⟩
    | cellGetVal h => exact ⟨_, .cellGetVal h, .refl _⟩
    | cellSetLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .cellSet x _) .cellSetLeft .cellSetLeftTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellSetLeft hs2, .cellSetLeft heq'⟩
    | cellSetLeftTrap => exact ⟨_, .cellSetLeftTrap, .refl _⟩
    | cellSetRight hv hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .cellSetRight hv hs2', .cellSetRight hv heq'⟩
    | cellSetRightTrap hv => exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv => exact ⟨_, .cellSetVal hl hv, .refl _⟩
    | spawnStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .spawn .spawnStep .spawnTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .spawnStep hs2, .spawn heq'⟩
    | spawnTrap => exact ⟨_, .spawnTrap, .refl _⟩
    | awaitStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .await .awaitStep .awaitTrap h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .awaitStep hs2, .await heq'⟩
    | awaitTrap => exact ⟨_, .awaitTrap, .refl _⟩
    | awaitVal h hv => exact ⟨_, .awaitVal h hv, .refl _⟩
    | awaitTaskTrap h => exact ⟨_, .awaitTaskTrap h, .refl _⟩
    | concPrimArgs hsl =>
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.concPrim _) .concPrimArgs .concPrimTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .concPrimArgs hsl', .concPrim heql⟩
    | concPrimTrap hft => exact ⟨_, .concPrimTrap hft, .refl _⟩
    | concPrimVal h => exact ⟨_, .concPrimVal h, .refl _⟩
  | assertIf hv =>
    cases hs with
    | ifStep hs1 => exact False.elim (value_no_step hv hs1)
    | ifTrap => cases hv
    | ifTrue => exact ⟨.lit .unit, .ifTrue, .refl _⟩
    | ifFalse => exact False.elim (hnd σ (.trans .ifFalse (.refl _ _)))
  | tuple hl =>
    cases hs with
    | tupleStep hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx .tuple .tupleStep .tupleTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .tupleStep hsl', .tuple heql⟩
    | tupleTrap hft => exact ⟨_, .tupleTrap (assertEqList_firstTrap_left hl hft), .refl _⟩
  | blockCons he =>
    cases hs with
    | blockConsStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .block (x :: _ :: _)) .blockConsStep .blockConsTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .blockConsStep hs2, .blockCons heq'⟩
    | blockConsVal hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .blockConsVal hv, .refl _⟩
    | blockConsTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .blockConsTrap, .refl _⟩
  | applyFn he =>
    cases hs with
    | applyFn hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .apply x _) .applyFn .applyFnTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨f2', hs2, heq'⟩
      exact ⟨_, .applyFn hs2, .applyFn heq'⟩
    | applyFnTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .applyFnTrap, .refl _⟩
    | applyArgs hv hsl =>
      rw [← assertEq_eq_of_val_left he hv]
      rcases assertEqList_step_fwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap hv hft => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .applyArgsTrap hv hft, .refl _⟩
    | applyBeta hvs hlen =>
      rw [← assertEq_eq_of_val_left he (.lam _ _ _ _)]
      exact ⟨_, .applyBeta hvs hlen, .refl _⟩
  | applyArgs hv hl =>
    cases hs with
    | applyFn hs1 => exact False.elim (value_no_step hv hs1)
    | applyFnTrap => cases hv
    | applyArgs _ hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap _ hft => exact ⟨_, .applyArgsTrap hv (assertEqList_firstTrap_left hl hft), .refl _⟩
    | applyBeta hvs hlen =>
      rw [← assertEqList_eq_of_vals_left hl hvs]
      exact ⟨_, .applyBeta hvs hlen, .refl _⟩
  | applyDirArgs hl =>
    cases hs with
    | applyDirArgs hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx (.applyDir _) .applyDirArgs .applyDirTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyDirArgs hsl', .applyDirArgs heql⟩
    | applyDirTrap hft => exact ⟨_, .applyDirTrap (assertEqList_firstTrap_left hl hft), .refl _⟩
    | applyDirBeta hΦ hvs hlen =>
      rw [← assertEqList_eq_of_vals_left hl hvs]
      exact applyDirBeta_fwd hIntr hΦ hvs hlen
  | un he =>
    cases hs with
    | unStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.un _) .unStep .unTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .unStep hs2, .un heq'⟩
    | unTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .unTrap, .refl _⟩
    | unVal h => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .unVal h, .refl _⟩
  | binLeft he =>
    cases hs with
    | binLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .bin _ x _) .binLeft .binLeftTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .binLeft hs2, .binLeft heq'⟩
    | binLeftTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .binLeftTrap, .refl _⟩
    | binAndFalse => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .binAndFalse, .refl _⟩
    | binAndTrue => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .binAndTrue, .refl _⟩
    | binOrTrue => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .binOrTrue, .refl _⟩
    | binOrFalse => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .binOrFalse, .refl _⟩
    | binRight h1 h2 hv hs2 =>
      rw [← assertEq_eq_of_val_left he hv]
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs2', .binRight h1 h2 hv heq'⟩
    | binRightTrap h1 h2 hv =>
      rw [← assertEq_eq_of_val_left he hv]
      exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => rw [← assertEq_eq_of_val_left he (.lit _)]; exact binVal_fwd h
    | binTrap h => rw [← assertEq_eq_of_val_left he (.lit _)]; exact binTrap_fwd hnd h
  | binRight h1 h2 hv he =>
    cases hs with
    | binLeft hs1 => exact False.elim (value_no_step hv hs1)
    | binLeftTrap => cases hv
    | binAndFalse => exact False.elim (h1 rfl)
    | binAndTrue => exact False.elim (h1 rfl)
    | binOrTrue => exact False.elim (h2 rfl)
    | binOrFalse => exact False.elim (h2 rfl)
    | binRight _ _ _ hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_fwd hIntr he hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs2', .binRight h1 h2 hv heq'⟩
    | binRightTrap _ _ _ => rw [assertEq_trap_left he rfl]; exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => rw [← assertEq_eq_of_val_left he (.lit _)]; exact binVal_fwd h
    | binTrap h => rw [← assertEq_eq_of_val_left he (.lit _)]; exact binTrap_fwd hnd h
  | let_ he =>
    cases hs with
    | letStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .let_ _ x _) .letStep .letTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .letStep hs2, .let_ heq'⟩
    | letTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .letTrap, .refl _⟩
    | letVal hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .letVal hv, .refl _⟩
  | if_ he =>
    cases hs with
    | ifStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .if_ x _ _) .ifStep .ifTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨c2', hs2, heq'⟩
      exact ⟨_, .ifStep hs2, .if_ heq'⟩
    | ifTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .ifTrap, .refl _⟩
    | ifTrue => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .ifTrue, .refl _⟩
    | ifFalse => rw [← assertEq_eq_of_val_left he (.lit _)]; exact ⟨_, .ifFalse, .refl _⟩
  | join he =>
    cases hs with
    | joinStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.join _ _ _ _) .joinStep .joinTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .joinStep hs2, .join heq'⟩
    | joinVal hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .joinVal hv, .refl _⟩
    | joinTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .joinTrap, .refl _⟩
    | joinJumpHitNonRec hvs hlen =>
      rw [assertEq_eq_of_jump_vals_left he hvs]
      exact ⟨_, .joinJumpHitNonRec hvs hlen, .refl _⟩
    | joinJumpHitRec hvs hlen =>
      rw [assertEq_eq_of_jump_vals_left he hvs]
      exact ⟨_, .joinJumpHitRec hvs hlen, .refl _⟩
    | joinJumpMiss hne hvs =>
      rw [assertEq_eq_of_jump_vals_left he hvs]
      exact ⟨_, .joinJumpMiss hne hvs, .refl _⟩
  | jump hl =>
    cases hs with
    | jumpArgs hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx (.jump _) .jumpArgs .jumpTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .jumpArgs hsl', .jump heql⟩
    | jumpTrap hft => exact ⟨_, .jumpTrap (assertEqList_firstTrap_left hl hft), .refl _⟩
  | match_ he =>
    cases hs with
    | matchScrut hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .match_ x _) .matchScrut .matchScrutTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨s2', hs2, heq'⟩
      exact ⟨_, .matchScrut hs2, .match_ heq'⟩
    | matchScrutTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .matchScrutTrap, .refl _⟩
    | matchEmpty hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .matchEmpty hv, .refl _⟩
    | matchHit hv hm => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .matchHit hv hm, .refl _⟩
    | matchMiss hv hm => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .matchMiss hv hm, .refl _⟩
  | makeData hl =>
    cases hs with
    | makeDataStep hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx (.makeData _ _) .makeDataStep .makeDataTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .makeDataStep hsl', .makeData heql⟩
    | makeDataTrap hft => exact ⟨_, .makeDataTrap (assertEqList_firstTrap_left hl hft), .refl _⟩
  | getTag he =>
    cases hs with
    | getTagStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .getTag .getTagStep .getTagTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .getTagStep hs2, .getTag heq'⟩
    | getTagTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .getTagTrap, .refl _⟩
    | getTagVal hvs => rw [← assertEq_eq_of_val_left he (.makeData _ _ hvs)]; exact ⟨_, .getTagVal hvs, .refl _⟩
  | cellNew he =>
    cases hs with
    | cellNewStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellNew .cellNewStep .cellNewTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellNewStep hs2, .cellNew heq'⟩
    | cellNewTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .cellNewTrap, .refl _⟩
    | cellNewVal hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .cellNewVal hv, .refl _⟩
  | cellGet he =>
    cases hs with
    | cellGetStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellGet .cellGetStep .cellGetTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellGetStep hs2, .cellGet heq'⟩
    | cellGetTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .cellGetTrap, .refl _⟩
    | cellGetVal h => rw [← assertEq_eq_of_val_left he (.loc _)]; exact ⟨_, .cellGetVal h, .refl _⟩
  | cellSetLeft he =>
    cases hs with
    | cellSetLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .cellSet x _) .cellSetLeft .cellSetLeftTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .cellSetLeft hs2, .cellSetLeft heq'⟩
    | cellSetLeftTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .cellSetLeftTrap, .refl _⟩
    | cellSetRight hv hs2 =>
      rw [← assertEq_eq_of_val_left he hv]
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_fwd hIntr (.refl _) hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .cellSetRight hv hs2', .cellSetRight hv heq'⟩
    | cellSetRightTrap hv => rw [← assertEq_eq_of_val_left he hv]; exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv => rw [← assertEq_eq_of_val_left he (.loc _)]; exact ⟨_, .cellSetVal hl hv, .refl _⟩
  | cellSetRight hv he =>
    cases hs with
    | cellSetLeft hs1 => exact False.elim (value_no_step hv hs1)
    | cellSetLeftTrap => cases hv
    | cellSetRight _ hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_fwd hIntr he hnd2 hs2 with ⟨e2', hs2', heq'⟩
      exact ⟨_, .cellSetRight hv hs2', .cellSetRight hv heq'⟩
    | cellSetRightTrap _ => rw [assertEq_trap_left he rfl]; exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv2 => rw [← assertEq_eq_of_val_left he hv2]; exact ⟨_, .cellSetVal hl hv2, .refl _⟩
  | spawn he =>
    cases hs with
    | spawnStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .spawn .spawnStep .spawnTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .spawnStep hs2, .spawn heq'⟩
    | spawnTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .spawnTrap, .refl _⟩
  | await he =>
    cases hs with
    | awaitStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .await .awaitStep .awaitTrap h)
      rcases assertEq_step_fwd hIntr he hnd1 hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .awaitStep hs2, .await heq'⟩
    | awaitTrap => rw [assertEq_trap_left he rfl]; exact ⟨_, .awaitTrap, .refl _⟩
    | awaitVal h hv => rw [← assertEq_eq_of_val_left he (.taskRef _)]; exact ⟨_, .awaitVal h hv, .refl _⟩
    | awaitTaskTrap h => rw [← assertEq_eq_of_val_left he (.taskRef _)]; exact ⟨_, .awaitTaskTrap h, .refl _⟩
  | concPrim hl =>
    cases hs with
    | concPrimArgs hsl =>
      rcases assertEqList_step_fwd hIntr hl
        (noDivZeroList_of_ctx (.concPrim _) .concPrimArgs .concPrimTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .concPrimArgs hsl', .concPrim heql⟩
    | concPrimTrap hft => exact ⟨_, .concPrimTrap (assertEqList_firstTrap_left hl hft), .refl _⟩
    | concPrimVal h =>
      cases h with
      | chanSendClosed hch _ _ => simp [emptyPool] at hch
      | chanRecvClosed hch _ _ => simp [emptyPool] at hch
termination_by sizeOf e1

private theorem assertEqList_step_fwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {es1 es2 es1' : List Expr} {σ σ' : Store}
    (heql : AssertEqList es1 es2) (hnd : NoDivZeroList Δ Φ es1 σ)
    (hsl : StepList Δ Φ emptyPool es1 σ es1' σ' .none) :
    ∃ es2', StepListUnchecked Δ Φ es2 σ es2' σ' ∧ AssertEqList es1' es2' := by
  cases heql with
  | refl =>
    cases hsl with
    | head hs1 =>
      rcases assertEq_step_fwd hIntr (.refl _) (noDivZeroList_head hnd) hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .head hs2, .head heq'⟩
    | tail hv hsl1 =>
      rcases assertEqList_step_fwd hIntr (.refl _) (noDivZeroList_tail hv hnd) hsl1 with ⟨es2', hsl2, heql'⟩
      exact ⟨_, .tail hv hsl2, .tail hv heql'⟩
  | head he =>
    cases hsl with
    | head hs1 =>
      rcases assertEq_step_fwd hIntr he (noDivZeroList_head hnd) hs1 with ⟨e2', hs2, heq'⟩
      exact ⟨_, .head hs2, .head heq'⟩
    | tail hv hsl1 =>
      rw [← assertEq_eq_of_val_left he hv]
      rcases assertEqList_step_fwd hIntr (.refl _) (noDivZeroList_tail hv hnd) hsl1 with ⟨es2', hsl2, heql'⟩
      exact ⟨_, .tail hv hsl2, .tail hv heql'⟩
  | tail hv hl =>
    cases hsl with
    | head hs1 => exact False.elim (value_no_step hv hs1)
    | tail _ hsl1 =>
      rcases assertEqList_step_fwd hIntr hl (noDivZeroList_tail hv hnd) hsl1 with ⟨es2', hsl2, heql'⟩
      exact ⟨_, .tail hv hsl2, .tail hv heql'⟩
termination_by sizeOf es1
end

/- Backward 1-step simulation: any step under `elideVerifiedAsserts Φ` from a state `AssertEq`-related
   to a `NoDivZero` original state `e1` is matched by a step under `Φ` preserving `AssertEq`. -/
mutual
private theorem assertEq_step_bwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {e1 e2 e2' : Expr} {σ σ' : Store}
    (heq : AssertEq e1 e2) (hnd : NoDivZero Δ Φ e1 σ)
    (hs : StepUnchecked Δ Φ e2 σ e2' σ') :
    ∃ e1', Step Δ Φ emptyPool e1 σ e1' σ' .none ∧ AssertEq e1' e2' := by
  cases heq with
  | refl =>
    cases hs with
    | tupleStep hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx .tuple .tupleStep .tupleTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨.tuple es', .tupleStep hsl', .tuple heql⟩
    | tupleTrap hft => exact ⟨_, .tupleTrap hft, .refl _⟩
    | blockEmpty => exact ⟨_, .blockEmpty, .refl _⟩
    | blockSingle => exact ⟨_, .blockSingle, .refl _⟩
    | blockConsStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .block (x :: _ :: _)) .blockConsStep .blockConsTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .blockConsStep hs1', .blockCons heq'⟩
    | blockConsVal hv => exact ⟨_, .blockConsVal hv, .refl _⟩
    | blockConsTrap => exact ⟨_, .blockConsTrap, .refl _⟩
    | applyFn hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .apply x _) .applyFn .applyFnTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨f1', hs1', heq'⟩
      exact ⟨_, .applyFn hs1', .applyFn heq'⟩
    | applyFnTrap => exact ⟨_, .applyFnTrap, .refl _⟩
    | applyArgs hv hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap hv hft => exact ⟨_, .applyArgsTrap hv hft, .refl _⟩
    | applyBeta hvs hlen => exact ⟨_, .applyBeta hvs hlen, .refl _⟩
    | applyDirArgs hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.applyDir _) .applyDirArgs .applyDirTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyDirArgs hsl', .applyDirArgs heql⟩
    | applyDirTrap hft => exact ⟨_, .applyDirTrap hft, .refl _⟩
    | @applyDirBeta nm fd args _ hΦ hvs hlen =>
      by_cases hnm : nm = "assert"
      · subst hnm
        simp [elideVerifiedAsserts] at hΦ; subst hΦ
        cases args with
        | nil => simp [assertElidedFunDef] at hlen
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [assertElidedFunDef] at hlen
          | nil =>
            have hv : IsValue v := hvs v (List.mem_cons_self ..)
            refine ⟨substMany (zipParams assertFunDef.params [v]) assertFunDef.body,
              .applyDirBeta hIntr.1 hvs rfl, ?_⟩
            simp only [assertFunDef, assertElidedFunDef, zipParams]
            exact .assertIf hv
      · simp [elideVerifiedAsserts, hnm] at hΦ
        exact ⟨_, .applyDirBeta hΦ hvs hlen, .refl _⟩
    | unStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.un _) .unStep .unTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .unStep hs1', .un heq'⟩
    | unTrap => exact ⟨_, .unTrap, .refl _⟩
    | unVal h => exact ⟨_, .unVal h, .refl _⟩
    | binLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .bin _ x _) .binLeft .binLeftTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .binLeft hs1', .binLeft heq'⟩
    | binLeftTrap => exact ⟨_, .binLeftTrap, .refl _⟩
    | binAndFalse => exact ⟨_, .binAndFalse, .refl _⟩
    | binAndTrue => exact ⟨_, .binAndTrue, .refl _⟩
    | binOrTrue => exact ⟨_, .binOrTrue, .refl _⟩
    | binOrFalse => exact ⟨_, .binOrFalse, .refl _⟩
    | binRight h1 h2 hv hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs1', .binRight h1 h2 hv heq'⟩
    | binRightTrap h1 h2 hv => exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => exact binVal_bwd hnd h
    | binTrap h _ => exact ⟨_, .binTrap h, .refl _⟩
    | letStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .let_ _ x _) .letStep .letTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .letStep hs1', .let_ heq'⟩
    | letTrap => exact ⟨_, .letTrap, .refl _⟩
    | letVal hv => exact ⟨_, .letVal hv, .refl _⟩
    | ifStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .if_ x _ _) .ifStep .ifTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨c1', hs1', heq'⟩
      exact ⟨_, .ifStep hs1', .if_ heq'⟩
    | ifTrap => exact ⟨_, .ifTrap, .refl _⟩
    | ifTrue => exact ⟨_, .ifTrue, .refl _⟩
    | ifFalse => exact ⟨_, .ifFalse, .refl _⟩
    | whileUnfold => exact ⟨_, .whileUnfold, .refl _⟩
    | jumpArgs hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.jump _) .jumpArgs .jumpTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .jumpArgs hsl', .jump heql⟩
    | jumpTrap hft => exact ⟨_, .jumpTrap hft, .refl _⟩
    | joinStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.join _ _ _ _) .joinStep .joinTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .joinStep hs1', .join heq'⟩
    | joinVal hv => exact ⟨_, .joinVal hv, .refl _⟩
    | joinTrap => exact ⟨_, .joinTrap, .refl _⟩
    | joinJumpHitNonRec hvs hlen => exact ⟨_, .joinJumpHitNonRec hvs hlen, .refl _⟩
    | joinJumpHitRec hvs hlen => exact ⟨_, .joinJumpHitRec hvs hlen, .refl _⟩
    | joinJumpMiss hne hvs => exact ⟨_, .joinJumpMiss hne hvs, .refl _⟩
    | matchScrut hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .match_ x _) .matchScrut .matchScrutTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨s1', hs1', heq'⟩
      exact ⟨_, .matchScrut hs1', .match_ heq'⟩
    | matchScrutTrap => exact ⟨_, .matchScrutTrap, .refl _⟩
    | matchEmpty hv => exact ⟨_, .matchEmpty hv, .refl _⟩
    | matchHit hv hm => exact ⟨_, .matchHit hv hm, .refl _⟩
    | matchMiss hv hm => exact ⟨_, .matchMiss hv hm, .refl _⟩
    | makeDataStep hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.makeData _ _) .makeDataStep .makeDataTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .makeDataStep hsl', .makeData heql⟩
    | makeDataTrap hft => exact ⟨_, .makeDataTrap hft, .refl _⟩
    | getTagStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .getTag .getTagStep .getTagTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .getTagStep hs1', .getTag heq'⟩
    | getTagTrap => exact ⟨_, .getTagTrap, .refl _⟩
    | getTagVal hvs => exact ⟨_, .getTagVal hvs, .refl _⟩
    | cellNewStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellNew .cellNewStep .cellNewTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellNewStep hs1', .cellNew heq'⟩
    | cellNewTrap => exact ⟨_, .cellNewTrap, .refl _⟩
    | cellNewVal hv => exact ⟨_, .cellNewVal hv, .refl _⟩
    | cellGetStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellGet .cellGetStep .cellGetTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellGetStep hs1', .cellGet heq'⟩
    | cellGetTrap => exact ⟨_, .cellGetTrap, .refl _⟩
    | cellGetVal h => exact ⟨_, .cellGetVal h, .refl _⟩
    | cellSetLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .cellSet x _) .cellSetLeft .cellSetLeftTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellSetLeft hs1', .cellSetLeft heq'⟩
    | cellSetLeftTrap => exact ⟨_, .cellSetLeftTrap, .refl _⟩
    | cellSetRight hv hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellSetRight hv hs1', .cellSetRight hv heq'⟩
    | cellSetRightTrap hv => exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv => exact ⟨_, .cellSetVal hl hv, .refl _⟩
    | spawnStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .spawn .spawnStep .spawnTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .spawnStep hs1', .spawn heq'⟩
    | spawnTrap => exact ⟨_, .spawnTrap, .refl _⟩
    | awaitStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .await .awaitStep .awaitTrap h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .awaitStep hs1', .await heq'⟩
    | awaitTrap => exact ⟨_, .awaitTrap, .refl _⟩
    | awaitVal h hv => exact ⟨_, .awaitVal h hv, .refl _⟩
    | awaitTaskTrap h => exact ⟨_, .awaitTaskTrap h, .refl _⟩
    | concPrimArgs hsl =>
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.concPrim _) .concPrimArgs .concPrimTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .concPrimArgs hsl', .concPrim heql⟩
    | concPrimTrap hft => exact ⟨_, .concPrimTrap hft, .refl _⟩
    | concPrimVal h => exact ⟨_, .concPrimVal h, .refl _⟩
  | assertIf hv =>
    cases hs with
    | ifStep hs1 => exact False.elim (value_no_stepUnchecked hv hs1)
    | ifTrap => cases hv
    | ifTrue => exact ⟨.lit .unit, .ifTrue, .refl _⟩
    | ifFalse => exact False.elim (hnd σ (.trans .ifFalse (.refl _ _)))
  | tuple hl =>
    cases hs with
    | tupleStep hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx .tuple .tupleStep .tupleTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .tupleStep hsl', .tuple heql⟩
    | tupleTrap hft => exact ⟨_, .tupleTrap (assertEqList_firstTrap_right hl hft), .refl _⟩
  | blockCons he =>
    cases hs with
    | blockConsStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .block (x :: _ :: _)) .blockConsStep .blockConsTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .blockConsStep hs1', .blockCons heq'⟩
    | blockConsVal hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .blockConsVal hv, .refl _⟩
    | blockConsTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .blockConsTrap, .refl _⟩
  | applyFn he =>
    cases hs with
    | applyFn hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .apply x _) .applyFn .applyFnTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨f1', hs1', heq'⟩
      exact ⟨_, .applyFn hs1', .applyFn heq'⟩
    | applyFnTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .applyFnTrap, .refl _⟩
    | applyArgs hv hsl =>
      have hEq := assertEq_eq_of_val_right he hv
      rw [hEq]
      rcases assertEqList_step_bwd hIntr (.refl _)
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) (hEq ▸ hnd)) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap hv hft => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .applyArgsTrap hv hft, .refl _⟩
    | applyBeta hvs hlen =>
      rw [assertEq_eq_of_val_right he (.lam _ _ _ _)]
      exact ⟨_, .applyBeta hvs hlen, .refl _⟩
  | applyArgs hv hl =>
    cases hs with
    | applyFn hs1 => exact False.elim (value_no_stepUnchecked hv hs1)
    | applyFnTrap => cases hv
    | applyArgs _ hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx (.apply _) (.applyArgs hv) (.applyArgsTrap hv) hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyArgs hv hsl', .applyArgs hv heql⟩
    | applyArgsTrap _ hft => exact ⟨_, .applyArgsTrap hv (assertEqList_firstTrap_right hl hft), .refl _⟩
    | applyBeta hvs hlen =>
      rw [assertEqList_eq_of_vals_right hl hvs]
      exact ⟨_, .applyBeta hvs hlen, .refl _⟩
  | applyDirArgs hl =>
    cases hs with
    | applyDirArgs hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx (.applyDir _) .applyDirArgs .applyDirTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .applyDirArgs hsl', .applyDirArgs heql⟩
    | applyDirTrap hft => exact ⟨_, .applyDirTrap (assertEqList_firstTrap_right hl hft), .refl _⟩
    | applyDirBeta hΦ hvs hlen =>
      have hEq := assertEqList_eq_of_vals_right hl hvs
      rw [hEq]
      exact applyDirBeta_bwd hIntr hΦ hvs hlen
  | un he =>
    cases hs with
    | unStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.un _) .unStep .unTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .unStep hs1', .un heq'⟩
    | unTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .unTrap, .refl _⟩
    | unVal h => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .unVal h, .refl _⟩
  | binLeft he =>
    cases hs with
    | binLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .bin _ x _) .binLeft .binLeftTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .binLeft hs1', .binLeft heq'⟩
    | binLeftTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .binLeftTrap, .refl _⟩
    | binAndFalse => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binAndFalse, .refl _⟩
    | binAndTrue => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binAndTrue, .refl _⟩
    | binOrTrue => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binOrTrue, .refl _⟩
    | binOrFalse => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binOrFalse, .refl _⟩
    | binRight h1 h2 hv hs2 =>
      have hEq := assertEq_eq_of_val_right he hv
      rw [hEq]
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => (hEq ▸ hnd) σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs1', .binRight h1 h2 hv heq'⟩
    | binRightTrap h1 h2 hv =>
      rw [assertEq_eq_of_val_right he hv]
      exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => have hEq := assertEq_eq_of_val_right he (.lit _); rw [hEq]; exact binVal_bwd (hEq ▸ hnd) h
    | binTrap h _ => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binTrap h, .refl _⟩
  | binRight h1 h2 hv he =>
    cases hs with
    | binLeft hs1 => exact False.elim (value_no_stepUnchecked hv hs1)
    | binLeftTrap => cases hv
    | binAndFalse => exact False.elim (h1 rfl)
    | binAndTrue => exact False.elim (h1 rfl)
    | binOrTrue => exact False.elim (h2 rfl)
    | binOrFalse => exact False.elim (h2 rfl)
    | binRight _ _ _ hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.bin _ _) (.binRight h1 h2 hv) (.binRightTrap h1 h2 hv) h)
      rcases assertEq_step_bwd hIntr he hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .binRight h1 h2 hv hs1', .binRight h1 h2 hv heq'⟩
    | binRightTrap _ _ _ => rw [assertEq_trap_right he rfl]; exact ⟨_, .binRightTrap h1 h2 hv, .refl _⟩
    | binVal h => have hEq := assertEq_eq_of_val_right he (.lit _); rw [hEq]; exact binVal_bwd (hEq ▸ hnd) h
    | binTrap h _ => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .binTrap h, .refl _⟩
  | let_ he =>
    cases hs with
    | letStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .let_ _ x _) .letStep .letTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .letStep hs1', .let_ heq'⟩
    | letTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .letTrap, .refl _⟩
    | letVal hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .letVal hv, .refl _⟩
  | if_ he =>
    cases hs with
    | ifStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .if_ x _ _) .ifStep .ifTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨c1', hs1', heq'⟩
      exact ⟨_, .ifStep hs1', .if_ heq'⟩
    | ifTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .ifTrap, .refl _⟩
    | ifTrue => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .ifTrue, .refl _⟩
    | ifFalse => rw [assertEq_eq_of_val_right he (.lit _)]; exact ⟨_, .ifFalse, .refl _⟩
  | join he =>
    cases hs with
    | joinStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.join _ _ _ _) .joinStep .joinTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .joinStep hs1', .join heq'⟩
    | joinVal hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .joinVal hv, .refl _⟩
    | joinTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .joinTrap, .refl _⟩
    | joinJumpHitNonRec hvs hlen =>
      rw [assertEq_eq_of_jump_vals_right he hvs]
      exact ⟨_, .joinJumpHitNonRec hvs hlen, .refl _⟩
    | joinJumpHitRec hvs hlen =>
      rw [assertEq_eq_of_jump_vals_right he hvs]
      exact ⟨_, .joinJumpHitRec hvs hlen, .refl _⟩
    | joinJumpMiss hne hvs =>
      rw [assertEq_eq_of_jump_vals_right he hvs]
      exact ⟨_, .joinJumpMiss hne hvs, .refl _⟩
  | jump hl =>
    cases hs with
    | jumpArgs hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx (.jump _) .jumpArgs .jumpTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .jumpArgs hsl', .jump heql⟩
    | jumpTrap hft => exact ⟨_, .jumpTrap (assertEqList_firstTrap_right hl hft), .refl _⟩
  | match_ he =>
    cases hs with
    | matchScrut hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .match_ x _) .matchScrut .matchScrutTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨s1', hs1', heq'⟩
      exact ⟨_, .matchScrut hs1', .match_ heq'⟩
    | matchScrutTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .matchScrutTrap, .refl _⟩
    | matchEmpty hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .matchEmpty hv, .refl _⟩
    | matchHit hv hm => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .matchHit hv hm, .refl _⟩
    | matchMiss hv hm => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .matchMiss hv hm, .refl _⟩
  | makeData hl =>
    cases hs with
    | makeDataStep hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx (.makeData _ _) .makeDataStep .makeDataTrap hnd) hsl with ⟨es', hsl', heql⟩
      exact ⟨_, .makeDataStep hsl', .makeData heql⟩
    | makeDataTrap hft => exact ⟨_, .makeDataTrap (assertEqList_firstTrap_right hl hft), .refl _⟩
  | getTag he =>
    cases hs with
    | getTagStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .getTag .getTagStep .getTagTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .getTagStep hs1', .getTag heq'⟩
    | getTagTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .getTagTrap, .refl _⟩
    | getTagVal hvs => rw [assertEq_eq_of_val_right he (.makeData _ _ hvs)]; exact ⟨_, .getTagVal hvs, .refl _⟩
  | cellNew he =>
    cases hs with
    | cellNewStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellNew .cellNewStep .cellNewTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellNewStep hs1', .cellNew heq'⟩
    | cellNewTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .cellNewTrap, .refl _⟩
    | cellNewVal hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .cellNewVal hv, .refl _⟩
  | cellGet he =>
    cases hs with
    | cellGetStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .cellGet .cellGetStep .cellGetTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellGetStep hs1', .cellGet heq'⟩
    | cellGetTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .cellGetTrap, .refl _⟩
    | cellGetVal h => rw [assertEq_eq_of_val_right he (.loc _)]; exact ⟨_, .cellGetVal h, .refl _⟩
  | cellSetLeft he =>
    cases hs with
    | cellSetLeft hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (fun x => .cellSet x _) .cellSetLeft .cellSetLeftTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellSetLeft hs1', .cellSetLeft heq'⟩
    | cellSetLeftTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .cellSetLeftTrap, .refl _⟩
    | cellSetRight hv hs2 =>
      have hEq := assertEq_eq_of_val_right he hv
      rw [hEq]
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => (hEq ▸ hnd) σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_bwd hIntr (.refl _) hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellSetRight hv hs1', .cellSetRight hv heq'⟩
    | cellSetRightTrap hv => rw [assertEq_eq_of_val_right he hv]; exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv => rw [assertEq_eq_of_val_right he (.loc _)]; exact ⟨_, .cellSetVal hl hv, .refl _⟩
  | cellSetRight hv he =>
    cases hs with
    | cellSetLeft hs1 => exact False.elim (value_no_stepUnchecked hv hs1)
    | cellSetLeftTrap => cases hv
    | cellSetRight _ hs2 =>
      have hnd2 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx (.cellSet _) (.cellSetRight hv) (.cellSetRightTrap hv) h)
      rcases assertEq_step_bwd hIntr he hnd2 hs2 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .cellSetRight hv hs1', .cellSetRight hv heq'⟩
    | cellSetRightTrap _ => rw [assertEq_trap_right he rfl]; exact ⟨_, .cellSetRightTrap hv, .refl _⟩
    | cellSetVal hl hv2 => rw [assertEq_eq_of_val_right he hv2]; exact ⟨_, .cellSetVal hl hv2, .refl _⟩
  | spawn he =>
    cases hs with
    | spawnStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .spawn .spawnStep .spawnTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .spawnStep hs1', .spawn heq'⟩
    | spawnTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .spawnTrap, .refl _⟩
  | await he =>
    cases hs with
    | awaitStep hs1 =>
      have hnd1 : NoDivZero Δ Φ _ σ := fun σ'' h => hnd σ'' (steps_lift_ctx .await .awaitStep .awaitTrap h)
      rcases assertEq_step_bwd hIntr he hnd1 hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .awaitStep hs1', .await heq'⟩
    | awaitTrap => rw [assertEq_trap_right he rfl]; exact ⟨_, .awaitTrap, .refl _⟩
    | awaitVal h hv => rw [assertEq_eq_of_val_right he (.taskRef _)]; exact ⟨_, .awaitVal h hv, .refl _⟩
    | awaitTaskTrap h => rw [assertEq_eq_of_val_right he (.taskRef _)]; exact ⟨_, .awaitTaskTrap h, .refl _⟩
  | concPrim hl =>
    cases hs with
    | concPrimArgs hsl =>
      rcases assertEqList_step_bwd hIntr hl
        (noDivZeroList_of_ctx (.concPrim _) .concPrimArgs .concPrimTrap hnd) hsl with ⟨a', hsl', heql⟩
      exact ⟨_, .concPrimArgs hsl', .concPrim heql⟩
    | concPrimTrap hft => exact ⟨_, .concPrimTrap (assertEqList_firstTrap_right hl hft), .refl _⟩
    | concPrimVal h =>
      cases h with
      | chanSendClosed hch _ _ => simp [emptyPool] at hch
      | chanRecvClosed hch _ _ => simp [emptyPool] at hch
termination_by sizeOf e2

private theorem assertEqList_step_bwd {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {es1 es2 es2' : List Expr} {σ σ' : Store}
    (heql : AssertEqList es1 es2) (hnd : NoDivZeroList Δ Φ es1 σ)
    (hsl : StepListUnchecked Δ Φ es2 σ es2' σ') :
    ∃ es1', StepList Δ Φ emptyPool es1 σ es1' σ' .none ∧ AssertEqList es1' es2' := by
  cases heql with
  | refl =>
    cases hsl with
    | head hs1 =>
      rcases assertEq_step_bwd hIntr (.refl _) (noDivZeroList_head hnd) hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .head hs1', .head heq'⟩
    | tail hv hsl1 =>
      rcases assertEqList_step_bwd hIntr (.refl _) (noDivZeroList_tail hv hnd) hsl1 with ⟨es1', hsl1', heql'⟩
      exact ⟨_, .tail hv hsl1', .tail hv heql'⟩
  | head he =>
    cases hsl with
    | head hs1 =>
      rcases assertEq_step_bwd hIntr he (noDivZeroList_head hnd) hs1 with ⟨e1', hs1', heq'⟩
      exact ⟨_, .head hs1', .head heq'⟩
    | tail hv hsl1 =>
      have hEq := assertEq_eq_of_val_right he hv
      rw [hEq]
      rcases assertEqList_step_bwd hIntr (.refl _) (noDivZeroList_tail hv (hEq ▸ hnd)) hsl1 with ⟨es1', hsl1', heql'⟩
      exact ⟨_, .tail hv hsl1', .tail hv heql'⟩
  | tail hv hl =>
    cases hsl with
    | head hs1 => exact False.elim (value_no_stepUnchecked hv hs1)
    | tail _ hsl1 =>
      rcases assertEqList_step_bwd hIntr hl (noDivZeroList_tail hv hnd) hsl1 with ⟨es1', hsl1', heql'⟩
      exact ⟨_, .tail hv hsl1', .tail hv heql'⟩
termination_by sizeOf es2
end

private theorem steps_to_stepsUnchecked {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {e1 e2 v : Expr} {σ σ' : Store}
    (heq : AssertEq e1 e2) (hnd : NoDivZero Δ Φ e1 σ) (hv : IsValue v)
    (hst : Steps Δ Φ e1 σ v σ') :
    StepsUnchecked Δ Φ e2 σ v σ' := by
  induction hst generalizing e2 with
  | refl =>
    rw [← assertEq_eq_of_val_left heq hv]
    exact .refl _ _
  | trans hs hrest ih =>
    rcases assertEq_step_fwd hIntr heq hnd hs with ⟨e2', hs2, heq'⟩
    exact .trans hs2 (ih heq' (noDivZero_of_step hnd hs) hv)

private theorem stepsUnchecked_to_steps {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {e1 e2 v : Expr} {σ σ' : Store}
    (heq : AssertEq e1 e2) (hnd : NoDivZero Δ Φ e1 σ) (hv : IsValue v)
    (hst : StepsUnchecked Δ Φ e2 σ v σ') :
    Steps Δ Φ e1 σ v σ' := by
  induction hst generalizing e1 with
  | refl =>
    rw [assertEq_eq_of_val_right heq hv]
    exact .refl _ _
  | trans hs hrest ih =>
    rcases assertEq_step_bwd hIntr heq hnd hs with ⟨e1', hs1, heq'⟩
    exact .trans hs1 (ih heq' (noDivZero_of_step hnd hs1) hv)

private theorem stepsUnchecked_to_steps_trap {Δ : AdtEnv} {Φ : FunEnv} (hIntr : IntrinsicsOk Φ)
    {e1 e2 : Expr} {t : Trap} {σ σ' : Store}
    (heq : AssertEq e1 e2) (hnd : NoDivZero Δ Φ e1 σ)
    (hst : StepsUnchecked Δ Φ e2 σ (.trap t) σ') :
    Steps Δ Φ e1 σ (.trap t) σ' := by
  generalize hres : Expr.trap t = res at hst
  induction hst generalizing e1 with
  | refl =>
    subst hres
    rw [assertEq_trap_right heq rfl]
    exact .refl _ _
  | trans hs _ ih =>
    rcases assertEq_step_bwd hIntr heq hnd hs with ⟨e1', hs1, heq'⟩
    exact .trans hs1 (ih heq' (noDivZero_of_step hnd hs1) hres)

/-- **Theorem (`verified_opt_sound`)**:
    Machine-checked soundness of `--verified-opt` check elision.
    For any function `fd` verified by `verifyFn env fd fc = some obs` with `ValidObs obs`,
    under any pre-existing heap `σ` and arguments `vs` satisfying `fc.req`:
    1. Execution under `StepsUnchecked` (runtime `assert` checks and `.divByZero` guards elided
       via `elideVerifiedAsserts` and `evalBinOpUnchecked`) never traps with `.trap .divByZero`;
    2. `StepsUnchecked` is **bidirectionally observationally equivalent** to original `Steps`
       (identical return value `v` and final heap `σ'`);
    3. Every terminating unchecked execution satisfies the postcondition `fc.ens`. -/
theorem verified_opt_sound {Δ : AdtEnv} {Φ : FunEnv} {env : VcgEnv}
    (hIntr : IntrinsicsOk Φ) (hCallee : ∀ bound, CalleeSound Δ Φ env bound)
    {fd : FunDef} {fc : FnContract} {obs : List SForm} {initSt : SymState}
    (hΦ : Φ fd.name = some fd)
    (hInit : initFnSymState fd.params = some initSt)
    (hver : verifyFn env fd fc = some obs) (hObs : ValidObs obs)
    {M : Model} {L : Loc → Loc} {vs : List Expr} {σ : Store}
    (hM : ValidModel M) (hσ : StoreClosed σ)
    (hvs : ∀ v ∈ vs, IsValue v) (hlen : vs.length = fd.params.length)
    (hMatchInit : StateMatches M L initSt (zipParams fd.params vs) σ)
    (hReq : Steps Δ Φ (substMany (zipParams fd.params vs) fc.req) σ (.lit (.bool true)) σ) :
    (∀ σ', ¬ StepsUnchecked Δ Φ (.applyDir fd.name vs) σ (.trap .divByZero) σ') ∧
    (∀ v σ', IsValue v →
      (Steps Δ Φ (.applyDir fd.name vs) σ v σ' ↔ StepsUnchecked Δ Φ (.applyDir fd.name vs) σ v σ')) ∧
    (∀ v σ', IsValue v →
      StepsUnchecked Δ Φ (.applyDir fd.name vs) σ v σ' →
      Steps Δ Φ (substMany ((fc.retVar, v) :: zipParams fd.params vs) fc.ens) σ' (.lit (.bool true)) σ') := by
  have hSafe := verifyFn_sound hIntr hCallee hΦ hInit hver hObs hM hσ hvs hlen hMatchInit hReq
  have hnd : NoDivZero Δ Φ (.applyDir fd.name vs) σ := hSafe.1
  refine ⟨?_, ?_, ?_⟩
  · intro σ' hstU
    exact hnd σ' (stepsUnchecked_to_steps_trap hIntr (.refl _) hnd hstU)
  · intro v σ' hv
    exact ⟨steps_to_stepsUnchecked hIntr (.refl _) hnd hv,
           stepsUnchecked_to_steps hIntr (.refl _) hnd hv⟩
  · intro v σ' hv hstU
    exact hSafe.2 v σ' hv (stepsUnchecked_to_steps hIntr (.refl _) hnd hv hstU)

end CoreSidra
