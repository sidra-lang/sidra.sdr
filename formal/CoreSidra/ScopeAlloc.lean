import CoreSidra.Escape
import CoreSidra.GC

namespace CoreSidra

inductive ScopeAllocKind where
  | array | pointerArray | bytes | string
  deriving Repr, BEq, DecidableEq

inductive ScopeAllocStrategy where
  | stack (capacity : Nat)
  | scratch (capacity : Nat)
  | free
  deriving Repr, BEq, DecidableEq

private def scalarStorageBytes : Ty → Option Nat
  | .void | .bool | .char => some 1
  | .float32 => some 4
  | .int | .int64 | .float => some 8
  | _ => none

mutual
/-- Monomorphic element types that may have GC pointer slots. An ADT's
    exact representation is decided later by native code generation. -/
def arrayPointerCandidate : Ty → Bool
  | .void | .bool | .char | .int | .int64 | .float | .float32 | .scopedPtr => false
  | .tuple fields => arrayPointerFields fields
  | _ => true

def arrayPointerFields : List Ty → Bool
  | [] => false
  | field :: rest => arrayPointerCandidate field || arrayPointerFields rest
end

/-- Only the dumper's reserved names denote trusted allocation and borrow primitives. -/
def scopeBuiltin (name : Ident) : Option String :=
  match name.splitOn "$" with
  | ["", "gs", "scope", builtin] => some builtin
  | ["", "gs", "scope", builtin, suffix] =>
    if suffix.toNat?.isSome then some builtin else none
  | _ => none

private def arrayStrategy (width : Nat) : Expr → ScopeAllocStrategy
  | .lit (.int n) =>
    let bytes := 8 + width * n.toInt.toNat
    if 0 ≤ n.toInt ∧ bytes ≤ 256 then .stack bytes else .free
  | _ => .scratch 256

private def scopedArrayAllocation (externs : List ExternDecl) (f : Ident) (n : Expr) :
    Option (ScopeAllocKind × ScopeAllocStrategy) :=
  match externs.find? (fun d : ExternDecl => d.name == f) with
  | some d =>
    match d.retTy with
    | .mutArray element =>
      match scalarStorageBytes element with
      | some width => some (.array, arrayStrategy width n)
      | none => if arrayPointerCandidate element then some (.pointerArray, .free) else none
    | _ => none
  | none => none

def scopeAllocation (externs : List ExternDecl) : Expr → Option (ScopeAllocKind × ScopeAllocStrategy)
  | .bin .strConcat _ _ => some (.string, .scratch 256)
  | .applyDir f (n :: rest) =>
    match scopeBuiltin f, rest with
    | some "strConcat", [_] | some "strSlice", [_, _] => some (.string, .scratch 256)
    | some "ptrAllocBytes", [] =>
      match n with
      | .lit (.int n) =>
        if 0 ≤ n.toInt then
          some (.bytes, if n.toInt ≤ 256 then .stack n.toInt.toNat else .free)
        else none
      | _ => some (.bytes, .scratch 256)
    | some "arrayNew", [_] | some "arrayNewZeroed", [] => scopedArrayAllocation externs f n
    | _, _ => none
  | _ => none

def scopeBorrow (kind : ScopeAllocKind) (fn : Ident) (arity : Nat) (index : Nat) : Bool :=
  match kind, scopeBuiltin fn with
  | .array, some name | .pointerArray, some name =>
    index == 0 &&
      ((name == "arrayLen" && arity == 1)
        || (name == "arrayGet" && arity == 2)
        || (name == "arraySet" && arity == 3)
        || (name == "__arrayClearSlot" && arity == 2))
  | .bytes, some name =>
    index == 0 &&
      ((name == "ptrByteAt" && arity == 2)
        || (name == "ptrSetByte" && arity == 3)
        || (name == "__ptrFillBytes" && arity == 4))
  | .string, some name =>
    (index == 0 &&
      ((name == "strLen" && arity == 1)
        || (name == "strByteAt" && arity == 2)
        || (name == "strSlice" && arity == 3)
        || (name == "printLn" && arity == 1)))
      || (index < 2 && name == "strConcat" && arity == 2)
  | _, _ => false

private def stringBin : BinOp → Bool
  | .strConcat | .eqStr | .neStr | .ltStr | .leStr | .gtStr | .geStr => true
  | _ => false

mutual
def scopedUses (kind : ScopeAllocKind) (x : Ident) : Expr → Bool
  | .applyDir f args => scopedArguments kind x f args.length 0 args
  | .bin op left right =>
    let borrow := kind == .string && stringBin op
    ((borrow && asVar? left == some x) || scopedUses kind x left)
      && ((borrow && asVar? right == some x) || scopedUses kind x right)
  | .let_ y value body => y != x && scopedUses kind x value && scopedUses kind x body
  | .if_ c t e => scopedUses kind x c && scopedUses kind x t && scopedUses kind x e
  | .while_ c b => scopedUses kind x c && scopedUses kind x b
  | .join _ _ ps jsBody entryBody => !(ps.contains x) && scopedUses kind x jsBody && scopedUses kind x entryBody
  | .jump _ es => scopedTerms kind x es
  | .match_ s arms => scopedUses kind x s && scopedArms kind x arms
  | .makeData _ _ es | .tuple es | .block es | .concPrim _ es => scopedTerms kind x es
  | .apply f es => scopedUses kind x f && scopedTerms kind x es
  | .un _ e | .getTag e | .cellNew e | .cellGet e | .spawn e | .await e => scopedUses kind x e
  | .cellSet lhs rhs => scopedUses kind x lhs && scopedUses kind x rhs
  | .var y => y != x
  | .lam m ps ret body => !((freeVars (.lam m ps ret body)).contains x)
  | .lit _ | .loc _ | .taskRef _ | .syncRef _ _ | .trap _ => true

def scopedArguments (kind : ScopeAllocKind) (x f : Ident) (arity i : Nat) : List Expr → Bool
  | [] => true
  | e :: es =>
    ((scopeBorrow kind f arity i && asVar? e == some x) || scopedUses kind x e)
      && scopedArguments kind x f arity (i + 1) es

def scopedTerms (kind : ScopeAllocKind) (x : Ident) : List Expr → Bool
  | [] => true
  | e :: es => scopedUses kind x e && scopedTerms kind x es

def scopedArms (kind : ScopeAllocKind) (x : Ident) : List (Pat × Expr) → Bool
  | [] => true
  | (p, e) :: es =>
    !((patBoundNames p).contains x) && scopedUses kind x e && scopedArms kind x es
end

def checkScopeLet (externs : List ExternDecl) (kind : ScopeAllocKind)
    (strategy : ScopeAllocStrategy) (x : Ident) (init body : Expr) : Bool :=
  decide (scopeAllocation externs init = some (kind, strategy)) && scopedUses kind x body

/-- An array admitted by the checker has a layout with no traced GC edges. -/
theorem scoped_array_needs_scalar_element
    {externs : List ExternDecl} {binding : Ident} {length : Expr}
    {strategy : ScopeAllocStrategy}
    (h : scopedArrayAllocation externs binding length = some (.array, strategy)) :
    ∃ d elem width, externs.find? (·.name == binding) = some d
      ∧ d.retTy = .mutArray elem ∧ scalarStorageBytes elem = some width := by
  unfold scopedArrayAllocation at h
  split at h <;> try contradiction
  rename_i d hd
  split at h <;> try contradiction
  rename_i elem hty
  cases hs : scalarStorageBytes elem with
  | some width => exact ⟨d, elem, width, hd, hty, hs⟩
  | none =>
    by_cases hp : arrayPointerCandidate elem = true <;> simp [hs, hp] at h

theorem scoped_pointer_array_needs_traced_storage
    {externs : List ExternDecl} {binding : Ident} {length : Expr}
    {strategy : ScopeAllocStrategy}
    (h : scopedArrayAllocation externs binding length = some (.pointerArray, strategy)) :
    ∃ d elem, externs.find? (·.name == binding) = some d ∧
      d.retTy = .mutArray elem ∧ arrayPointerCandidate elem = true ∧ strategy = .free := by
  unfold scopedArrayAllocation at h
  split at h <;> try contradiction
  rename_i d hd
  split at h <;> try contradiction
  rename_i elem hty
  cases hs : scalarStorageBytes elem with
  | some width => simp [hs] at h
  | none =>
    by_cases hp : arrayPointerCandidate elem = true
    · have eq : strategy = .free := by simpa [hs, hp, eq_comm] using h
      exact ⟨d, elem, hd, hty, hp, eq⟩
    · simp [hs, hp] at h

theorem scoped_argument_requires_borrow {kind : ScopeAllocKind} {x f : Ident}
    {arity i : Nat} {before after : List Expr}
    (h : scopedArguments kind x f arity i (before ++ .var x :: after) = true) :
    scopeBorrow kind f arity (i + before.length) = true := by
  induction before generalizing i with
  | nil =>
    simp [scopedArguments, scopedUses, asVar?] at h
    simpa using h.1
  | cons a rest ih =>
    simp only [List.cons_append, scopedArguments, Bool.and_eq_true] at h
    have hrest := ih h.2
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hrest

theorem array_stack_capacity_covers_payload (n : Int64) (width capacity : Nat)
    (h : arrayStrategy width (.lit (.int n)) = .stack capacity) :
    0 ≤ n.toInt ∧ 8 + width * n.toInt.toNat = capacity ∧ capacity ≤ 256 := by
  by_cases hb : 0 ≤ n.toInt ∧ 8 + width * n.toInt.toNat ≤ 256
  · have hsize : 8 + width * n.toInt.toNat = capacity := by
      simpa only [arrayStrategy, ite_eq_left hb, ScopeAllocStrategy.stack.injEq] using h
    exact ⟨hb.1, hsize, hsize ▸ hb.2⟩
  · simp only [arrayStrategy, ite_eq_right hb, reduceCtorEq] at h

/-- Lowering the adaptive slot has three outcomes. Only raw allocations can
    preserve the legacy GC path on a negative signed size. Array guards and
    string sizing otherwise supply a nonnegative byte count. -/
inductive ScratchPlacement where
  | legacyGc | slot | ownedHeap
  deriving Repr, DecidableEq

def scratchPlacement (capacity : Nat) (bytes : Int) : ScratchPlacement :=
  if bytes < 0 then .legacyGc
  else if bytes ≤ capacity then .slot
  else .ownedHeap

def ScratchPlacement.releaseOnExit : ScratchPlacement → Bool
  | .ownedHeap => true
  | .slot | .legacyGc => false

theorem scratch_slot_in_bounds (capacity : Nat) (bytes : Int)
    (h : scratchPlacement capacity bytes = .slot) :
    0 ≤ bytes ∧ bytes ≤ capacity := by
  unfold scratchPlacement at h
  split at h <;> try contradiction
  rename_i hn
  split at h <;> try contradiction
  rename_i hcap
  exact ⟨Int.not_lt.mp hn, hcap⟩

theorem scratch_release_iff_owned (capacity : Nat) (bytes : Int) :
    (scratchPlacement capacity bytes).releaseOnExit = true ↔ (capacity : Int) < bytes := by
  unfold scratchPlacement
  split
  · simp only [ScratchPlacement.releaseOnExit, Bool.false_eq_true, false_iff]
    omega
  · split <;> simp [ScratchPlacement.releaseOnExit, *] <;> omega

theorem scratch_gc_fallback_is_not_released (capacity : Nat) (bytes : Int) (h : bytes < 0) :
    scratchPlacement capacity bytes = .legacyGc ∧
      (scratchPlacement capacity bytes).releaseOnExit = false := by
  simp [scratchPlacement, ScratchPlacement.releaseOnExit, h]

/-- The accepted fragment of memory operations. A borrow can read or change
    bytes. A scope exit drops the private block and has no observable output. -/
inductive AtomicOp where
  | load (offset : Nat)
  | store (offset : Nat) (value : UInt8)
  deriving Repr

def atomicStep : AtomicOp → Array UInt8 → Array UInt8 × Option UInt8
  | .load n, bytes => (bytes, bytes[n]?)
  | .store n value, bytes => (bytes.setIfInBounds n value, none)

inductive ScopedFault where
  | dangling | doubleFree
  deriving Repr

inductive ScopedEvent where
  | use (op : AtomicOp)
  | release
  deriving Repr

def scopedStep (state : Option (Array UInt8)) :
    ScopedEvent → Except ScopedFault (Option (Array UInt8) × Option UInt8)
  | .use op =>
    match state with
    | none => .error .dangling
    | some bytes =>
      let (next, value) := atomicStep op bytes
      .ok (some next, value)
  | .release =>
    match state with
    | none => .error .doubleFree
    | some _ => .ok (none, none)

def runScoped (state : Option (Array UInt8)) :
    List ScopedEvent → Except ScopedFault (Option (Array UInt8) × List (Option UInt8))
  | [] => .ok (state, [])
  | e :: rest => do
    let (next, value) ← scopedStep state e
    let (last, values) ← runScoped next rest
    pure (last, value :: values)

theorem release_before_last_use_is_dangling :
    runScoped (some #[0]) [.release, .use (.load 0)] = .error .dangling := rfl

theorem release_twice_is_double_free :
    runScoped (some #[0]) [.release, .release] = .error .doubleFree := rfl

theorem returned_scope_pointer_is_rejected :
    scopedUses .array "buffer" (.var "buffer") = false := by decide

theorem scope_used_as_array_store_value_is_rejected :
    scopedUses .array "buffer"
      (.applyDir "$gs$scope$arraySet" [.var "destination", .lit (.int 0), .var "buffer"]) =
      false := by
  have h : scopeBorrow .array "$gs$scope$arraySet" 3 2 = false := by
    unfold scopeBorrow
    split <;> simp
  simp [scopedUses, scopedArguments, asVar?, h]

theorem bytes_fill_borrows_dest_only {fn : Ident} (h : scopeBuiltin fn = some "__ptrFillBytes") :
    scopedUses .bytes "p"
      (.applyDir fn
        [.var "p", .lit (.int 0), .lit (.int 42), .lit (.int 4)]) = true := by
  simp [scopedUses, scopedArguments, scopeBorrow, asVar?, h]

theorem bytes_fill_rejects_wrong_position_arity_or_identity {fn rawFn : Ident}
    (hFill : scopeBuiltin fn = some "__ptrFillBytes")
    (hRaw : scopeBuiltin rawFn = none) :
    scopedUses .bytes "p"
      (.applyDir fn
        [.var "dst", .var "p", .lit (.int 42), .lit (.int 4)]) = false ∧
    scopedUses .bytes "p"
      (.applyDir fn
        [.var "p", .lit (.int 0), .lit (.int 42)]) = false ∧
    scopedUses .bytes "p"
      (.applyDir rawFn
        [.var "p", .lit (.int 0), .lit (.int 42), .lit (.int 4)]) = false := by
  simp [scopedUses, scopedArguments, scopeBorrow, asVar?, hFill, hRaw]

/-! ## Lifetime projection of Core evaluation

The projection retains Core evaluation order and the identity of the checked
binding. Ordinary computations that cannot observe the binding are silent.
Control decisions and the byte effect of an audited primitive are supplied
by the evaluator. The safety theorem quantifies over every sequence of
those decisions, so it also covers any number of loop back-edges.
-/

inductive ScopeFocus where
  | expression (expr : Expr)
  | terms (exprs : List Expr)
  | arguments (fn : Ident) (arity : Nat) (index : Nat) (exprs : List Expr)
  | operand (borrows : Bool) (expr : Expr)
  | borrow

private def ScopeFocus.approved (kind : ScopeAllocKind) (x : Ident) : ScopeFocus → Bool
  | .expression e => scopedUses kind x e
  | .terms es => scopedTerms kind x es
  | .arguments f arity i es => scopedArguments kind x f arity i es
  | .operand allowed e => (allowed && asVar? e == some x) || scopedUses kind x e
  | .borrow => true

inductive ScopeAction where
  | silent
  | access (op : AtomicOp)
  | escape

private def ScopeAction.isLocal : ScopeAction → Bool
  | .escape => false
  | _ => true

structure ScopeDecision where
  takeBranch : Bool
  armIndex : Nat
  byteEffect : AtomicOp

private def focusArms (arms : List (Pat × Expr)) (i : Nat) : List ScopeFocus :=
  match arms[i]? with
  | some (_, body) => [.expression body]
  | none => []

private theorem focusArms_approved {kind : ScopeAllocKind} {x : Ident}
    (arms : List (Pat × Expr)) (i : Nat) (ok : scopedArms kind x arms = true) :
    (focusArms arms i).all (ScopeFocus.approved kind x) = true := by
  induction arms generalizing i with
  | nil => simp [focusArms]
  | cons arm rest ih =>
    rcases arm with ⟨pat, body⟩
    cases i with
    | zero => simp_all [scopedArms, focusArms, ScopeFocus.approved]
    | succ i =>
      simp only [scopedArms, Bool.and_eq_true] at ok
      simpa [focusArms] using ih i ok.2

private def scopeAdvance (kind : ScopeAllocKind) (x : Ident) (decision : ScopeDecision) :
    ScopeFocus → ScopeAction × List ScopeFocus
  | .expression (.var y) => (if x == y then .escape else .silent, [])
  | .expression (.lam m ps ret body) =>
      (if (freeVars (.lam m ps ret body)).contains x then .escape else .silent, [])
  | .expression (.let_ _ init body) => (.silent, [.expression init, .expression body])
  | .expression (.if_ c t e) => (.silent, [.expression c, .expression (if decision.takeBranch then t else e)])
  | .expression (.while_ c b) =>
      (.silent, if decision.takeBranch then [.expression c, .expression b, .expression (.while_ c b)]
                else [.expression c])
  -- Abstract stepper over `ScopeDecision` traces: for `Expr.join`/`joinrec`, `scopeAdvance`
  -- conservatively visits both `entryBody` and `jsBody` (even when a jump does not take
  -- `jsBody`) to verify non-escape across all subterms; it does not establish a direct
  -- trace correspondence from Core `Step` to `ScopeDecision`.
  | .expression (.join isRec lbl ps jsBody entryBody) =>
      (.silent, if isRec then
          if decision.takeBranch then [.expression entryBody, .expression jsBody, .expression (.join true lbl ps jsBody entryBody)]
          else [.expression entryBody]
        else [.expression entryBody, .expression jsBody])
  | .expression (.jump _ es) => (.silent, [.terms es])
  | .expression (.match_ s arms) => (.silent, .expression s :: focusArms arms decision.armIndex)
  | .expression (.applyDir f args) => (.silent, [.arguments f args.length 0 args])
  | .expression (.apply f args) => (.silent, [.expression f, .terms args])
  | .expression (.bin op l r) =>
      let allowed := kind == .string && stringBin op
      let hasBorrow := (allowed && asVar? l == some x) || (allowed && asVar? r == some x)
      (.silent, [.operand allowed l, .operand allowed r] ++ (if hasBorrow then [.borrow] else []))
  | .expression (.tuple es) | .expression (.block es) | .expression (.makeData _ _ es)
  | .expression (.concPrim _ es) =>
      (.silent, [.terms es])
  | .expression (.un _ e) | .expression (.getTag e) | .expression (.cellNew e)
  | .expression (.cellGet e) | .expression (.spawn e) | .expression (.await e) =>
      (.silent, [.expression e])
  | .expression (.cellSet l r) => (.silent, [.expression l, .expression r])
  | .expression (.lit _) | .expression (.loc _) | .expression (.taskRef _)
  | .expression (.syncRef _ _) | .expression (.trap _) => (.silent, [])
  | .terms [] | .arguments _ _ _ [] => (.silent, [])
  | .terms (e :: es) => (.silent, [.expression e, .terms es])
  | .arguments f arity i (e :: es) =>
      let allowed := scopeBorrow kind f arity i
      (.silent, [.operand allowed e, .arguments f arity (i + 1) es] ++
        (if allowed && asVar? e == some x then [.borrow] else []))
  | .operand allowed e =>
      (.silent, if allowed && asVar? e == some x then [] else [.expression e])
  | .borrow => (.access decision.byteEffect, [])

private theorem scopeAdvance_preserves {kind : ScopeAllocKind} {x : Ident}
    (decision : ScopeDecision) (focus : ScopeFocus) (ok : focus.approved kind x = true) :
    (scopeAdvance kind x decision focus).1.isLocal = true ∧
    (scopeAdvance kind x decision focus).2.all (ScopeFocus.approved kind x) = true := by
  cases focus with
  | expression e =>
    cases e <;>
      simp only [ScopeFocus.approved, scopedUses, Bool.and_eq_true] at ok <;>
      simp only [scopeAdvance, ScopeAction.isLocal, ScopeFocus.approved, List.all_cons,
        List.all_nil, List.all_append, Bool.and_eq_true, Bool.and_true, true_and]
    case var y =>
      by_cases equal : x = y
      · subst y
        simp at ok
      · simp [equal]
    case lam m ps ret body =>
      cases captured : (freeVars (.lam m ps ret body)).contains x with
      | false => simp
      | true =>
        rw [captured] at ok
        cases ok
    case let_ y init body => exact ⟨ok.1.2, ok.2⟩
    case if_ c t e => exact ⟨ok.1.1, by split <;> simp [ok.1.2, ok.2]⟩
    case while_ c b =>
      split <;> simp [ScopeFocus.approved, scopedUses, ok.1, ok.2]
    case join isRec lbl ps jsBody entryBody =>
      have hnotmem : x ∉ ps := by simpa [List.contains_iff_mem] using ok.1.1
      cases isRec with
      | false => simp [ScopeFocus.approved, ok.1.2, ok.2]
      | true =>
        cases decision.takeBranch <;> simp [ScopeFocus.approved, scopedUses, hnotmem, ok.1.2, ok.2]
    case jump lbl es => exact ok
    case match_ scrut arms => exact ⟨ok.1, focusArms_approved arms _ ok.2⟩
    case bin op l r => split <;> simp [ScopeFocus.approved, ok.1, ok.2]
    all_goals first | exact ok | trivial
  | terms es =>
    cases es <;> simp_all [scopeAdvance, ScopeFocus.approved, ScopeAction.isLocal, scopedTerms]
  | arguments f arity i es =>
    cases es with
    | nil => simp [scopeAdvance, ScopeAction.isLocal]
    | cons e rest =>
      simp only [ScopeFocus.approved, scopedArguments, Bool.and_eq_true] at ok
      simp only [scopeAdvance, ScopeFocus.approved, ScopeAction.isLocal, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true, ok.1, ok.2, Bool.true_and, true_and]
      split <;> rfl
  | operand allowed e =>
    simp only [scopeAdvance, ScopeAction.isLocal, ScopeFocus.approved] at *
    split <;> simp_all [ScopeFocus.approved]
  | borrow => simp [scopeAdvance, ScopeAction.isLocal]

inductive ScopeMemory where
  | lexical
  | gcHeap

inductive ScopeControl where
  | visiting (pending : List ScopeFocus)
  | returned

structure CoreScopeState where
  control : ScopeControl
  storage : Option (Array UInt8)
  observations : List (Option UInt8)

private def initialScope (body : Expr) (bytes : Array UInt8) : CoreScopeState :=
  ⟨.visiting [.expression body], some bytes, []⟩

private def coreScopeStep (memory : ScopeMemory) (kind : ScopeAllocKind) (x : Ident)
    (decision : ScopeDecision) (state : CoreScopeState) : Except ScopedFault CoreScopeState :=
  match state.control with
  | .returned => .ok state
  | .visiting [] =>
      match memory with
      | .lexical => do
          let (storage, _) ← scopedStep state.storage .release
          pure ⟨.returned, storage, state.observations⟩
      | .gcHeap => .ok { state with control := .returned }
  | .visiting (focus :: rest) =>
      let (action, pending) := scopeAdvance kind x decision focus
      let next := { state with control := .visiting (pending ++ rest) }
      match action with
      | .silent => .ok next
      | .escape => .error .dangling
      | .access op => do
          let (storage, value) ← scopedStep state.storage (.use op)
          pure { next with storage, observations := value :: state.observations }

inductive CoreScopeMatches (kind : ScopeAllocKind) (x : Ident) :
    CoreScopeState → CoreScopeState → Prop where
  | live (pending : List ScopeFocus) (bytes : Array UInt8) (seen : List (Option UInt8)) :
      pending.all (ScopeFocus.approved kind x) = true →
      CoreScopeMatches kind x ⟨.visiting pending, some bytes, seen⟩
        ⟨.visiting pending, some bytes, seen⟩
  | returned (bytes : Array UInt8) (seen : List (Option UInt8)) :
      CoreScopeMatches kind x ⟨.returned, none, seen⟩ ⟨.returned, some bytes, seen⟩

private theorem coreScopeStep_simulates {kind : ScopeAllocKind} {x : Ident}
    {localState heap : CoreScopeState} (h : CoreScopeMatches kind x localState heap)
    (decision : ScopeDecision) :
    ∃ localState' heap', coreScopeStep .lexical kind x decision localState = .ok localState' ∧
      coreScopeStep .gcHeap kind x decision heap = .ok heap' ∧ CoreScopeMatches kind x localState' heap' := by
  cases h with
  | returned bytes seen =>
    exact ⟨_, _, rfl, rfl, .returned bytes seen⟩
  | live pending bytes seen ok =>
    cases pending with
    | nil => exact ⟨_, _, rfl, rfl, .returned bytes seen⟩
    | cons focus rest =>
      simp only [List.all_cons, Bool.and_eq_true] at ok
      have preserve := scopeAdvance_preserves decision focus ok.1
      cases advance : scopeAdvance kind x decision focus with
      | mk action work =>
        rw [advance] at preserve
        have allOk : (work ++ rest).all (ScopeFocus.approved kind x) = true := by
          simp [List.all_append, preserve.2, ok.2]
        cases action with
        | silent =>
          exact ⟨_, _, by simp [coreScopeStep, advance], by simp [coreScopeStep, advance],
            .live _ bytes seen allOk⟩
        | access op =>
          cases effect : atomicStep op bytes with
          | mk next value =>
            exact ⟨_, _, by simp [coreScopeStep, advance, scopedStep, effect]; rfl,
              by simp [coreScopeStep, advance, scopedStep, effect]; rfl, .live _ _ _ allOk⟩
        | escape => cases preserve.1

private def runCoreScope (memory : ScopeMemory) (kind : ScopeAllocKind) (x : Ident)
    (state : CoreScopeState) : List ScopeDecision → Except ScopedFault CoreScopeState
  | [] => .ok state
  | decision :: rest => do
      let next ← coreScopeStep memory kind x decision state
      runCoreScope memory kind x next rest

private theorem runCoreScope_simulates {kind : ScopeAllocKind} {x : Ident}
    {localState heap : CoreScopeState} (h : CoreScopeMatches kind x localState heap)
    (decisions : List ScopeDecision) :
    ∃ localState' heap', runCoreScope .lexical kind x localState decisions = .ok localState' ∧
      runCoreScope .gcHeap kind x heap decisions = .ok heap' ∧ CoreScopeMatches kind x localState' heap' := by
  induction decisions generalizing localState heap with
  | nil => exact ⟨_, _, rfl, rfl, h⟩
  | cons decision rest ih =>
    obtain ⟨a, b, ha, hb, next⟩ := coreScopeStep_simulates h decision
    obtain ⟨a', b', ha', hb', related⟩ := ih next
    exact ⟨a', b', by simp [runCoreScope, ha, ha', Bind.bind, Except.bind],
      by simp [runCoreScope, hb, hb', Bind.bind, Except.bind], related⟩

/-- The actual serialized Core continuation drives each abstract `ScopeDecision`
    microstep (`scopeAdvance`). Every finite `ScopeDecision` prefix is free of dangling
    and repeated release faults, and `.lexical` and `.gcHeap` produce identical byte
    observations. Coverage boundary: this theorem relates the two storage models over
    arbitrary `ScopeDecision` traces (conservatively traversing `jsBody` on `Expr.join`
    and `Expr.joinrec`), without asserting a step-by-step trace projection from Core
    `Step` to `ScopeDecision`. -/
theorem checkScopeLet_core_simulation {externs : List ExternDecl}
    {kind : ScopeAllocKind} {strategy : ScopeAllocStrategy} {x : Ident}
    {init body : Expr} (checked : checkScopeLet externs kind strategy x init body = true)
    (bytes : Array UInt8) (decisions : List ScopeDecision) :
    ∃ localState heap,
      runCoreScope .lexical kind x (initialScope body bytes) decisions = .ok localState ∧
      runCoreScope .gcHeap kind x (initialScope body bytes) decisions = .ok heap ∧
      localState.observations = heap.observations := by
  simp only [checkScopeLet, Bool.and_eq_true] at checked
  have initial : CoreScopeMatches kind x (initialScope body bytes) (initialScope body bytes) :=
    .live _ _ _ (by simp [ScopeFocus.approved, checked.2])
  obtain ⟨localState, heap, hscoped, hheap, related⟩ := runCoreScope_simulates initial decisions
  exact ⟨localState, heap, hscoped, hheap, by cases related <;> rfl⟩

/-- The metadata determines the actual initializer and strategy, including
    the scalar layout and the fixed-slot capacity check on array allocation. -/
theorem checkScopeLet_checks_initializer {externs : List ExternDecl}
    {kind : ScopeAllocKind} {strategy : ScopeAllocStrategy} {x : Ident}
    {init body : Expr} (checked : checkScopeLet externs kind strategy x init body = true) :
    scopeAllocation externs init = some (kind, strategy) := by
  simp only [checkScopeLet, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.1

def reuseScopeSlot (state : CoreScopeState) (body : Expr) (bytes : Array UInt8) :
    Option CoreScopeState :=
  match state.control, state.storage with
  | .returned, none => some (initialScope body bytes)
  | _, _ => none

/-- A loop back-edge can reuse the slot after the Core continuation exits.
    Simulation ensures the previous invocation released the slot exactly
    once. The next invocation starts with fresh storage and observations. -/
theorem checkScopeLet_reuses_slot_on_backedge {externs : List ExternDecl}
    {kind : ScopeAllocKind} {strategy : ScopeAllocStrategy} {x : Ident}
    {init body : Expr} (checked : checkScopeLet externs kind strategy x init body = true)
    (bytes nextBytes : Array UInt8) (decisions : List ScopeDecision) {state : CoreScopeState}
    (ran : runCoreScope .lexical kind x (initialScope body bytes) decisions = .ok state)
    (finished : state.control = .returned) :
    reuseScopeSlot state body nextBytes = some (initialScope body nextBytes) := by
  simp only [checkScopeLet, Bool.and_eq_true] at checked
  have initial : CoreScopeMatches kind x (initialScope body bytes) (initialScope body bytes) :=
    .live _ _ _ (by simp [ScopeFocus.approved, checked.2])
  obtain ⟨localState, heap, localRan, _, related⟩ := runCoreScope_simulates initial decisions
  rw [ran] at localRan
  cases localRan
  cases related with
  | live _ _ _ _ => cases finished
  | returned _ _ => rfl

/-- Even an attempted use of a forged borrow task cannot read a dead slot. -/
theorem stale_task_cannot_borrow (decision : ScopeDecision) :
    coreScopeStep .lexical .bytes "slot" decision ⟨.visiting [.borrow], none, []⟩ =
      .error .dangling := rfl

theorem unchecked_core_escape_is_detected (x : Ident) (decision : ScopeDecision) :
    coreScopeStep .lexical .bytes x decision (initialScope (.var x) #[0]) =
      .error .dangling := by
  simp [coreScopeStep, initialScope, scopeAdvance]

/-! ## Pointer roots of lexical storage -/

/-- One active array's semantic words. Codegen supplies the exact offsets
    of the pointer words, so scalar words and empty slots contribute no root. -/
def scopedPointerRoots (words : List Word) : List ObjId :=
  words.filterMap fun
    | .ptr value => value
    | .scalar _ => none

theorem scopedPointerRoots_exact {words : List Word} {object : ObjId} :
    object ∈ scopedPointerRoots words ↔ Word.ptr (some object) ∈ words := by
  simp only [scopedPointerRoots, List.mem_filterMap]
  constructor
  · rintro ⟨word, present, found⟩
    cases word with
    | scalar _ => contradiction
    | ptr value =>
      cases found
      exact present
  · intro present
    exact ⟨.ptr (some object), present, rfl⟩

/-- The side table selects the true entries in this layout, independent
    of the bits in each scalar word. -/
def scanScopedPointerLayout : List Bool → List Word → List ObjId
  | true :: flags, .ptr value :: words => value.toList ++ scanScopedPointerLayout flags words
  | _ :: flags, _ :: words => scanScopedPointerLayout flags words
  | _, _ => []

theorem scanScopedPointerLayout_exact {words : List Word} {flags : List Bool}
    (layout : WordsMatchLayout words flags) :
    scanScopedPointerLayout flags words = scopedPointerRoots words := by
  induction layout with
  | nil => rfl
  | @cons word flag words flags agrees _ ih =>
    cases word <;> cases flag <;>
      simp_all [WordMatchesFlag, scanScopedPointerLayout, scopedPointerRoots, Option.toList]
    split <;> rfl

theorem omitted_pointer_slot_loses_root :
    scanScopedPointerLayout [false] [.ptr (some 0)] = [] ∧
    scopedPointerRoots [.ptr (some 0)] = [0] := by decide

inductive ScopeArrayStorage where
  | pointerArray | noscanArray | gcArray
  deriving DecidableEq, Repr

structure ScopeArrayLayout where
  storage : ScopeArrayStorage
  stride : Nat
  offsets : List Nat
  deriving DecidableEq, Repr

structure ScopeArrayLayoutSpec where
  allocator : Ident
  layout : ScopeArrayLayout
  deriving Repr

structure ScopeArrayContext where
  adts : List AdtDef
  gcMasks : List AdtGcMaskSpec
  externs : List ExternDecl
  layouts : List ScopeArrayLayoutSpec

/-- Compute stride and all pointer slots from the types and the separately
    checked ADT representation declarations in the GC ABI section (cached per ADT,
    fail-closed on cyclic or invalid unboxed ADT declarations). -/
def expectedScopeArrayLayout (ctx : ScopeArrayContext) (element : Ty) : Option ScopeArrayLayout := do
  let unboxed := abiUnboxedAdts ctx.gcMasks
  let cstructs := abiCStructAdts ctx.gcMasks
  let cache := buildAbiLayoutCache ctx.adts unboxed cstructs
  let (sz, _) ← abiTypeSizeAlignCached unboxed cache element
  let stride := max 1 sz
  let offsets ← abiTypePtrOffsetsCached unboxed cache element 0
  if offsets.isEmpty then some ⟨.noscanArray, stride, []⟩
  else some ⟨.pointerArray, stride, offsets⟩

def ScopeArrayLayout.scanFlags (layout : ScopeArrayLayout) : List Bool :=
  (List.range ((layout.stride + 7) / 8)).map fun index => layout.offsets.contains (index * 8)

def expectedScopeAllocatorLayout (ctx : ScopeArrayContext) (name : Ident) : Option ScopeArrayLayout := do
  let decl ← ctx.externs.find? (·.name == name)
  let .mutArray element := decl.retTy | none
  match scopeBuiltin name, decl.params.map Prod.snd with
  | some "arrayNew", [.int, value] =>
    if value == element then expectedScopeArrayLayout ctx element else none
  | some "arrayNewZeroed", [.int] => expectedScopeArrayLayout ctx element
  | _, _ => none

-- Regression check (P1-3): 3-level nested pure-scalar overlapping unions (`S0`/`S1`/`S2`)
-- and 30-level two-branch shared DAG (`S0..S30`) must compute exact noscan layouts linearly,
-- and an uncached/missing unboxed ADT must fail closed (`none`).
private def nestedScalarOverlapCtx : ScopeArrayContext :=
  { adts := [
      { name := "S0", variants := [{ tag := 0, fields := [.char] }, { tag := 1, fields := [.bool] }] },
      { name := "S1", variants := [{ tag := 0, fields := [.adt "S0"] }, { tag := 1, fields := [.char] }] },
      { name := "S2", variants := [{ tag := 0, fields := [.adt "S1"] }, { tag := 1, fields := [.char] }] }
    ],
    gcMasks := [
      { adtName := "S0", variants := [(0, .unboxedValue), (1, .unboxedValue)] },
      { adtName := "S1", variants := [(0, .unboxedValue), (1, .unboxedValue)] },
      { adtName := "S2", variants := [(0, .unboxedValue), (1, .unboxedValue)] }
    ],
    externs := [],
    layouts := [] }

private def sharedOverlap30Ctx : ScopeArrayContext :=
  { adts := (List.range 31).map fun k =>
      if k == 0 then
        { name := "S0", variants := [{ tag := 0, fields := [.char] }, { tag := 1, fields := [.char] }] }
      else
        let prev := s!"S{k - 1}"
        { name := s!"S{k}", variants := [{ tag := 0, fields := [.adt prev] }, { tag := 1, fields := [.adt prev] }] },
    gcMasks := (List.range 31).map fun k =>
      { adtName := s!"S{k}", variants := [(0, .unboxedValue), (1, .unboxedValue)] },
    externs := [],
    layouts := [] }

private def sharedOverlap30RevCtx : ScopeArrayContext :=
  { sharedOverlap30Ctx with adts := sharedOverlap30Ctx.adts.reverse, gcMasks := sharedOverlap30Ctx.gcMasks.reverse }

#guard expectedScopeArrayLayout nestedScalarOverlapCtx (.adt "S2") == some ⟨.noscanArray, 4, []⟩
#guard expectedScopeArrayLayout sharedOverlap30Ctx (.adt "S30") == some ⟨.noscanArray, 32, []⟩
#guard expectedScopeArrayLayout sharedOverlap30RevCtx (.adt "S30") == some ⟨.noscanArray, 32, []⟩
#guard abiTypeSizeAlignCached ["S0", "S1", "S2"] [] (.adt "S2") == none
#guard abiTypePtrOffsetsCached ["S0", "S1", "S2"] [] (.adt "S2") 0 == none

def checkedScopeArrayLayout (ctx : ScopeArrayContext) (name : Ident) : Option ScopeArrayLayout := do
  let expected ← expectedScopeAllocatorLayout ctx name
  let claimed ← ctx.layouts.find? (·.allocator == name)
  if claimed.layout = expected then some claimed.layout else none

theorem checkedScopeArrayLayout_exact {ctx name layout}
    (checked : checkedScopeArrayLayout ctx name = some layout) :
    expectedScopeAllocatorLayout ctx name = some layout := by
  unfold checkedScopeArrayLayout at checked
  cases expected : expectedScopeAllocatorLayout ctx name with
  | none => simp [expected] at checked
  | some oracle =>
    cases entry : ctx.layouts.find? (·.allocator == name) with
    | none => simp [expected, entry] at checked
    | some claim =>
      by_cases eq : claim.layout = oracle
      · simpa [expected, entry, eq] using checked
      · simp [expected, entry, eq] at checked

def scopedArrayInitializer : Expr → Option Ident
  | .let_ _ _ body => scopedArrayInitializer body
  | .applyDir allocator _ => some allocator
  | _ => none

def checkScopedBufferLayout (ctx : ScopeArrayContext) (init : Expr) : Bool :=
  match scopedArrayInitializer init with
  | some allocator =>
    scopeBuiltin allocator == some "ptrAllocBytes" ||
      (checkedScopeArrayLayout ctx allocator).isSome
  | none => false

/-- The parked thread's registration list is scanned afresh in either
    generation. Roots from the ordinary stack and globals can be added. -/
def threadPointerRoots (arrays : List (List Word)) (roots : List ObjId) : List ObjId :=
  arrays.flatMap scopedPointerRoots ++ roots

theorem activePointerArray_survives_minor_and_major
    {state : GcState} {arrays : List (List Word)} {roots : List ObjId}
    {object : ObjId} (inv : GenHeapInv state)
    (reachable : Reachable state.heap (threadPointerRoots arrays roots) object) :
    Reachable (minorGcCollect state (threadPointerRoots arrays roots)).heap
      (threadPointerRoots arrays roots) object ∧
    Reachable (majorGcCollect state (threadPointerRoots arrays roots)).heap
      (threadPointerRoots arrays roots) object :=
  ⟨(minorGc_reachable_iff _ _ _ inv).2 reachable,
   (majorGc_reachable_iff _ _ _ inv).2 reachable⟩

theorem activePointerSlot_isRoot {arrays : List (List Word)} {words : List Word}
    {object : ObjId} (active : words ∈ arrays) (slot : Word.ptr (some object) ∈ words) :
    object ∈ threadPointerRoots arrays roots :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨words, active, scopedPointerRoots_exact.mpr slot⟩)

/-! ## Generational state of an exclusive pointer array -/

inductive ScopedPointerAge where
  | young | cleanOld | dirtyOld
  deriving DecidableEq

structure ScopedPointerArray where
  age : ScopedPointerAge
  words : List Word

def ScopedPointerArray.rootsFor (array : ScopedPointerArray) (major : Bool) : List ObjId :=
  if major || decide (array.age ≠ .cleanOld) then scopedPointerRoots array.words else []

/-- Pointer stores keep a young array young, or dirty an already old array. -/
def ScopedPointerArray.write (array : ScopedPointerArray) (slot : Nat) (value : Word) :
    ScopedPointerArray :=
  ⟨if array.age = .young then .young else .dirtyOld, array.words.set slot value⟩

def ScopedPointerArray.cleanInvariant (array : ScopedPointerArray) (state : GcState) : Prop :=
  array.age = .cleanOld → ∀ object ∈ scopedPointerRoots array.words, isOldObj state object = true

theorem clean_array_without_new_writes_has_no_young_root {array : ScopedPointerArray} {state : GcState}
    (valid : array.cleanInvariant state) (clean : array.age = .cleanOld)
    {object : ObjId} (root : object ∈ scopedPointerRoots array.words) :
    isYoungObj state object = false := by
  have old := valid clean object root
  simp only [isOldObj, Bool.and_eq_true, decide_eq_true_eq] at old
  simp [isYoungObj, old.2]

theorem minorGc_scoped_array_skip_is_exact (array : ScopedPointerArray) (state : GcState)
    (roots : List ObjId) (valid : array.cleanInvariant state) :
    minorGcCollect state (array.rootsFor false ++ roots) =
      minorGcCollect state (scopedPointerRoots array.words ++ roots) := by
  by_cases clean : array.age = .cleanOld
  · rw [minorGc_ignores_nonYoungRoots state _ roots
      (fun _ present => clean_array_without_new_writes_has_no_young_root valid clean present)]
    simp [ScopedPointerArray.rootsFor, clean]
  · simp [ScopedPointerArray.rootsFor, clean]

theorem scoped_pointer_write_restores_minor_scan (array : ScopedPointerArray)
    (slot : Nat) (value : Word) :
    (array.write slot value).rootsFor false = scopedPointerRoots (array.words.set slot value) := by
  by_cases young : array.age = .young <;> simp [ScopedPointerArray.write, ScopedPointerArray.rootsFor, young]

theorem scoped_pointer_write_survives_minor
    (array : ScopedPointerArray) (state : GcState) (slot : Nat) (value : Word)
    (roots : List ObjId) {object : ObjId} {obj : HeapObj}
    (inv : GenHeapInv state)
    (stored : Word.ptr (some object) ∈ array.words.set slot value)
    (live : state.heap[object]? = some (some obj)) :
    (minorGcCollect state ((array.write slot value).rootsFor false ++ roots)).heap[object]? =
      some (some obj) := by
  rw [scoped_pointer_write_restores_minor_scan]
  refine (minorGc_sound _ _ _ inv (.root ?_ live)).trans live
  exact List.mem_append_left _ (scopedPointerRoots_exact.mpr stored)

theorem majorGc_scans_all_scoped_arrays (array : ScopedPointerArray) :
    array.rootsFor true = scopedPointerRoots array.words := by
  simp [ScopedPointerArray.rootsFor]

/-- A scan promotes its surviving direct roots. Omitting a later clean scan
    is exact until a store dirties the array. -/
theorem scoped_collection_establishes_clean_invariant
    (array : ScopedPointerArray) (state : GcState) (major : Bool) (roots : List ObjId)
    (heapInv : GenHeapInv state) (arrayInv : array.cleanInvariant state)
    (present : ∀ object ∈ scopedPointerRoots array.words, ∃ obj, state.heap[object]? = some (some obj)) :
    let next := if major then majorGcCollect state (array.rootsFor true ++ roots)
      else minorGcCollect state (array.rootsFor false ++ roots)
    ({ array with age := .cleanOld } : ScopedPointerArray).cleanInvariant next := by
  dsimp only [ScopedPointerArray.cleanInvariant]
  intro _ object root
  obtain ⟨obj, live⟩ := present object root
  have reach : Reachable state.heap (scopedPointerRoots array.words ++ roots) object :=
    .root (List.mem_append_left _ root) live
  cases major with
  | false =>
    change isOldObj (minorGcCollect state (array.rootsFor false ++ roots)) object = true
    rw [minorGc_scoped_array_skip_is_exact _ _ _ arrayInv]
    exact minorGc_survivor_isOld _ _ ((minorGc_sound _ _ _ heapInv reach).trans live)
  | true =>
    change isOldObj (majorGcCollect state (array.rootsFor true ++ roots)) object = true
    rw [majorGc_scans_all_scoped_arrays]
    exact majorGc_survivor_isOld _ _ ((majorGc_sound _ _ _ heapInv reach).trans live)

/-- A released shell is removed from the registry and cannot be read through
    the lexical owner. This does not constrain other roots of its elements. -/
def readScopedPointerSlot (storage : Option (List Word)) (index : Nat) :
    Except ScopedFault (Option Word) :=
  match storage with
  | some words => .ok words[index]?
  | none => .error .dangling

theorem releasedPointerArray_isUnreadable (index : Nat) :
    readScopedPointerSlot none index = .error .dangling := rfl

theorem pointer_array_rejects_escape :
    scopedUses .pointerArray "buffer" (.var "buffer") = false ∧
    scopedUses .pointerArray "buffer"
      (.applyDir "$gs$scope$arraySet" [.var "destination", .lit (.int 0), .var "buffer"]) = false ∧
    scopedUses .pointerArray "buffer" (.spawn (.var "buffer")) = false := by
  have blocked : scopeBorrow .pointerArray "$gs$scope$arraySet" 3 2 = false := by
    unfold scopeBorrow
    split <;> simp
  simp [scopedUses, scopedArguments, asVar?, blocked]

end CoreSidra
