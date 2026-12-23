import CoreSidra.ScopeAlloc

namespace CoreSidra

/-! A sequential semantics for the container ownership projection of Core.
    The ordinary Core evaluator supplies the values of non-ownership
    computations. Managed operands, replacements, and frame exit follow
    the rules in this module. -/

/-- Ordinary operations are rebuilt from values, with no source argument
    expressions retained in the operator itself. -/
inductive OwnershipOperator where
  | bin (op : BinOp)
  | un (op : UnOp)
  | tuple
  | makeData (adt : Ident) (tag : Nat)
  | getTag
  | cellNew
  | cellGet
  | cellSet
  | apply
  | applyDir (callee : Ident)
  | spawn
  | await
  | concPrim (op : ConcPrim)

def OwnershipOperator.expression (op : OwnershipOperator) (args : List Expr) : Option Expr :=
  match op, args with
  | .bin op, [a, b] => some (.bin op a b)
  | .un op, [a] => some (.un op a)
  | .tuple, es => some (.tuple es)
  | .makeData adt tag, es => some (.makeData adt tag es)
  | .getTag, [a] => some (.getTag a)
  | .cellNew, [a] => some (.cellNew a)
  | .cellGet, [a] => some (.cellGet a)
  | .cellSet, [a, b] => some (.cellSet a b)
  | .apply, fn :: es => some (.apply fn es)
  | .applyDir callee, es => some (.applyDir callee es)
  | .spawn, [a] => some (.spawn a)
  | .await, [a] => some (.await a)
  | .concPrim op, es => some (.concPrim op es)
  | _, _ => none

/-- The ownership projection keeps one value-producing node for each
    evaluated subexpression. A parent consumes that node's value and store. -/
inductive OwnershipFlow where
  | pure
  | atom (expression : Expr)
  | seq (first rest : OwnershipFlow)
  | args (items : List OwnershipFlow)
  | ordinary (op : OwnershipOperator) (args : OwnershipFlow)
  | bind (name : Ident) (init : OwnershipFlow) (alias : Option Bool) (body : OwnershipFlow)
  | primitive (callee : Ident) (operands : List (Option Ident × Nat)) (args : OwnershipFlow)
  | replace (name : Ident)
  | branch (condition yes no : OwnershipFlow)
  | match_ (scrutinee : OwnershipFlow) (arms : List (Pat × OwnershipFlow))
  | loop (condition body : OwnershipFlow)
  | join (isRec : Bool) (label : Ident) (params : List Ident) (jsBody entryBody : OwnershipFlow)
  | jump (label : Ident) (args : OwnershipFlow)
  | call (callee : Ident) (args : OwnershipFlow)
  deriving Inhabited

-- If this operand traps, its enclosing node has no later work to run.
def OwnershipFlow.firstOperand : OwnershipFlow → Option OwnershipFlow
  | .seq first _ | .args (first :: _) | .ordinary _ first | .bind _ first _ _
  | .primitive _ _ first | .branch first _ _ | .match_ first _ | .loop first _
  | .jump _ first | .call _ first => some first
  | _ => none

abbrev LiveAliases := List (Ident × Bool)

private def aliasesAfter (stable : Bool) (aliases : LiveAliases) : LiveAliases :=
  if stable then aliases else []

private def bindAlias (name : Ident) (kind : Option Bool) (aliases : LiveAliases) : LiveAliases :=
  match kind with
  | some fresh => (name, fresh) :: aliases
  | none => aliases

private def operandLive (aliases : LiveAliases) (operand : Option Ident × Nat) : Bool :=
  match operand.1 with
  | none => true
  | some name => (aliases.lookup name).isSome

mutual
/-- The result says whether all runs keep the incoming generation unchanged.
    A loop that may replace a buffer is rechecked without incoming aliases. -/
def checkOwnershipFlow (aliases : LiveAliases) : OwnershipFlow → Option Bool
  | .pure | .atom _ => some true
  | .seq first rest => do
    let stable ← checkOwnershipFlow aliases first
    let after ← checkOwnershipFlow (aliasesAfter stable aliases) rest
    return stable && after
  | .args items => checkOwnershipArgs aliases items
  | .ordinary _ args => checkOwnershipFlow aliases args
  | .bind name init kind body => do
    let stable ← checkOwnershipFlow aliases init
    let after ← checkOwnershipFlow (bindAlias name kind (aliasesAfter stable aliases)) body
    return stable && after
  | .primitive _ operands args => do
    let stable ← checkOwnershipFlow aliases args
    if stable && operands.all (operandLive aliases) then some true else none
  | .replace name =>
    if aliases.lookup name == some true then some false else none
  | .branch condition yes no => do
    let stable ← checkOwnershipFlow aliases condition
    let after := aliasesAfter stable aliases
    let l ← checkOwnershipFlow after yes
    let r ← checkOwnershipFlow after no
    return stable && l && r
  | .match_ scrutinee arms => do
    let stable ← checkOwnershipFlow aliases scrutinee
    let after ← checkOwnershipFlowArms (aliasesAfter stable aliases) arms
    return stable && after
  | .loop condition body => do
    let c ← checkOwnershipFlow aliases condition
    let b ← checkOwnershipFlow (aliasesAfter c aliases) body
    if c && b then some true else do
      let _ ← checkOwnershipFlow [] condition
      let _ ← checkOwnershipFlow [] body
      return false
  | .join isRec _ _ jsBody entryBody => do
    let e ← checkOwnershipFlow aliases entryBody
    let j ← checkOwnershipFlow (aliasesAfter e aliases) jsBody
    if !isRec then
      return e && j
    else if e && j then
      return true
    else do
      let _ ← checkOwnershipFlow [] jsBody
      return false
  | .jump _ args => checkOwnershipFlow aliases args
  | .call _ args => do
    let _ ← checkOwnershipFlow aliases args
    return false
termination_by e => sizeOf e

def checkOwnershipArgs (aliases : LiveAliases) : List OwnershipFlow → Option Bool
  | [] => some true
  | arg :: rest => do
    let stable ← checkOwnershipFlow aliases arg
    let after ← checkOwnershipArgs (aliasesAfter stable aliases) rest
    return stable && after
termination_by args => sizeOf args

def checkOwnershipFlowArms (aliases : LiveAliases) : List (Pat × OwnershipFlow) → Option Bool
  | [] => some true
  | (_, arm) :: rest => do
    let here ← checkOwnershipFlow aliases arm
    let later ← checkOwnershipFlowArms aliases rest
    return here && later
termination_by arms => sizeOf arms
end

structure ActiveBuffer where
  generation : Nat
  payload : Array Expr
  deriving Repr

/-! ## Executing Core ownership operations

Core itself leaves host primitives opaque. The rules below extend sequential
Core with operations on one managed owner. Active and pending references
are distinct: a fresh replacement can be filled before it becomes current.
-/

inductive ContainerPrimitive where
  | length
  | load (index : Int)
  | store (index : Int) (value : Expr)
  | clear (index : Int)
  | readRange (offset count : Int)
  | copyRange (offset sourceOffset count : Int) (source : Array Expr)
  | sliceString (count : Int)
  deriving Repr

private def wordIndex : Expr → Option Int
  | .lit (.int n) => some n.toInt
  | .lit (.int64 n) => some n.toInt
  | _ => none

private def rawByte (n : UInt8) : Expr := .lit (.int (Int64.ofNat n.toNat))

private def wordByte : Expr → Option UInt8
  | .lit (.int n) => some (UInt8.ofNat n.toUInt64.toNat)
  | .lit (.char c) => some (UInt8.ofNat c.toNat)
  | _ => none

private def zeroScalar : Expr → Option Expr
  | .lit (.int _) => some (.lit (.int 0))
  | .lit (.int64 _) => some (.lit (.int64 0))
  | .lit (.floatBits _) => some (.lit (.floatBits 0))
  | .lit (.float32Bits _) => some (.lit (.float32Bits 0))
  | .lit (.char _) => some (.lit (.char 0))
  | .lit (.bool _) => some (.lit (.bool false))
  | .lit .unit => some (.lit .unit)
  | _ => none

def containerPrimitive (callee : Ident) (i : Nat) (args : List Expr) (aux : Array Expr) :
    Option ContainerPrimitive :=
  match scopeBuiltin callee, i, args with
  | some "arrayLen", 0, [_] => some .length
  | some "arrayGet", 0, [_, j] | some "ptrByteAt", 0, [_, j] => wordIndex j |>.map .load
  | some "arraySet", 0, [_, j, v] => (wordIndex j).map (.store · v)
  | some "ptrSetByte", 0, [_, j, v] => do
    return .store (← wordIndex j) (rawByte (← wordByte v))
  | some "__arrayClearSlot", 0, [_, j] => (wordIndex j).map .clear
  | some "ptrSliceToString", 0, [_, size] => (wordIndex size).map .sliceString
  | some "ptrCopyBytes", 2, [_, _, _, off, size] => do
    return .readRange (← wordIndex off) (← wordIndex size)
  | some "ptrCopyBytes", 0, [_, dstOff, _, srcOff, size] => do
    return .copyRange (← wordIndex dstOff) (← wordIndex srcOff) (← wordIndex size) aux
  | some "ptrCopyFromStr", 0, [_, off, .lit (.str s), size] => do
    return .copyRange (← wordIndex off) 0 (← wordIndex size) (s.toUTF8.data.map rawByte)
  | some "__ptrFillBytes", 0, [_, off, val, size] => do
    let count ← wordIndex size
    let b ← wordByte val
    return .copyRange (← wordIndex off) 0 count (List.replicate count.toNat (rawByte b)).toArray
  | _, _, _ => none

private def rangeFits (offset count : Int) (size : Nat) : Prop :=
  0 ≤ offset ∧ 0 ≤ count ∧ offset.toNat + count.toNat ≤ size

private instance (offset count : Int) (size : Nat) : Decidable (rangeFits offset count size) :=
  inferInstanceAs (Decidable (0 ≤ offset ∧ 0 ≤ count ∧ offset.toNat + count.toNat ≤ size))

def containerPrimitiveStep (op : ContainerPrimitive) (contents : Array Expr) :
    Option (Expr × Array Expr) :=
  match op with
  | .length => some (.lit (.int (Int64.ofNat contents.size)), contents)
  | .load index =>
    if 0 ≤ index ∧ index.toNat < contents.size then do
      let value ← contents[index.toNat]?
      return (value, contents)
    else none
  | .store index value =>
    if 0 ≤ index ∧ index.toNat < contents.size then
      some (.lit .unit, contents.setIfInBounds index.toNat value)
    else none
  | .clear index =>
    if 0 ≤ index ∧ index.toNat < contents.size then do
      let value ← contents[index.toNat]?
      let zero ← zeroScalar value
      return (.lit .unit, contents.setIfInBounds index.toNat zero)
    else none
  | .readRange offset count =>
    if rangeFits offset count contents.size then some (.lit .unit, contents) else none
  | .copyRange offset sourceOffset count source =>
    if rangeFits offset count contents.size ∧ rangeFits sourceOffset count source.size then
      let first := sourceOffset.toNat
      let data := source.extract first (first + count.toNat)
      some (.lit .unit, (contents.extract 0 offset.toNat) ++ data ++
        (contents.extract (offset.toNat + count.toNat) contents.size))
    else none
  | .sliceString count => do
    if rangeFits 0 count contents.size then
      let bytes ← (contents.extract 0 count.toNat).toList.mapM wordByte
      let string ← String.fromUTF8? ⟨bytes.toArray⟩
      return (.lit (.str string), contents)
    else none

theorem arrayLen_isReadOnly {callee args contents aux value final}
    (builtin : scopeBuiltin callee = some "arrayLen")
    (evaluated : (containerPrimitive callee 0 args aux).bind
      (fun op => containerPrimitiveStep op contents) = some (value, final)) :
    final = contents ∧ value = .lit (.int (Int64.ofNat contents.size)) := by
  cases args with
  | nil => simp [containerPrimitive, builtin] at evaluated
  | cons arg rest =>
    cases rest with
    | nil =>
      simp [containerPrimitive, containerPrimitiveStep, builtin] at evaluated
      exact ⟨evaluated.2.symm, evaluated.1.symm⟩
    | cons b bs => simp [containerPrimitive, builtin] at evaluated

/-- Concrete lexical environment for the ownership projection. A staged
    allocation is distinct from a snapshot of the current owner buffer. -/
structure OwnershipVariables where
  values : List (Ident × Expr) := []
  aliases : List (Ident × (Nat × Bool)) := []

private def OwnershipVariables.bind (env : OwnershipVariables) (name : Ident)
    (value : Expr) (kind : Option Bool) (generation : Nat) : OwnershipVariables :=
  { values := (name, value) :: env.values
    aliases := match kind with
      | none => env.aliases
      | some fresh => (name, (generation, fresh)) :: env.aliases }

def RealizesLiveAliases (env : OwnershipVariables) (live : LiveAliases) (generation : Nat) : Prop :=
  ∀ name kind, live.lookup name = some kind → env.aliases.lookup name = some (generation, kind)

-- This interface interprets the ordinary Core computations used by the
-- ownership projection. The ownership rules fix all managed operations.
structure OwnershipValues (σ : Type) where
  eval : σ → List (Ident × Expr) → Expr → Expr → σ → Prop
  contents : σ → Expr → Array Expr → Prop
  /-- Write a byte slice to ordinary storage. Invalid addresses or ranges fail. -/
  writeBytes : σ → Expr → Nat → Array Expr → Option σ

/-- Resolve the managed action from the evaluated operands. A byte copy
    samples its other source object after argument evaluation. -/
def primitiveResolved (values : OwnershipValues σ) (state : σ) (callee : Ident) (index : Nat)
    (args : List Expr) (op : ContainerPrimitive) : Prop :=
  match scopeBuiltin callee, index, args with
  | some "ptrCopyBytes", 0, [_, _, source, _, _] =>
    ∃ aux, values.contents state source aux ∧ containerPrimitive callee index args aux = some op
  | _, _, _ => containerPrimitive callee index args #[] = some op

theorem arrayLen_resolves {σ : Type} {values : OwnershipValues σ} {state : σ}
    {callee : Ident} {arg : Expr} (builtin : scopeBuiltin callee = some "arrayLen") :
    primitiveResolved values state callee 0 [arg] .length := by
  simp [primitiveResolved, containerPrimitive, builtin]

abbrev OwnershipCallees := Ident → Option (List (Ident × Ty) × OwnershipFlow)

private def chosenOwnershipArm (value : Expr) :
    List (Pat × OwnershipFlow) → Option (List (Ident × Expr) × OwnershipFlow)
  | [] => none
  | (pat, arm) :: rest =>
    match matchPat pat value with
    | some bindings => some (bindings, arm)
    | none => chosenOwnershipArm value rest

inductive OwnershipAction where
  | access (generation : Nat) (primitive : ContainerPrimitive)
  | stage (name : Ident) (payload : Array Expr)
  | pending (generation : Nat) (name : Ident) (primitive : ContainerPrimitive)
  | replace (generation : Nat) (name : Ident)
  | unstage (name : Ident)
  | hostTrap
  deriving Repr

abbrev StagedBuffers := List (Ident × Array Expr)

/-- Observable state of an owner. Staged payloads are separate lexical
    storage. The source heap also retains retired active generations. -/
structure OwnershipMemory where
  current : Option ActiveBuffer
  retired : List ActiveBuffer := []
  observed : List Expr := []
  staged : StagedBuffers := []

private def updateStaged (name : Ident) (payload : Array Expr) : StagedBuffers → StagedBuffers
  | [] => []
  | (key, prior) :: rest =>
    if name == key then (key, payload) :: rest
    else (key, prior) :: updateStaged name payload rest

private theorem updateStaged_names (name : Ident) (payload : Array Expr) (buffers : StagedBuffers) :
    (updateStaged name payload buffers).map Prod.fst = buffers.map Prod.fst := by
  induction buffers with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨key, prior⟩
    simp only [updateStaged]
    split <;> simp [ih]

private theorem lookupStaged {name : Ident} {buffers : StagedBuffers}
    (present : name ∈ buffers.map Prod.fst) : ∃ payload, buffers.lookup name = some payload := by
  induction buffers with
  | nil => simp at present
  | cons head rest ih =>
    rcases head with ⟨key, payload⟩
    by_cases eq : name = key
    · subst name
      exact ⟨payload, by simp⟩
    · have h : (name == key) = false := by simp [eq]
      obtain ⟨found, read⟩ := ih (by simpa [eq] using present)
      exact ⟨found, by simp [List.lookup, h, read]⟩

private def activeAt (keepHistory : Bool) (memory : OwnershipMemory) (generation : Nat) :
    Option ActiveBuffer :=
  let current := memory.current.filter (fun block => block.generation == generation)
  current.orElse fun _ =>
    if keepHistory then memory.retired.find? (fun block => block.generation == generation) else none

private def pendingAt (memory : OwnershipMemory) (generation : Nat) (name : Ident) :
    Option (Array Expr) :=
  if memory.current.any (fun block => block.generation == generation) then memory.staged.lookup name
  else none

/-! ## Registered storage during a replacement

The staging stack supplies the payload written by the checked Core operations.
Publishing moves that registered array into the Cell and records the old
generation for a subsequent unlink. Only a retiring generation can be unlinked.
-/

structure PointerReplacementFrame where
  current : ActiveBuffer
  pending : Option ActiveBuffer := none
  retiring : Option ActiveBuffer := none

def PointerReplacementFrame.roots (frame : PointerReplacementFrame)
    (words : Array Expr → List Word) (other : List ObjId) : List ObjId :=
  let arrays := frame.current :: frame.pending.toList ++ frame.retiring.toList
  threadPointerRoots (arrays.map (words ∘ ActiveBuffer.payload)) other

inductive PointerReplacementStep where
  | publish
  | unlink (generation : Nat)

def PointerReplacementFrame.step (frame : PointerReplacementFrame) :
    PointerReplacementStep → Option PointerReplacementFrame
  | .publish =>
    match frame.pending, frame.retiring with
    | some next, none => some ⟨next, none, some frame.current⟩
    | _, _ => none
  | .unlink generation =>
    match frame.retiring with
    | some old =>
      if old.generation == generation && frame.current.generation != generation then
        some { frame with retiring := none }
      else none
    | none => none

def registeredReplacement (memory : OwnershipMemory) (generation : Nat) (name : Ident) :
    Option PointerReplacementFrame := do
  let current ← memory.current
  let payload ← pendingAt memory generation name
  return ⟨current, some ⟨generation + 1, payload⟩, none⟩

structure PointerReplacementTrace where
  beforePublish : PointerReplacementFrame
  afterPublish : PointerReplacementFrame
  afterUnlink : PointerReplacementFrame

/-- This is the implementation used by the managed `.replace` action.
    The registered replacement comes from a prior `.stage` and any
    intervening writes to its staged payload. -/
def lowerPointerReplacement (memory : OwnershipMemory) (generation : Nat) (name : Ident) :
    Option PointerReplacementTrace := do
  let before ← registeredReplacement memory generation name
  let published ← before.step .publish
  let released ← published.step (.unlink generation)
  return ⟨before, published, released⟩

private theorem lowerPointerReplacement_staged
    {memory : OwnershipMemory} {previous : ActiveBuffer} {payload : Array Expr} {name : Ident}
    (active : memory.current = some previous) (staged : memory.staged.lookup name = some payload) :
    let next : ActiveBuffer := ⟨previous.generation + 1, payload⟩
    lowerPointerReplacement memory previous.generation name =
      some ⟨⟨previous, some next, none⟩, ⟨next, none, some previous⟩, ⟨next, none, none⟩⟩ := by
  simp [lowerPointerReplacement, registeredReplacement, pendingAt, active, staged,
    PointerReplacementFrame.step]

private theorem updateStaged_lookup (name : Ident) (old payload : Array Expr)
    (buffers : StagedBuffers) (found : buffers.lookup name = some old) :
    (updateStaged name payload buffers).lookup name = some payload := by
  induction buffers with
  | nil => simp at found
  | cons entry rest ih =>
    rcases entry with ⟨key, previous⟩
    by_cases eq : name == key
    · simp [updateStaged, List.lookup, eq]
    · simp [updateStaged, List.lookup, eq] at found ⊢
      exact ih found

private def interpretOwnership (keepHistory : Bool) (memory : OwnershipMemory) :
    OwnershipAction → Except (Sum ScopedFault Trap) OwnershipMemory
  | .access generation primitive => do
    let some block := activeAt keepHistory memory generation | .error (.inl .dangling)
    let some (result, payload) := containerPrimitiveStep primitive block.payload | .error (.inr .hostTrap)
    let current := if (memory.current.any (fun b => b.generation == generation))
      then some { block with payload } else memory.current
    return { memory with current, observed := result :: memory.observed }
  | .stage name payload =>
    .ok { memory with staged := (name, payload) :: memory.staged }
  | .pending generation name primitive => do
    let some payload := pendingAt memory generation name | .error (.inl .dangling)
    let some (observation, updated) := containerPrimitiveStep primitive payload |
      .error (.inr .hostTrap)
    return { memory with
      staged := updateStaged name updated memory.staged
      observed := observation :: memory.observed }
  | .replace generation name => do
    let some trace := lowerPointerReplacement memory generation name | .error (.inl .dangling)
    -- The logical staged alias stays until lexical exit. Advancing the
    -- generation makes it inaccessible. The new array is already published.
    .ok { memory with
      current := some trace.afterUnlink.current
      retired := if keepHistory then trace.beforePublish.current :: memory.retired else [] }
  | .unstage name =>
    match memory.staged with
    | (key, _) :: rest =>
      if key == name then .ok { memory with staged := rest } else .error (.inl .dangling)
    | [] => .error (.inl .dangling)

  | .hostTrap => .error (.inr .hostTrap)

private def exitOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    Except (Sum ScopedFault Trap) OwnershipMemory :=
  if close then
    match memory.current with
    | none => .error (.inl .doubleFree)
    | some active =>
      .ok { memory with
        current := none
        retired := if keepHistory then active :: memory.retired else [] }
  else .ok memory

def runOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    List OwnershipAction → Except (Sum ScopedFault Trap) OwnershipMemory
  | [] => exitOwnership keepHistory close memory
  | action :: rest => do
    let next ← interpretOwnership keepHistory memory action
    runOwnership keepHistory close next rest

theorem stage_registers_pointer_replacement
    (memory : OwnershipMemory) (current : ActiveBuffer) (name : Ident) (payload : Array Expr)
    (active : memory.current = some current) :
    ∃ staged, interpretOwnership false memory (.stage name payload) = .ok staged ∧
      registeredReplacement staged current.generation name =
        some ⟨current, some ⟨current.generation + 1, payload⟩, none⟩ := by
  refine ⟨{ memory with staged := (name, payload) :: memory.staged }, rfl, ?_⟩
  simp [registeredReplacement, pendingAt, active, List.lookup]

/-- The staged array remains registered both before and after a write made
    during copying. The old array is still the published Cell at these points. -/
theorem pending_access_preserves_registered_arrays
    (memory : OwnershipMemory) (current : ActiveBuffer) (name : Ident)
    (payload updated : Array Expr) (op : ContainerPrimitive) (observed : Expr)
    (active : memory.current = some current)
    (staged : memory.staged.lookup name = some payload)
    (access : containerPrimitiveStep op payload = some (observed, updated)) :
    ∃ written, interpretOwnership false memory (.pending current.generation name op) = .ok written ∧
      registeredReplacement memory current.generation name =
        some ⟨current, some ⟨current.generation + 1, payload⟩, none⟩ ∧
      registeredReplacement written current.generation name =
        some ⟨current, some ⟨current.generation + 1, updated⟩, none⟩ := by
  let written : OwnershipMemory := { memory with
    staged := updateStaged name updated memory.staged
    observed := observed :: memory.observed }
  refine ⟨written, ?_, ?_, ?_⟩
  · simp [interpretOwnership, pendingAt, active, staged, access, Pure.pure, Except.pure, written]
  · simp [registeredReplacement, pendingAt, active, staged]
  · simp [registeredReplacement, pendingAt, active, written, updateStaged_lookup _ _ _ _ staged]

theorem published_pointer_slot_is_root
    (frame : PointerReplacementFrame) (words : Array Expr → List Word) (other : List ObjId)
    {object : ObjId} (slot : Word.ptr (some object) ∈ words frame.current.payload) :
    object ∈ frame.roots words other :=
  activePointerSlot_isRoot (by simp [Function.comp_def]) slot

theorem pending_pointer_slot_is_root
    (frame : PointerReplacementFrame) (words : Array Expr → List Word) (other : List ObjId)
    {pending : ActiveBuffer} {object : ObjId} (registered : frame.pending = some pending)
    (slot : Word.ptr (some object) ∈ words pending.payload) :
    object ∈ frame.roots words other :=
  activePointerSlot_isRoot (by simp [Function.comp_def, registered]) slot

theorem retiring_pointer_slot_is_root
    (frame : PointerReplacementFrame) (words : Array Expr → List Word) (other : List ObjId)
    {retiring : ActiveBuffer} {object : ObjId} (registered : frame.retiring = some retiring)
    (slot : Word.ptr (some object) ∈ words retiring.payload) :
    object ∈ frame.roots words other :=
  activePointerSlot_isRoot (by simp [Function.comp_def, registered]) slot

theorem release_before_pointer_publication_is_invalid
    (frame : PointerReplacementFrame) (staged : frame.retiring = none) :
    (frame.step (.unlink frame.current.generation) >>= (·.step .publish)) = none := by
  simp [PointerReplacementFrame.step, staged]

theorem pointerArrayReplacement_publishes_staged_payload
    (memory : OwnershipMemory) (previous : ActiveBuffer) (replacement : Array Expr)
    (name : Ident) (active : memory.current = some previous)
    (staged : memory.staged.lookup name = some replacement) :
    let next : ActiveBuffer := ⟨previous.generation + 1, replacement⟩
    runOwnership false false memory [.replace previous.generation name] =
      .ok { memory with current := some next, retired := [] } := by
  simp [runOwnership, interpretOwnership, exitOwnership,
    lowerPointerReplacement_staged active staged, Bind.bind, Except.bind]

theorem replaced_pointer_array_access_is_dangling
    (memory : OwnershipMemory) (previous : ActiveBuffer) (replacement : Array Expr)
    (name : Ident) (active : memory.current = some previous)
    (staged : memory.staged.lookup name = some replacement)
    (access : ContainerPrimitive) :
    runOwnership false false memory [.replace previous.generation name, .access previous.generation access] =
      .error (.inl .dangling) := by
  simp [runOwnership, interpretOwnership, lowerPointerReplacement_staged active staged,
    activeAt, Option.filter, Bind.bind, Except.bind]

/-- The ordinary store and the managed heap view advance together. The
    managed view supplies return values for ownership primitives. -/
structure OwnershipState (σ : Type) where
  ordinary : σ
  owned : OwnershipMemory

private def applyManaged (state : OwnershipState σ) (actions : List OwnershipAction)
    (returnsObservation : Bool) : Expr × OwnershipState σ :=
  match runOwnership true false state.owned actions with
  | .error (.inr trap) => (.trap trap, state)
  | .error (.inl _) => (.trap .hostTrap, state)
  | .ok owned =>
    let value := if returnsObservation && !actions.isEmpty then
      owned.observed.headD (.lit .unit)
    else .lit .unit
    (value, { state with owned })

private def managedOperandPayload (memory : OwnershipMemory) (env : OwnershipVariables)
    (generation : Nat) : Option Ident → Option (Array Expr)
  | none => (activeAt true memory generation).map ActiveBuffer.payload
  | some name => do
    let (stored, fresh) ← env.aliases.lookup name
    if fresh then pendingAt memory stored name
    else (activeAt true memory stored).map ActiveBuffer.payload

/-- Both operands of a managed-to-managed copy resolve against the same
    pre-write snapshot. Ordinary sources still use the host store. -/
private def copyResolver (values : OwnershipValues σ) (state : OwnershipState σ)
    (env : OwnershipVariables) (generation : Nat) (operands : List (Option Ident × Nat)) :
    OwnershipValues σ :=
  match operands.find? (fun operand => operand.2 == 2) with
  | none => values
  | some (source, _) =>
    { values with contents := fun _ _ payload =>
        managedOperandPayload state.owned env generation source = some payload }

private structure PrimitiveCompletion (σ : Type) where
  value : Expr
  state : OwnershipState σ
  writebackFailed : Bool := false

private def PrimitiveCompletion.faultActions (result : PrimitiveCompletion σ) : List OwnershipAction :=
  if result.writebackFailed then [.hostTrap] else []

private def writeCopyDestination (values : OwnershipValues σ) (store : σ) (actual : List Expr)
    (source : Option (Array Expr)) (offset count : Int) : Option σ := do
  let [destination, destOffset, _, _, _] := actual | none
  let start ← wordIndex destOffset
  let payload ← source
  if 0 ≤ start ∧ rangeFits offset count payload.size then
    let slice := payload.extract offset.toNat (offset.toNat + count.toNat)
    values.writeBytes store destination start.toNat slice
  else none

/-- A lone managed range read is the source leg of a copy whose
    destination is ordinary storage. Apply that write to the same
    evaluated operands, after a successful managed range check. -/
private def completePrimitive (values : OwnershipValues σ) (before : OwnershipState σ)
    (actual : List Expr) (actions : List OwnershipAction) : PrimitiveCompletion σ :=
  let (value, after) := applyManaged before actions true
  let writeback := fun (source : Option (Array Expr)) (offset count : Int) =>
    match value with
    | .trap _ => ⟨value, after, false⟩
    | _ =>
      match writeCopyDestination values after.ordinary actual source offset count with
      | some store => ⟨value, { after with ordinary := store }, false⟩
      | none => ⟨.trap .hostTrap, before, true⟩
  match actions with
  | [.access generation (.readRange offset count)] =>
    writeback ((activeAt true before.owned generation).map ActiveBuffer.payload) offset count
  | [.pending generation name (.readRange offset count)] =>
    writeback (pendingAt before.owned generation name) offset count
  | _ => ⟨value, after, false⟩

/-- Resolve ownership operations only after the argument values are
    available. An operand's epoch identifies its current or staged slot. -/
inductive ResolveOwnershipOperands (values : OwnershipValues σ) (state : σ)
    (env : OwnershipVariables) (callee : Ident) (actual : List Expr) (generation : Nat) :
    List (Option Ident × Nat) → List OwnershipAction → Prop where
  | nil : ResolveOwnershipOperands values state env callee actual generation [] []
  | active :
      primitiveResolved values state callee index actual op →
      ResolveOwnershipOperands values state env callee actual generation rest actions →
      ResolveOwnershipOperands values state env callee actual generation ((none, index) :: rest)
        (.access generation op :: actions)
  | alias :
      env.aliases.lookup name = some (old, false) →
      primitiveResolved values state callee index actual op →
      ResolveOwnershipOperands values state env callee actual generation rest actions →
      ResolveOwnershipOperands values state env callee actual generation ((some name, index) :: rest)
        (.access old op :: actions)
  | staged :
      env.aliases.lookup name = some (old, true) →
      primitiveResolved values state callee index actual op →
      ResolveOwnershipOperands values state env callee actual generation rest actions →
      ResolveOwnershipOperands values state env callee actual generation ((some name, index) :: rest)
        (.pending old name op :: actions)

/-- Each evaluated node returns a value and an updated store. Compound
    nodes only consume values from their premises, never their source
    expressions. The action list records the managed heap work. -/
inductive ExecuteOwnership (values : OwnershipValues σ) (callees : OwnershipCallees) :
    OwnershipVariables → OwnershipFlow → OwnershipState σ → OwnershipState σ →
    Nat → Nat → Expr → List OwnershipAction → Prop where
  | pure : ExecuteOwnership values callees env .pure state state n n (.lit .unit) []
  | atom :
      values.eval start.ordinary env.values expression result finish →
      ExecuteOwnership values callees env (.atom expression) start
        { start with ordinary := finish } n n result []
  | seq :
      ExecuteOwnership values callees env first start middle n m value a →
      IsValue value →
      ExecuteOwnership values callees env rest middle finish m k result b →
      ExecuteOwnership values callees env (.seq first rest) start finish n k result (a ++ b)
  | argsNil : ExecuteOwnership values callees env (.args []) state state n n (.tuple []) []
  | argsCons :
      ExecuteOwnership values callees env first start middle n m value a →
      IsValue value →
      ExecuteOwnership values callees env (.args rest) middle finish m k (.tuple actual) b →
      ExecuteOwnership values callees env (.args (first :: rest)) start finish n k
        (.tuple (value :: actual)) (a ++ b)
  | ordinary :
      ExecuteOwnership values callees env args start middle n m (.tuple actual) actions →
      IsValue (.tuple actual) →
      op.expression actual = some ready →
      values.eval middle.ordinary [] ready result finish →
      ExecuteOwnership values callees env (.ordinary op args) start
        { middle with ordinary := finish } n m result actions
  | bind :
      kind ≠ some true →
      ExecuteOwnership values callees env init start middle n m value first →
      IsValue value →
      ExecuteOwnership values callees (env.bind name value kind m) body middle finish m k result rest →
      ExecuteOwnership values callees env (.bind name init kind body) start finish n k result (first ++ rest)
  | bindStaged :
      ExecuteOwnership values callees env init start middle n m value first →
      IsValue value →
      values.contents middle.ordinary value payload →
      ExecuteOwnership values callees (env.bind name value (some true) m) body
        (applyManaged middle [.stage name payload] false).2 finish m k result rest →
      ExecuteOwnership values callees env (.bind name init (some true) body) start
        (applyManaged finish [.unstage name] false).2 n k result
        (first ++ (.stage name payload :: (rest ++ [.unstage name])))
  | primitive :
      ExecuteOwnership values callees env args start middle n m (.tuple actual) argumentActions →
      IsValue (.tuple actual) →
      ResolveOwnershipOperands (copyResolver values middle env m operands)
        middle.ordinary env callee actual m operands actions →
      ExecuteOwnership values callees env (.primitive callee operands args) start
        (completePrimitive values middle actual actions).state n m
        (completePrimitive values middle actual actions).value
        (argumentActions ++ actions ++ (completePrimitive values middle actual actions).faultActions)
  | replace :
      env.aliases.lookup name = some (old, true) →
      ExecuteOwnership values callees env (.replace name) state
        (applyManaged state [.replace old name] false).2 n (n + 1)
        (applyManaged state [.replace old name] false).1 [.replace old name]
  | yes :
      ExecuteOwnership values callees env condition start middle n m (.lit (.bool true)) test →
      ExecuteOwnership values callees env yes middle finish m k result actions →
      ExecuteOwnership values callees env (.branch condition yes no) start finish n k result (test ++ actions)
  | no :
      ExecuteOwnership values callees env condition start middle n m (.lit (.bool false)) test →
      ExecuteOwnership values callees env no middle finish m k result actions →
      ExecuteOwnership values callees env (.branch condition yes no) start finish n k result (test ++ actions)
  | match_ :
      ExecuteOwnership values callees env scrutinee start middle n m value examined →
      IsValue value →
      chosenOwnershipArm value arms = some (bindings, body) →
      ExecuteOwnership values callees { env with values := bindings ++ env.values } body
        middle finish m k result actions →
      ExecuteOwnership values callees env (.match_ scrutinee arms) start finish n k result
        (examined ++ actions)
  | loopDone :
      ExecuteOwnership values callees env condition start finish n m (.lit (.bool false)) actions →
      ExecuteOwnership values callees env (.loop condition body) start finish n m (.lit .unit) actions
  | loopMore :
      ExecuteOwnership values callees env condition start middle n m (.lit (.bool true)) a →
      ExecuteOwnership values callees env body middle afterBody m k value b →
      IsValue value →
      ExecuteOwnership values callees env (.loop condition body) afterBody finish k l result c →
      ExecuteOwnership values callees env (.loop condition body) start finish n l result (a ++ b ++ c)
  | jump :
      ExecuteOwnership values callees env args start finish n m (.tuple actual) actions →
      IsValue (.tuple actual) →
      ExecuteOwnership values callees env (.jump label args) start finish n m (.jump label actual) actions
  | joinVal :
      ExecuteOwnership values callees env entryBody start finish n m value actions →
      IsValue value →
      ExecuteOwnership values callees env (.join isRec label params jsBody entryBody)
        start finish n m value actions
  | joinTrap :
      ExecuteOwnership values callees env entryBody start finish n m (.trap trap) actions →
      ExecuteOwnership values callees env (.join isRec label params jsBody entryBody)
        start finish n m (.trap trap) actions
  | joinJumpHitNonRec :
      ExecuteOwnership values callees env entryBody start middle n m (.jump label actual) first →
      IsValue (.tuple actual) →
      actual.length = params.length →
      ExecuteOwnership values callees { env with values := params.zip actual ++ env.values }
        jsBody middle finish m k result rest →
      ExecuteOwnership values callees env (.join false label params jsBody entryBody)
        start finish n k result (first ++ rest)
  | joinJumpHitRec :
      ExecuteOwnership values callees env entryBody start middle n m (.jump label actual) first →
      IsValue (.tuple actual) →
      actual.length = params.length →
      ExecuteOwnership values callees { env with values := params.zip actual ++ env.values }
        (.join true label params jsBody jsBody) middle finish m k result rest →
      ExecuteOwnership values callees env (.join true label params jsBody entryBody)
        start finish n k result (first ++ rest)
  | joinJumpMiss :
      lbl' ≠ label →
      ExecuteOwnership values callees env entryBody start finish n m (.jump lbl' actual) actions →
      IsValue (.tuple actual) →
      ExecuteOwnership values callees env (.join isRec label params jsBody entryBody)
        start finish n m (.jump lbl' actual) actions
  | call :
      callees target = some (params, body) →
      ExecuteOwnership values callees env args start middle n m (.tuple actual) first →
      IsValue (.tuple actual) →
      actual.length = params.length →
      ExecuteOwnership values callees ⟨zipParams params actual, []⟩ body middle finish m k result rest →
      ExecuteOwnership values callees env (.call target args) start finish n k result (first ++ rest)

  | trapFirst :
      flow.firstOperand = some first →
      ExecuteOwnership values callees env first start finish n m (.trap trap) actions →
      ExecuteOwnership values callees env flow start finish n m (.trap trap) actions
  | argsTrapRest :
      ExecuteOwnership values callees env first start middle n m value a →
      IsValue value →
      ExecuteOwnership values callees env (.args rest) middle finish m k (.trap trap) b →
      ExecuteOwnership values callees env (.args (first :: rest)) start finish n k (.trap trap) (a ++ b)
  | loopTrapBody :
      ExecuteOwnership values callees env condition start middle n m (.lit (.bool true)) a →
      ExecuteOwnership values callees env body middle finish m k (.trap trap) b →
      ExecuteOwnership values callees env (.loop condition body) start finish n k (.trap trap) (a ++ b)

/-- Every statically live fresh alias has a slot in the staging stack. -/
def HasStagedAliases (live : LiveAliases) (stages : List Ident) : Prop :=
  ∀ name, live.lookup name = some true → name ∈ stages

/-- A replacement accepted by the checker uses an actually registered name.
    Its lowered trace keeps the old and the staged payload reachable before
    publishing, and the new payload reachable on both sides of unlink. -/
theorem checkedReplace_retains_pointer_roots {live name memory previous stable}
    (checked : checkOwnershipFlow live (.replace name) = some stable)
    (stages : HasStagedAliases live (memory.staged.map Prod.fst))
    (active : memory.current = some previous)
    (words : Array Expr → List Word) (other : List ObjId) :
    ∃ trace payload,
      lowerPointerReplacement memory previous.generation name = some trace ∧
      (trace.beforePublish.step (.unlink previous.generation) >>= (·.step .publish)) = none ∧
      (∀ object, Word.ptr (some object) ∈ words previous.payload →
        object ∈ trace.beforePublish.roots words other ∧
        object ∈ trace.afterPublish.roots words other) ∧
      (∀ object, Word.ptr (some object) ∈ words payload →
        object ∈ trace.beforePublish.roots words other ∧
        object ∈ trace.afterPublish.roots words other ∧
        object ∈ trace.afterUnlink.roots words other) := by
  by_cases fresh : live.lookup name = some true
  · obtain ⟨payload, found⟩ := lookupStaged (stages name fresh)
    let next : ActiveBuffer := ⟨previous.generation + 1, payload⟩
    refine ⟨⟨⟨previous, some next, none⟩, ⟨next, none, some previous⟩, ⟨next, none, none⟩⟩,
      payload, lowerPointerReplacement_staged active found, rfl, ?_, ?_⟩
    · intro _ slot
      exact ⟨published_pointer_slot_is_root _ _ _ slot, retiring_pointer_slot_is_root _ _ _ rfl slot⟩
    · intro _ slot
      exact ⟨pending_pointer_slot_is_root _ _ _ rfl slot,
        published_pointer_slot_is_root _ _ _ slot, published_pointer_slot_is_root _ _ _ slot⟩
  · simp [checkOwnershipFlow, fresh] at checked

private inductive LiveActions : List Ident → Nat → List OwnershipAction → List Ident → Nat → Prop where
  | empty : LiveActions stages n [] stages n
  | access : LiveActions stages n actions final m → LiveActions stages n (.access n op :: actions) final m
  | stage : LiveActions (name :: stages) n actions final m →
      LiveActions stages n (.stage name payload :: actions) final m
  | pending : name ∈ stages → LiveActions stages n actions final m →
      LiveActions stages n (.pending n name op :: actions) final m
  | replace : name ∈ stages → LiveActions stages (n + 1) actions final m →
      LiveActions stages n (.replace n name :: actions) final m
  | unstage : LiveActions stages n actions final m →
      LiveActions (name :: stages) n (.unstage name :: actions) final m
  | hostTrap : LiveActions stages n actions final m → LiveActions stages n (.hostTrap :: actions) final m

private theorem LiveActions.append {before middle after : List Ident} {n m k : Nat}
    {a b : List OwnershipAction}
    (first : LiveActions before n a middle m) (rest : LiveActions middle m b after k) :
    LiveActions before n (a ++ b) after k := by
  induction first with
  | empty => exact rest
  | access _ ih => exact .access (ih rest)
  | stage _ ih => exact .stage (ih rest)
  | pending present _ ih => exact .pending present (ih rest)
  | replace present _ ih => exact .replace present (ih rest)
  | unstage _ ih => exact .unstage (ih rest)
  | hostTrap _ ih => exact .hostTrap (ih rest)

private theorem faultActions_live (result : PrimitiveCompletion σ) (stages : List Ident) (n : Nat) :
    LiveActions stages n result.faultActions stages n := by
  unfold PrimitiveCompletion.faultActions
  cases result.writebackFailed
  · exact .empty
  · exact .hostTrap .empty

private theorem realizes_bind {env live n} (ok : RealizesLiveAliases env live n)
    (name : Ident) (value : Expr) (kind : Option Bool) :
    RealizesLiveAliases (env.bind name value kind n)
      (match kind with | some fresh => (name, fresh) :: live | none => live) n := by
  cases kind with
  | none => exact ok
  | some fresh =>
    intro x k found
    by_cases eq : name = x
    · subst x
      simp [List.lookup] at found
      subst k
      simp [OwnershipVariables.bind]
    · have neq : (x == name) = false := by simp [Ne.symm eq]
      simp [OwnershipVariables.bind, List.lookup, neq] at found ⊢
      exact ok _ _ found

private theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private theorem chosenOwnershipArm_checked {live arms value bindings body stable}
    (checked : checkOwnershipFlowArms live arms = some stable)
    (chosen : chosenOwnershipArm value arms = some (bindings, body)) :
    ∃ ok, checkOwnershipFlow live body = some ok ∧ (stable = true → ok = true) := by
  induction arms generalizing stable with
  | nil => simp [chosenOwnershipArm] at chosen
  | cons head rest ih =>
    rcases head with ⟨pat, arm⟩
    cases a : checkOwnershipFlow live arm with
    | none => simp [checkOwnershipFlowArms, a] at checked
    | some sa =>
      cases b : checkOwnershipFlowArms live rest with
      | none => simp [checkOwnershipFlowArms, a, b] at checked
      | some sb =>
        have joined : (sa && sb) = stable := by simpa [checkOwnershipFlowArms, a, b] using checked
        cases matched : matchPat pat value with
        | none =>
          obtain ⟨ok, check, stableRest⟩ := ih b (by simpa [chosenOwnershipArm, matched] using chosen)
          exact ⟨ok, check, fun h => stableRest (bothTrue (joined.trans h)).2⟩
        | some names =>
          simp [chosenOwnershipArm, matched] at chosen
          obtain ⟨rfl, rfl⟩ := chosen
          exact ⟨sa, a, fun h => (bothTrue (joined.trans h)).1⟩

private theorem splitChecked {first : Option Bool} {rest : Bool → Option Bool} {stable : Bool}
    (checked : (do
      let a ← first
      let b ← rest a
      pure (a && b)) = some stable) :
    ∃ a b, first = some a ∧ rest a = some b ∧ stable = (a && b) := by
  cases first with
  | none => simp at checked
  | some a =>
    cases h : rest a with
    | none => simp [h] at checked
    | some b => exact ⟨a, b, rfl, h, by simpa [h] using checked.symm⟩

private theorem checkBranch {aliases condition yes no stable}
    (checked : checkOwnershipFlow aliases (.branch condition yes no) = some stable) :
    ∃ a l r, checkOwnershipFlow aliases condition = some a ∧
      checkOwnershipFlow (aliasesAfter a aliases) yes = some l ∧
      checkOwnershipFlow (aliasesAfter a aliases) no = some r ∧ stable = (a && l && r) := by
  cases a : checkOwnershipFlow aliases condition with
  | none => simp [checkOwnershipFlow, a] at checked
  | some av =>
    cases l : checkOwnershipFlow (aliasesAfter av aliases) yes with
    | none => simp [checkOwnershipFlow, a, l] at checked
    | some lv =>
      cases r : checkOwnershipFlow (aliasesAfter av aliases) no with
      | none => simp [checkOwnershipFlow, a, l, r] at checked
      | some rv => exact ⟨av, lv, rv, rfl, l, r, by simpa [checkOwnershipFlow, a, l, r] using checked.symm⟩

private theorem checkLoop {aliases test body stable}
    (checked : checkOwnershipFlow aliases (.loop test body) = some stable) :
    if stable then
      checkOwnershipFlow aliases test = some true ∧ checkOwnershipFlow aliases body = some true
    else
      (checkOwnershipFlow [] test).isSome ∧ (checkOwnershipFlow [] body).isSome := by
  cases a : checkOwnershipFlow aliases test with
  | none => simp [checkOwnershipFlow, a] at checked
  | some av =>
    cases b : checkOwnershipFlow (aliasesAfter av aliases) body with
    | none => simp [checkOwnershipFlow, a, b] at checked
    | some bv =>
      cases av <;> cases bv <;> simp_all [checkOwnershipFlow, aliasesAfter]
      all_goals
        cases t : checkOwnershipFlow [] test <;>
          cases l : checkOwnershipFlow [] body <;> simp_all

private theorem checkLoop_empty {test body} (t : (checkOwnershipFlow [] test).isSome)
    (b : (checkOwnershipFlow [] body).isSome) :
    (checkOwnershipFlow [] (.loop test body)).isSome := by
  cases ht : checkOwnershipFlow [] test with
  | none => simp [ht] at t
  | some tv =>
    cases hb : checkOwnershipFlow [] body with
    | none => simp [hb] at b
    | some bv => cases tv <;> cases bv <;> simp [checkOwnershipFlow, ht, hb, aliasesAfter]

private theorem checkJoin {aliases isRec lbl ps jsBody entryBody stable}
    (checked : checkOwnershipFlow aliases (.join isRec lbl ps jsBody entryBody) = some stable) :
    ∃ e j, checkOwnershipFlow aliases entryBody = some e ∧
      checkOwnershipFlow (aliasesAfter e aliases) jsBody = some j ∧
      (if !isRec then stable = (e && j)
       else if e && j then stable = true
       else stable = false ∧ (checkOwnershipFlow [] jsBody).isSome) := by
  cases he : checkOwnershipFlow aliases entryBody with
  | none => simp [checkOwnershipFlow, he] at checked
  | some ev =>
    cases hj : checkOwnershipFlow (aliasesAfter ev aliases) jsBody with
    | none => simp [checkOwnershipFlow, he, hj] at checked
    | some jv =>
      refine ⟨ev, jv, rfl, hj, ?_⟩
      cases isRec with
      | false => simpa [checkOwnershipFlow, he, hj] using checked.symm
      | true =>
        cases ev <;> cases jv <;> simp_all [checkOwnershipFlow, aliasesAfter]
        all_goals
          cases h0 : checkOwnershipFlow [] jsBody <;> simp_all

private theorem checkJoinRec_empty {lbl ps jsBody} (h : (checkOwnershipFlow [] jsBody).isSome) :
    (checkOwnershipFlow [] (.join true lbl ps jsBody jsBody)).isSome := by
  cases hj : checkOwnershipFlow [] jsBody with
  | none => simp [hj] at h
  | some jv => cases jv <;> simp [checkOwnershipFlow, hj, aliasesAfter]

private theorem stages_bind {live stages} (ok : HasStagedAliases live stages) (name : Ident)
    (fresh : Bool) :
    HasStagedAliases ((name, fresh) :: live) (if fresh then name :: stages else stages) := by
  intro x found
  by_cases eq : x = name
  · subst x
    simp at found
    subst fresh
    simp
  · have neq : (x == name) = false := by simp [eq]
    simp [List.lookup, neq] at found
    have member := ok x found
    cases fresh <;> simp [member]

private theorem advanceAliases {env live stages n m stable}
    (initial : RealizesLiveAliases env live n) (staged : HasStagedAliases live stages)
    (same : stable = true → n = m) :
    RealizesLiveAliases env (aliasesAfter stable live) m ∧
      HasStagedAliases (aliasesAfter stable live) stages := by
  cases stable
  · simp [aliasesAfter, RealizesLiveAliases, HasStagedAliases]
  · rw [← same rfl]
    exact ⟨initial, staged⟩

private theorem resolveOperands_live {σ : Type} {values : OwnershipValues σ}
    {store env callee actual n operands actions live stages}
    (resolved : ResolveOwnershipOperands values store env callee actual n operands actions)
    (initial : RealizesLiveAliases env live n) (staged : HasStagedAliases live stages)
    (checked : operands.all (operandLive live) = true) :
    LiveActions stages n actions stages n := by
  induction resolved with
  | nil => exact .empty
  | active _ _ ih =>
    exact .access (ih (by simpa [operandLive] using checked))
  | @alias name old _ _ _ _ found _ _ ih =>
    have both := bothTrue (by simpa only [List.all_cons] using checked)
    have present : (live.lookup name).isSome = true := both.1
    obtain ⟨kind, atName⟩ := Option.isSome_iff_exists.mp present
    have pair := Option.some.inj (found.symm.trans (initial name kind atName))
    have same : old = n := congrArg Prod.fst pair
    subst old
    exact .access (ih both.2)
  | @staged name old _ _ _ _ found _ _ ih =>
    have both := bothTrue (by simpa only [List.all_cons] using checked)
    have present : (live.lookup name).isSome = true := both.1
    obtain ⟨kind, atName⟩ := Option.isSome_iff_exists.mp present
    have pair := Option.some.inj (found.symm.trans (initial name kind atName))
    have same : old = n := congrArg Prod.fst pair
    have fresh : true = kind := congrArg Prod.snd pair
    subst old kind
    exact .pending (staged name atName) (ih both.2)

private theorem allThreeTrue {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem checkedFirst {flow child live stable}
    (first : flow.firstOperand = some child)
    (checked : checkOwnershipFlow live flow = some stable) :
    ∃ status, checkOwnershipFlow live child = some status ∧ (stable = true → status = true) := by
  cases flow with
  | pure | atom _ | replace _ | join _ _ _ _ _ => simp [OwnershipFlow.firstOperand] at first
  | seq _ _ | bind _ _ _ _ | match_ _ _ =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    obtain ⟨status, _, got, _, rfl⟩ := splitChecked (by simpa only [checkOwnershipFlow] using checked)
    exact ⟨status, got, fun h => (bothTrue h).1⟩
  | args items =>
    cases items with
    | nil => simp [OwnershipFlow.firstOperand] at first
    | cons item rest =>
      simp [OwnershipFlow.firstOperand] at first
      subst child
      obtain ⟨status, _, got, _, rfl⟩ :=
        splitChecked (by simpa only [checkOwnershipFlow, checkOwnershipArgs] using checked)
      exact ⟨status, got, fun h => (bothTrue h).1⟩
  | ordinary _ args | jump _ args =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    exact ⟨stable, by simpa only [checkOwnershipFlow] using checked, id⟩
  | branch _ _ _ =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    obtain ⟨a, _, _, got, _, _, rfl⟩ := checkBranch checked
    exact ⟨a, got, fun h => (allThreeTrue h).1⟩
  | loop test body =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    cases stable with
    | false =>
      cases arg : checkOwnershipFlow live test with
      | none => simp [checkOwnershipFlow, arg] at checked
      | some a => exact ⟨a, rfl, by simp⟩
    | true => exact ⟨true, (checkLoop checked).1, id⟩
  | primitive _ _ args =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    cases arg : checkOwnershipFlow live args with
    | none => simp [checkOwnershipFlow, arg] at checked
    | some a =>
      cases a
      · simp [checkOwnershipFlow, arg] at checked
      · exact ⟨true, rfl, fun _ => rfl⟩
  | call _ args =>
    simp [OwnershipFlow.firstOperand] at first
    subst child
    cases arg : checkOwnershipFlow live args with
    | none => simp [checkOwnershipFlow, arg] at checked
    | some a =>
      simp [checkOwnershipFlow, arg] at checked
      subst stable
      exact ⟨a, rfl, by simp⟩

/-- The generation and lexical-slot checks are independent of which
    ordinary values select control-flow edges. -/
private theorem executeOwnership_live {σ : Type} {values : OwnershipValues σ}
    {callees env flow start finish n m result actions}
    (ran : ExecuteOwnership values callees env flow start finish n m result actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    {live : LiveAliases} {stable : Bool} {stages : List Ident}
    (initial : RealizesLiveAliases env live n) (staged : HasStagedAliases live stages)
    (checked : checkOwnershipFlow live flow = some stable) :
    LiveActions stages n actions stages m ∧ (stable = true → n = m) := by
  induction ran generalizing live stable stages with
  | pure | atom _ | argsNil => exact ⟨.empty, fun _ => rfl⟩
  | seq _ _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := splitChecked (by simpa only [checkOwnershipFlow] using checked)
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨rest, sameRest⟩ := ih2 next present hb
    exact ⟨first.append rest, fun h => (same (bothTrue h).1).trans (sameRest (bothTrue h).2)⟩
  | argsCons _ _ _ ih1 ih2 | argsTrapRest _ _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ :=
      splitChecked (by simpa only [checkOwnershipFlow, checkOwnershipArgs] using checked)
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨rest, sameRest⟩ := ih2 next present (by simpa only [checkOwnershipFlow] using hb)
    exact ⟨first.append rest, fun h => (same (bothTrue h).1).trans (sameRest (bothTrue h).2)⟩
  | ordinary _ _ _ _ ih =>
    exact ih initial staged (by simpa only [checkOwnershipFlow] using checked)
  | @bind kind _ _ _ _ _ _ value _ name _ _ _ _ _ plain _ _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := splitChecked (by simpa only [checkOwnershipFlow] using checked)
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    have stagedBody : HasStagedAliases (bindAlias name kind (aliasesAfter a live)) stages := by
      cases kind with
      | none => exact present
      | some fresh =>
        cases fresh
        · exact stages_bind present name false
        · exact False.elim (plain rfl)
    obtain ⟨body, sameBody⟩ := ih2 (realizes_bind next name value kind) stagedBody hb
    exact ⟨first.append body, fun h => (same (bothTrue h).1).trans (sameBody (bothTrue h).2)⟩
  | @bindStaged _ _ _ _ _ _ value _ payload name _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := splitChecked (by simpa only [checkOwnershipFlow] using checked)
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨body, sameBody⟩ := ih2 (realizes_bind next name value (some true))
      (stages_bind present name true) hb
    exact ⟨first.append (.stage (body.append (.unstage .empty))),
      fun h => (same (bothTrue h).1).trans (sameBody (bothTrue h).2)⟩
  | @primitive _ args _ _ _ _ _ _ operands _ _ _ _ resolved ih =>
    cases argCheck : checkOwnershipFlow live args with
    | none => simp [checkOwnershipFlow, argCheck] at checked
    | some a =>
      cases a
      · simp [checkOwnershipFlow, argCheck] at checked
      · by_cases h : operands.all (operandLive live) = true
        · obtain ⟨first, same⟩ := ih initial staged argCheck
          have next := advanceAliases initial staged same
          exact ⟨(first.append (resolveOperands_live resolved next.1 staged h)).append
            (faultActions_live _ _ _), fun _ => same rfl⟩
        · simp [checkOwnershipFlow, argCheck, h] at checked
  | @replace old _ name _ n found =>
    by_cases h : live.lookup name == some true
    · have valid : live.lookup name = some true := by simpa using h
      have same := Option.some.inj (found.symm.trans (initial _ _ valid))
      have epoch : old = n := congrArg Prod.fst same
      subst old
      simp [checkOwnershipFlow, h] at checked
      subst stable
      exact ⟨.replace (staged name valid) .empty, by simp⟩
    · simp [checkOwnershipFlow, h] at checked
  | yes _ _ ih1 ih2 =>
    obtain ⟨a, l, r, ha, hl, _, rfl⟩ := checkBranch checked
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨body, sameBody⟩ := ih2 next present hl
    exact ⟨first.append body, fun h => (same (allThreeTrue h).1).trans (sameBody (allThreeTrue h).2.1)⟩
  | no _ _ ih1 ih2 =>
    obtain ⟨a, l, r, ha, _, hr, rfl⟩ := checkBranch checked
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨body, sameBody⟩ := ih2 next present hr
    exact ⟨first.append body, fun h => (same (allThreeTrue h).1).trans (sameBody (allThreeTrue h).2.2)⟩
  | match_ _ _ chosen _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := splitChecked (by simpa only [checkOwnershipFlow] using checked)
    obtain ⟨first, same⟩ := ih1 initial staged ha
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨ok, hc, selectedStable⟩ := chosenOwnershipArm_checked hb chosen
    obtain ⟨body, sameBody⟩ := ih2 next present hc
    exact ⟨first.append body, fun h => (same (bothTrue h).1).trans (sameBody (selectedStable (bothTrue h).2))⟩
  | loopDone _ ih =>
    have ctl := checkLoop checked
    cases stable
    · obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp ctl.1
      exact ⟨(ih (live := []) (by simp [RealizesLiveAliases]) (by simp [HasStagedAliases]) h).1, by simp⟩
    · exact ih initial staged ctl.1
  | loopMore _ _ _ _ ih1 ih2 ih3 =>
    have ctl := checkLoop checked
    cases stable
    · have empty : HasStagedAliases [] stages := by simp [HasStagedAliases]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ctl.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ctl.2
      have first := (ih1 (live := []) (by simp [RealizesLiveAliases]) empty ht).1
      have body := (ih2 (by simp [RealizesLiveAliases]) empty hb).1
      obtain ⟨ok, loopCheck⟩ := Option.isSome_iff_exists.mp (checkLoop_empty ctl.1 ctl.2)
      have rest := (ih3 (live := []) (by simp [RealizesLiveAliases]) empty loopCheck).1
      exact ⟨(first.append body).append rest, by simp⟩
    · obtain ⟨a, ha⟩ := ih1 initial staged ctl.1
      obtain ⟨b, hb⟩ := ih2 (by rw [← ha rfl]; exact initial) staged ctl.2
      obtain ⟨c, hc⟩ := ih3 (by rw [← hb rfl, ← ha rfl]; exact initial) staged checked
      exact ⟨(a.append b).append c, fun _ => (ha rfl).trans ((hb rfl).trans (hc rfl))⟩
  | trapFirst first _ ih =>
    obtain ⟨_, childCheck, childStable⟩ := checkedFirst first checked
    obtain ⟨valid, same⟩ := ih initial staged childCheck
    exact ⟨valid, fun h => same (childStable h)⟩
  | loopTrapBody _ _ ih1 ih2 =>
    have ctl := checkLoop checked
    cases stable
    · have empty : HasStagedAliases [] stages := by simp [HasStagedAliases]
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ctl.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ctl.2
      have first := (ih1 (live := []) (by simp [RealizesLiveAliases]) empty ha).1
      have body := (ih2 (live := []) (by simp [RealizesLiveAliases]) empty hb).1
      exact ⟨first.append body, by simp⟩
    · obtain ⟨a, ha⟩ := ih1 initial staged ctl.1
      obtain ⟨b, hb⟩ := ih2 (by rw [← ha rfl]; exact initial) staged ctl.2
      exact ⟨a.append b, fun _ => (ha rfl).trans (hb rfl)⟩
  | jump _ _ ih =>
    exact ih initial staged (by simpa only [checkOwnershipFlow] using checked)
  | joinVal _ _ ih | joinTrap _ ih | joinJumpMiss _ _ _ ih =>
    obtain ⟨e, j, he, _, hst⟩ := checkJoin checked
    obtain ⟨first, same⟩ := ih initial staged he
    refine ⟨first, fun h => ?_⟩
    subst h
    apply same
    split at hst
    · exact (bothTrue hst.symm).1
    · split at hst
      · exact (bothTrue (by assumption)).1
      · exact False.elim (Bool.noConfusion hst.1)
  | joinJumpHitNonRec _ _ _ _ ih1 ih2 =>
    obtain ⟨e, j, he, hj, hst⟩ := checkJoin checked
    simp only [Bool.not_false, ↓reduceIte] at hst
    subst hst
    obtain ⟨first, same⟩ := ih1 initial staged he
    obtain ⟨next, present⟩ := advanceAliases initial staged same
    obtain ⟨rest, sameRest⟩ := ih2 next present hj
    exact ⟨first.append rest, fun h => (same (bothTrue h).1).trans (sameRest (bothTrue h).2)⟩
  | joinJumpHitRec _ _ _ _ ih1 ih2 =>
    obtain ⟨e, j, he, hj, hst⟩ := checkJoin checked
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
    by_cases hboth : (e && j) = true
    · obtain ⟨rfl, rfl⟩ := bothTrue hboth
      simp only [hboth, ↓reduceIte] at hst
      subst hst
      simp only [aliasesAfter, ↓reduceIte] at hj
      obtain ⟨first, same⟩ := ih1 initial staged he
      obtain ⟨rest, sameRest⟩ := ih2 (stable := true) (by rw [← same rfl]; exact initial) staged
        (by simp [checkOwnershipFlow, hj, aliasesAfter])
      exact ⟨first.append rest, fun _ => (same rfl).trans (sameRest rfl)⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hst
      obtain ⟨rfl, hjs0⟩ := hst
      obtain ⟨first, _⟩ := ih1 initial staged he
      obtain ⟨ok, recCheck⟩ := Option.isSome_iff_exists.mp (checkJoinRec_empty hjs0)
      have empty : HasStagedAliases [] stages := by simp [HasStagedAliases]
      obtain ⟨rest, _⟩ := ih2 (live := []) (by simp [RealizesLiveAliases]) empty recCheck
      exact ⟨first.append rest, by simp⟩
  | @call target params body _ args _ _ _ _ _ _ _ _ _ _ found _ _ _ _ ih1 ih2 =>
    cases argCheck : checkOwnershipFlow live args with
    | none => simp [checkOwnershipFlow, argCheck] at checked
    | some status =>
      have first := (ih1 initial staged argCheck).1
      obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp (verifiedCallees target params body found)
      have calleeOk := (ih2 (live := []) (stages := stages)
        (by simp [RealizesLiveAliases]) (by simp [HasStagedAliases]) h).1
      simp [checkOwnershipFlow, argCheck] at checked
      subst stable
      exact ⟨first.append calleeOk, by simp⟩

private def observeOwnership (memory : OwnershipMemory) :
    Option ActiveBuffer × List Expr × StagedBuffers :=
  (memory.current, memory.observed, memory.staged)

def ownershipAgreement (localFrame : Bool) (memory : OwnershipMemory)
    (actions : List OwnershipAction) : Prop :=
  let frame := runOwnership false localFrame { memory with retired := [] } actions
  let heap := runOwnership true localFrame memory actions
  (frame.map observeOwnership = heap.map observeOwnership) ∧
    ∀ fault : ScopedFault, frame ≠ .error (.inl fault)

private theorem liveActions_simulate {before after generation finish actions}
    (valid : LiveActions before generation actions after finish) (localFrame : Bool)
    (initial : Array Expr) (history : List ActiveBuffer) (seen : List Expr) (staged : StagedBuffers)
    (domain : staged.map Prod.fst = before) :
    ownershipAgreement localFrame ⟨some ⟨generation, initial⟩, history, seen, staged⟩ actions := by
  induction valid generalizing initial history seen staged with
  | empty => cases localFrame <;> simp [ownershipAgreement, runOwnership, exitOwnership, Except.map, observeOwnership]
  | access more ih =>
    rename_i primitive
    cases result : containerPrimitiveStep primitive initial with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result,
        Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      simpa [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result,
        Bind.bind, Except.bind, Pure.pure, Except.pure] using ih updated history (value :: seen) staged domain
  | @stage name _ _ _ _ _ payload _ ih =>
    simpa [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind]
      using ih initial history seen ((name, payload) :: staged) (by simp [domain])
  | @pending stages name _ _ _ _ primitive member _ ih =>
    obtain ⟨payload, payloadAt⟩ := lookupStaged (domain.symm ▸ member)
    cases result : containerPrimitiveStep primitive payload with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, pendingAt, payloadAt, result,
        Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      have named : (updateStaged name updated staged).map Prod.fst = stages :=
        (updateStaged_names name updated staged).trans domain
      simpa [ownershipAgreement, runOwnership, interpretOwnership, pendingAt, payloadAt, result,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
        using ih initial history (value :: seen) (updateStaged name updated staged) named
  | @replace _ name generation _ _ _ member _ ih =>
    obtain ⟨payload, payloadAt⟩ := lookupStaged (domain.symm ▸ member)
    have lowered (past : List ActiveBuffer) := lowerPointerReplacement_staged
      (memory := ⟨some ⟨generation, initial⟩, past, seen, staged⟩)
      (previous := ⟨generation, initial⟩) rfl payloadAt
    simpa [ownershipAgreement, runOwnership, interpretOwnership, lowered, Bind.bind, Except.bind]
      using ih payload (⟨generation, initial⟩ :: history) seen staged domain
  | @unstage stages _ _ _ _ name _ ih =>
    cases staged with
    | nil => simp at domain
    | cons head rest =>
      rcases head with ⟨key, payload⟩
      simp at domain
      obtain ⟨rfl, named⟩ := domain
      simpa [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind]
        using ih initial history seen rest named

  | hostTrap _ _ =>
    simp [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind, Except.map]

/-- Every execution of a checked flow agrees with retaining old buffers
    in the source heap, starting from the execution's own memory. Live
    fresh aliases entering an open expression come with staging slots. -/
theorem executeOwnership_simulates {σ : Type} {values : OwnershipValues σ}
    {callees env flow start finish n m result actions live stable}
    (execution : ExecuteOwnership values callees env flow start finish n m result actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    (initialEnv : RealizesLiveAliases env live n)
    (checked : checkOwnershipFlow live flow = some stable)
    (localFrame : Bool) (initial : Array Expr)
    (current : start.owned.current = some ⟨n, initial⟩)
    (stagedLive : HasStagedAliases live (start.owned.staged.map Prod.fst)) :
    ownershipAgreement localFrame start.owned actions := by
  have valid := (executeOwnership_live execution verifiedCallees initialEnv stagedLive checked).1
  have simulation := liveActions_simulate valid localFrame initial
    start.owned.retired start.owned.observed start.owned.staged rfl
  have same : start.owned =
      ⟨some ⟨n, initial⟩, start.owned.retired, start.owned.observed, start.owned.staged⟩ := by
    rw [← current]
  simpa only [← same] using simulation

end CoreSidra
