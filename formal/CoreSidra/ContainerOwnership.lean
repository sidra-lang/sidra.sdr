import CoreSidra.ContainerExecution

namespace CoreSidra

structure ContainerGroupSpec where
  owner : Ident
  cells : List (Ident × Bool)
  deriving Repr

structure ContainerSpec where
  name : Ident
  borrower : Option (Nat × Option Nat)
  groups : List ContainerGroupSpec
  slots : List Ident
  buffers : List Ident
  moves : List Ident
  deriving Repr

inductive BufferFlavor where
  | bytes | array | pointerArray
  deriving BEq, Repr, DecidableEq

private def scalar : Ty → Bool
  | .void | .int | .int64 | .float | .float32 | .char | .bool => true
  | _ => false

private def flavor : Ty → Option BufferFlavor
  | .cell .ptr => some .bytes
  | .cell (.mutArray t) =>
    if scalar t then some .array else if arrayPointerCandidate t then some .pointerArray else none
  | _ => none

private def cellType : Ty → Bool
  | .cell _ => true
  | _ => false

private def recordFields (adts : List AdtDef) (name : Ident) (tag : Nat) : Option (List Ty) :=
  match adts.find? (·.name == name) with
  | some ⟨_, [v]⟩ =>
    if v.tag == tag && v.fields.length >= 2 && v.fields.length <= 8 && v.fields.all cellType
    then some v.fields else none
  | _ => none

private def ownedAllocator (k : BufferFlavor) : Expr → Bool
  | .let_ _ _ body => ownedAllocator k body
  | .applyDir f args =>
    match k, scopeBuiltin f with
    | .bytes, some "ptrAllocBytes" => args.length == 1
    | .array, some "arrayNew" | .pointerArray, some "arrayNew" => args.length == 2
    | .array, some "arrayNewZeroed" | .pointerArray, some "arrayNewZeroed" => args.length == 1
    | _, _ => false
  | _ => false

private def bufferOperand (k : BufferFlavor) (f : Ident) (arity i : Nat) : Bool :=
  match k, scopeBuiltin f with
  | .array, some _ | .pointerArray, some _ =>
    scopeBorrow .array f arity i
  | .bytes, some name =>
    scopeBorrow .bytes f arity i
      || (i == 0 &&
          ((name == "ptrCopyFromStr" && arity == 4)
            || (name == "ptrCopyBytes" && arity == 5)
            || (name == "ptrSliceToString" && arity == 2)))
      || (i == 2 && name == "ptrCopyBytes" && arity == 5)
  | _, _ => false

structure Owner where
  label : Ident
  adt : Ident
  tag : Nat
  owned : Option (Nat × BufferFlavor)
  deriving Repr

private def ownedIndex (o : Owner) : Option Nat := o.owned.map Prod.fst

private def ownerProjection (o : Owner) : Pat → Option (List Ident × Option Ident)
  | .ctor adt tag ps =>
    if adt == o.adt && tag == o.tag && ps.all (fun | .wild | .var _ => true | _ => false) then
      let slots := ps.filterMap fun | .var n => some n | _ => none
      let selected := o.owned.bind fun (i, _) => ps[i]?.bind fun | .var n => some n | _ => none
      some (slots, selected)
    else none
  | _ => none

private def rootBinding (target : Ident) (preceding : List (Ident × Expr)) :
    Expr → Option (List (Ident × Expr) × Ident × Nat × List Expr)
  | .let_ x init body =>
    if x == target then
      match init with
      | .makeData adt tag fields => some (preceding, adt, tag, fields)
      | _ => none
    else rootBinding target ((x, init) :: preceding) body
  | _ => none

private def rootOwner (adts : List AdtDef) (body : Expr) (group : ContainerGroupSpec) :
    Option Owner := do
  let (preceding, adt, tag, values) ← rootBinding group.owner [] body
  let types ← recordFields adts adt tag
  let names := group.cells.map Prod.fst
  if !(noDupIdents (group.owner :: names)) || types.length != names.length
      || values.length != names.length || values.map asVar? != names.map some then none
  else
    let fresh := (preceding.take names.length).reverse
    if fresh.map Prod.fst != names then none else
      let selected ← inspectGroup (List.zip fresh types) (group.cells.map Prod.snd) names 0 none
      some ⟨group.owner, adt, tag, selected⟩
where
  inspectGroup (fields : List ((Ident × Expr) × Ty)) (claimed : List Bool) (names : List Ident)
      (index : Nat) (known : Option (Nat × BufferFlavor)) : Option (Option (Nat × BufferFlavor)) :=
    match fields, claimed with
    | [], [] => some known
    | ((_, .cellNew init), t) :: rest, wants :: cs =>
      if (freeVars init).any names.contains then none
      else if wants then
        if known.isSome then none else do
          let k ← flavor t
          if ownedAllocator k init then inspectGroup rest cs names (index + 1) (some (index, k)) else none
      else inspectGroup rest cs names (index + 1) known
    | _, _ => none

private def borrowOwner (adts : List AdtDef) (fn : FunDef) (spec : Nat × Option Nat) : Option Owner := do
  let (label, .adt name) ← fn.params[spec.1]? | none
  let fields ← recordFields adts name 0
  match spec.2 with
  | none => some ⟨label, name, 0, none⟩
  | some idx => do
    let field ← fields[idx]?
    let kind ← flavor field
    some ⟨label, name, 0, some (idx, kind)⟩

structure BoundBuffer where
  label : Ident
  epoch : Nat
  fresh : Bool
  deriving Repr

structure OwnershipContext where
  owners : List Owner
  slots : List Ident
  buffers : List Ident
  aliases : List BoundBuffer := []

structure OwnershipReport where
  epoch : Nat
  slots : List Ident := []
  buffers : List Ident := []
  moves : List Ident := []
  effects : OwnershipFlow := .pure

private def mergeReport (a b : OwnershipReport) : OwnershipReport :=
  ⟨max a.epoch b.epoch, a.slots ++ b.slots, a.buffers ++ b.buffers,
    a.moves ++ b.moves, .seq a.effects b.effects⟩

private def ownerNamed (env : OwnershipContext) (x : Ident) : Option Owner :=
  env.owners.find? (·.label == x)

private def bufferNamed (env : OwnershipContext) (x : Ident) : Option BoundBuffer :=
  env.aliases.find? (·.label == x)

private def ownedRead (env : OwnershipContext) : Expr → Bool
  | .cellGet (.var x) => env.buffers.contains x
  | _ => false

private def operandEpoch (env : OwnershipContext) (epoch : Nat) (arg : Expr) : Option Nat :=
  if ownedRead env arg then some epoch
  else ((asVar? arg).bind (bufferNamed env)).map BoundBuffer.epoch

private def ownedMove (env : OwnershipContext) (name : Ident) : Expr → Bool
  | .cellSet (.var x) (.var y) => env.buffers.contains x && y == name
  | _ => false

mutual
private def definitelyMoves (env : OwnershipContext) (name : Ident) : Expr → Bool
  | .let_ _ _ body => definitelyMoves env name body
  | .block es => anyDefiniteMove env name es
  | e => ownedMove env name e

private def anyDefiniteMove (env : OwnershipContext) (name : Ident) : List Expr → Bool
  | [] => false
  | e :: es => definitelyMoves env name e || anyDefiniteMove env name es
end

private def capturedNames (env : OwnershipContext) : List Ident :=
  env.slots ++ env.owners.map Owner.label ++ env.aliases.map BoundBuffer.label

mutual
private def tailCallInScope (fnNames : List Ident) : Expr → Bool
  | .applyDir fn _ => fnNames.contains fn
  | .apply _ _ => true
  | .let_ _ _ body => tailCallInScope fnNames body
  | .block items => tailCallInList fnNames items
  | .if_ _ t e => tailCallInScope fnNames t || tailCallInScope fnNames e
  | .join _ _ _ jsBody entryBody => tailCallInScope fnNames jsBody || tailCallInScope fnNames entryBody
  | .match_ _ arms => tailCallInArms fnNames arms
  | _ => false

private def tailCallInList (fnNames : List Ident) : List Expr → Bool
  | [] => false
  | [e] => tailCallInScope fnNames e
  | _ :: rest => tailCallInList fnNames rest

private def tailCallInArms (fnNames : List Ident) : List (Pat × Expr) → Bool
  | [] => false
  | (_, e) :: rest => tailCallInScope fnNames e || tailCallInArms fnNames rest
end

structure OwnershipInput where
  plans : List ContainerSpec
  localOwnerNames : List Ident
  declaredGroups : List ContainerGroupSpec
  tracked : Option Ident

private def trackedFlavor (input : OwnershipInput) (env : OwnershipContext) : Option BufferFlavor :=
  input.tracked.bind fun name => (ownerNamed env name).bind fun o => o.owned.map Prod.snd

private def anyBufferFlavor (input : OwnershipInput) (env : OwnershipContext) (init : Expr) : Bool :=
  (trackedFlavor input env).any (fun k => ownedAllocator k init)

private def particularBufferUse (input : OwnershipInput) (env : OwnershipContext)
    (f : Ident) (arity idx : Nat) : Bool :=
  (trackedFlavor input env).any (fun k => bufferOperand k f arity idx)

private def verifyCallOwner (input : OwnershipInput) (fn : Ident) (index : Nat)
    (owner : Owner) (tailPosition : Bool) : Bool :=
  match input.plans.find? (·.name == fn) with
  | some spec => spec.borrower == some (index, ownedIndex owner)
      && !(tailPosition && input.localOwnerNames.contains owner.label)
  | none => false

-- The permitted direct operands are variables and reads through named cells.
private def namedOperand (term : Expr) : OwnershipFlow :=
  match term with
  | .cellGet cell => .ordinary .cellGet (.args [.atom cell])
  | _ => .atom term

-- The same dataflow traversal emits value-producing nodes. Combining reports
-- must not splice a child's effects in front of a second evaluation of it.
mutual
def inferOwnedExpr (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | .var x =>
      if (capturedNames env).contains x then none else some { epoch := epoch, effects := .atom work }
    | .lam m ps ret e =>
      if (freeVars (.lam m ps ret e)).any ((capturedNames env).contains ·) then none
      else do
        let report ← inferOwnedExpr n ⟨input.plans, [], [], none⟩ ⟨[], [], [], []⟩ epoch true e
        return { report with effects := .atom work }
    | .let_ x init body => do
      if env.aliases.any (·.label == x) then none
      else if ownedRead env init then
        let next ← inferOwnedExpr n input { env with aliases := ⟨x, epoch, false⟩ :: env.aliases }
          epoch tailPosition body
        return { next with effects := .bind x (namedOperand init) (some false) next.effects }
      else if anyBufferFlavor input env init && definitelyMoves env x body then do
        let first ← inferOwnedExpr n input env epoch false init
        let next ← inferOwnedExpr n input { env with aliases := ⟨x, first.epoch, true⟩ :: env.aliases }
          first.epoch tailPosition body
        return { mergeReport first next with
          moves := first.moves ++ [x] ++ next.moves
          effects := .bind x first.effects (some true) next.effects }
      else if let some group := input.declaredGroups.find? (·.owner == x) then
        match init with
        | .makeData adt tag fields =>
          if fields.map asVar? == group.cells.map (some ∘ Prod.fst) then do
            let report ← inferOwnedExpr n input env epoch tailPosition body
            let constructor : OwnershipFlow := .ordinary (.makeData adt tag) (.args (fields.map .atom))
            return { report with effects := .bind x constructor none report.effects }
          else none
        | _ => none
      else
        let first ← inferOwnedExpr n input env epoch false init
        let next ← inferOwnedExpr n input env first.epoch tailPosition body
        return { mergeReport first next with effects := .bind x first.effects none next.effects }
    | .cellGet e =>
      match e with
      | .var x =>
        if env.buffers.contains x then none
        else if env.slots.contains x then some { epoch := epoch, effects := namedOperand work }
        else checkOwnedOperation n input env epoch .cellGet [e]
      | _ => checkOwnedOperation n input env epoch .cellGet [e]
    | .cellSet l r => do
      match l with
      | .var x =>
        if env.buffers.contains x then
          match asVar? r with
          | some y =>
            match bufferNamed env y with
            | some a =>
              if a.fresh && a.epoch == epoch then
                some { epoch := epoch + 1, effects := .replace y }
              else none
            | none => none
          | none => none
        else if env.slots.contains x then
          let right ← inferOwnedExpr n input env epoch false r
          return { right with effects := .ordinary .cellSet (.args [.atom l, right.effects]) }
        else checkOwnedOperation n input env epoch .cellSet [l, r]
      | _ => checkOwnedOperation n input env epoch .cellSet [l, r]
    | .applyDir f args => do
      let (result, argumentFlows, usedOwner, operands) ←
        checkOwnedArgs n input env epoch f args.length 0 tailPosition args false
      let argumentNode := OwnershipFlow.args argumentFlows
      let intendedBorrow := (input.plans.find? (·.name == f)).any (·.borrower.isSome)
      if usedOwner != intendedBorrow then none
      else if (scopeBuiltin f).isSome then
        if operands.isEmpty then
          some { result with effects := .ordinary (.applyDir f) argumentNode }
        else if result.epoch != epoch then none
        else some { result with effects := .primitive f operands argumentNode }
      else
        let replaces := usedOwner && input.tracked.any (fun name => args.any (fun arg => asVar? arg == some name))
        return if replaces then
          { result with epoch := result.epoch + 1, effects := .call f argumentNode }
        else
          { result with effects := .ordinary (.applyDir f) argumentNode }
    | .match_ (.var x) [(pat, body)] =>
      match ownerNamed env x with
      | some owner =>
        match ownerProjection owner pat with
        | none => none
        | some (slots, owned) =>
          if !noDupIdents (capturedNames env ++ slots) then none else do
            let buffers := if input.tracked == some owner.label then owned.toList else []
            let projected := { env with
              slots := env.slots ++ slots
              buffers := env.buffers ++ buffers }
            let flow ← inferOwnedExpr n input projected epoch tailPosition body
            return { flow with
              slots := slots ++ flow.slots
              buffers := buffers ++ flow.buffers
              effects := .match_ (.atom (.var x)) [(pat, flow.effects)] }
      | none => do
        let before ← inferOwnedExpr n input env epoch false (.var x)
        let (after, checkedArms) ← checkOwnedArms n input env before.epoch tailPosition [(pat, body)]
        return { mergeReport before after with effects := .match_ before.effects checkedArms }
    | .match_ scrut arms => do
      let before ← inferOwnedExpr n input env epoch false scrut
      let (after, checkedArms) ← checkOwnedArms n input env before.epoch tailPosition arms
      return { mergeReport before after with effects := .match_ before.effects checkedArms }
    | .if_ c t e => do
      let before ← inferOwnedExpr n input env epoch false c
      let yes ← inferOwnedExpr n input env before.epoch tailPosition t
      let no ← inferOwnedExpr n input env before.epoch tailPosition e
      return { mergeReport before (mergeReport yes no) with
        effects := .branch before.effects yes.effects no.effects }
    | .while_ c b => do
      let test ← inferOwnedExpr n input env epoch false c
      let body ← inferOwnedExpr n input env test.epoch false b
      let done := { mergeReport test body with effects := .loop test.effects body.effects }
      if done.epoch != epoch && (freeVars (.while_ c b)).any (fun name => (bufferNamed env name).isSome)
        then none else some done
    | .join isRec lbl ps jsBody entryBody => do
      if ps.any ((capturedNames env).contains ·) then none else do
        let entry ← inferOwnedExpr n input env epoch tailPosition entryBody
        let js ← inferOwnedExpr n input env entry.epoch tailPosition jsBody
        let done := { mergeReport entry js with
          effects := .join isRec lbl ps js.effects entry.effects }
        if isRec && done.epoch != epoch &&
            (freeVars (.join isRec lbl ps jsBody entryBody)).any (fun name => (bufferNamed env name).isSome)
          then none else some done
    | .jump lbl args => do
      let (report, flows) ← checkOwnedElements n input env epoch args
      return { report with effects := .jump lbl (.args flows) }
    | .block es => checkOwnedList n input env epoch tailPosition es
    | .tuple es => checkOwnedOperation n input env epoch .tuple es
    | .makeData adt tag es => checkOwnedOperation n input env epoch (.makeData adt tag) es
    | .concPrim op es => checkOwnedOperation n input env epoch (.concPrim op) es
    | .apply f es => checkOwnedOperation n input env epoch .apply (f :: es)
    | .bin op a b => do
      let left ← inferOwnedExpr n input env epoch false a
      let right ← inferOwnedExpr n input env left.epoch false b
      let effects := match op with
        | .and => .branch left.effects right.effects (.atom (.lit (.bool false)))
        | .or => .branch left.effects (.atom (.lit (.bool true))) right.effects
        | _ => .ordinary (.bin op) (.args [left.effects, right.effects])
      return { mergeReport left right with effects }
    | .getTag e => checkOwnedOperation n input env epoch .getTag [e]
    | .un op e => checkOwnedOperation n input env epoch (.un op) [e]
    | .cellNew e => checkOwnedOperation n input env epoch .cellNew [e]
    | .spawn e => checkOwnedOperation n input env epoch .spawn [e]
    | .await e => checkOwnedOperation n input env epoch .await [e]
    | _ => some { epoch := epoch, effects := .atom work }

def checkOwnedOperation (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (op : OwnershipOperator) (terms : List Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 => do
    let (report, flows) ← checkOwnedElements n input env epoch terms
    return { report with effects := .ordinary op (.args flows) }

def checkOwnedElements (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (work : List Expr) : Option (OwnershipReport × List OwnershipFlow) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some ({ epoch := epoch }, [])
    | e :: es => do
      let first ← inferOwnedExpr n input env epoch false e
      let (rest, right) ← checkOwnedElements n input env first.epoch es
      return (mergeReport first rest, first.effects :: right)

def checkOwnedList (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : List Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some { epoch := epoch }
    | [e] => inferOwnedExpr n input env epoch tailPosition e
    | e :: rest => do
      let first ← inferOwnedExpr n input env epoch false e
      let next ← checkOwnedList n input env first.epoch tailPosition rest
      return mergeReport first next

def checkOwnedArgs (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (f : Ident) (arity idx : Nat) (tailPosition : Bool) (args : List Expr) (used : Bool) :
    Option (OwnershipReport × List OwnershipFlow × Bool × List (Option Ident × Nat)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match args with
    | [] => some ({ epoch := epoch }, [], used, [])
    | arg :: rest => do
      let owned := (asVar? arg).bind (ownerNamed env)
      let (first, access) ← (match owned with
        | some o =>
          if !used && verifyCallOwner input f idx o tailPosition then
            some ({ epoch := epoch, effects := namedOperand arg }, [])
          else none
        | none =>
          match operandEpoch env epoch arg with
          | some bound =>
            if bound == epoch && particularBufferUse input env f arity idx then
              some ({ epoch := epoch, effects := namedOperand arg }, [(asVar? arg, idx)])
            else none
          | none => do
            let report ← inferOwnedExpr n input env epoch false arg
            pure (report, []) : Option (OwnershipReport × List (Option Ident × Nat)))
      let (next, right, didUse, operands) ←
        checkOwnedArgs n input env first.epoch f arity (idx + 1) tailPosition rest (used || owned.isSome)
      return (mergeReport first next, first.effects :: right, didUse, access ++ operands)

def checkOwnedArms (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : List (Pat × Expr)) : Option (OwnershipReport × List (Pat × OwnershipFlow)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some ({ epoch := epoch }, [])
    | (pat, e) :: rest =>
      if (patBoundNames pat).any ((capturedNames env).contains ·) then none else do
        let here ← inferOwnedExpr n input env epoch tailPosition e
        let (other, checkedRest) ← checkOwnedArms n input env epoch tailPosition rest
        return (mergeReport here other, (pat, here.effects) :: checkedRest)
end

private def currentAliases (env : OwnershipContext) (epoch : Nat) : LiveAliases :=
  (env.aliases.filter (·.epoch == epoch)).map fun a => (a.label, a.fresh)

def checkOwnedExpr (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : Expr) : Option OwnershipReport := do
  let report ← inferOwnedExpr fuel input env epoch tailPosition work
  let _ ← checkOwnershipFlow (currentAliases env epoch) report.effects
  return report

private def sameNames (expected actual : List Ident) : Bool :=
  noDupIdents expected && expected.all actual.contains && actual.all expected.contains

mutual
private def ownershipWeight : Expr → Nat
  | .let_ _ a b | .bin _ a b | .while_ a b | .cellSet a b | .join _ _ _ a b =>
    1 + ownershipWeight a + ownershipWeight b
  | .if_ c t e => 1 + ownershipWeight c + ownershipWeight t + ownershipWeight e
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es | .jump _ es =>
    1 + ownershipListWeight es
  | .apply fn args => 1 + ownershipWeight fn + ownershipListWeight args
  | .match_ e arms => 1 + ownershipWeight e + ownershipArmWeight arms
  | .lam _ _ _ e | .cellNew e | .cellGet e | .getTag e | .un _ e | .spawn e | .await e =>
    1 + ownershipWeight e
  | _ => 1

private def ownershipListWeight : List Expr → Nat
  | [] => 1
  | e :: es => 1 + ownershipWeight e + ownershipListWeight es

private def ownershipArmWeight : List (Pat × Expr) → Nat
  | [] => 1
  | (_, e) :: es => 1 + ownershipWeight e + ownershipArmWeight es
end

mutual
private def localBindings : Expr → List (Ident × Option Expr)
  | .let_ name init body => (name, some init) :: localBindings init ++ localBindings body
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es | .jump _ es => localListBindings es
  | .apply fn es => localBindings fn ++ localListBindings es
  | .bin _ l r | .while_ l r | .cellSet l r => localBindings l ++ localBindings r
  | .join _ _ ps jsBody entryBody =>
    ps.map (fun name => (name, none)) ++ localBindings jsBody ++ localBindings entryBody
  | .if_ c t e => localBindings c ++ localBindings t ++ localBindings e
  | .match_ x arms => localBindings x ++ localArmBindings arms
  | .un _ e | .cellGet e | .cellNew e | .getTag e | .spawn e | .await e => localBindings e
  | _ => []

private def localListBindings : List Expr → List (Ident × Option Expr)
  | [] => []
  | e :: es => localBindings e ++ localListBindings es

private def localArmBindings : List (Pat × Expr) → List (Ident × Option Expr)
  | [] => []
  | (pat, e) :: arms => (patBoundNames pat).map (fun name => (name, none)) ++ localBindings e ++ localArmBindings arms
end

-- The dumper puts globals in a reserved let spine ahead of main's frame.
private def mainBodyAfterGlobals (input : OwnershipInput) : Expr → Option Expr
  | .let_ name init body =>
    if name.startsWith "__glob$" then
      match checkOwnedExpr (4 * ownershipWeight init + 1) input ⟨[], [], [], []⟩ 0 false init with
      | some _ => mainBodyAfterGlobals input body
      | none => none
    else some (.let_ name init body)
  | e => some e

private def rootBufferNames (groups : List ContainerGroupSpec) (owner : Ident) : List Ident :=
  groups.flatMap fun g =>
    if g.owner == owner then (g.cells.filter Prod.snd).map Prod.fst else []

structure OwnerReport where
  owner : Ident
  localFrame : Bool
  flow : OwnershipReport
  validEffects : (checkOwnershipFlow [] flow.effects).isSome = true

def containerFunctionReports (adts : List AdtDef) (plans : List ContainerSpec)
    (fns : List FunDef) (fn : FunDef) : Option (List OwnerReport) := do
  let spec := (plans.find? (·.name == fn.name)).getD ⟨fn.name, none, [], [], [], []⟩
  let emptyInput : OwnershipInput := ⟨plans, [], [], none⟩
  let body ← if fn.name == "main" then mainBodyAfterGlobals emptyInput fn.body else some fn.body
  let locals ← spec.groups.mapM (rootOwner adts body)
  let borrowed ← spec.borrower.mapM (borrowOwner adts fn)
  let fields := spec.groups.flatMap (·.cells.map Prod.fst)
  let declared := (fn.params.map Prod.fst) ++ (localBindings body).map Prod.fst
  let owners := locals ++ borrowed.toList
  let planned := spec.slots ++ spec.buffers ++ spec.moves ++ owners.map Owner.label
  if !planned.all (fun name => declared.count name == 1) then none else
    let env : OwnershipContext := ⟨owners, fields, [], []⟩
    let input : OwnershipInput := ⟨plans, locals.map Owner.label, spec.groups, none⟩
    let rootBuffers := spec.groups.flatMap (fun g => (g.cells.filter Prod.snd).map Prod.fst)
    if !noDupIdents (capturedNames env)
        || (!rootBuffers.isEmpty && tailCallInScope (fns.map FunDef.name) body) then none else do
      let fuel := 4 * ownershipWeight body + 1
      let structureReport ← checkOwnedExpr fuel input env 0 true body
      let managed := owners.filter (·.owned.isSome)
      let reports ← managed.mapM fun owner => do
        let roots := rootBufferNames spec.groups owner.label
        let report ← checkOwnedExpr fuel { input with tracked := some owner.label }
          { env with buffers := roots } 0 true body
        if h : (checkOwnershipFlow [] report.effects).isSome then
          some ⟨owner.label, input.localOwnerNames.contains owner.label,
            { report with buffers := roots ++ report.buffers }, h⟩
        else none
      let buffers := reports.flatMap (·.flow.buffers)
      let moves := reports.flatMap (·.flow.moves)
      if !noDupIdents buffers || !noDupIdents moves then none
      else if sameNames spec.slots (fields ++ structureReport.slots)
          && sameNames spec.buffers buffers && sameNames spec.moves moves then
        some reports
      else none

def checkContainerFunction (adts : List AdtDef) (plans : List ContainerSpec)
    (fns : List FunDef) (fn : FunDef) : Bool :=
  (containerFunctionReports adts plans fns fn).isSome

private def reservedBorrower (name : Ident) : Bool :=
  name.startsWith "$gs$owned$" || name.startsWith "$gs$borrow$"

def checkContainerPlans (adts : List AdtDef) (funs : List FunDef) (plans : List ContainerSpec) :
    Except String Unit := do
  for fn in funs do
    if reservedBorrower fn.name && !(plans.any (fun p => p.name == fn.name && p.borrower.isSome)) then
      throw s!"missing container borrower certificate for '{fn.name}'"
  if plans.isEmpty then return ()
  if !noDupIdents (plans.map ContainerSpec.name) then throw "duplicate container plan"
  for plan in plans do
    if !funs.any (·.name == plan.name) then throw s!"unknown container plan function '{plan.name}'"
  for fn in funs do
    if !checkContainerFunction adts plans funs fn then
      throw s!"invalid container ownership in '{fn.name}'"

/-- Bind the layout table to all allocations that a checked container plan
    owns, including staged replacements in specialized borrowers. -/
def checkContainerArrayLayouts (ctx : ScopeArrayContext) (fns : List FunDef)
    (plans : List ContainerSpec) : Except String Unit := do
  for plan in plans do
    let some fn := fns.find? (·.name == plan.name) | throw "unknown container plan function"
    let roots := plan.groups.flatMap (fun group => (group.cells.filter Prod.snd).map Prod.fst)
    if !roots.isEmpty || !plan.moves.isEmpty then
      let body ← if fn.name == "main" then
        match mainBodyAfterGlobals ⟨plans, [], [], none⟩ fn.body with
        | some body => pure body
        | none => throw "invalid global initializer before container root"
      else pure fn.body
      let bindings := localBindings body
      for name in roots do
        match bindings.lookup name with
        | some (some (.cellNew init)) =>
          if !checkScopedBufferLayout ctx init then
            throw s!"invalid container array layout for '{plan.name}.{name}'"
        | _ => throw s!"missing container Cell initialization for '{plan.name}.{name}'"
      for name in plan.moves do
        match bindings.lookup name with
        | some (some init) =>
          if !checkScopedBufferLayout ctx init then
            throw s!"invalid container array layout for '{plan.name}.{name}'"
        | _ => throw s!"missing container replacement initialization for '{plan.name}.{name}'"

theorem scanningBuffersRequirePointerStorage (t : Ty) (nonScalar : scalar t = false)
    (traced : arrayPointerCandidate t = true) :
    flavor (.cell (.mutArray t)) = some .pointerArray := by simp [flavor, nonScalar, traced]

theorem pointerBufferBorrowDoesNotPublishShell (f : Ident) (arity i : Nat)
    (borrow : bufferOperand .pointerArray f arity i = true) : i = 0 := by
  unfold bufferOperand at borrow
  split at borrow <;> simp_all [scopeBorrow]

private def sampleBytesOwnerAdts : List AdtDef :=
  [⟨"ByteBuf", [⟨0, [.cell .ptr, .cell .int]⟩]⟩]

private def sampleBytesFillPlan : List ContainerSpec :=
  [⟨"fillBuf", some (0, some 0), [], ["buf"], ["buf"], []⟩]

private def mkSampleBytesFillFn (call : Expr) : FunDef :=
  ⟨"fillBuf", [("b", .adt "ByteBuf")], .void,
    .match_ (.var "b") [(.ctor "ByteBuf" 0 [.var "buf", .wild], call)]⟩

private theorem checkContainerPlans_single_ok (fd : FunDef)
    (hName : fd.name = "fillBuf")
    (hTrue : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fd] fd = true) :
    checkContainerPlans sampleBytesOwnerAdts [fd] sampleBytesFillPlan = .ok () := by
  have hPlan : sampleBytesFillPlan = [⟨"fillBuf", some (0, some 0), [], ["buf"], ["buf"], []⟩] := rfl
  unfold checkContainerPlans
  simp [reservedBorrower, hName, hTrue]
  rw [hPlan]
  simp [noDupIdents]
  rfl

private theorem checkContainerPlans_single_err (fd : FunDef)
    (hName : fd.name = "fillBuf")
    (hFalse : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fd] fd = false) :
    checkContainerPlans sampleBytesOwnerAdts [fd] sampleBytesFillPlan =
      .error "invalid container ownership in 'fillBuf'" := by
  have hPlan : sampleBytesFillPlan = [⟨"fillBuf", some (0, some 0), [], ["buf"], ["buf"], []⟩] := rfl
  unfold checkContainerPlans
  simp [reservedBorrower, hName, hFalse]
  rw [hPlan]
  simp [noDupIdents]
  rfl

theorem container_bytes_fill_four_arg_accepted {fn : Ident}
    (hFill : scopeBuiltin fn = some "__ptrFillBytes") (hNe : fn ≠ "fillBuf") :
    let fd := mkSampleBytesFillFn
      (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])
    checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fd] fd = true ∧
      checkContainerPlans sampleBytesOwnerAdts [fd] sampleBytesFillPlan = .ok () := by
  have hNe' : ("fillBuf" == fn) = false := beq_false_of_ne hNe.symm
  have hFlow1 : checkOwnershipFlow []
      ((OwnershipFlow.atom (Expr.var "b")).match_
        [(Pat.ctor "ByteBuf" 0 [Pat.var "buf", Pat.wild],
            OwnershipFlow.ordinary (OwnershipOperator.applyDir fn)
              (OwnershipFlow.args
                [OwnershipFlow.ordinary OwnershipOperator.cellGet
                    (OwnershipFlow.args [OwnershipFlow.atom (Expr.var "buf")]),
                  OwnershipFlow.atom (Expr.lit (Lit.int 0)), OwnershipFlow.atom (Expr.lit (Lit.int 42)),
                  OwnershipFlow.atom (Expr.lit (Lit.int 4))]))]) = some true := by
    simp [checkOwnershipFlow, checkOwnershipFlowArms, checkOwnershipArgs]
  have hFlow2 : checkOwnershipFlow []
      ((OwnershipFlow.atom (Expr.var "b")).match_
        [(Pat.ctor "ByteBuf" 0 [Pat.var "buf", Pat.wild],
            OwnershipFlow.primitive fn [(none, 0)]
              (OwnershipFlow.args
                [OwnershipFlow.ordinary OwnershipOperator.cellGet
                    (OwnershipFlow.args [OwnershipFlow.atom (Expr.var "buf")]),
                  OwnershipFlow.atom (Expr.lit (Lit.int 0)), OwnershipFlow.atom (Expr.lit (Lit.int 42)),
                  OwnershipFlow.atom (Expr.lit (Lit.int 4))]))]) = some true := by
    simp [checkOwnershipFlow, checkOwnershipFlowArms, checkOwnershipArgs]
    rfl
  have hCheck : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan
      [mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])]
      (mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])) = true := by
    simp [checkContainerFunction, containerFunctionReports, sampleBytesOwnerAdts,
      sampleBytesFillPlan, mkSampleBytesFillFn, borrowOwner, recordFields, cellType, flavor,
      localBindings, localListBindings, localArmBindings, patBoundNames, capturedNames,
      noDupIdents, ownershipWeight, ownershipArmWeight, ownershipListWeight, rootBufferNames,
      checkOwnedExpr, inferOwnedExpr, ownerNamed, ownerProjection, checkOwnedArgs,
      asVar?, operandEpoch, ownedRead, particularBufferUse, trackedFlavor, bufferOperand,
      scopeBorrow, hFill, hNe', mergeReport, currentAliases, namedOperand, sameNames,
      hFlow1, hFlow2]
  exact ⟨hCheck, checkContainerPlans_single_ok _ rfl hCheck⟩

theorem container_bytes_fill_rejects_arity_position_or_identity {fn rawFn : Ident}
    (hFill : scopeBuiltin fn = some "__ptrFillBytes") (hNe : fn ≠ "fillBuf")
    (hRaw : scopeBuiltin rawFn = none) (hRawNe : rawFn ≠ "fillBuf") :
    let fn3 := mkSampleBytesFillFn
      (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42)])
    let fn5 := mkSampleBytesFillFn
      (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4), .lit (.int 0)])
    let fnPos := mkSampleBytesFillFn
      (.applyDir fn
        [.lit (.int 0), .cellGet (.var "buf"), .lit (.int 42), .lit (.int 4)])
    let fnRaw := mkSampleBytesFillFn
      (.applyDir rawFn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])
    checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fn3] fn3 = false ∧
      checkContainerPlans sampleBytesOwnerAdts [fn3] sampleBytesFillPlan =
        .error "invalid container ownership in 'fillBuf'" ∧
    checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fn5] fn5 = false ∧
      checkContainerPlans sampleBytesOwnerAdts [fn5] sampleBytesFillPlan =
        .error "invalid container ownership in 'fillBuf'" ∧
    checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fnPos] fnPos = false ∧
      checkContainerPlans sampleBytesOwnerAdts [fnPos] sampleBytesFillPlan =
        .error "invalid container ownership in 'fillBuf'" ∧
    checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan [fnRaw] fnRaw = false ∧
      checkContainerPlans sampleBytesOwnerAdts [fnRaw] sampleBytesFillPlan =
        .error "invalid container ownership in 'fillBuf'" := by
  have hNe' : ("fillBuf" == fn) = false := beq_false_of_ne hNe.symm
  have hRawNe' : ("fillBuf" == rawFn) = false := beq_false_of_ne hRawNe.symm
  have h3 : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan
      [mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42)])]
      (mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42)])) = false := by
    simp [checkContainerFunction, containerFunctionReports, sampleBytesOwnerAdts,
      sampleBytesFillPlan, mkSampleBytesFillFn, borrowOwner, recordFields, cellType, flavor,
      localBindings, localListBindings, localArmBindings, patBoundNames, capturedNames,
      noDupIdents, ownershipWeight, ownershipArmWeight, ownershipListWeight, rootBufferNames,
      checkOwnedExpr, inferOwnedExpr, ownerNamed, ownerProjection, checkOwnedArgs,
      asVar?, operandEpoch, ownedRead, particularBufferUse, trackedFlavor, bufferOperand,
      scopeBorrow, hFill, hNe', mergeReport, currentAliases, namedOperand]
  have h5 : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan
      [mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4), .lit (.int 0)])]
      (mkSampleBytesFillFn (.applyDir fn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4), .lit (.int 0)])) = false := by
    simp [checkContainerFunction, containerFunctionReports, sampleBytesOwnerAdts,
      sampleBytesFillPlan, mkSampleBytesFillFn, borrowOwner, recordFields, cellType, flavor,
      localBindings, localListBindings, localArmBindings, patBoundNames, capturedNames,
      noDupIdents, ownershipWeight, ownershipArmWeight, ownershipListWeight, rootBufferNames,
      checkOwnedExpr, inferOwnedExpr, ownerNamed, ownerProjection, checkOwnedArgs,
      asVar?, operandEpoch, ownedRead, particularBufferUse, trackedFlavor, bufferOperand,
      scopeBorrow, hFill, hNe', mergeReport, currentAliases, namedOperand]
  have hPos : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan
      [mkSampleBytesFillFn (.applyDir fn
        [.lit (.int 0), .cellGet (.var "buf"), .lit (.int 42), .lit (.int 4)])]
      (mkSampleBytesFillFn (.applyDir fn
        [.lit (.int 0), .cellGet (.var "buf"), .lit (.int 42), .lit (.int 4)])) = false := by
    simp [checkContainerFunction, containerFunctionReports, sampleBytesOwnerAdts,
      sampleBytesFillPlan, mkSampleBytesFillFn, borrowOwner, recordFields, cellType, flavor,
      localBindings, localListBindings, localArmBindings, patBoundNames, capturedNames,
      noDupIdents, ownershipWeight, ownershipArmWeight, ownershipListWeight, rootBufferNames,
      checkOwnedExpr, inferOwnedExpr, ownerNamed, ownerProjection, checkOwnedArgs,
      asVar?, operandEpoch, ownedRead, particularBufferUse, trackedFlavor, bufferOperand,
      scopeBorrow, hFill, hNe', mergeReport, currentAliases, namedOperand]
  have hRawCheck : checkContainerFunction sampleBytesOwnerAdts sampleBytesFillPlan
      [mkSampleBytesFillFn (.applyDir rawFn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])]
      (mkSampleBytesFillFn (.applyDir rawFn
        [.cellGet (.var "buf"), .lit (.int 0), .lit (.int 42), .lit (.int 4)])) = false := by
    simp [checkContainerFunction, containerFunctionReports, sampleBytesOwnerAdts,
      sampleBytesFillPlan, mkSampleBytesFillFn, borrowOwner, recordFields, cellType, flavor,
      localBindings, localListBindings, localArmBindings, patBoundNames, capturedNames,
      noDupIdents, ownershipWeight, ownershipArmWeight, ownershipListWeight, rootBufferNames,
      checkOwnedExpr, inferOwnedExpr, ownerNamed, ownerProjection, checkOwnedArgs,
      asVar?, operandEpoch, ownedRead, particularBufferUse, trackedFlavor, bufferOperand,
      hRaw, hRawNe', mergeReport, currentAliases, namedOperand]
  exact ⟨h3, checkContainerPlans_single_err _ rfl h3,
    h5, checkContainerPlans_single_err _ rfl h5,
    hPos, checkContainerPlans_single_err _ rfl hPos,
    hRawCheck, checkContainerPlans_single_err _ rfl hRawCheck⟩

private theorem checkOwnedExpr_checksFlow {fuel input static epoch tail expression report}
    (checked : checkOwnedExpr fuel input static epoch tail expression = some report) :
    (checkOwnershipFlow (currentAliases static epoch) report.effects).isSome := by
  unfold checkOwnedExpr at checked
  cases inferred : inferOwnedExpr fuel input static epoch tail expression with
  | none => simp [inferred] at checked
  | some candidate =>
    cases flow : checkOwnershipFlow (currentAliases static epoch) candidate.effects with
    | none => simp [inferred, flow] at checked
    | some stable =>
      simp [inferred, flow] at checked
      subst report
      simp [flow]

/-- Ownership execution of a Core expression. Elaboration is determined
    by the expression and its lexical context; execution can visit a stale
    binding even if the independent generation check rejects the expression. -/
def ExecutesOwnedExpr {σ : Type} (fuel : Nat) (input : OwnershipInput) (static : OwnershipContext)
    (epoch : Nat) (tail : Bool) (expression : Expr) (values : OwnershipValues σ)
    (callees : OwnershipCallees) (env : OwnershipVariables) (start finish : OwnershipState σ)
    (generation lastGeneration : Nat) (value : Expr)
    (actions : List OwnershipAction) : Prop :=
  ∃ report, inferOwnedExpr fuel input static epoch tail expression = some report ∧
    ExecuteOwnership values callees env report.effects start finish generation lastGeneration value actions

/-- Checking the Core expression is sufficient for safe replay of every
    execution from a realizing environment, including a primitive trap. -/
theorem checkOwnedExpr_simulates {σ : Type} {values : OwnershipValues σ}
    {fuel input static epoch tail expression report callees env start finish generation lastGeneration value actions}
    (checked : checkOwnedExpr fuel input static epoch tail expression = some report)
    (run : ExecutesOwnedExpr fuel input static epoch tail expression values callees
      env start finish generation lastGeneration value actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    (initialEnv : RealizesLiveAliases env (currentAliases static epoch) generation)
    (initial : Array Expr) (current : start.owned.current = some ⟨generation, initial⟩)
    (stagedLive : HasStagedAliases (currentAliases static epoch) (start.owned.staged.map Prod.fst)) :
    ownershipAgreement (input.tracked.any input.localOwnerNames.contains) start.owned actions := by
  obtain ⟨actual, elaborated, executed⟩ := run
  obtain ⟨stable, flow⟩ := Option.isSome_iff_exists.mp (checkOwnedExpr_checksFlow checked)
  unfold checkOwnedExpr at checked
  have same : actual = report := by
    cases check : checkOwnershipFlow (currentAliases static epoch) actual.effects with
    | none => simp [elaborated, check] at checked
    | some ok => simpa [elaborated, check] using checked
  subst actual
  exact executeOwnership_simulates executed verifiedCallees initialEnv flow _ initial current stagedLive

def ownershipCallees (adts : List AdtDef) (plans : List ContainerSpec) (fns : List FunDef) :
    OwnershipCallees := fun name => do
  let fn ← fns.find? (·.name == name)
  let reports ← containerFunctionReports adts plans fns fn
  let borrower ← reports.find? (! ·.localFrame)
  let _ ← checkOwnershipFlow [] borrower.flow.effects
  return (fn.params, borrower.flow.effects)

private theorem ownershipCallees_valid {adts plans fns fn params body}
    (target : ownershipCallees adts plans fns fn = some (params, body)) :
    (checkOwnershipFlow [] body).isSome := by
  unfold ownershipCallees at target
  cases found : fns.find? (·.name == fn) with
  | none => simp [found] at target
  | some fd =>
    cases output : containerFunctionReports adts plans fns fd with
    | none => simp [found, output] at target
    | some reports =>
      cases chosen : reports.find? (! ·.localFrame) with
      | none => simp [found, output, chosen] at target
      | some report =>
        cases checked : checkOwnershipFlow [] report.flow.effects with
        | none => simp [found, output, chosen, checked] at target
        | some stable =>
          simp [found, output, chosen, checked] at target
          rw [← target.2]
          simp [checked]

/-- The chosen owner determines the executable frame of a Core function. -/
def ExecutesContainerFunction {σ : Type} (adts : List AdtDef) (plans : List ContainerSpec) (fns : List FunDef)
    (fn : FunDef) (owner : Ident) (values : OwnershipValues σ) (args : List Expr)
    (start finish : OwnershipState σ) (generation lastGeneration : Nat) (value : Expr)
    (actions : List OwnershipAction) (localFrame : Bool) : Prop :=
  ∃ reports, containerFunctionReports adts plans fns fn = some reports ∧
    ∃ report ∈ reports, report.owner = owner ∧ report.localFrame = localFrame ∧
      ExecuteOwnership values (ownershipCallees adts plans fns) ⟨zipParams fn.params args, []⟩
        report.flow.effects start finish generation lastGeneration value actions

/-- A checked function has one lifetime simulation per owner. The borrowed
    callee continues with the caller's generation; lexical release happens
    only for a locally allocated owner. -/
theorem checkContainerFunction_simulates {σ : Type} {values : OwnershipValues σ}
    {adts plans fns fn owner args start finish generation lastGeneration value actions release}
    (checked : checkContainerFunction adts plans fns fn = true)
    (execution : ExecutesContainerFunction adts plans fns fn owner values args
      start finish generation lastGeneration value actions release)
    (initial : Array Expr) (current : start.owned.current = some ⟨generation, initial⟩) :
    ownershipAgreement release start.owned actions := by
  unfold checkContainerFunction at checked
  obtain ⟨acceptedReports, accepted⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨reports, reportsEq, report, _, _, localFrame, ran⟩ := execution
  have reportSet : reports = acceptedReports := Option.some.inj (reportsEq.symm.trans accepted)
  subst reports
  obtain ⟨stable, flow⟩ := Option.isSome_iff_exists.mp report.validEffects
  exact localFrame ▸ executeOwnership_simulates ran (fun _ _ _ eq => ownershipCallees_valid eq)
    (by simp [RealizesLiveAliases]) flow report.localFrame initial current
      (by simp [HasStagedAliases])

/-! ## Compact frame layout

Logical Cell locations remain the source addresses. The native layout maps
each one to a payload in the frame and an eight-byte prefix used by release.
Padding and payload width may vary across fields (for example for SIMD).
Only the payload contributes GC roots. -/

structure PackedCellSlot where
  location : Loc
  flagOffset : Nat
  payloadOffset : Nat
  payloadBytes : Nat
  deriving DecidableEq

inductive FrameWord where
  | flag (release : Bool)
  | payload (value : Expr)

abbrev PackedFrame := Nat → Option FrameWord

structure PackedCellLayout (slots : List PackedCellSlot) : Prop where
  nodup : slots.Nodup
  prefixAligned : ∀ slot ∈ slots, slot.flagOffset % 8 = 0 ∧
    slot.flagOffset + 8 = slot.payloadOffset ∧ 0 < slot.payloadBytes
  separate : ∀ l ∈ slots, ∀ r ∈ slots, l ≠ r →
    l.location ≠ r.location ∧
    (l.payloadOffset + l.payloadBytes ≤ r.flagOffset ∨
      r.payloadOffset + r.payloadBytes ≤ l.flagOffset)

def packedCellRead (frame : PackedFrame) (slot : PackedCellSlot) : Option Expr :=
  match frame slot.payloadOffset with
  | some (.payload value) => some value
  | _ => none

def FrameRepresents (slots : List PackedCellSlot) (heap : Store) (frame : PackedFrame) : Prop :=
  ∀ slot ∈ slots, ∃ value release, heap[slot.location]? = some value ∧
    frame slot.flagOffset = some (.flag release) ∧ frame slot.payloadOffset = some (.payload value)

def heapCellRoots (slots : List PackedCellSlot) (heap : Store) : List Loc :=
  (slots.map (fun slot => (heap[slot.location]?).toList.flatMap exprLocs)).flatten

def packedCellRoots (slots : List PackedCellSlot) (frame : PackedFrame) : List Loc :=
  (slots.map (fun slot => (packedCellRead frame slot).toList.flatMap exprLocs)).flatten

theorem packedCellRoots_equivalent {slots heap frame} (related : FrameRepresents slots heap frame) :
    packedCellRoots slots frame = heapCellRoots slots heap := by
  unfold packedCellRoots heapCellRoots
  congr 1
  apply List.map_congr_left
  intro slot mem
  obtain ⟨value, release, loaded, flag, payload⟩ := related slot mem
  simp [packedCellRead, payload, loaded]

def packedCellWrite (frame : PackedFrame) (slot : PackedCellSlot) (value : Expr)
    (release : Bool) : PackedFrame :=
  fun offset =>
    if offset = slot.payloadOffset then some (.payload value)
    else if offset = slot.flagOffset then some (.flag release)
    else frame offset

/-- A native write at the mapped frame offsets simulates Core's independent
    heap Cell update. Other Cell locations and their flags are preserved by
    disjoint byte ranges. The resulting GC root lists agree. -/
theorem packedCellWritePreservesRoots {Δ Φ pool slots heap frame slot value}
    (layout : PackedCellLayout slots) (related : FrameRepresents slots heap frame)
    (selected : slot ∈ slots) (isValue : IsValue value) (release : Bool) :
    let heap' := heap.set slot.location value
    let frame' := packedCellWrite frame slot value release
    Step Δ Φ pool (.cellSet (.loc slot.location) value) heap (.lit .unit) heap' .none ∧
      FrameRepresents slots heap' frame' ∧
      packedCellRoots slots frame' = heapCellRoots slots heap' := by
  obtain ⟨previous, _, readPrevious, _, _⟩ := related slot selected
  have ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp readPrevious
  have ⟨_, prefixEq, width⟩ := layout.prefixAligned slot selected
  dsimp only
  refine ⟨.cellSetVal inBounds isValue, ?_⟩
  have preserved : FrameRepresents slots (heap.set slot.location value)
      (packedCellWrite frame slot value release) := by
    intro other member
    by_cases eq : other = slot
    · subst other
      have unaliased : slot.flagOffset ≠ slot.payloadOffset := by omega
      exact ⟨value, release, List.getElem?_set_self inBounds,
        by simp [packedCellWrite, unaliased], by simp [packedCellWrite]⟩
    · obtain ⟨loc, ranges⟩ := layout.separate other member slot selected eq
      obtain ⟨_, otherPrefix, otherWidth⟩ := layout.prefixAligned other member
      have noFF : other.flagOffset ≠ slot.flagOffset := by omega
      have noFP : other.flagOffset ≠ slot.payloadOffset := by omega
      have noPF : other.payloadOffset ≠ slot.flagOffset := by omega
      have noPP : other.payloadOffset ≠ slot.payloadOffset := by omega
      obtain ⟨prior, mark, loaded, flag, payload⟩ := related other member
      exact ⟨prior, mark, by rw [List.getElem?_set_ne loc.symm, loaded],
        by simp [packedCellWrite, noFF, noFP, flag],
        by simp [packedCellWrite, noPF, noPP, payload]⟩
  exact ⟨preserved, packedCellRoots_equivalent preserved⟩

private theorem matchPats_bindCell {pats : List Pat} {values : List Expr} {bindings : List (Ident × Expr)}
    {index : Nat} {x : Ident} {value : Expr}
    (matched : matchPats pats values = some bindings)
    (named : pats[index]? = some (.var x)) (atIndex : values[index]? = some value) :
    (x, value) ∈ bindings := by
  induction pats generalizing values bindings index with
  | nil => simp at named
  | cons head rest ih =>
    cases values with
    | nil => simp at atIndex
    | cons v vs =>
      cases index with
      | zero =>
        simp at named atIndex
        subst head v
        cases tail : matchPats rest vs with
        | none => simp [matchPats, matchPat, tail] at matched
        | some tailBindings =>
          simp [matchPats, matchPat, tail] at matched
          simp [← matched]
      | succ i =>
        cases first : matchPat head v with
        | none => simp [matchPats, first] at matched
        | some headBindings =>
          cases tail : matchPats rest vs with
          | none => simp [matchPats, first, tail] at matched
          | some tailBindings =>
            simp [matchPats, first, tail] at matched
            rw [← matched]
            exact List.mem_append_right _ (ih tail named atIndex)

private theorem matchVariablePats {pats : List Pat} {values : List Expr}
    (simple : pats.all (fun | .wild | .var _ => true | _ => false) = true)
    (sameWidth : pats.length = values.length) :
    ∃ bindings, matchPats pats values = some bindings := by
  induction pats generalizing values with
  | nil =>
    cases values with
    | nil => exact ⟨[], rfl⟩
    | cons => simp at sameWidth
  | cons p rest ih =>
    cases values with
    | nil => simp at sameWidth
    | cons v vs =>
      simp only [List.all_cons, Bool.and_eq_true] at simple
      have ⟨bindings, eq⟩ := ih (values := vs) simple.2 (by simpa using sameWidth)
      cases p <;> simp_all [matchPats, matchPat]

/-- A checked constructor projection binds the same logical Cell as Core's
    match reduction. Reading that location through the packed layout yields
    the source heap payload. A wildcard leaves the other bindings intact. -/
theorem checkedProjectionReadsPackedCell {Δ Φ pool owner pats names buffer body} {index : Nat}
    {x slots slot heap frame}
    (valid : ownerProjection owner (.ctor owner.adt owner.tag pats) = some (names, buffer))
    (sameWidth : pats.length = slots.length)
    (named : pats[index]? = some (Pat.var x)) (inSlot : slots[index]? = some slot)
    (related : FrameRepresents slots heap frame) :
    let record := Expr.makeData owner.adt owner.tag (slots.map (.loc ∘ PackedCellSlot.location))
    ∃ bindings value,
      (x, .loc slot.location) ∈ bindings ∧
      Step Δ Φ pool (.match_ record [(.ctor owner.adt owner.tag pats, body)]) heap
        (substMany bindings body) heap .none ∧
      Step Δ Φ pool (.cellGet (.loc slot.location)) heap value heap .none ∧
      packedCellRead frame slot = some value := by
  have simple : pats.all (fun | .wild | .var _ => true | _ => false) = true := by
    simp only [ownerProjection, BEq.rfl, Bool.true_and] at valid
    split at valid
    · assumption
    · contradiction
  let values := slots.map (Expr.loc ∘ PackedCellSlot.location)
  obtain ⟨bindings, matched⟩ := matchVariablePats (values := values) simple (by simpa [values] using sameWidth)
  have atIndex : values[index]? = some (Expr.loc slot.location) := by simp [values, inSlot, Function.comp_def]
  have recordValue : IsValue (.makeData owner.adt owner.tag values) := by
    apply IsValue.makeData
    intro v mem
    obtain ⟨s, _, eq⟩ := List.mem_map.mp mem
    subst v
    exact .loc s.location
  obtain ⟨value, _, loaded, _, payload⟩ := related slot (List.mem_of_getElem? inSlot)
  exact ⟨bindings, value, matchPats_bindCell matched named atIndex,
    .matchHit recordValue (by simpa [matchPat, values] using matched), .cellGetVal loaded,
    by simp [packedCellRead, payload]⟩

end CoreSidra
