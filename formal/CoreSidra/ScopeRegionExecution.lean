import CoreSidra.ScopeRegion
import CoreSidra.ContainerExecution

namespace CoreSidra

/-! The value-returning Core projection for implicit regions. Ordinary Core
    computations use the same host and ordinary store in both placements.
    The heap placement keeps retired allocations, the region placement drops
    them. Only active region handles can be supplied to a Core operation. -/

inductive RegionOperand where
  | ordinary (value : Expr)
  | address (handle slot : Nat)
  | nullary (family : Ident) (tag : Nat)
  deriving Repr

structure RegionNode where
  family : Ident
  tag : Nat
  fields : List RegionOperand
  deriving Repr

structure RegionFrame where
  family : Ident
  nodes : List RegionNode := []
  active : Bool := true
  deriving Repr

structure RegionLive (σ : Type) where
  ordinary : σ
  nextHandle : Nat := 0
  frames : Nat → Option RegionFrame := fun _ => none

abbrev RegionHandles := List (Ident × Nat)
abbrev RegionEnv := List (Ident × RegionOperand)

def setRegionFrame (state : RegionLive σ) (handle : Nat)
    (frame : Option RegionFrame) : RegionLive σ :=
  { state with frames := fun id => if id = handle then frame else state.frames id }

def regionEnter (state : RegionLive σ) (family : Ident) : RegionLive σ :=
  { setRegionFrame state state.nextHandle (some ⟨family, [], true⟩) with
    nextHandle := state.nextHandle + 1 }

def regionRead (state : RegionLive σ) (handle slot : Nat) : Option RegionNode := do
  let frame ← state.frames handle
  frame.nodes[slot]?

def regionAllocate (state : RegionLive σ) (handle : Nat) (node : RegionNode) :
    Option (RegionOperand × RegionLive σ) := do
  let frame ← state.frames handle
  return (.address handle frame.nodes.length,
    setRegionFrame state handle (some { frame with nodes := frame.nodes ++ [node] }))

def regionLeave (state : RegionLive σ) (handle : Nat) : RegionLive σ :=
  setRegionFrame state handle none

/-- Retired heap frames remain readable through an unchecked address. -/
def regionRetire (state : RegionLive σ) (heap : Bool) (handle : Nat) : RegionLive σ :=
  if heap then setRegionFrame state handle ((state.frames handle).map fun f => { f with active := false })
  else regionLeave state handle

def eraseRetired (state : RegionLive σ) : RegionLive σ :=
  { state with frames := fun id => (state.frames id).filter (·.active) }

theorem regionLeave_invalidates (state : RegionLive σ) (handle slot : Nat) :
    regionRead (regionLeave state handle) handle slot = none := by
  simp [regionRead, regionLeave, setRegionFrame]

theorem regionRetire_heap_read (state : RegionLive σ) (handle slot : Nat) :
    regionRead (regionRetire state true handle) handle slot = regionRead state handle slot := by
  cases h : state.frames handle <;> simp [regionRead, regionRetire, setRegionFrame, h]

/-- Allocation makes the freshly returned slot readable in the same handle. -/
theorem regionAllocate_read (state next : RegionLive σ) (handle slot : Nat) (node : RegionNode)
    (allocated : regionAllocate state handle node = some (.address handle slot, next)) :
    regionRead next handle slot = some node := by
  unfold regionAllocate at allocated
  cases found : state.frames handle with
  | none => simp [found] at allocated
  | some frame =>
    simp [found] at allocated
    obtain ⟨length, rfl⟩ := allocated
    simp [regionRead, setRegionFrame, ← length]

-- All child values are evaluated by their own node. The host only sees
-- atoms, or operators reconstructed with already evaluated arguments.
-- The resulting store includes effects completed before a trap.
abbrev RegionHost (σ : Type) := σ → List (Ident × Expr) → Expr → Except Trap Expr × σ
abbrev RegionCallees := Ident → Option (List Ident × RegionCode)

inductive RegionResult where
  | values (items : List RegionOperand)
  | jump (label : Ident) (args : List RegionOperand)
  | trap (fault : Trap)
  deriving Repr

def ordinaryOperands (items : List RegionOperand) : Option (List Expr) :=
  items.mapM fun | .ordinary value => some value | _ => none

def ordinaryEnv (env : RegionEnv) : List (Ident × Expr) :=
  env.filterMap fun | (name, .ordinary x) => some (name, x) | _ => none

def finishHost (host : RegionHost σ) (env : RegionEnv) (state : RegionLive σ) (expr : Expr) :
    RegionResult × RegionLive σ :=
  match host state.ordinary (ordinaryEnv env) expr with
  | (.ok value, ordinary) => (.values [.ordinary value], { state with ordinary })
  | (.error fault, ordinary) => (.trap fault, { state with ordinary })

def resident (state : RegionLive σ) (operand : RegionOperand) : Option RegionNode :=
  match operand with
  | .address handle slot => regionRead state handle slot
  | .nullary adt tag => some ⟨adt, tag, []⟩
  | .ordinary (.makeData adt tag fields) => some ⟨adt, tag, fields.map .ordinary⟩
  | _ => none

mutual
def matchRegion (state : RegionLive σ) (pat : Pat) (value : RegionOperand) :
    Option RegionEnv :=
  match pat with
  | .var name => some [(name, value)]
  | .wild => some []
  | .ctor family tag children =>
    match value with
    | .ordinary e =>
      (matchPat pat e).map (fun bindings => bindings.map fun (name, v) => (name, .ordinary v))
    | _ => do
      let node ← resident state value
      if node.family == family && node.tag == tag then matchRegionFields state children node.fields
      else none
  | _ =>
    match value with
    | .ordinary e =>
      (matchPat pat e).map (fun bindings => bindings.map fun (name, v) => (name, .ordinary v))
    | _ => none
termination_by sizeOf pat

def matchRegionFields (state : RegionLive σ) (pats : List Pat)
    (values : List RegionOperand) : Option RegionEnv :=
  match pats, values with
  | [], [] => some []
  | pat :: ps, value :: vs => do
    let here ← matchRegion state pat value
    let rest ← matchRegionFields state ps vs
    return here ++ rest
  | _, _ => none
termination_by sizeOf pats
end

def chooseRegionArm (state : RegionLive σ) (value : RegionOperand) :
    List (Pat × RegionCode) → Option (RegionEnv × RegionCode)
  | [] => none
  | (pat, body) :: rest =>
    match matchRegion state pat value with
    | some bindings => some (bindings, body)
    | none => chooseRegionArm state value rest

def regionFirstOperand : RegionCode → Option RegionCode
  | .seq e _ | .bind _ e _ | .args (e :: _) | .constructor _ _ e | .ordinary _ e
  | .tag e | .branch e _ _ | .match_ e _ | .loop e _ | .jump _ e | .out _ _ e => some e
  | _ => none

def regionScalarField : Ty → Bool
  | .void | .int | .int64 | .float | .float32 | .char | .bool => true
  | _ => false

/-- NoScan payloads are well-typed ordinary Core values. Scalar types
    imply the absence of locations; aggregates carry that extra witness.
    Scanned fields may contain a heap location. Their region provenance
    is checked separately. -/
def regionFieldLayout : RegionMode → Ty → RegionOperand → Prop
  | .noscan, ty, .ordinary value =>
    ∃ (adts : AdtEnv) (fns : FunEnv) (store : StoreTy) (tasks : TaskTy),
      IsValue value ∧ HasType adts fns store tasks emptyCtx value ty ∧
        (regionScalarField ty = false → exprLocs value = [])
  | _, _, _ => True

theorem noScanField_noHeapLocations {ty value}
    (valid : regionFieldLayout .noscan ty (.ordinary value)) : exprLocs value = [] := by
  obtain ⟨_, _, _, _, v, ht, aggregate⟩ := valid
  by_cases scalar : regionScalarField ty = true
  · cases v with
    | lit l => cases ht with | lit hl => cases hl <;> simp [exprLocs]
    | syncRef _ _ => cases ht with | syncRef lookup => cases lookup <;> simp_all [regionScalarField]
    | loc _ | taskRef _ | lam _ _ _ _ | tuple _ | makeData _ _ _ =>
      cases ht <;> simp_all [regionScalarField]
  · exact aggregate (Bool.eq_false_iff.mpr scalar)

def closedRegionOperands (mode : RegionMode) (family : Ident) (handle : Nat) (fields : List RegionOperand) : Prop :=
  ∀ field ∈ fields,
    match field with
    | .ordinary value => mode = .noscan → exprLocs value = []
    | .nullary name _ => name = family
    | .address pointer _ => pointer = handle

inductive RegionPairs (rel : α → β → Prop) : List α → List β → Prop where
  | nil : RegionPairs rel [] []
  | cons : rel a b → RegionPairs rel as bs → RegionPairs rel (a :: as) (b :: bs)

/-- A finite, value-returning execution. Retained heap frames appear only
    at lexical exit. The checker rules out references to those frames.
    Borrowed calls carry the same active region handle into the callee. -/
inductive ExecuteRegion (host : RegionHost σ) (callees : RegionCallees)
    (adts : List AdtDef) (masks : List AdtGcMaskSpec) (heap : Bool) :
    RegionHandles → RegionEnv → RegionCode → RegionLive σ → RegionLive σ →
    RegionResult → List RegionFrame → Prop where
  | atom :
      ExecuteRegion host callees adts masks heap handles env (.atom e) state (finishHost host env state e).2
        (finishHost host env state e).1 []
  | readVar :
      env.lookup name = some value →
      ExecuteRegion host callees adts masks heap handles env (.readVar name) state state (.values [value]) []
  | argsNil :
      ExecuteRegion host callees adts masks heap handles env (.args []) state state (.values []) []
  | argsCons :
      ExecuteRegion host callees adts masks heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees adts masks heap handles env (.args rest) mid finish (.values values) b →
      ExecuteRegion host callees adts masks heap handles env (.args (first :: rest)) start finish
        (.values (value :: values)) (a ++ b)
  | seq :
      ExecuteRegion host callees adts masks heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees adts masks heap handles env rest mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.seq first rest) start finish result (a ++ b)
  | bind :
      ExecuteRegion host callees adts masks heap handles env init start mid (.values [value]) a →
      ExecuteRegion host callees adts masks heap handles ((name, value) :: env) body mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.bind name init body) start finish result (a ++ b)
  | scope :
      ExecuteRegion host callees adts masks heap ((family, start.nextHandle) :: handles) env body
        (regionEnter start family) finish result history →
      ExecuteRegion host callees adts masks heap handles env (.scope family body) start
        (regionRetire finish heap start.nextHandle) result
        (if heap then history ++ (finish.frames start.nextHandle).toList else history)
  | allocate :
      ExecuteRegion host callees adts masks heap handles env args start mid (.values fields) history →
      handles.lookup family = some handle →
      fields ≠ [] →
      regionFields adts family tag = some layout →
      certifiedRegionMode adts masks family = some mode →
      RegionPairs (regionFieldLayout mode) layout fields →
      regionAllocate mid handle ⟨family, tag, fields⟩ = some (ref, finish) →
      ExecuteRegion host callees adts masks heap handles env (.constructor family tag args) start finish
        (.values [ref]) history
  | nullary :
      ExecuteRegion host callees adts masks heap handles env args start finish (.values []) history →
      handles.lookup family = some handle →
      regionFields adts family tag = some [] →
      ExecuteRegion host callees adts masks heap handles env (.constructor family tag args) start finish
        (.values [.nullary family tag]) history
  | ordinaryConstructor :
      ExecuteRegion host callees adts masks heap handles env args start finish (.values fields) history →
      handles.lookup family = none →
      ordinaryOperands fields = some actual →
      ExecuteRegion host callees adts masks heap handles env (.constructor family tag args) start finish
        (.values [.ordinary (.makeData family tag actual)]) history
  | ordinary :
      ExecuteRegion host callees adts masks heap handles env args start mid (.values values) history →
      ordinaryOperands values = some actual →
      operator.expression actual = some ready →
      ExecuteRegion host callees adts masks heap handles env (.ordinary operator args) start
        (finishHost host [] mid ready).2 (finishHost host [] mid ready).1 history
  | tag :
      ExecuteRegion host callees adts masks heap handles env expr start finish (.values [value]) history →
      resident finish value = some node →
      ExecuteRegion host callees adts masks heap handles env (.tag expr) start finish
        (.values [.ordinary (.lit (.int (Int64.ofNat node.tag)))]) history
  | yes :
      ExecuteRegion host callees adts masks heap handles env test start mid (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees adts masks heap handles env yes mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.branch test yes no) start finish result (a ++ b)
  | no :
      ExecuteRegion host callees adts masks heap handles env test start mid (.values [.ordinary (.lit (.bool false))]) a →
      ExecuteRegion host callees adts masks heap handles env no mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.branch test yes no) start finish result (a ++ b)
  | match_ :
      ExecuteRegion host callees adts masks heap handles env scrutinee start mid (.values [value]) a →
      chooseRegionArm mid value arms = some (bindings, arm) →
      ExecuteRegion host callees adts masks heap handles (bindings ++ env) arm mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.match_ scrutinee arms) start finish result (a ++ b)
  | loopDone :
      ExecuteRegion host callees adts masks heap handles env test start finish (.values [.ordinary (.lit (.bool false))]) a →
      ExecuteRegion host callees adts masks heap handles env (.loop test body) start finish
        (.values [.ordinary (.lit .unit)]) a
  | loopMore :
      ExecuteRegion host callees adts masks heap handles env test start checked (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees adts masks heap handles env body checked iteration (.values [unused]) b →
      ExecuteRegion host callees adts masks heap handles env (.loop test body) iteration finish result c →
      ExecuteRegion host callees adts masks heap handles env (.loop test body) start finish result (a ++ b ++ c)
  | loopTrap :
      ExecuteRegion host callees adts masks heap handles env test start checked (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees adts masks heap handles env body checked finish (.trap fault) b →
      ExecuteRegion host callees adts masks heap handles env (.loop test body) start finish (.trap fault) (a ++ b)
  | jump :
      ExecuteRegion host callees adts masks heap handles env args start finish (.values values) history →
      ExecuteRegion host callees adts masks heap handles env (.jump label args) start finish
        (.jump label values) history
  | joinVal :
      ExecuteRegion host callees adts masks heap handles env entryBody start finish (.values values) history →
      ExecuteRegion host callees adts masks heap handles env (.join isRec label params jsBody entryBody)
        start finish (.values values) history
  | joinTrap :
      ExecuteRegion host callees adts masks heap handles env entryBody start finish (.trap fault) history →
      ExecuteRegion host callees adts masks heap handles env (.join isRec label params jsBody entryBody)
        start finish (.trap fault) history
  | joinJumpHitNonRec :
      ExecuteRegion host callees adts masks heap handles env entryBody start mid (.jump label values) a →
      params.length = values.length →
      ExecuteRegion host callees adts masks heap handles (params.zip values ++ env) jsBody mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.join false label params jsBody entryBody)
        start finish result (a ++ b)
  | joinJumpHitRec :
      ExecuteRegion host callees adts masks heap handles env entryBody start mid (.jump label values) a →
      params.length = values.length →
      ExecuteRegion host callees adts masks heap handles (params.zip values ++ env)
        (.join true label params jsBody jsBody) mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.join true label params jsBody entryBody)
        start finish result (a ++ b)
  | joinJumpMiss :
      lbl' ≠ label →
      ExecuteRegion host callees adts masks heap handles env entryBody start finish (.jump lbl' values) history →
      ExecuteRegion host callees adts masks heap handles env (.join isRec label params jsBody entryBody)
        start finish (.jump lbl' values) history
  | out :
      ExecuteRegion host callees adts masks heap handles env args start mid (.values values) a →
      callees fn = some (params, body) →
      params.length = values.length →
      handles.lookup family = some handle →
      ExecuteRegion host callees adts masks heap [(family, handle)] (params.zip values) body mid finish result b →
      ExecuteRegion host callees adts masks heap handles env (.out fn family args) start finish result (a ++ b)
  | trap :
      ExecuteRegion host callees adts masks heap handles env (.trap fault) state state (.trap fault) []

  | trapFirst :
      regionFirstOperand code = some operand →
      ExecuteRegion host callees adts masks heap handles env operand start finish (.trap fault) history →
      ExecuteRegion host callees adts masks heap handles env code start finish (.trap fault) history
  | argsTrapRest :
      ExecuteRegion host callees adts masks heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees adts masks heap handles env (.args rest) mid finish (.trap fault) b →
      ExecuteRegion host callees adts masks heap handles env (.args (first :: rest)) start finish (.trap fault) (a ++ b)

/-- Every ordinary operand stored in a NoScan node is location-free. -/
theorem closedRegionOperands_noHeapLocations {family : Ident} {handle : Nat}
    {fields : List RegionOperand} (closed : closedRegionOperands .noscan family handle fields)
    {value : Expr} (member : .ordinary value ∈ fields) : exprLocs value = [] :=
  closed (.ordinary value) member rfl

/-- A regional edge points into the same frame in either mode. -/
theorem closedRegionOperands_sameHandle {mode : RegionMode} {family : Ident} {handle : Nat}
    {fields : List RegionOperand} (closed : closedRegionOperands mode family handle fields)
    {pointer index : Nat} (member : .address pointer index ∈ fields) : pointer = handle :=
  closed (.address pointer index) member

def checkedRegionProjection (adts : List AdtDef) (fns : List FunDef)
    (scopes callees : List (Ident × Ident)) (fn : FunDef) : Option RegionCode :=
  (checkRegionBody adts fns scopes callees fn).map (·.code)

theorem checkedRegionProjection_eq {adts fns scopes callees fn}
    (checked : checkRegionFunction adts fns scopes callees fn = true) :
    checkedRegionProjection adts fns scopes callees fn = projectRegionBody scopes callees fn := by
  cases body : checkRegionBody adts fns scopes callees fn with
  | none => simp [checkRegionFunction, body] at checked
  | some verified =>
    rw [checkRegionBody_projects body]
    simp [checkedRegionProjection, body]

def checkedRegionEntries (adts : List AdtDef) (fns : List FunDef)
    (callees : List (Ident × Ident)) : RegionCallees := fun name => do
  let _ ← callees.lookup name
  let fn ← fns.find? (·.name == name)
  let code ← checkedRegionProjection adts fns [] callees fn
  return (fn.params.map Prod.fst, code)

def ExecutesCheckedRegionFunction {σ : Type} (host : RegionHost σ)
    (adts : List AdtDef) (masks : List AdtGcMaskSpec) (fns : List FunDef) (scopes callees : List (Ident × Ident))
    (fn : FunDef) (heap : Bool) (handles : RegionHandles) (env : RegionEnv)
    (start finish : RegionLive σ) (result : RegionResult) (history : List RegionFrame) : Prop :=
  ∃ code, checkedRegionProjection adts fns scopes callees fn = some code ∧
    ExecuteRegion host (checkedRegionEntries adts fns callees) adts masks heap
      handles env code start finish result history

end CoreSidra
