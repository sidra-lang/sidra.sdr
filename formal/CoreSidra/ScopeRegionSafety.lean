import CoreSidra.ScopeRegionExecution
import CoreSidra.OptSoundness

namespace CoreSidra

/-! The heap evaluator may read a retained slot. A typing derivation
    obtained from the actual certificate instead confines all projected
    addresses to a live handle. -/

def RegionOperandFits (adts : List AdtDef) (handles : RegionHandles) :
    RegionValue → RegionOperand → Prop
  | .ordinary, .ordinary _ => True
  | .regional family, .address handle _ => handles.lookup family = some handle
  | .regional family, .nullary name tag => name = family ∧ regionFields adts family tag = some []
  | _, _ => False

abbrev RegionValuesFit (adts : List AdtDef) (handles : RegionHandles) :=
  RegionPairs (RegionOperandFits adts handles)

def RegionEnvironmentFits (adts : List AdtDef) (handles : RegionHandles)
    (types : RegionBindings) (env : RegionEnv) : Prop :=
  RegionPairs (fun (ty : Ident × RegionValue) (value : Ident × RegionOperand) =>
    ty.1 = value.1 ∧ RegionOperandFits adts handles ty.2 value.2) types env

def RegionResultFits (adts : List AdtDef) (handles : RegionHandles)
    (types : List RegionValue) : RegionResult → Prop
  | .trap _ => True
  | .jump _ values => ∀ v ∈ values, RegionOperandFits adts handles .ordinary v
  | .values values => RegionValuesFit adts handles types values

def LiveRegionHandles (state : RegionLive σ) (handles : RegionHandles) : Prop :=
  ∀ family handle, handles.lookup family = some handle →
    ∃ frame, state.frames handle = some frame ∧ frame.family = family ∧ frame.active = true

structure TypedRegionNode (adts : List AdtDef) (masks : List AdtGcMaskSpec)
    (family : Ident) (handle : Nat) (mode : RegionMode) (node : RegionNode) : Prop where
  familyEq : node.family = family
  modeCertified : certifiedRegionMode adts masks family = some mode
  confined : closedRegionOperands mode family handle node.fields
  layout : ∃ fields, regionFields adts family node.tag = some fields ∧
    RegionValuesFit adts [(family, handle)] (fields.map (typeProvenance family)) node.fields ∧
    RegionPairs (regionFieldLayout mode) fields node.fields

theorem TypedRegionNode.noHeapLocations {adts masks family handle node}
    (typed : TypedRegionNode adts masks family handle .noscan node)
    {value : Expr} (member : .ordinary value ∈ node.fields) : exprLocs value = [] :=
  closedRegionOperands_noHeapLocations typed.confined member

def RegionHeapWellFormed (adts : List AdtDef) (masks : List AdtGcMaskSpec) (state : RegionLive σ) : Prop :=
  ∀ handle frame, state.frames handle = some frame →
    handle < state.nextHandle ∧
      ∀ node ∈ frame.nodes, ∃ mode, TypedRegionNode adts masks frame.family handle mode node

private theorem pairs_append {rel : α → β → Prop} {a b : List α} {x y : List β}
    (first : RegionPairs rel a x) (rest : RegionPairs rel b y) :
    RegionPairs rel (a ++ b) (x ++ y) := by
  induction first with
  | nil => exact rest
  | cons head _ ih => exact .cons head ih

private theorem pairs_map {rel : α → β → Prop} {other : α → β → Prop} {a : List α} {b : List β}
    (values : RegionPairs rel a b) (compatible : ∀ x y, rel x y → other x y) :
    RegionPairs other a b := by
  induction values with
  | nil => exact .nil
  | cons head _ ih => exact .cons (compatible _ _ head) ih

private theorem fit_lookup {adts handles types env name value}
    (fit : RegionEnvironmentFits adts handles types env)
    (found : env.lookup name = some value) :
    RegionOperandFits adts handles (environmentValue types name) value := by
  unfold RegionEnvironmentFits at fit
  induction fit with
  | nil => simp at found
  | @cons current currentValue _ _ ok _ ih =>
    rcases current with ⟨x, ty⟩
    rcases currentValue with ⟨y, old⟩
    rcases ok with ⟨rfl, typed⟩
    by_cases eq : name = x
    · subst name
      simp at found
      simpa [environmentValue, ← found] using typed
    · have different : (name == x) = false := by simp [eq]
      simp only [List.lookup, different] at found
      simpa [environmentValue, List.lookup, different] using ih found

private theorem operand_weaken {adts handles more kind value}
    (extended : ∀ key handle, handles.lookup key = some handle → more.lookup key = some handle)
    (fits : RegionOperandFits adts handles kind value) : RegionOperandFits adts more kind value := by
  cases kind <;> cases value <;> simp_all [RegionOperandFits]

private theorem lookup_underScope {handles : RegionHandles} {family other : Ident} {handle value : Nat}
    (different : other ≠ family) (found : handles.lookup other = some value) :
    ((family, handle) :: handles).lookup other = some value := by
  have ne : (other == family) = false := by simp [different]
  simp [List.lookup, ne, found]

private theorem fit_outsideScope {adts handles family handle types result}
    (fit : RegionResultFits adts ((family, handle) :: handles) types result)
    (confined : .regional family ∉ types) : RegionResultFits adts handles types result := by
  cases result with
  | trap _ => trivial
  | jump _ values =>
    intro v mem
    have h := fit v mem
    cases v <;> exact h
  | values values =>
    unfold RegionResultFits at fit ⊢
    induction fit with
    | nil => exact .nil
    | @cons kind value _ _ head _ ih =>
      have different : kind ≠ .regional family := fun eq => confined (by simp [eq])
      have narrower : RegionOperandFits adts handles kind value := by
        cases kind with
        | ordinary => cases value <;> exact head
        | regional other =>
          cases value with
          | ordinary _ => exact head
          | nullary _ _ => exact head
          | address ptr slot =>
            have neq : (other == family) = false := by
              simp [show other ≠ family from fun eq => different (by rw [eq])]
            simpa [RegionOperandFits, List.lookup, neq] using head
      exact .cons narrower (ih (fun member => confined (List.mem_cons_of_mem _ member)))

theorem verifiedScopeResult_noClosedAddress {masks : List AdtGcMaskSpec} {σ : Type} {adts handles family types values}
    {state : RegionLive σ} {slot : Nat}
    (wf : RegionHeapWellFormed adts masks state) (live : LiveRegionHandles state handles)
    (fit : RegionValuesFit adts ((family, state.nextHandle) :: handles) types values)
    (confined : .regional family ∉ types) : .address state.nextHandle slot ∉ values := by
  have narrowed : RegionValuesFit adts handles types values :=
    fit_outsideScope (result := .values values) fit confined
  clear confined fit
  intro member
  induction narrowed with
  | nil => simp at member
  | @cons kind value _ _ head _ ih =>
    rcases List.mem_cons.mp member with same | rest
    · subst value
      cases kind with
      | ordinary => exact head
      | regional other =>
        obtain ⟨frame, found, _, _⟩ := live other state.nextHandle head
        exact (Nat.lt_irrefl _) (wf _ _ found).1
    · exact ih rest

private theorem typedNode {adts masks family tag handle types fields mode}
    (layout : regionFields adts family tag = some types)
    (certified : certifiedRegionMode adts masks family = some mode)
    (fieldsFit : RegionPairs (regionFieldLayout mode) types fields)
    (fit : RegionValuesFit adts [(family, handle)] (types.map (typeProvenance family)) fields) :
    TypedRegionNode adts masks family handle mode ⟨family, tag, fields⟩ := by
  refine ⟨rfl, certified, ?_, ⟨types, layout, fit, fieldsFit⟩⟩
  clear layout certified
  induction fieldsFit with
  | nil => simp [closedRegionOperands]
  | @cons ty operand tys operands fieldFit _ ih =>
    cases fit with
    | cons head rest =>
      intro field member
      rcases List.mem_cons.mp member with rfl | later
      · cases provenance : typeProvenance family ty with
        | ordinary =>
          cases field with
          | ordinary _ => exact fun noScan => noScanField_noHeapLocations (noScan ▸ fieldFit)
          | nullary _ _ | address _ _ => simp [provenance, RegionOperandFits] at head
        | regional name =>
          cases ty <;> simp_all [typeProvenance]
          split at provenance
          next =>
            cases provenance
            cases field <;> simp_all [RegionOperandFits]
          next => contradiction
      · exact ih rest _ later

private def frameIdentity (frame : RegionFrame) : Ident × Bool := (frame.family, frame.active)

/-- Executing a child may append nodes, but it cannot retire a handle
    issued before that child's entry. -/
def RegionExtends (before after : RegionLive σ) : Prop :=
  before.nextHandle ≤ after.nextHandle ∧
    ∀ h < before.nextHandle, (after.frames h).map frameIdentity = (before.frames h).map frameIdentity

private theorem regionExtends_refl (s : RegionLive σ) : RegionExtends s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem regionExtends_trans {a b c : RegionLive σ}
    (ab : RegionExtends a b) (bc : RegionExtends b c) : RegionExtends a c :=
  ⟨Nat.le_trans ab.1 bc.1, fun h bound =>
    (bc.2 h (Nat.lt_of_lt_of_le bound ab.1)).trans (ab.2 h bound)⟩

private theorem regionExtends_ordinary (state : RegionLive σ) (host : RegionHost σ)
    (env : RegionEnv) (expr : Expr) : RegionExtends state (finishHost host env state expr).2 := by
  unfold finishHost
  split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem regionExtends_allocate {state next : RegionLive σ} {handle node ref}
    (allocated : regionAllocate state handle node = some (ref, next)) : RegionExtends state next := by
  unfold regionAllocate at allocated
  cases found : state.frames handle with
  | none => simp [found] at allocated
  | some frame =>
    simp [found] at allocated
    obtain ⟨_, rfl⟩ := allocated
    refine ⟨Nat.le_refl _, ?_⟩
    intro id _
    by_cases eq : id = handle <;> simp [setRegionFrame, eq, found, frameIdentity]

private theorem regionExtends_scope {start finish : RegionLive σ} {heap : Bool} {family : Ident}
    (body : RegionExtends (regionEnter start family) finish) :
    RegionExtends start (regionRetire finish heap start.nextHandle) := by
  refine ⟨?_, ?_⟩
  · have inc : start.nextHandle + 1 ≤ finish.nextHandle := body.1
    cases heap <;> simpa [regionRetire, regionLeave, setRegionFrame]
      using Nat.le_trans (Nat.le_succ _) inc
  · intro id bound
    have ne := Nat.ne_of_lt bound
    have old := body.2 id (Nat.lt_succ_of_lt bound)
    cases heap <;> simpa [regionRetire, ne, regionLeave, setRegionFrame, regionEnter] using old

theorem executeRegion_extends {σ : Type} {host : RegionHost σ}
    {callees adts masks heap handles env code start finish result history}
    (run : ExecuteRegion host callees adts masks heap handles env code start finish result history) :
    RegionExtends start finish := by
  induction run with
  | atom => exact regionExtends_ordinary _ _ _ _
  | readVar _ | argsNil | trap => exact regionExtends_refl _
  | argsCons _ _ first rest | seq _ _ first rest | bind _ _ first rest
  | yes _ _ first rest | no _ _ first rest | match_ _ _ _ first rest
  | loopTrap _ _ first rest | joinJumpHitNonRec _ _ _ first rest
  | joinJumpHitRec _ _ _ first rest | out _ _ _ _ _ first rest
  | argsTrapRest _ _ first rest => exact regionExtends_trans first rest
  | scope _ body => exact regionExtends_scope body
  | allocate _ _ _ _ _ _ assigned earlier =>
    exact regionExtends_trans earlier (regionExtends_allocate assigned)
  | ordinary _ _ _ earlier => exact regionExtends_trans earlier (regionExtends_ordinary _ _ _ _)
  | nullary _ _ _ earlier | ordinaryConstructor _ _ _ earlier | tag _ _ earlier
  | loopDone _ earlier | jump _ earlier | joinVal _ earlier | joinTrap _ earlier
  | joinJumpMiss _ _ earlier | trapFirst _ _ earlier => exact earlier
  | loopMore _ _ _ test body rest =>
    exact regionExtends_trans (regionExtends_trans test body) rest

private theorem live_preserved {masks : List AdtGcMaskSpec} {adts : List AdtDef} {a b : RegionLive σ} {handles}
    (wf : RegionHeapWellFormed adts masks a) (old : LiveRegionHandles a handles)
    (ext : RegionExtends a b) : LiveRegionHandles b handles := by
  intro family handle found
  obtain ⟨frame, here, label, active⟩ := old family handle found
  have identity := ext.2 handle (wf _ _ here).1
  rw [here] at identity
  cases next : b.frames handle with
  | none => simp [next] at identity
  | some grown =>
    simp [next, frameIdentity] at identity
    exact ⟨grown, rfl, identity.1.trans label, identity.2.trans active⟩

private theorem erase_enter (state : RegionLive σ) (family : Ident) :
    eraseRetired (regionEnter state family) = regionEnter (eraseRetired state) family := by
  unfold eraseRetired regionEnter setRegionFrame
  congr
  funext id
  by_cases eq : id = state.nextHandle <;> simp [eq]

private theorem erase_leave (state : RegionLive σ) (handle : Nat) :
    eraseRetired (regionRetire state true handle) = regionLeave (eraseRetired state) handle := by
  unfold eraseRetired regionRetire regionLeave setRegionFrame
  simp only [ite_true]
  congr
  funext id
  by_cases eq : id = handle
  · subst id
    cases state.frames handle <;> simp
  · simp [eq]

private theorem erase_host (state : RegionLive σ) (host : RegionHost σ) (env : RegionEnv) (e : Expr) :
    finishHost host env (eraseRetired state) e =
      ((finishHost host env state e).1, eraseRetired (finishHost host env state e).2) := by
  have sameStore : (eraseRetired state).ordinary = state.ordinary := rfl
  unfold finishHost
  rw [sameStore]
  rcases host state.ordinary (ordinaryEnv env) e with ⟨result, ordinary⟩
  cases result <;> rfl

private theorem resident_wf {masks : List AdtGcMaskSpec} {adts handles family} {state : RegionLive σ} {value : RegionOperand}
    (wf : RegionHeapWellFormed adts masks state) (available : LiveRegionHandles state handles)
    (fit : RegionOperandFits adts handles (.regional family) value) :
    resident state value = resident (eraseRetired state) value ∧
      ∀ node, resident state value = some node → node.family = family ∧
        ∃ types, regionFields adts family node.tag = some types ∧
          RegionValuesFit adts handles (types.map (typeProvenance family)) node.fields := by
  cases value with
  | ordinary _ => contradiction
  | nullary name tag =>
    obtain ⟨rfl, empty⟩ := fit
    refine ⟨rfl, fun node found => ?_⟩
    simp [resident] at found
    subst node
    exact ⟨rfl, [], empty, .nil⟩
  | address handle slot =>
    obtain ⟨frame, stored, label, live⟩ := available family handle fit
    constructor
    · simp [resident, regionRead, eraseRetired, stored, Option.filter, live]
    · intro node read
      have member : node ∈ frame.nodes :=
        List.mem_of_getElem? (by simpa [resident, regionRead, stored] using read)
      obtain ⟨_, correct, _, _, types, layout, fields, _⟩ := (wf _ _ stored).2 node member
      subst label
      have widened : RegionValuesFit adts handles (types.map (typeProvenance frame.family)) node.fields :=
        pairs_map fields (fun _ _ => operand_weaken (fun key id found => by
          by_cases name : key = frame.family
          · subst key
            simp at found
            exact found ▸ fit
          · have neq : (key == frame.family) = false := by simp [name]
            simp [List.lookup, neq] at found))
      exact ⟨correct, types, layout, widened⟩

private theorem resident_erases {masks : List AdtGcMaskSpec} {adts handles kind} {state : RegionLive σ} {value : RegionOperand}
    (wf : RegionHeapWellFormed adts masks state) (available : LiveRegionHandles state handles)
    (fit : RegionOperandFits adts handles kind value) :
    resident (eraseRetired state) value = resident state value := by
  cases kind with
  | ordinary => cases value with
    | ordinary x => cases x <;> rfl
    | address _ _ | nullary _ _ => contradiction
  | regional _ => exact (resident_wf wf available fit).1.symm

/-- A checked regional operand resolves through a live handle; filtering
    retained heap frames cannot change that lookup. -/
theorem checkedRegionRead_ignoresRetired {masks : List AdtGcMaskSpec} {adts handles family} {state : RegionLive σ}
    {handle slot : Nat} (wf : RegionHeapWellFormed adts masks state)
    (available : LiveRegionHandles state handles)
    (fit : RegionOperandFits adts handles (.regional family) (.address handle slot)) :
    regionRead (eraseRetired state) handle slot = regionRead state handle slot :=
  (resident_wf wf available fit).1.symm

private theorem ordinaryEnv_fit (adts : List AdtDef) (handles : RegionHandles)
    (bindings : List (Ident × Expr)) :
    RegionEnvironmentFits adts handles
      (bindings.map fun (x, _) => (x, .ordinary))
      (bindings.map fun (x, v) => (x, .ordinary v)) := by
  induction bindings with
  | nil => exact .nil
  | cons a _ ih =>
    rcases a with ⟨name, value⟩
    exact .cons ⟨rfl, trivial⟩ ih

private theorem ordinaryMatch (state : RegionLive σ) (pat : Pat) (expr : Expr) :
    matchRegion state pat (.ordinary expr) =
      (matchPat pat expr).map (List.map fun (name, v) => (name, .ordinary v)) := by
  cases pat <;> simp only [matchRegion] <;> try rfl

mutual
private theorem match_refines {masks : List AdtGcMaskSpec} {adts : List AdtDef} {input : RegionInput} (adtsEq : input.adts = adts)
    (state : RegionLive σ) (handles : RegionHandles) (pat : Pat) (type : RegionValue) (value : RegionOperand)
    (wf : RegionHeapWellFormed adts masks state) (live : LiveRegionHandles state handles)
    (fit : RegionOperandFits adts handles type value) :
    matchRegion state pat value = matchRegion (eraseRetired state) pat value ∧
      ∀ types env, regionPattern input type pat = some types →
        matchRegion state pat value = some env → RegionEnvironmentFits adts handles types env := by
  cases type with
  | ordinary =>
    cases value with
    | nullary _ _ | address _ _ => contradiction
    | ordinary expr =>
      rw [ordinaryMatch, ordinaryMatch]
      refine ⟨rfl, fun types env typed matched => ?_⟩
      cases found : matchPat pat expr with
      | none => simp [found] at matched
      | some bindings =>
        simp only [found, Option.map_some, Option.some.injEq] at matched
        subst env
        have names := matchPat_fst_eq_patBoundNames pat found
        have static : types = (patBoundNames pat).map (fun name => (name, RegionValue.ordinary)) := by
          cases pat <;> simpa [regionPattern, patBoundNames] using typed.symm
        subst types
        rw [← names, List.map_map]
        exact ordinaryEnv_fit adts handles bindings
  | regional family =>
    cases pat with
    | wild => simp [regionPattern, matchRegion, RegionEnvironmentFits]; exact .nil
    | var name =>
      refine ⟨by simp [matchRegion], fun types env typed matched => ?_⟩
      have exactly : types = [(name, .regional family)] := by
        simp [regionPattern] at typed
        exact typed.2.symm
      have binds : env = [(name, value)] := by simpa [matchRegion] using matched.symm
      subst types env
      exact .cons ⟨rfl, fit⟩ .nil
    | lit _ | tuple _ =>
      cases value <;> simp_all [RegionOperandFits, matchRegion]
    | ctor name tag children =>
      obtain ⟨same, qualified⟩ := resident_wf wf live fit
      cases observed : resident state value with
      | none =>
        have absent := same.symm.trans observed
        cases value <;> simp_all [RegionOperandFits, matchRegion]
      | some node =>
        have represented := same.symm.trans observed
        obtain ⟨belongs, fields, layout, shaped⟩ := qualified node observed
        by_cases tagMatch : node.family == name && node.tag == tag
        · have q : (node.family == name) = true ∧ (node.tag == tag) = true := by
            simpa only [Bool.and_eq_true] using tagMatch
          have nameEq : node.family = name := eq_of_beq q.1
          have tagEq : node.tag = tag := eq_of_beq q.2
          subst name tag
          have nested := fields_refine adtsEq state handles children (fields.map (typeProvenance family))
            node.fields wf live shaped
          cases value with
          | ordinary _ => contradiction
          | nullary _ _ | address _ _ =>
            constructor
            · simp [matchRegion, observed, represented, nested.1]
            · intro types env typed matched
              have static : regionPatternList input (fields.map (typeProvenance family)) children = some types := by
                simpa [regionPattern, belongs, adtsEq, layout] using typed
              have dynamic : matchRegionFields state children node.fields = some env := by
                simpa [matchRegion, observed] using matched
              exact nested.2 types env static dynamic
        · cases value with
          | ordinary _ => contradiction
          | address _ _ | nullary _ _ =>
            simp [matchRegion, observed, represented, show ¬ (node.family = name ∧ node.tag = tag) by simpa using tagMatch]
termination_by sizeOf pat

private theorem fields_refine {masks : List AdtGcMaskSpec} {adts : List AdtDef} {input : RegionInput} (adtsEq : input.adts = adts)
    (state : RegionLive σ) (handles : RegionHandles) (pats : List Pat)
    (types : List RegionValue) (values : List RegionOperand)
    (wf : RegionHeapWellFormed adts masks state) (live : LiveRegionHandles state handles)
    (fit : RegionValuesFit adts handles types values) :
    matchRegionFields state pats values = matchRegionFields (eraseRetired state) pats values ∧
      ∀ typed env, regionPatternList input types pats = some typed →
        matchRegionFields state pats values = some env → RegionEnvironmentFits adts handles typed env := by
  cases pats with
  | nil =>
    cases fit with
    | nil =>
      simp [regionPatternList, matchRegionFields, RegionEnvironmentFits]
      exact .nil
    | cons _ _ => simp [matchRegionFields]
  | cons pat rest =>
    cases fit with
    | nil => simp [matchRegionFields]
    | @cons ty value types values head tail =>
      have first := match_refines adtsEq state handles pat ty value wf live head
      have restMatch := fields_refine adtsEq state handles rest types values wf live tail
      refine ⟨by simp [matchRegionFields, first.1, restMatch.1], ?_⟩
      intro typed env checked matched
      cases s1 : regionPattern input ty pat with
      | none => simp [regionPatternList, s1] at checked
      | some here =>
        cases s2 : regionPatternList input types rest with
        | none => simp [regionPatternList, s1, s2] at checked
        | some later =>
          cases d1 : matchRegion state pat value with
          | none => simp [matchRegionFields, d1] at matched
          | some headEnv =>
            cases d2 : matchRegionFields state rest values with
            | none => simp [matchRegionFields, d1, d2] at matched
            | some tailEnv =>
              simp [regionPatternList, s1, s2] at checked
              simp [matchRegionFields, d1, d2] at matched
              subst typed env
              exact pairs_append (first.2 _ _ s1 d1) (restMatch.2 _ _ s2 d2)
termination_by sizeOf pats
end

private theorem arms_refine {masks : List AdtGcMaskSpec} {input : RegionInput} {state : RegionLive σ}
    {handles env type values result arms binding body}
    (typed : RegionalArmTyping input (handles.map Prod.fst) env type arms result)
    (wf : RegionHeapWellFormed input.adts masks state) (live : LiveRegionHandles state handles)
    (fit : RegionOperandFits input.adts handles type values)
    (chosen : chooseRegionArm state values arms = some (binding, body)) :
    chooseRegionArm (eraseRetired state) values arms = some (binding, body) ∧
      ∃ bindings, RegionEnvironmentFits input.adts handles bindings binding ∧
        RegionalTyping input (handles.map Prod.fst) (bindings ++ env) body result := by
  cases arms with
  | nil => simp [chooseRegionArm] at chosen
  | cons entry rest =>
    rcases entry with ⟨pat, code⟩
    cases typed with
    | cons known head tail =>
      have matched := match_refines rfl state handles pat type values wf live fit
      cases found : matchRegion state pat values with
      | none =>
        have skipped := matched.1.symm.trans found
        obtain ⟨same, later⟩ := arms_refine tail wf live fit (by simpa [chooseRegionArm, found] using chosen)
        exact ⟨by simp [chooseRegionArm, skipped, same], later⟩
      | some used =>
        have same := matched.1.symm.trans found
        simp [chooseRegionArm, found] at chosen
        obtain ⟨rfl, rfl⟩ := chosen
        exact ⟨by simp [chooseRegionArm, same], _, matched.2 _ _ known found, head⟩
termination_by arms.length


private theorem wf_host {masks : List AdtGcMaskSpec} {adts : List AdtDef} {state : RegionLive σ}
    (wf : RegionHeapWellFormed adts masks state) (host : RegionHost σ) (env : RegionEnv) (e : Expr) :
    RegionHeapWellFormed adts masks (finishHost host env state e).2 := by
  unfold finishHost
  split <;> exact wf

private theorem enter_wf {masks : List AdtGcMaskSpec} {adts} {state : RegionLive σ} (wf : RegionHeapWellFormed adts masks state) (family : Ident) :
    RegionHeapWellFormed adts masks (regionEnter state family) := by
  intro id frame found
  by_cases eq : id = state.nextHandle
  · subst id
    simp [regionEnter, setRegionFrame] at found
    subst frame
    exact ⟨Nat.lt_succ_self _, by simp⟩
  · have old : state.frames id = some frame := by simpa [regionEnter, setRegionFrame, eq] using found
    exact ⟨Nat.lt_succ_of_lt (wf _ _ old).1, (wf _ _ old).2⟩

private theorem enter_handles {masks : List AdtGcMaskSpec} {adts : List AdtDef} {state : RegionLive σ} {handles}
    (wf : RegionHeapWellFormed adts masks state) (live : LiveRegionHandles state handles) (family : Ident) :
    LiveRegionHandles (regionEnter state family) ((family, state.nextHandle) :: handles) := by
  intro key id found
  by_cases same : key = family
  · subst key
    simp at found
    subst id
    exact ⟨⟨family, [], true⟩, by simp [regionEnter, setRegionFrame], rfl, rfl⟩
  · have different : (key == family) = false := by simp [same]
    simp [List.lookup, different] at found
    obtain ⟨old, member, name, active⟩ := live _ _ found
    have fresh := Nat.ne_of_lt (wf _ _ member).1
    exact ⟨old, by simp [regionEnter, setRegionFrame, fresh, member], name, active⟩

private theorem retire_wf {masks : List AdtGcMaskSpec} {adts : List AdtDef} {state : RegionLive σ}
    (wf : RegionHeapWellFormed adts masks state) (handle : Nat) :
    RegionHeapWellFormed adts masks (regionRetire state true handle) := by
  intro id frame found
  by_cases eq : id = handle
  · subst id
    cases old : state.frames handle with
    | none => simp [regionRetire, setRegionFrame, old] at found
    | some saved =>
      simp [regionRetire, setRegionFrame, old] at found
      subst frame
      exact ⟨(wf _ _ old).1, (wf _ _ old).2⟩
  · apply wf id frame
    simpa [regionRetire, setRegionFrame, eq] using found

private theorem allocation_correct {masks : List AdtGcMaskSpec} {adts : List AdtDef} {state finish : RegionLive σ} {handle : Nat}
    {node : RegionNode} {ref : RegionOperand} {family : Ident} {frame : RegionFrame}
    (wf : RegionHeapWellFormed adts masks state) (stored : state.frames handle = some frame)
    (active : frame.active = true) (label : frame.family = family)
    {mode : RegionMode} (allowed : TypedRegionNode adts masks family handle mode node)
    (alloc : regionAllocate state handle node = some (ref, finish)) :
    RegionHeapWellFormed adts masks finish ∧ regionAllocate (eraseRetired state) handle node =
      some (ref, eraseRetired finish) ∧ ref = .address handle frame.nodes.length := by
  simp [regionAllocate, stored] at alloc
  obtain ⟨rfl, rfl⟩ := alloc
  refine ⟨?_, ?_, rfl⟩
  · intro id block found
    by_cases eq : id = handle
    · subst id
      simp [setRegionFrame] at found
      subst block
      refine ⟨(wf _ _ stored).1, ?_⟩
      intro v member
      rcases List.mem_append.mp member with old | added
      · exact (wf _ _ stored).2 _ old
      · simp at added
        subst v
        exact ⟨mode, by simpa only [label] using allowed⟩
    · exact wf _ _ (by simpa [setRegionFrame, eq] using found)
  · simp [regionAllocate, eraseRetired, Option.filter, active, stored, setRegionFrame]
    congr
    funext id
    by_cases eq : id = handle <;> simp [eq]

private theorem narrowOperand {adts family h operand} {handles : RegionHandles} {kind : RegionValue}
    (found : handles.lookup family = some h)
    (localKind : ∀ other, kind = .regional other → other = family)
    (fit : RegionOperandFits adts handles kind operand) :
    RegionOperandFits adts [(family, h)] kind operand := by
  cases kind with
  | ordinary => cases operand <;> exact fit
  | regional other =>
    have same := localKind other rfl
    subst other
    cases operand <;> simp_all [RegionOperandFits]

private theorem constructorKind {family other : Ident} {ty : Ty}
    (kind : typeProvenance family ty = .regional other) : other = family := by
  cases ty <;> simp [typeProvenance] at kind
  split at kind <;> simp_all

private theorem narrowedToFamily {adts family h fields} {handles : RegionHandles} {types : List Ty}
    (found : handles.lookup family = some h)
    (fit : RegionValuesFit adts handles (types.map (typeProvenance family)) fields) :
    RegionValuesFit adts [(family, h)] (types.map (typeProvenance family)) fields := by
  induction types generalizing fields with
  | nil => cases fit; exact .nil
  | cons ty types ih =>
    cases fit with
    | cons first rest => exact .cons (narrowOperand found (fun _ => constructorKind) first) (ih rest)

private theorem fits_host_result (adts : List AdtDef) (handles : RegionHandles)
    (host : RegionHost σ) (env : RegionEnv) (state : RegionLive σ) (expr : Expr) :
    RegionResultFits adts handles [.ordinary] (finishHost host env state expr).1 := by
  unfold finishHost
  split
  · exact .cons trivial .nil
  · trivial

private theorem typedFirst {input active kinds code types first}
    (typed : RegionalTyping input active kinds code types)
    (chosen : regionFirstOperand code = some first) :
    ∃ checked, RegionalTyping input active kinds first checked := by
  cases typed <;> simp [regionFirstOperand] at chosen <;> subst first <;> exact ⟨_, by assumption⟩

private theorem lookup_region_iff {handles : RegionHandles} {family : Ident} :
    (handles.lookup family).isSome = true ↔ family ∈ handles.map Prod.fst := by
  induction handles with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨key, handle⟩
    by_cases same : family = key
    · subst family
      simp
    · have neq : (family == key) = false := by simp [same]
      simp [List.lookup, neq, same, ih]

private theorem lookup_must_exist {handles : RegionHandles} {family : Ident}
    (member : family ∈ handles.map Prod.fst) : ∃ handle, handles.lookup family = some handle :=
  Option.isSome_iff_exists.mp (lookup_region_iff.mpr member)

private theorem lookup_member {handles : RegionHandles} {family handle}
    (found : handles.lookup family = some handle) : family ∈ handles.map Prod.fst :=
  lookup_region_iff.mp (by simp [found])

private theorem parameterKind {family other : Ident} {param : Ident × Ty}
    (kind : paramProvenance family param = .regional other) : other = family := by
  unfold paramProvenance at kind
  split at kind
  · cases kind
  · exact constructorKind kind

private theorem onlyFamilyArgs {adts handles family h params vals}
    (known : handles.lookup family = some h)
    (fit : RegionValuesFit adts handles ((params : List (Ident × Ty)).map (paramProvenance family)) vals) :
    RegionEnvironmentFits adts [(family, h)]
      (params.map fun param => (param.1, paramProvenance family param)) ((params.map Prod.fst).zip vals) := by
  induction params generalizing vals with
  | nil => cases fit; exact .nil
  | cons param params ih =>
    cases fit with
    | cons head tail =>
      exact .cons ⟨rfl, narrowOperand known (fun _ => parameterKind) head⟩ (ih tail)

private theorem ordinaryValues_fit {adts handles types values}
    (plain : ordinaryValues types = true)
    (fit : RegionValuesFit adts handles types values) :
    ∀ v ∈ values, RegionOperandFits adts handles .ordinary v := by
  induction fit with
  | nil => intro v mem; cases mem
  | @cons ty val tys vals head _ ih =>
    simp only [ordinaryValues, List.all_cons, Bool.and_eq_true, beq_iff_eq] at plain
    obtain ⟨rfl, rest⟩ := plain
    intro v mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact head
    · exact ih rest v later

private theorem ordinaryJoinParams_fit {adts handles} {ps : List Ident} {vs : List RegionOperand}
    (hlen : ps.length = vs.length)
    (ordinary : ∀ v ∈ vs, RegionOperandFits adts handles .ordinary v) :
    RegionEnvironmentFits adts handles (ps.map fun x => (x, RegionValue.ordinary)) (ps.zip vs) := by
  induction ps generalizing vs with
  | nil => cases vs <;> exact .nil
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      exact .cons ⟨rfl, ordinary v (by simp)⟩
        (ih (by simpa using hlen) (fun w mem => ordinary w (List.mem_cons_of_mem _ mem)))

private theorem environmentValue_append_congr {prefixEnv env1 env2 : RegionBindings}
    (same : ∀ x, environmentValue env1 x = environmentValue env2 x) :
    ∀ x, environmentValue (prefixEnv ++ env1) x = environmentValue (prefixEnv ++ env2) x := by
  intro x
  induction prefixEnv with
  | nil => exact same x
  | cons entry rest ih =>
    rcases entry with ⟨k, v⟩
    by_cases eq : x = k
    · subst x
      simp [environmentValue]
    · have neq : (x == k) = false := by simp [eq]
      simpa [environmentValue, List.lookup, neq] using ih

private theorem environmentValue_append_ordinary (ps : List Ident) (env : RegionBindings) (x : Ident) :
    environmentValue (ps.map (fun n => (n, RegionValue.ordinary)) ++ env) x =
      if x ∈ ps then .ordinary else environmentValue env x := by
  induction ps with
  | nil => simp [environmentValue]
  | cons p ps ih =>
    by_cases eq : x = p
    · subst x
      simp [environmentValue]
    · have neq : (x == p) = false := by simp [eq]
      simpa [environmentValue, List.lookup, neq, eq] using ih

private theorem environmentValue_dupPrefix (ps : List Ident) (env : RegionBindings) (x : Ident) :
    environmentValue (ps.map (fun n => (n, RegionValue.ordinary)) ++
      (ps.map (fun n => (n, RegionValue.ordinary)) ++ env)) x =
    environmentValue (ps.map (fun n => (n, RegionValue.ordinary)) ++ env) x := by
  rw [environmentValue_append_ordinary, environmentValue_append_ordinary]
  split <;> rfl

mutual
private theorem regionalTyping_env_congr {input active env1 env2 code types}
    (typed : RegionalTyping input active env1 code types)
    (same : ∀ x, environmentValue env1 x = environmentValue env2 x) :
    RegionalTyping input active env2 code types := by
  cases typed with
  | atom h =>
    apply RegionalTyping.atom
    rw [← capturesRegion_congr same]
    exact h
  | readVar =>
    rw [same]
    exact .readVar
  | argsNil => exact .argsNil
  | argsCons a b => exact .argsCons (regionalTyping_env_congr a same) (regionalTyping_env_congr b same)
  | seq a b => exact .seq (regionalTyping_env_congr a same) (regionalTyping_env_congr b same)
  | bind init good body =>
    exact .bind (regionalTyping_env_congr init same) good
      (regionalTyping_env_congr body (environmentValue_append_congr (prefixEnv := [(_, _)]) same))
  | scope fresh closed body confined =>
    exact .scope fresh closed (regionalTyping_env_congr body same) confined
  | regionalCtor mem closed layout args =>
    exact .regionalCtor mem closed layout (regionalTyping_env_congr args same)
  | ordinaryCtor mem args plain =>
    exact .ordinaryCtor mem (regionalTyping_env_congr args same) plain
  | ordinary args plain =>
    exact .ordinary (regionalTyping_env_congr args same) plain
  | tag e => exact .tag (regionalTyping_env_congr e same)
  | branch c y n =>
    exact .branch (regionalTyping_env_congr c same) (regionalTyping_env_congr y same)
      (regionalTyping_env_congr n same)
  | match_ s arms =>
    exact .match_ (regionalTyping_env_congr s same) (regionalArmTyping_env_congr arms same)
  | loop t b =>
    exact .loop (regionalTyping_env_congr t same) (regionalTyping_env_congr b same)
  | join js entry =>
    exact .join
      (regionalTyping_env_congr js (environmentValue_append_congr same))
      (regionalTyping_env_congr entry same)
  | jump args plain =>
    exact .jump (regionalTyping_env_congr args same) plain
  | out mem callee found args =>
    exact .out mem callee found (regionalTyping_env_congr args same)
  | trap => exact .trap

private theorem regionalArmTyping_env_congr {input active env1 env2 val arms types}
    (typed : RegionalArmTyping input active env1 val arms types)
    (same : ∀ x, environmentValue env1 x = environmentValue env2 x) :
    RegionalArmTyping input active env2 val arms types := by
  cases typed with
  | nil => exact .nil
  | cons pat body rest =>
    exact .cons pat
      (regionalTyping_env_congr body (environmentValue_append_congr same))
      (regionalArmTyping_env_congr rest same)
end

private theorem checkedEntryTyping {input : RegionInput} {name family params body fn}
    (callee : input.callees.lookup name = some family)
    (found : input.functions.find? (·.name == name) = some fn)
    (entry : checkedRegionEntries input.adts input.functions input.callees name = some (params, body)) :
    params = fn.params.map Prod.fst ∧
      RegionalTyping (functionRegionInput input.adts input.functions [] input.callees fn) [family]
        (fn.params.map fun param => (param.1, paramProvenance family param))
        body [typeProvenance family fn.retTy] := by
  have named : fn.name = name := by simpa using List.find?_some found
  unfold checkedRegionEntries checkedRegionProjection at entry
  simp only [callee, found, Bind.bind, Option.bind] at entry
  cases checked : checkRegionBody input.adts input.functions [] input.callees fn with
  | none => simp [checked] at entry
  | some artifact =>
    simp [checked] at entry
    rcases entry with ⟨rfl, rfl⟩
    have lookup : (functionRegionInput input.adts input.functions [] input.callees fn).callees.lookup fn.name =
        some family := by simpa [functionRegionInput, named] using callee
    exact ⟨rfl, by simpa [functionRegionBindings_forCallee lookup, functionRegionResult, lookup] using artifact.typed⟩

/-- Replaying a heap execution after erasing retired frames is justified
    by the provenance derivation. The proof also checks every allocation's
    payload and maintains that the resulting values fit the live handles. -/
theorem typedRegionExecution_simulates {masks : List AdtGcMaskSpec} {σ : Type} {host : RegionHost σ} {adts fns callees}
    {handles env code start finish result history}
    (run : ExecuteRegion host (checkedRegionEntries adts fns callees) adts masks true
      handles env code start finish result history)
    {input : RegionInput} {kinds : RegionBindings} {types : List RegionValue}
    (typed : RegionalTyping input (handles.map Prod.fst) kinds code types)
    (usesAdts : input.adts = adts) (usesFns : input.functions = fns) (usesCallees : input.callees = callees)
    (envFit : RegionEnvironmentFits adts handles kinds env)
    (wf : RegionHeapWellFormed adts masks start) (live : LiveRegionHandles start handles) :
    RegionHeapWellFormed adts masks finish ∧ RegionResultFits adts handles types result ∧
      ExecuteRegion host (checkedRegionEntries adts fns callees) adts masks false
        handles env code (eraseRetired start) (eraseRetired finish) result [] := by
  induction run generalizing input kinds types with
  | @atom handles env e state =>
    cases typed
    refine ⟨wf_host wf host env e, fits_host_result adts handles host env state e, ?_⟩
    have erased := erase_host state host env e
    simpa only [erased] using (ExecuteRegion.atom (host := host) (handles := handles)
      (env := env) (e := e) (state := eraseRetired state))
  | readVar found =>
    cases typed
    exact ⟨wf, .cons (fit_lookup envFit found) .nil, .readVar found⟩
  | argsNil =>
    cases typed
    exact ⟨wf, .nil, .argsNil⟩
  | argsCons first rest ih1 ih2 =>
    cases typed with
    | argsCons ta tb =>
      obtain ⟨w1, va, fa⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, vb, fb⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends first))
      cases va with
      | cons fit _ => exact ⟨w2, .cons fit vb, .argsCons fa fb⟩
  | seq first rest ih1 ih2 =>
    cases typed with
    | seq ta tb =>
      obtain ⟨w1, _, fa⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, vb, fb⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends first))
      exact ⟨w2, vb, .seq fa fb⟩
  | bind init body ih1 ih2 =>
    cases typed with
    | bind ta _ tb =>
      obtain ⟨w1, va, fa⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      cases va with
      | cons fit _ =>
        obtain ⟨w2, vb, fb⟩ := ih2 tb usesAdts usesFns usesCallees
          (.cons ⟨rfl, fit⟩ envFit) w1 (live_preserved wf live (executeRegion_extends init))
        exact ⟨w2, vb, .bind fa fb⟩
  | @scope family handles env body start finish result history run ih =>
    cases typed with
    | scope fresh _ checkedBody confined =>
      have inside : RegionEnvironmentFits adts ((family, start.nextHandle) :: handles) kinds env :=
        pairs_map envFit (fun ta va f => ⟨f.1, operand_weaken (fun key id found =>
          lookup_underScope (fun eq => fresh (eq ▸ lookup_member found)) found) f.2⟩)
      obtain ⟨w1, fits, frameRun⟩ := ih checkedBody usesAdts usesFns usesCallees inside
        (enter_wf wf family) (enter_handles wf live family)
      refine ⟨retire_wf w1 start.nextHandle, fit_outsideScope fits confined, ?_⟩
      rw [erase_leave]
      apply ExecuteRegion.scope (history := [])
      have sameNext : (eraseRetired start).nextHandle = start.nextHandle := rfl
      rw [sameNext, ← erase_enter]
      exact frameRun
  | allocate checkedArgs handle nonempty layout certified shape allocated ih =>
    cases typed with
    | ordinaryCtor absent _ _ =>
      exact False.elim (absent (lookup_member handle))
    | regionalCtor _ _ typedLayout args =>
      obtain ⟨w1, fields, lowerArgs⟩ := ih args usesAdts usesFns usesCallees envFit wf live
      rw [usesAdts] at typedLayout
      have both := Option.some.inj (typedLayout.symm.trans layout)
      cases both
      have narrow := narrowedToFamily handle fields
      have allowed := typedNode layout certified shape narrow
      obtain ⟨frame, stored, label, active⟩ := live_preserved wf live
        (executeRegion_extends checkedArgs) _ _ handle
      obtain ⟨w2, placed, rfl⟩ := allocation_correct w1 stored active label allowed allocated
      exact ⟨w2, .cons handle .nil, .allocate lowerArgs handle nonempty layout certified shape placed⟩
  | nullary _ handle layout ih =>
    cases typed with
    | ordinaryCtor absent _ _ => exact False.elim (absent (lookup_member handle))
    | regionalCtor _ _ _ args =>
      obtain ⟨w1, _, lower⟩ := ih args usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, .cons ⟨rfl, layout⟩ .nil, .nullary lower handle layout⟩
  | ordinaryConstructor _ missing plain ih =>
    cases typed with
    | regionalCtor member _ _ _ =>
      obtain ⟨_, someHandle⟩ := lookup_must_exist member
      simp [missing] at someHandle
    | ordinaryCtor _ args _ =>
      obtain ⟨w1, _, lower⟩ := ih args usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, .cons trivial .nil, .ordinaryConstructor lower missing plain⟩
  | @ordinary handles env args start mid values history actual evaluated operator evaluatedArgs plain ready ih =>
    cases typed with
    | ordinary args _ =>
      obtain ⟨w1, _, lower⟩ := ih args usesAdts usesFns usesCallees envFit wf live
      refine ⟨wf_host w1 host [] evaluated, fits_host_result adts handles host [] mid evaluated, ?_⟩
      have erased := erase_host mid host [] evaluated
      simpa only [erased] using ExecuteRegion.ordinary lower plain ready
  | @tag handles env expr start finish value history tagNode read node ih =>
    cases typed with
    | tag arg =>
      obtain ⟨w1, val, lowered⟩ := ih arg usesAdts usesFns usesCallees envFit wf live
      cases val with
      | cons fits _ =>
        exact ⟨w1, .cons trivial .nil, .tag lowered
          ((resident_erases w1 (live_preserved wf live (executeRegion_extends read)) fits).trans node)⟩
  | yes test branch ih1 ih2 =>
    cases typed with
    | branch ta tb _ =>
      obtain ⟨w1, _, first⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, fits, rest⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends test))
      exact ⟨w2, fits, .yes first rest⟩
  | no test branch ih1 ih2 =>
    cases typed with
    | branch ta _ tb =>
      obtain ⟨w1, _, first⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, fits, rest⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends test))
      exact ⟨w2, fits, .no first rest⟩
  | match_ read chosen body ih1 ih2 =>
    cases typed with
    | match_ inspected arms =>
      obtain ⟨w1, value, tested⟩ := ih1 inspected usesAdts usesFns usesCallees envFit wf live
      cases value with
      | cons fit _ =>
        have living := live_preserved wf live (executeRegion_extends read)
        have wf' : RegionHeapWellFormed input.adts masks _ := usesAdts.symm ▸ w1
        have fit' : RegionOperandFits input.adts _ _ _ := usesAdts.symm ▸ fit
        obtain ⟨selected, _, bound, checkedBody⟩ := arms_refine arms wf' living fit' chosen
        have bindings : RegionEnvironmentFits adts _ _ _ := usesAdts ▸ bound
        obtain ⟨w2, value, branch⟩ := ih2 checkedBody usesAdts usesFns usesCallees
          (pairs_append bindings envFit) w1 living
        exact ⟨w2, value, .match_ tested selected branch⟩
  | loopDone _ ih =>
    cases typed with
    | loop test _ =>
      obtain ⟨w1, _, first⟩ := ih test usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, .cons trivial .nil, .loopDone first⟩
  | loopMore test body rest ih1 ih2 ih3 =>
    cases typed with
    | loop ta tb =>
      have original := RegionalTyping.loop ta tb
      obtain ⟨w1, _, t⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      have afterTest := live_preserved wf live (executeRegion_extends test)
      obtain ⟨w2, _, b⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1 afterTest
      have afterBody := live_preserved w1 afterTest (executeRegion_extends body)
      obtain ⟨w3, value, c⟩ := ih3 original usesAdts usesFns usesCallees envFit w2 afterBody
      exact ⟨w3, value, .loopMore t b c⟩
  | loopTrap test body ih1 ih2 =>
    cases typed with
    | loop ta tb =>
      obtain ⟨w1, _, t⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, _, b⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends test))
      exact ⟨w2, trivial, .loopTrap t b⟩
  | jump args ih =>
    cases typed with
    | jump ta plain =>
      obtain ⟨w1, fits, lowered⟩ := ih ta usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, ordinaryValues_fit plain fits, .jump lowered⟩
  | joinVal entry ih =>
    cases typed with
    | join _ te =>
      obtain ⟨w1, fits, lowered⟩ := ih te usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, fits, .joinVal lowered⟩
  | joinTrap entry ih =>
    cases typed with
    | join _ te =>
      obtain ⟨w1, _, lowered⟩ := ih te usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, trivial, .joinTrap lowered⟩
  | joinJumpHitNonRec entry hlen js ih1 ih2 =>
    cases typed with
    | join tj te =>
      obtain ⟨w1, fits, lowerEntry⟩ := ih1 te usesAdts usesFns usesCallees envFit wf live
      have psFit := ordinaryJoinParams_fit hlen fits
      obtain ⟨w2, fits2, lowerJs⟩ := ih2 tj usesAdts usesFns usesCallees
        (pairs_append psFit envFit) w1 (live_preserved wf live (executeRegion_extends entry))
      exact ⟨w2, fits2, .joinJumpHitNonRec lowerEntry hlen lowerJs⟩
  | joinJumpHitRec entry hlen recRun ih1 ih2 =>
    cases typed with
    | join tj te =>
      obtain ⟨w1, fits, lowerEntry⟩ := ih1 te usesAdts usesFns usesCallees envFit wf live
      have psFit := ordinaryJoinParams_fit hlen fits
      have tjDup : RegionalTyping input _ (_ ++ (_ ++ kinds)) _ types :=
        regionalTyping_env_congr tj (fun x => (environmentValue_dupPrefix _ kinds x).symm)
      obtain ⟨w2, fits2, lowerRec⟩ := ih2 (.join tjDup tj) usesAdts usesFns usesCallees
        (pairs_append psFit envFit) w1 (live_preserved wf live (executeRegion_extends entry))
      exact ⟨w2, fits2, .joinJumpHitRec lowerEntry hlen lowerRec⟩
  | joinJumpMiss neq entry ih =>
    cases typed with
    | join _ te =>
      obtain ⟨w1, fits, lowered⟩ := ih te usesAdts usesFns usesCallees envFit wf live
      exact ⟨w1, fits, .joinJumpMiss neq lowered⟩
  | @out hs env arg start mid vals before name params code family generation finish returned after
      args entry arity handle called ih1 ih2 =>
    cases typed with
    | out _ callee declared checkedArgs =>
      obtain ⟨w1, fits, first⟩ := ih1 checkedArgs usesAdts usesFns usesCallees envFit wf live
      have entry' : checkedRegionEntries input.adts input.functions input.callees name = some (params, code) := by
        simpa only [usesAdts, usesFns, usesCallees] using entry
      obtain ⟨rfl, calleeCode⟩ := checkedEntryTyping callee declared entry'
      have bound := onlyFamilyArgs handle fits
      have later := live_preserved wf live (executeRegion_extends args)
      have oneHandle : LiveRegionHandles mid [(family, generation)] := by
        intro ty id loaded
        obtain ⟨eq, index⟩ : family = ty ∧ generation = id := by
          by_cases same : ty = family
          · subst ty; simp at loaded; exact ⟨rfl, loaded⟩
          · have no : (ty == family) = false := by simp [same]
            simp [List.lookup, no] at loaded
        subst ty id
        exact later _ _ handle
      rw [usesAdts, usesFns, usesCallees] at calleeCode
      obtain ⟨w2, result, inside⟩ := ih2 calleeCode rfl rfl rfl bound w1 oneHandle
      have widen : ∀ key id, ([(family, generation)] : RegionHandles).lookup key = some id →
          hs.lookup key = some id := by
        intro key id got
        by_cases equal : key = family
        · subst key
          simp at got
          exact got ▸ handle
        · have no : (key == family) = false := by simp [equal]
          simp [List.lookup, no] at got
      have widenResult : ∀ types, RegionResultFits adts [(family, generation)] types returned →
          RegionResultFits adts hs types returned := by
        cases returned with
        | trap _ => intros; trivial
        | jump _ values =>
          intro _ fits v mem
          have h := fits v mem
          cases v <;> exact h
        | values _ =>
          intro types fits
          exact pairs_map fits (fun _ _ => operand_weaken widen)
      have widened := widenResult _ result
      exact ⟨w2, widened, .out first entry arity handle inside⟩
  | trap =>
    cases typed
    exact ⟨wf, trivial, .trap⟩
  | trapFirst chosen _ ih =>
    obtain ⟨_, child⟩ := typedFirst typed chosen
    obtain ⟨w1, _, stopped⟩ := ih child usesAdts usesFns usesCallees envFit wf live
    exact ⟨w1, trivial, .trapFirst chosen stopped⟩
  | argsTrapRest first rest ih1 ih2 =>
    cases typed with
    | argsCons ta tb =>
      obtain ⟨w1, _, a⟩ := ih1 ta usesAdts usesFns usesCallees envFit wf live
      obtain ⟨w2, _, b⟩ := ih2 tb usesAdts usesFns usesCallees envFit w1
        (live_preserved wf live (executeRegion_extends first))
      exact ⟨w2, trivial, .argsTrapRest a b⟩

/-- Certificate acceptance supplies the provenance derivation for this Core
    projection. The comparison retains the ordinary store and return value,
    erasing only the inactive frames from the reference execution. -/
theorem checkedRegionExecution_simulates {masks : List AdtGcMaskSpec} {σ : Type} {host : RegionHost σ}
    {adts fns scopes callees fn handles env code start finish result history}
    (accepted : checkRegionFunction adts fns scopes callees fn = true)
    (projected : projectRegionBody scopes callees fn = some code)
    (heapRun : ExecuteRegion host (checkedRegionEntries adts fns callees) adts masks true
      handles env code start finish result history)
    (handleFamilies : handles.map Prod.fst = (callees.lookup fn.name).toList)
    (fit : RegionEnvironmentFits adts handles
      (functionRegionBindings (functionRegionInput adts fns scopes callees fn) fn) env)
    (wf : RegionHeapWellFormed adts masks start) (live : LiveRegionHandles start handles) :
    RegionHeapWellFormed adts masks finish ∧
    ExecutesCheckedRegionFunction host adts masks fns scopes callees fn false
      handles env (eraseRetired start) (eraseRetired finish) result [] := by
  cases inferred : checkRegionBody adts fns scopes callees fn with
  | none => simp [checkRegionFunction, inferred] at accepted
  | some verified =>
    have equal := Option.some.inj ((checkRegionBody_projects inferred).symm.trans projected)
    have checked : checkedRegionProjection adts fns scopes callees fn = some code := by
      rw [checkedRegionProjection_eq accepted, projected]
    have typing : RegionalTyping (functionRegionInput adts fns scopes callees fn)
        (handles.map Prod.fst)
        (functionRegionBindings (functionRegionInput adts fns scopes callees fn) fn)
        code [functionRegionResult (functionRegionInput adts fns scopes callees fn) fn] :=
      by rw [handleFamilies, ← equal]; exact verified.typed
    obtain ⟨final, _, replayed⟩ := typedRegionExecution_simulates heapRun typing rfl rfl rfl fit wf live
    exact ⟨final, code, checked, replayed⟩

end CoreSidra
