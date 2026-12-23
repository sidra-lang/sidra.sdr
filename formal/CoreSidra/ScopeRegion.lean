import CoreSidra.ContainerExecution
import CoreSidra.Checker

namespace CoreSidra

inductive RegionCertificate where
  | scope (fn binding family : Ident) (layout : RegionLayout)
  | callee (fn family : Ident) (layout : RegionLayout)
  deriving Repr

/-- A region's mode is the one recomputed by the LP64 layout checker. -/
def certifiedRegionMode (adts : List AdtDef) (masks : List AdtGcMaskSpec)
    (family : Ident) : Option RegionMode :=
  (abiExpectedRegionLayout adts masks family).map (·.mode)

theorem checkRegionLayout_certifiesMode {adts masks family layout}
    (checked : checkRegionLayout adts masks family layout = true) :
    certifiedRegionMode adts masks family = some layout.mode := by
  simp [certifiedRegionMode, checkRegionLayout_exact checked]

/-- Direct recursive fields are region edges. Every other field is
    checked as ordinary and may refer to a GC heap object. -/
def closedRegionFamily (adts : List AdtDef) (family : Ident) : Bool :=
  match adts.find? (·.name == family) with
  | some defn => defn.variants.any (fun variant => variant.fields.contains (.adt family))
  | none => false

inductive RegionValue where
  | ordinary
  | regional (family : Ident)
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

abbrev RegionBindings := List (Ident × RegionValue)

def typeProvenance (family : Ident) : Ty → RegionValue
  | .adt name => if name = family then .regional family else .ordinary
  | _ => .ordinary

private def isGlobalBinding (name : Ident) : Bool := name.startsWith "__glob$"

/-- The Core exporter passes referenced globals as ordinary heap values,
    even to a specialized callee whose result belongs to the same family. -/
def paramProvenance (family : Ident) (param : Ident × Ty) : RegionValue :=
  if isGlobalBinding param.1 then .ordinary else typeProvenance family param.2

private def parameterBindings (family : Option Ident) (params : List (Ident × Ty)) : RegionBindings :=
  params.map fun param => (param.1, (family.map (fun name => paramProvenance name param)).getD .ordinary)

def regionFields (adts : List AdtDef) (family : Ident) (tag : Nat) : Option (List Ty) := do
  let defn ← adts.find? (·.name == family)
  let variant ← defn.variants.find? (·.tag == tag)
  return variant.fields

structure RegionInput where
  adts : List AdtDef
  functions : List FunDef
  scopes : List (Ident × Ident)
  callees : List (Ident × Ident)
  declarations : List Ident

private def binder (input : RegionInput) (name : Ident) (value : RegionValue) : Bool :=
  match value with
  | .ordinary => true
  | .regional _ => input.declarations.count name == 1

mutual
def regionPattern (input : RegionInput) (value : RegionValue) (pat : Pat) :
    Option RegionBindings :=
    match value, pat with
    | .ordinary, _ => some ((patBoundNames pat).map (fun x => (x, .ordinary)))
    | .regional _, .wild => some []
    | .regional family, .var name =>
      if binder input name value then some [(name, .regional family)] else none
    | .regional family, .ctor adt tag children => do
      if adt != family then none else
        let fields ← regionFields input.adts adt tag
        regionPatternList input (fields.map (typeProvenance family)) children
    | _, _ => none
termination_by sizeOf pat

def regionPatternList (input : RegionInput) :
    List RegionValue → List Pat → Option RegionBindings
  | [], [] => some []
  | value :: values, pat :: pats => do
    let here ← regionPattern input value pat
    let rest ← regionPatternList input values pats
    return here ++ rest
  | _, _ => none
termination_by _ pats => sizeOf pats
end

def environmentValue (env : RegionBindings) (name : Ident) : RegionValue :=
  (env.lookup name).getD .ordinary

private def capturesRegion (env : RegionBindings) (names : List Ident) : Bool :=
  names.any (fun x => environmentValue env x != .ordinary)

theorem capturesRegion_congr {env1 env2 : RegionBindings}
    (same : ∀ x, environmentValue env1 x = environmentValue env2 x) (names : List Ident) :
    capturesRegion env1 names = capturesRegion env2 names := by
  unfold capturesRegion
  induction names with
  | nil => rfl
  | cons n ns ih => simp [same n, ih]

def ordinaryValues (values : List RegionValue) : Bool :=
  values.all (· == .ordinary)

private def regionCallResult (input : RegionInput) (active : List Ident) (fn : Ident)
    (values : List RegionValue) : Option RegionValue :=
  match input.callees.lookup fn with
  | none => if ordinaryValues values then some .ordinary else none
  | some family => do
    let callee ← input.functions.find? (·.name == fn)
    if active.contains family && callee.params.map (paramProvenance family) == values then
      some (typeProvenance family callee.retTy)
    else none

mutual
/-- Validate the descriptor against the dumped Core, deriving provenance
    from the actual expression rather than from compiler-declared aliases. -/
def inferRegion (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (expr : Expr) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match expr with
    | .var x => some (environmentValue env x)
    | .let_ x init body => do
      match input.scopes.lookup x with
      | some family =>
        if active.contains family then none else
          let inside := family :: active
          let allocated ← inferRegion n input inside env init
          if allocated != .regional family || !binder input x allocated then none else
            let result ← inferRegion n input inside ((x, allocated) :: env) body
            if result == .regional family then none else some result
      | none =>
        let value ← inferRegion n input active env init
        if binder input x value then inferRegion n input active ((x, value) :: env) body else none
    | .makeData adt tag fields => do
      let values ← inferRegionArgs n input active env fields
      if active.contains adt then
        let types ← regionFields input.adts adt tag
        if types.map (typeProvenance adt) == values then some (.regional adt) else none
      else if ordinaryValues values then some .ordinary else none
    | .applyDir fn args => do
      let values ← inferRegionArgs n input active env args
      regionCallResult input active fn values
    | .apply callee args => do
      let values ← inferRegionArgs n input active env (callee :: args)
      if ordinaryValues values then some .ordinary else none
    | .match_ scrutinee arms => do
      let value ← inferRegion n input active env scrutinee
      inferRegionArms n input active env value arms
    | .if_ cond yes no => do
      let test ← inferRegion n input active env cond
      let left ← inferRegion n input active env yes
      let right ← inferRegion n input active env no
      if test == .ordinary && left == right then some left else none
    | .block items => inferRegionBlock n input active env items
    | .lam _ _ _ body =>
      if capturesRegion env (freeVars expr) then none else do
        let result ← inferRegion n { input with scopes := [] } [] [] body
        if result == .ordinary then some .ordinary else none
    | .getTag e => (inferRegion n input active env e).map (fun _ => .ordinary)
    | .tuple items | .concPrim _ items => do
      let values ← inferRegionArgs n input active env items
      if ordinaryValues values then some .ordinary else none
    | .cellSet a b | .bin _ a b | .while_ a b => do
      let left ← inferRegion n input active env a
      let right ← inferRegion n input active env b
      if left == .ordinary && right == .ordinary then some .ordinary else none
    | .join _ _ ps jsBody entryBody => do
      let env' := ps.map (fun x => (x, RegionValue.ordinary)) ++ env
      let left ← inferRegion n input active env' jsBody
      let right ← inferRegion n input active env entryBody
      if left == right then some left else none
    | .jump _ items => do
      let values ← inferRegionArgs n input active env items
      if ordinaryValues values then some .ordinary else none
    | .cellGet e | .cellNew e | .un _ e | .spawn e | .await e => do
      let value ← inferRegion n input active env e
      if value == .ordinary then some .ordinary else none
    | _ => some .ordinary

def inferRegionArgs (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (args : List Expr) : Option (List RegionValue) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match args with
    | [] => some []
    | e :: rest => do
      let first ← inferRegion n input active env e
      let later ← inferRegionArgs n input active env rest
      return first :: later

def inferRegionArms (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (value : RegionValue) (arms : List (Pat × Expr)) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match arms with
    | [] => some .ordinary
    | (pat, body) :: rest => do
      let projected ← regionPattern input value pat
      let result ← inferRegion n input active (projected ++ env) body
      match rest with
      | [] => some result
      | _ =>
        let others ← inferRegionArms n input active env value rest
        if result == others then some result else none

def inferRegionBlock (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (items : List Expr) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match items with
    | [] => some .ordinary
    | [e] => inferRegion n input active env e
    | e :: rest => do
      let first ← inferRegion n input active env e
      if first == .ordinary then inferRegionBlock n input active env rest else none
end

mutual
private def regionDeclarations : Expr → List (Ident × Bool)
  | .let_ name init body => (name, true) :: regionDeclarations init ++ regionDeclarations body
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es | .jump _ es => regionListDeclarations es
  | .apply fn es => regionDeclarations fn ++ regionListDeclarations es
  | .bin _ l r | .while_ l r | .cellSet l r => regionDeclarations l ++ regionDeclarations r
  | .join _ _ ps jsBody entryBody =>
    ps.map (fun name => (name, false)) ++ regionDeclarations jsBody ++ regionDeclarations entryBody
  | .if_ c t e => regionDeclarations c ++ regionDeclarations t ++ regionDeclarations e
  | .match_ x arms => regionDeclarations x ++ regionArmDeclarations arms
  | .un _ e | .cellGet e | .cellNew e | .getTag e | .spawn e | .await e => regionDeclarations e
  | _ => []

private def regionListDeclarations : List Expr → List (Ident × Bool)
  | [] => []
  | e :: es => regionDeclarations e ++ regionListDeclarations es

private def regionArmDeclarations : List (Pat × Expr) → List (Ident × Bool)
  | [] => []
  | (pat, e) :: rest => (patBoundNames pat).map (fun name => (name, false)) ++ regionDeclarations e ++ regionArmDeclarations rest
end

mutual
private def regionWeight : Expr → Nat
  | .let_ _ a b | .bin _ a b | .while_ a b | .cellSet a b => 1 + regionWeight a + regionWeight b
  | .join _ _ ps a b => 1 + ps.length + regionWeight a + regionWeight b
  | .if_ c t e => 1 + regionWeight c + regionWeight t + regionWeight e
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es | .jump _ es =>
    1 + regionListWeight es
  | .apply fn args => 1 + regionWeight fn + regionListWeight args
  | .match_ e arms => 1 + regionWeight e + regionArmWeight arms
  | .lam _ _ _ e | .cellNew e | .cellGet e | .getTag e | .un _ e | .spawn e | .await e =>
    1 + regionWeight e
  | _ => 1

private def regionListWeight : List Expr → Nat
  | [] => 1
  | e :: es => 1 + regionWeight e + regionListWeight es

private def regionArmWeight : List (Pat × Expr) → Nat
  | [] => 1
  | (_, e) :: es => 1 + regionWeight e + regionArmWeight es
end

def regionFuel (expr : Expr) : Nat := regionWeight expr * 4 + 1

theorem checkedRegionScope_does_not_escape {fuel input active env label init body family value}
    (declared : input.scopes.lookup label = some family)
    (checked : inferRegion (fuel + 1) input active env (.let_ label init body) = some value) :
    value ≠ .regional family := by
  simp only [inferRegion, declared] at checked
  split at checked
  · contradiction
  · cases alloc : inferRegion fuel input (family :: active) env init with
    | none => simp [alloc] at checked
    | some allocated =>
      simp only [alloc, Bind.bind, Option.bind] at checked
      split at checked
      · contradiction
      · cases result : inferRegion fuel input (family :: active) ((label, allocated) :: env) body with
        | none => simp [result] at checked
        | some output =>
          by_cases escape : output = .regional family
          · simp [result, escape] at checked
          · have equal : output = value := by simpa [result, escape] using checked
            simpa only [← equal] using escape

private def mainAfterGlobals (input : RegionInput) : Expr → Option Expr
  | .let_ name init body =>
    if isGlobalBinding name then
      if inferRegion (regionWeight init * 4 + 1) { input with scopes := [] } [] [] init == some .ordinary
      then mainAfterGlobals input body else none
    else some (.let_ name init body)
  | e => some e

private def checkCoreRegionFunction (adts : List AdtDef) (fns : List FunDef) (scopes : List (Ident × Ident))
    (callees : List (Ident × Ident)) (fn : FunDef) : Bool := ((do
  let original := fn.body
  let base : RegionInput := ⟨adts, fns, scopes, callees, []⟩
  let body ← if fn.name == "main" then mainAfterGlobals base original else some original
  let bindings := regionDeclarations body
  let declarations := fn.params.map Prod.fst ++ bindings.map Prod.fst
  let input := { base with declarations }
  let family := callees.lookup fn.name
  let initial := parameterBindings family fn.params
  let expected := (family.map fun region => typeProvenance region fn.retTy).getD .ordinary
  if !scopes.all (fun (label, _) => declarations.count label == 1 &&
      bindings.contains (label, true))
      || !initial.all (fun (name, value) => binder input name value) then none
  else if family.isSome && (!scopes.isEmpty || (ordinaryValues (initial.map Prod.snd) && expected == .ordinary))
    then none
  else
    let actual ← inferRegion (regionWeight body * 4 + 1) input family.toList initial body
    if actual == expected then some () else none) : Option Unit).isSome

inductive RegionCode where
  | atom (expr : Expr)
  | readVar (name : Ident)
  | args (items : List RegionCode)
  | seq (first rest : RegionCode)
  | bind (name : Ident) (init body : RegionCode)
  | scope (family : Ident) (body : RegionCode)
  | constructor (family : Ident) (tag : Nat) (args : RegionCode)
  | ordinary (operator : OwnershipOperator) (args : RegionCode)
  | tag (e : RegionCode)
  | branch (condition yes no : RegionCode)
  | match_ (scrutinee : RegionCode) (arms : List (Pat × RegionCode))
  | loop (test body : RegionCode)
  | join (isRec : Bool) (label : Ident) (params : List Ident) (jsBody entryBody : RegionCode)
  | jump (label : Ident) (args : RegionCode)
  | out (callee family : Ident) (args : RegionCode)
  | trap (fault : Trap)
  deriving Inhabited

mutual
def projectRegion (fuel : Nat) (scopes callees : List (Ident × Ident)) : Expr → Option RegionCode :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun expr =>
    let child := projectRegion n scopes callees
    let operation := fun op args => (projectRegionList n scopes callees args).map
      (fun items => .ordinary op (.args items))
    match expr with
    | .var name => some (.readVar name)
    | .let_ name init body => do
      let init ← child init
      let body ← child body
      let bind := RegionCode.bind name init body
      return (scopes.lookup name).map (fun family => .scope family bind) |>.getD bind
    | .makeData family tag args =>
      (projectRegionList n scopes callees args).map (fun items => .constructor family tag (.args items))
    | .applyDir callee args => do
      let args ← projectRegionList n scopes callees args
      return match callees.lookup callee with
        | some family => .out callee family (.args args)
        | none => .ordinary (.applyDir callee) (.args args)
    | .apply funExpr args => operation .apply (funExpr :: args)
    | .if_ cond yes no => do return .branch (← child cond) (← child yes) (← child no)
    | .while_ cond body => do return .loop (← child cond) (← child body)
    | .join isRec lbl ps jsBody entryBody => do
      return .join isRec lbl ps (← child jsBody) (← child entryBody)
    | .jump lbl items =>
      (projectRegionList n scopes callees items).map (fun args => .jump lbl (.args args))
    | .match_ scrutinee arms => do
      return .match_ (← child scrutinee) (← projectRegionArms n scopes callees arms)
    | .block items => projectRegionBlock n scopes callees items
    | .bin .and a b => do return .branch (← child a) (← child b) (.atom (.lit (.bool false)))
    | .bin .or a b => do return .branch (← child a) (.atom (.lit (.bool true))) (← child b)
    | .bin op a b => operation (.bin op) [a, b]
    | .un op e => operation (.un op) [e]
    | .getTag e => (child e).map .tag
    | .cellNew e => operation .cellNew [e]
    | .cellGet e => operation .cellGet [e]
    | .cellSet a b => operation .cellSet [a, b]
    | .tuple items => operation .tuple items
    | .spawn e => operation .spawn [e]
    | .await e => operation .await [e]
    | .concPrim op items => operation (.concPrim op) items
    | .trap fault => some (.trap fault)
    | _ => some (.atom expr)

def projectRegionList (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List Expr → Option (List RegionCode) :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some []
    | e :: rest => do
      return (← projectRegion n scopes callees e) :: (← projectRegionList n scopes callees rest)

def projectRegionBlock (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List Expr → Option RegionCode :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some (.atom (.lit .unit))
    | [e] => projectRegion n scopes callees e
    | e :: rest => do
      return .seq (← projectRegion n scopes callees e) (← projectRegionBlock n scopes callees rest)

def projectRegionArms (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List (Pat × Expr) → Option (List (Pat × RegionCode)) :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some []
    | (pat, e) :: rest => do
      return (pat, ← projectRegion n scopes callees e) :: (← projectRegionArms n scopes callees rest)
end

private def projectMainRegion (scopes callees : List (Ident × Ident)) : Expr → Option RegionCode
  | .let_ name init body =>
    if isGlobalBinding name then do
      return .bind name (← projectRegion (regionFuel init) [] callees init)
        (← projectMainRegion scopes callees body)
    else projectRegion (regionFuel (.let_ name init body)) scopes callees (.let_ name init body)
  | e => projectRegion (regionFuel e) scopes callees e

mutual
/-- A derivation for the projection actually executed by the model. The
    certificate checker constructs it while computing result provenance. -/
inductive RegionalTyping (input : RegionInput) :
    List Ident → RegionBindings → RegionCode → List RegionValue → Prop where
  | atom :
      capturesRegion env (freeVars expr) = false →
      RegionalTyping input active env (.atom expr) [.ordinary]
  | readVar :
      RegionalTyping input active env (.readVar name) [environmentValue env name]
  | argsNil : RegionalTyping input active env (.args []) []
  | argsCons :
      RegionalTyping input active env first [value] →
      RegionalTyping input active env (.args rest) values →
      RegionalTyping input active env (.args (first :: rest)) (value :: values)
  | seq :
      RegionalTyping input active env first [.ordinary] →
      RegionalTyping input active env rest results →
      RegionalTyping input active env (.seq first rest) results
  | bind :
      RegionalTyping input active env init [value] →
      binder input name value = true →
      RegionalTyping input active ((name, value) :: env) body results →
      RegionalTyping input active env (.bind name init body) results
  | scope :
      family ∉ active →
      closedRegionFamily input.adts family = true →
      RegionalTyping input (family :: active) env body results →
      .regional family ∉ results →
      RegionalTyping input active env (.scope family body) results
  | regionalCtor :
      family ∈ active →
      closedRegionFamily input.adts family = true →
      regionFields input.adts family tag = some fields →
      RegionalTyping input active env args (fields.map (typeProvenance family)) →
      RegionalTyping input active env (.constructor family tag args) [.regional family]
  | ordinaryCtor :
      family ∉ active →
      RegionalTyping input active env args argsTypes →
      ordinaryValues argsTypes = true →
      RegionalTyping input active env (.constructor family tag args) [.ordinary]
  | ordinary :
      RegionalTyping input active env args argsTypes →
      ordinaryValues argsTypes = true →
      RegionalTyping input active env (.ordinary operator args) [.ordinary]
  | tag :
      RegionalTyping input active env expr [value] →
      RegionalTyping input active env (.tag expr) [.ordinary]
  | branch :
      RegionalTyping input active env test [.ordinary] →
      RegionalTyping input active env yes results →
      RegionalTyping input active env no results →
      RegionalTyping input active env (.branch test yes no) results
  | match_ :
      RegionalTyping input active env scrutinee [value] →
      RegionalArmTyping input active env value arms results →
      RegionalTyping input active env (.match_ scrutinee arms) results
  | loop :
      RegionalTyping input active env test [.ordinary] →
      RegionalTyping input active env body [.ordinary] →
      RegionalTyping input active env (.loop test body) [.ordinary]
  | join :
      RegionalTyping input active (params.map (fun x => (x, RegionValue.ordinary)) ++ env) jsBody results →
      RegionalTyping input active env entryBody results →
      RegionalTyping input active env (.join isRec label params jsBody entryBody) results
  | jump :
      RegionalTyping input active env args argsTypes →
      ordinaryValues argsTypes = true →
      RegionalTyping input active env (.jump label args) [.ordinary]
  | out :
      family ∈ active →
      input.callees.lookup name = some family →
      input.functions.find? (·.name == name) = some fn →
      RegionalTyping input active env args (fn.params.map (paramProvenance family)) →
      RegionalTyping input active env (.out name family args) [typeProvenance family fn.retTy]
  | trap : RegionalTyping input active env (.trap fault) [.ordinary]

inductive RegionalArmTyping (input : RegionInput) :
    List Ident → RegionBindings → RegionValue → List (Pat × RegionCode) → List RegionValue → Prop where
  | nil : RegionalArmTyping input active env value [] types
  | cons :
      regionPattern input value pat = some bindings →
      RegionalTyping input active (bindings ++ env) body types →
      RegionalArmTyping input active env value rest types →
      RegionalArmTyping input active env value ((pat, body) :: rest) types
end

structure InferredRegionCode (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (code : RegionCode) where
  types : List RegionValue
  derivation : RegionalTyping input active env code types

private structure InferredRegionArms (input : RegionInput) (active : List Ident) (env : RegionBindings)
    (value : RegionValue) (arms : List (Pat × RegionCode)) where
  types : List RegionValue
  derivation : RegionalArmTyping input active env value arms types

mutual
def inferRegionCode (fuel : Nat) (input : RegionInput) (active : List Ident) (env : RegionBindings)
    (code : RegionCode) : Option (InferredRegionCode input active env code) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    let child := inferRegionCode n input active env
    match code with
    | .atom e =>
      if safe : capturesRegion env (freeVars e) = false then some ⟨_, .atom safe⟩ else none
    | .readVar _ => some ⟨_, .readVar⟩
    | .args [] => some ⟨_, .argsNil⟩
    | .args (first :: rest) => do
      let ⟨value, head⟩ ← child first
      let ⟨_, tail⟩ ← child (.args rest)
      match value, head with
      | [_], head => some ⟨_, .argsCons head tail⟩
      | _, _ => none
    | .seq first rest => do
      let ⟨before, first⟩ ← child first
      let ⟨after, rest⟩ ← child rest
      if ordinary : before = [.ordinary] then
        some ⟨after, .seq (ordinary ▸ first) rest⟩
      else none
    | .bind name init body => do
      let ⟨types, init⟩ ← child init
      match types, init with
      | [value], init =>
        if good : binder input name value = true then do
          let ⟨results, body⟩ ← inferRegionCode n input active ((name, value) :: env) body
          return ⟨results, .bind init good body⟩
        else none
      | _, _ => none
    | .scope family body =>
      if fresh : family ∉ active then
        if closed : closedRegionFamily input.adts family = true then do
          let ⟨results, body⟩ ← inferRegionCode n input (family :: active) env body
          if confined : .regional family ∉ results then
            some ⟨results, .scope fresh closed body confined⟩
          else none
        else none
      else none
    | .constructor family tag args => do
      let ⟨types, args⟩ ← child args
      if member : family ∈ active then
        match layout : regionFields input.adts family tag with
        | none => none
        | some fields =>
          if closed : closedRegionFamily input.adts family = true then
            if compatible : types = fields.map (typeProvenance family) then
              some ⟨_, .regionalCtor member closed layout (compatible ▸ args)⟩
            else none
          else none
      else if plain : ordinaryValues types = true then some ⟨_, .ordinaryCtor member args plain⟩
      else none
    | .ordinary _ args => do
      let ⟨types, args⟩ ← child args
      if plain : ordinaryValues types = true then some ⟨_, .ordinary args plain⟩ else none
    | .tag e => do
      let ⟨types, arg⟩ ← child e
      match types, arg with
      | [_], arg => some ⟨_, .tag arg⟩
      | _, _ => none
    | .branch test yes no => do
      let ⟨condTypes, cond⟩ ← child test
      let ⟨leftTypes, left⟩ ← child yes
      let ⟨rightTypes, right⟩ ← child no
      if ordinary : condTypes = [.ordinary] then
        if same : rightTypes = leftTypes then
          some ⟨leftTypes, .branch (ordinary ▸ cond) left (same ▸ right)⟩
        else none
      else none
    | .match_ scrutinee arms => do
      let ⟨types, inspected⟩ ← child scrutinee
      match types, inspected with
      | [value], inspected => do
        let ⟨results, arms⟩ ← inferRegionCodeArms n input active env value arms
        return ⟨results, .match_ inspected arms⟩
      | _, _ => none
    | .loop test body => do
      let ⟨condTypes, cond⟩ ← child test
      let ⟨bodyTypes, body⟩ ← child body
      if ordinary : condTypes = [.ordinary] then
        if stable : bodyTypes = [.ordinary] then some ⟨_, .loop (ordinary ▸ cond) (stable ▸ body)⟩
        else none
      else none
    | .join _ _ ps jsBody entryBody => do
      let ⟨jsTypes, js⟩ ← inferRegionCode n input active
        (ps.map (fun x => (x, RegionValue.ordinary)) ++ env) jsBody
      let ⟨entryTypes, entry⟩ ← child entryBody
      if same : entryTypes = jsTypes then
        some ⟨jsTypes, .join js (same ▸ entry)⟩
      else none
    | .jump _ args => do
      let ⟨types, args⟩ ← child args
      if plain : ordinaryValues types = true then some ⟨_, .jump args plain⟩ else none
    | .out name family args =>
      if member : family ∈ active then
        if callee : input.callees.lookup name = some family then
          match found : input.functions.find? (·.name == name) with
          | none => none
          | some fn => do
            let ⟨types, args⟩ ← child args
            if compatible : types = fn.params.map (paramProvenance family) then
              some ⟨_, .out member callee found (compatible ▸ args)⟩
            else none
        else none
      else none
    | .trap _ => some ⟨_, .trap⟩

private def inferRegionCodeArms (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (value : RegionValue) (arms : List (Pat × RegionCode)) :
    Option (InferredRegionArms input active env value arms) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match arms with
    | [] => some ⟨[.ordinary], .nil⟩
    | (pat, body) :: rest => do
      match projected : regionPattern input value pat with
      | none => none
      | some bindings =>
        let ⟨results, head⟩ ← inferRegionCode n input active (bindings ++ env) body
        match shape : rest with
        | [] =>
          have tail : RegionalArmTyping input active env value [] results := .nil
          some ⟨results, .cons projected head (shape.symm ▸ tail)⟩
        | next :: later => do
          let ⟨other, tail⟩ ← inferRegionCodeArms n input active env value (next :: later)
          if compatible : other = results then
            have tail : RegionalArmTyping input active env value (next :: later) results := compatible ▸ tail
            some ⟨results, .cons projected head (shape.symm ▸ tail)⟩
          else none
end

def functionRegionInput (adts : List AdtDef) (fns : List FunDef) (scopes callees : List (Ident × Ident))
    (fn : FunDef) : RegionInput :=
  let base : RegionInput := ⟨adts, fns, scopes, callees, []⟩
  let body := if fn.name == "main" then (mainAfterGlobals base fn.body).getD fn.body else fn.body
  { base with declarations := fn.params.map Prod.fst ++ (regionDeclarations body).map Prod.fst }

def functionRegionBindings (input : RegionInput) (fn : FunDef) : RegionBindings :=
  parameterBindings (input.callees.lookup fn.name) fn.params

theorem functionRegionBindings_forCallee {input : RegionInput} {fn : FunDef} {family : Ident}
    (found : input.callees.lookup fn.name = some family) :
    functionRegionBindings input fn = fn.params.map (fun param => (param.1, paramProvenance family param)) := by
  simp [functionRegionBindings, parameterBindings, found]

def functionRegionResult (input : RegionInput) (fn : FunDef) : RegionValue :=
  ((input.callees.lookup fn.name).map fun family => typeProvenance family fn.retTy).getD .ordinary

structure CheckedRegionBody (input : RegionInput) (fn : FunDef) where
  code : RegionCode
  typed : RegionalTyping input (input.callees.lookup fn.name).toList (functionRegionBindings input fn)
    code [functionRegionResult input fn]

def projectRegionBody (scopes callees : List (Ident × Ident)) (fn : FunDef) : Option RegionCode :=
  if fn.name == "main" then projectMainRegion scopes callees fn.body
  else projectRegion (regionFuel fn.body) scopes callees fn.body

def checkRegionBody (adts : List AdtDef) (fns : List FunDef) (scopes callees : List (Ident × Ident))
    (fn : FunDef) : Option (CheckedRegionBody (functionRegionInput adts fns scopes callees fn) fn) := do
  if !checkCoreRegionFunction adts fns scopes callees fn then none else
  let input := functionRegionInput adts fns scopes callees fn
  let code ← projectRegionBody scopes callees fn
  let checked ← inferRegionCode (regionFuel fn.body * 2) input (callees.lookup fn.name).toList
    (functionRegionBindings input fn) code
  if same : checked.types = [functionRegionResult input fn] then
    some ⟨code, same ▸ checked.derivation⟩
  else none

def checkRegionFunction (adts : List AdtDef) (fns : List FunDef) (scopes callees : List (Ident × Ident))
    (fn : FunDef) : Bool := (checkRegionBody adts fns scopes callees fn).isSome

theorem checkRegionBody_projects {adts fns scopes callees fn verified}
    (checked : checkRegionBody adts fns scopes callees fn = some verified) :
    projectRegionBody scopes callees fn = some verified.code := by
  unfold checkRegionBody at checked
  split at checked
  · contradiction
  · cases raw : projectRegionBody scopes callees fn with
    | none => simp [raw] at checked
    | some code =>
      simp only [raw, Bind.bind, Option.bind] at checked
      split at checked
      next => contradiction
      next =>
        dsimp only at checked
        split at checked
        · cases checked
          rfl
        · contradiction

def checkRegionPlans (adts : List AdtDef) (masks : List AdtGcMaskSpec) (fns : List FunDef)
    (certificates : List RegionCertificate) : Except String Unit := do
  let callees := certificates.filterMap fun
    | .callee fn family _ => some (fn, family)
    | _ => none
  let scopes := certificates.filterMap fun
    | .scope fn x family _ => some (fn, x, family)
    | _ => none
  for fn in fns do
    if fn.name.startsWith "$gs$region$" && (callees.lookup fn.name).isNone then
      throw s!"missing Out-Region certificate for '{fn.name}'"
  if certificates.isEmpty then return ()
  if !noDupIdents (callees.map Prod.fst)
      || (scopes.map fun (fn, x, _) => (fn, x)).eraseDups.length != scopes.length then
    throw "duplicate region certificate"
  for certificate in certificates do
    let (name, family, layout) := match certificate with
      | .scope fn _ adt layout | .callee fn adt layout => (fn, adt, layout)
    if (match certificate with | .callee .. => !name.startsWith "$gs$region$" | _ => false) then
      throw s!"invalid Out-Region entry name '{name}'"
    if !fns.any (·.name == name) then throw s!"unknown region function '{name}'"
    if !checkRegionLayout adts masks family layout then throw s!"invalid region layout for family '{family}'"
  for fn in fns do
    let locals := scopes.filterMap fun (name, x, family) =>
      if name == fn.name then some (x, family) else none
    if !checkRegionFunction adts fns locals callees fn then
      throw s!"invalid region ownership in '{fn.name}'"

end CoreSidra
