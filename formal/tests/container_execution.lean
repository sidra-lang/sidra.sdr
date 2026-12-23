import CoreSidra.ContainerOwnership
import CoreSidra.Eval

open CoreSidra

private def i (n : Int64) := Expr.lit (.int n)
private def unitValue := Expr.lit .unit
private def lengthName := "$gs$scope$arrayLen"
private def readName := "$gs$scope$arrayGet"
private def writeName := "$gs$scope$arraySet"
private theorem lengthBuiltin : scopeBuiltin lengthName = some "arrayLen" := by native_decide
private theorem getBuiltin : scopeBuiltin readName = some "arrayGet" := by native_decide
private theorem setBuiltin : scopeBuiltin writeName = some "arraySet" := by native_decide

private def coreValues : OwnershipValues Store where
  eval before bindings term value after :=
    runSteps (fun _ => none) (fun _ => none) 64 (substMany bindings term) before =
      .ok (value, after)
  contents _ value payload := value = .loc 8 ∧ payload = #[i 7]
  writeBytes _ _ _ _ := none

private theorem substManyLiteral (bindings : List (Ident × Expr)) (literal : Lit) :
    substMany bindings (.lit literal) = .lit literal := by
  induction bindings with
  | nil => rfl
  | cons binding rest ih => simp [substMany, subst, ih]

private theorem evalLiteral (store : Store) (bindings : List (Ident × Expr)) (literal : Lit) :
    coreValues.eval store bindings (.lit literal) (.lit literal) store := by
  change runSteps _ _ 64 (substMany bindings (.lit literal)) store = _
  rw [substManyLiteral]
  simp [runSteps, isValB]

private def noCalls : OwnershipCallees := fun _ => none
private def input : OwnershipInput := ⟨[], [], [], some "record"⟩
private def layout : OwnershipContext :=
  ⟨[⟨"record", "Pocket", 0, some (0, .array)⟩], [], [], [⟨"snapshot", 0, false⟩]⟩
private def vars : OwnershipVariables :=
  ⟨[("counter", .loc 0), ("snapshot", .loc 7)], [("snapshot", (0, false))]⟩

private def state (ordinary : Store) (generation : Nat) (payload : Array Expr)
    (seen : List Expr := []) (staged : StagedBuffers := []) (retired : List ActiveBuffer := []) :
    OwnershipState Store :=
  ⟨ordinary, ⟨some ⟨generation, payload⟩, retired, seen, staged⟩⟩

private def atoms (exprs : List Expr) := OwnershipFlow.args (exprs.map .atom)

private theorem argsOfAtoms {values : OwnershipValues Store} {env before gen sources actual}
    (lengths : sources.length = actual.length)
    (evaluated : ∀ pair ∈ sources.zip actual,
      values.eval before.ordinary env.values pair.1 pair.2 before.ordinary)
    (valid : ∀ expr ∈ actual, IsValue expr) :
    ExecuteOwnership values noCalls env (atoms sources) before before gen gen (.tuple actual) [] := by
  induction sources generalizing actual with
  | nil =>
    cases actual with
    | nil => exact .argsNil
    | cons => simp at lengths
  | cons source sources ih =>
    cases actual with
    | nil => simp at lengths
    | cons value actual =>
      apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := before)
      · exact .atom (evaluated (source, value) (by simp))
      · exact valid value (by simp)
      · exact ih (by simpa using lengths)
          (fun pair mem => evaluated pair (by simp [mem])) (fun e mem => valid e (by simp [mem]))

private def lengthFlow := OwnershipFlow.primitive lengthName [(some "snapshot", 0)]
  (atoms [.var "snapshot"])

#guard (checkOwnedExpr 16 input layout 0 false (.applyDir lengthName [.var "snapshot"])).isSome

example : ExecuteOwnership coreValues noCalls vars lengthFlow
    (state [] 0 #[i 27]) (state [] 0 #[i 27] [i 1]) 0 0 (i 1) [.access 0 .length] := by
  have args : ExecuteOwnership coreValues noCalls vars (atoms [.var "snapshot"])
      (state [] 0 #[i 27]) (state [] 0 #[i 27]) 0 0 (.tuple [.loc 7]) [] := by
    apply argsOfAtoms
    · rfl
    · intro pair member
      simp at member
      subst pair
      cbv
    · intro value member
      simp at member
      subst value
      exact .loc _
  exact .primitive args (.tuple (by
    intro value member
    simp at member
    subst value
    exact .loc _)) (.alias (name := "snapshot") (old := 0) rfl (arrayLen_resolves lengthBuiltin) .nil)

example (final : Expr × Array Expr)
    (ran : (containerPrimitive lengthName 0 [.loc 7] #[]).bind
      (fun op => containerPrimitiveStep op #[i 27]) = some final) :
    final.2 = #[i 27] := (arrayLen_isReadOnly lengthBuiltin ran).1

private def replacing := OwnershipFlow.seq (.replace "fresh") lengthFlow
#guard (checkOwnershipFlow [("fresh", true), ("snapshot", false)] replacing).isNone

example : runOwnership false false (state [] 5 #[i 29]).owned [.access 4 .length] =
    .error (.inl .dangling) := rfl

example : runOwnership false true ⟨none, [], [], []⟩ [] = .error (.inl .doubleFree) := rfl

private def freshWrite := OwnershipFlow.primitive writeName [(some "fresh", 0)]
  (atoms [.var "fresh", i 0, i 99])
private def afterPromotion := OwnershipFlow.primitive readName [(none, 0)]
  (atoms [.loc 8, i 0])
private def replaceAfterWrite := OwnershipFlow.bind "fresh" (.atom (.loc 8)) (some true)
  (.seq freshWrite (.seq (.replace "fresh") afterPromotion))
private def stagedActions : List OwnershipAction :=
  [.stage "fresh" #[i 7], .pending 0 "fresh" (.store 0 (i 99)),
    .replace 0 "fresh", .access 1 (.load 0), .unstage "fresh"]

#guard (checkOwnershipFlow [] replaceAfterWrite).isSome

private theorem setPrimitive {values : OwnershipValues Store} {st callee target}
    (builtin : scopeBuiltin callee = some "arraySet") :
    primitiveResolved values st callee 0 [target, i 0, i 99] (.store 0 (i 99)) := by
  simp [primitiveResolved, containerPrimitive, builtin]
  rfl

private theorem getPrimitive {values : OwnershipValues Store} {st callee target index}
    (builtin : scopeBuiltin callee = some "arrayGet") :
    primitiveResolved values st callee 0 [target, i index] (.load index.toInt) := by
  simp [primitiveResolved, containerPrimitive, builtin]
  rfl

-- A staged mutation is visible to the very next managed read, including
-- its returned value. The lexical exit drops the slot in both replays.
example : ExecuteOwnership coreValues noCalls ⟨[], []⟩ replaceAfterWrite
    (state [] 0 #[i 1]) (state [] 1 #[i 99] [i 99, unitValue] [] [⟨0, #[i 1]⟩])
    0 1 (i 99) stagedActions := by
  apply ExecuteOwnership.bindStaged (value := .loc 8) (middle := state [] 0 #[i 1])
    (first := []) (payload := #[i 7])
    (rest := [.pending 0 "fresh" (.store 0 (i 99)), .replace 0 "fresh", .access 1 (.load 0)])
    (finish := state [] 1 #[i 99] [i 99, unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
  · apply ExecuteOwnership.atom
    cbv
  · exact .loc _
  · exact ⟨rfl, rfl⟩
  · apply ExecuteOwnership.seq (a := [.pending 0 "fresh" (.store 0 (i 99))])
      (b := [.replace 0 "fresh", .access 1 (.load 0)])
      (middle := state [] 0 #[i 1] [unitValue] [("fresh", #[i 99])])
    · apply ExecuteOwnership.primitive (actual := [.loc 8, i 0, i 99]) (argumentActions := [])
        (actions := [.pending 0 "fresh" (.store 0 (i 99))])
        (middle := state [] 0 #[i 1] [] [("fresh", #[i 7])])
      · apply argsOfAtoms
        · rfl
        · intro pair member
          simp [i] at member
          rcases member with rfl | rfl | rfl <;> cbv
        · intro v member
          simp [i] at member
          rcases member with rfl | rfl | rfl
          · exact .loc _
          · exact .lit _
          · exact .lit _
      · apply IsValue.tuple
        intro v member
        simp [i] at member
        rcases member with rfl | rfl | rfl
        · exact .loc _
        · exact .lit _
        · exact .lit _
      · exact .staged (name := "fresh") (old := 0) rfl (setPrimitive setBuiltin) .nil
    · exact .lit .unit
    · apply ExecuteOwnership.seq (a := [.replace 0 "fresh"]) (b := [.access 1 (.load 0)])
        (middle := state [] 1 #[i 99] [unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
      · exact .replace (old := 0) rfl
      · exact .lit .unit
      · apply ExecuteOwnership.primitive (actual := [.loc 8, i 0]) (argumentActions := [])
          (actions := [.access 1 (.load 0)])
          (middle := state [] 1 #[i 99] [unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
        · apply argsOfAtoms
          · rfl
          · intro pair member
            simp [i] at member
            rcases member with rfl | rfl <;> cbv
          · intro v member
            simp [i] at member
            rcases member with rfl | rfl
            · exact .loc _
            · exact .lit _
        · apply IsValue.tuple
          intro v member
          simp [i] at member
          rcases member with rfl | rfl
          · exact .loc _
          · exact .lit _
        · exact .active (getPrimitive (index := 0) getBuiltin) .nil

example (heap : Bool) :
    (runOwnership heap false (state [] 0 #[i 1]).owned stagedActions).map
      (fun memory => (memory.current.map (·.payload), memory.observed, memory.staged)) =
      .ok (some #[i 99], [i 99, unitValue], []) := by cases heap <;> rfl

private def negative := Expr.applyDir readName [.var "snapshot", i (-1)]
#guard (checkOwnedExpr 16 input layout 0 false negative).isSome

private theorem negativeRun : ExecuteOwnership coreValues noCalls vars
    (.primitive readName [(some "snapshot", 0)] (atoms [.var "snapshot", i (-1)]))
    (state [] 0 #[i 7]) (state [] 0 #[i 7]) 0 0 (.trap .hostTrap) [.access 0 (.load (-1))] := by
  apply ExecuteOwnership.primitive (actual := [.loc 7, i (-1)]) (argumentActions := [])
    (actions := [.access 0 (.load (-1))]) (middle := state [] 0 #[i 7])
  · apply argsOfAtoms
    · rfl
    · intro pair member
      simp [i] at member
      rcases member with rfl | rfl <;> cbv
    · intro v member
      simp [i] at member
      rcases member with rfl | rfl
      · exact .loc _
      · exact .lit _
  · apply IsValue.tuple
    intro v member
    simp [i] at member
    rcases member with rfl | rfl
    · exact .loc _
    · exact .lit _
  · exact .alias (name := "snapshot") (old := 0) rfl (getPrimitive (index := -1) getBuiltin) .nil

example (heap : Bool) :
    runOwnership heap false (state [] 0 #[i 7]).owned [.access 0 (.load (-1))] =
      .error (.inr .hostTrap) := by cases heap <;> rfl

private def counter := Expr.cellGet (.var "counter")
private def increment := Expr.cellSet (.var "counter") (.bin .add counter (i 1))
private def condition := Expr.bin .eqInt counter (i 1)
private def write := Expr.applyDir writeName [.var "snapshot", i 0, i 99]

private def readCounter := OwnershipFlow.ordinary .cellGet (atoms [.var "counter"])
private def counterOp (op : BinOp) :=
  OwnershipFlow.ordinary (.bin op) (.args [readCounter, .atom (i 1)])
private def incFlow := OwnershipFlow.ordinary .cellSet
  (.args [.atom (.var "counter"), counterOp .add])
private def writeFlow := OwnershipFlow.primitive writeName [(some "snapshot", 0)]
  (atoms [.var "snapshot", i 0, i 99])

private theorem counterExec (env : OwnershipVariables) (before : OwnershipState Store) (count : Int64)
    (located : coreValues.eval before.ordinary env.values (.var "counter") (.loc 0) before.ordinary)
    (read : coreValues.eval before.ordinary [] (.cellGet (.loc 0)) (i count) before.ordinary) :
    ExecuteOwnership coreValues noCalls env readCounter before before 0 0 (i count) [] := by
  refine .ordinary (.argsCons (a := []) (b := []) (.atom located) (.loc _) .argsNil)
    (.tuple ?_) rfl read
  intro value member
  simp at member
  subst value
  exact .loc _

private theorem counterOpExec (env : OwnershipVariables) (before : OwnershipState Store)
    (op : BinOp) (count : Int64) (result : Lit)
    (read : ExecuteOwnership coreValues noCalls env readCounter before before 0 0 (i count) [])
    (operation : coreValues.eval before.ordinary [] (.bin op (i count) (i 1))
      (.lit result) before.ordinary) :
    ExecuteOwnership coreValues noCalls env (counterOp op) before before 0 0 (.lit result) [] := by
  refine .ordinary (.argsCons (a := []) (b := []) read (.lit _)
    (.argsCons (a := []) (b := []) (.atom (finish := before.ordinary) ?_) (.lit _) .argsNil))
    (.tuple ?_) rfl operation
  · exact evalLiteral _ _ _
  · intro value member
    simp at member
    rcases member with rfl | rfl <;> exact .lit _

private theorem incrementOnce (owned : OwnershipMemory) :
    ExecuteOwnership coreValues noCalls vars incFlow
      ⟨[i 0, i 7], owned⟩ ⟨[i 1, i 7], owned⟩ 0 0 unitValue [] := by
  have first : ExecuteOwnership coreValues noCalls vars (.atom (.var "counter"))
      ⟨[i 0, i 7], owned⟩ ⟨[i 0, i 7], owned⟩ 0 0 (.loc 0) [] := by
    apply ExecuteOwnership.atom
    cbv
  have rhs := counterOpExec vars ⟨[i 0, i 7], owned⟩ .add 0 (.int 1)
    (counterExec _ _ 0 (by cbv) (by cbv)) (by cbv)
  refine .ordinary (.argsCons (a := []) (b := []) first (.loc _)
    (.argsCons (a := []) (b := []) rhs (.lit _) .argsNil)) (.tuple ?_) rfl ?_
  · intro value member
    simp at member
    rcases member with rfl | rfl
    · exact .loc _
    · exact .lit _
  · cbv

private theorem writeOnce (env : OwnershipVariables) (store : Store)
    (snapshot : coreValues.eval store env.values (.var "snapshot") (.loc 7) store)
    (alias : env.aliases.lookup "snapshot" = some (0, false)) :
    ExecuteOwnership coreValues noCalls env writeFlow (state store 0 #[i 7])
      (state store 0 #[i 99] [unitValue]) 0 0 unitValue [.access 0 (.store 0 (i 99))] := by
  have arguments : ExecuteOwnership coreValues noCalls env
      (atoms [.var "snapshot", i 0, i 99]) (state store 0 #[i 7]) (state store 0 #[i 7]) 0 0
      (.tuple [.loc 7, i 0, i 99]) [] := by
    apply argsOfAtoms
    · rfl
    · intro pair member
      simp [i] at member
      rcases member with rfl | rfl | rfl
      · exact snapshot
      · exact evalLiteral _ _ _
      · exact evalLiteral _ _ _
    · intro v member
      simp [i] at member
      rcases member with rfl | rfl | rfl
      · exact .loc _
      · exact .lit _
      · exact .lit _
  refine .primitive arguments (.tuple ?_) (.alias alias (setPrimitive setBuiltin) .nil)
  intro v member
  simp [i] at member
  rcases member with rfl | rfl | rfl
  · exact .loc _
  · exact .lit _
  · exact .lit _

private def sourceBranch := Expr.if_ condition write unitValue
private def managedLet := Expr.let_ "u" increment sourceBranch
private def managedCondition := Expr.if_ (.block [increment, condition]) write unitValue
private def projected (expression : Expr) :=
  ((checkOwnedExpr 128 input layout 0 false expression).getD { epoch := 0 }).effects

set_option maxRecDepth 4096 in
private theorem letProjection : projected managedLet =
    .bind "u" incFlow none (.branch (counterOp .eqInt) writeFlow (.atom unitValue)) := by cbv

set_option maxRecDepth 4096 in
private theorem conditionProjection : projected managedCondition =
    .branch (.seq incFlow (counterOp .eqInt)) writeFlow (.atom unitValue) := by cbv

-- Give the opaque arraySet primitive a one-element heap implementation
-- in Core. The source expression itself is unchanged.
private def referenceFunctions : FunEnv := fun name =>
  if name == writeName then
    some ⟨writeName, [("array", .cell .int), ("index", .int), ("value", .int)], .void,
      .cellSet (.var "array") (.var "value")⟩
  else none

private def referenceBindings : List (Ident × Expr) :=
  [("counter", .loc 0), ("snapshot", .loc 1)]

example : runSteps (fun _ => none) referenceFunctions 64
    (substMany referenceBindings managedLet) [i 0, i 7] =
    .ok (unitValue, [i 1, i 99]) := by cbv

example : runSteps (fun _ => none) referenceFunctions 64
    (substMany referenceBindings managedCondition) [i 0, i 7] =
    .ok (unitValue, [i 1, i 99]) := by cbv

private def withUnit : OwnershipVariables :=
  { vars with values := ("u", unitValue) :: vars.values }

example : ExecuteOwnership coreValues noCalls vars (projected managedLet)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [letProjection]
  apply ExecuteOwnership.bind (middle := state [i 1, i 7] 0 #[i 7]) (first := [])
    (value := unitValue) (rest := [.access 0 (.store 0 (i 99))])
  · decide
  · exact incrementOnce _
  · exact .lit .unit
  · change ExecuteOwnership coreValues noCalls withUnit _ _ _ _ _ _ _
    apply ExecuteOwnership.yes (middle := state [i 1, i 7] 0 #[i 7]) (test := [])
      (actions := [.access 0 (.store 0 (i 99))])
    · exact counterOpExec _ _ .eqInt 1 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
    · exact writeOnce withUnit _ (by cbv) rfl

example : ExecuteOwnership coreValues noCalls vars (projected managedCondition)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [conditionProjection]
  apply ExecuteOwnership.yes (middle := state [i 1, i 7] 0 #[i 7]) (test := [])
    (actions := [.access 0 (.store 0 (i 99))])
  · apply ExecuteOwnership.seq (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
    · exact incrementOnce _
    · exact .lit .unit
    · exact counterOpExec _ _ .eqInt 1 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
  · exact writeOnce vars _ (by cbv) rfl

private def loopCondition := Expr.bin .ltInt counter (i 1)
private def loopExpr := Expr.while_ loopCondition (.block [write, increment])

set_option maxRecDepth 4096 in
private theorem loopProjection : projected loopExpr =
    .loop (counterOp .ltInt) (.seq writeFlow incFlow) := by cbv

-- The counter is in the ordinary Core Store and advances before the next
-- test; the write persists in the managed heap.
example : ExecuteOwnership coreValues noCalls vars (projected loopExpr)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [loopProjection]
  apply ExecuteOwnership.loopMore (middle := state [i 0, i 7] 0 #[i 7])
    (afterBody := state [i 1, i 7] 0 #[i 99] [unitValue])
    (a := []) (b := [.access 0 (.store 0 (i 99))]) (c := [])
  · exact counterOpExec _ _ .ltInt 0 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
  · apply ExecuteOwnership.seq (a := [.access 0 (.store 0 (i 99))]) (b := [])
      (middle := state [i 0, i 7] 0 #[i 99] [unitValue])
    · exact writeOnce vars _ (by cbv) rfl
    · exact .lit .unit
    · exact incrementOnce _
  · exact .lit .unit
  · apply ExecuteOwnership.loopDone
    exact counterOpExec _ _ .ltInt 1 (.bool false) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)


private def sideEffectArgument := Expr.applyDir writeName [.var "snapshot", .block [increment, i 0], i 99]

set_option maxRecDepth 4096 in
private theorem argumentProjection : projected sideEffectArgument =
    .primitive writeName [(some "snapshot", 0)]
      (.args [.atom (.var "snapshot"), .seq incFlow (.atom (i 0)), .atom (i 99)]) := by cbv

example : ExecuteOwnership coreValues noCalls vars (projected sideEffectArgument)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [argumentProjection]
  apply ExecuteOwnership.primitive (actual := [.loc 7, i 0, i 99]) (argumentActions := [])
    (actions := [.access 0 (.store 0 (i 99))]) (middle := state [i 1, i 7] 0 #[i 7])
  · apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := state [i 0, i 7] 0 #[i 7])
    · apply ExecuteOwnership.atom
      cbv
    · exact .loc _
    · apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
      · apply ExecuteOwnership.seq (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
        · exact incrementOnce _
        · exact .lit .unit
        · exact .atom (evalLiteral _ _ _)
      · exact .lit _
      · exact .argsCons (a := []) (b := []) (.atom (evalLiteral _ _ _)) (.lit _) .argsNil
  · apply IsValue.tuple
    intro v member
    simp [i] at member
    rcases member with rfl | rfl | rfl
    · exact .loc _
    · exact .lit _
    · exact .lit _
  · exact .alias (name := "snapshot") (old := 0) rfl (setPrimitive setBuiltin) .nil

-- A trapping initializer produces no execution of the body.
set_option maxRecDepth 4096 in
example : ExecuteOwnership coreValues noCalls vars (projected (.let_ "u" negative unitValue))
    (state [] 0 #[i 7]) (state [] 0 #[i 7]) 0 0 (.trap .hostTrap)
    [.access 0 (.load (-1))] := by
  refine .trapFirst (first := .primitive readName [(some "snapshot", 0)]
    (atoms [.var "snapshot", i (-1)])) ?_ negativeRun
  cbv

private def copyName := "$gs$scope$ptrCopyBytes"
private def byteAtName := "$gs$scope$ptrByteAt"
private theorem copyBuiltin : scopeBuiltin copyName = some "ptrCopyBytes" := by native_decide
private theorem byteAtBuiltin : scopeBuiltin byteAtName = some "ptrByteAt" := by native_decide

-- Each pointer addresses one byte in this concrete Core reference store.
-- The two valid copy fixtures have zero offsets and length one.
private def copyFunctions : FunEnv := fun name =>
  if name == copyName then
    some ⟨copyName, [("dst", .cell .int), ("dstOff", .int), ("src", .cell .int),
      ("srcOff", .int), ("size", .int)], .void, .cellSet (.var "dst") (.cellGet (.var "src"))⟩
  else if name == byteAtName then
    some ⟨byteAtName, [("ptr", .cell .int), ("offset", .int)], .int, .cellGet (.var "ptr")⟩
  else none

private def copyValues : OwnershipValues Store where
  eval before env term value after :=
    runSteps (fun _ => none) copyFunctions 64 (substMany env term) before = .ok (value, after)
  contents store address payload :=
    ∃ loc byte, address = .loc loc ∧ store[loc]? = some byte ∧ payload = #[byte]
  writeBytes store address offset bytes :=
    match address, offset, bytes.toList with
    | .loc loc, 0, [byte] => if loc < store.length then some (store.set loc byte) else none
    | _, _, _ => none

private def copyBindings : List (Ident × Expr) := [("dst", .loc 0), ("src", .loc 1)]
private def managedSource : OwnershipVariables := ⟨copyBindings, [("src", (0, false))]⟩
private def managedBoth : OwnershipVariables :=
  ⟨copyBindings, [("dst", (0, true)), ("src", (0, false))]⟩

private def copyArgs (dstOff srcOff : Int64) :=
  [Expr.var "dst", i dstOff, .var "src", i srcOff, i 1]
private def copyActual (dstOff srcOff : Int64) :=
  [Expr.loc 0, i dstOff, .loc 1, i srcOff, i 1]
private def copyProgram := Expr.block
  [.applyDir copyName (copyArgs 0 0), .applyDir byteAtName [.var "dst", i 0]]
private def copyLayout (aliases : List BoundBuffer) : OwnershipContext :=
  ⟨[⟨"p", "Packet", 0, some (0, .bytes)⟩], [], [], aliases⟩
private def copyProjected (aliases : List BoundBuffer) : OwnershipFlow :=
  ((checkOwnedExpr 128 ⟨[], [], [], some "p"⟩ (copyLayout aliases) 0 false copyProgram).getD
    { epoch := 0 }).effects

private def copyFromManaged (dstOff srcOff : Int64) := OwnershipFlow.primitive copyName [(some "src", 2)]
  (atoms (copyArgs dstOff srcOff))
private def copyBetweenManaged := OwnershipFlow.primitive copyName [(some "dst", 0), (some "src", 2)]
  (atoms (copyArgs 0 0))
private def ordinaryByteRead := OwnershipFlow.ordinary (.applyDir byteAtName) (atoms [.var "dst", i 0])
private def stagedByteRead := OwnershipFlow.primitive byteAtName [(some "dst", 0)] (atoms [.var "dst", i 0])

set_option maxRecDepth 4096 in
private theorem copyToOrdinaryProjection : copyProjected [⟨"src", 0, false⟩] =
    .seq (copyFromManaged 0 0) ordinaryByteRead := by cbv

set_option maxRecDepth 4096 in
private theorem copyToStagedProjection : copyProjected [⟨"src", 0, false⟩, ⟨"dst", 0, true⟩] =
    .seq copyBetweenManaged stagedByteRead := by cbv

example : Steps (fun _ => none) copyFunctions (substMany copyBindings copyProgram) [i 7, i 99]
    (i 99) [i 99, i 99] :=
  (runSteps_sound (fuel := 64) (by cbv)).2

private theorem copyArgValues (dstOff srcOff : Int64) :
    IsValue (.tuple (copyActual dstOff srcOff)) := by
  apply IsValue.tuple
  intro v h
  simp [copyActual] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> constructor

private theorem executeCopyArgs (env : OwnershipVariables) (bindings : env.values = copyBindings)
    (before : OwnershipState Store) (dstOff srcOff : Int64) :
    ExecuteOwnership copyValues noCalls env (atoms (copyArgs dstOff srcOff))
      before before 0 0 (.tuple (copyActual dstOff srcOff)) [] := by
  apply argsOfAtoms
  · rfl
  · intro p h
    simp [copyArgs, copyActual] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rw [bindings] <;> cbv
  · intro v h
    exact (by
      cases copyArgValues dstOff srcOff with
      | tuple valid => exact valid v h)

/-- Resolve the source-leg range directly from the evaluated signed arguments. -/
private theorem copySourceLeg {values : OwnershipValues Store} {store : Store} (dstOff srcOff : Int64) :
    primitiveResolved values store copyName 2 (copyActual dstOff srcOff) (.readRange srcOff.toInt 1) := by
  simp [primitiveResolved, containerPrimitive, copyBuiltin, copyActual]
  rfl

private theorem executeCopyToOrdinary :
    ExecuteOwnership copyValues noCalls managedSource (copyFromManaged 0 0)
      (state [i 7, i 17] 0 #[i 99]) (state [i 99, i 17] 0 #[i 99] [unitValue])
      0 0 unitValue [.access 0 (.readRange 0 1)] := by
  exact .primitive (executeCopyArgs managedSource rfl _ 0 0) (copyArgValues 0 0)
    (.alias (name := "src") (old := 0) rfl (copySourceLeg 0 0) .nil)

-- The ordinary store deliberately has a stale value at src. The copy
-- reads the managed payload and the following ordinary read sees its write.
example : ExecuteOwnership copyValues noCalls managedSource (copyProjected [⟨"src", 0, false⟩])
    (state [i 7, i 17] 0 #[i 99]) (state [i 99, i 17] 0 #[i 99] [unitValue])
    0 0 (i 99) [.access 0 (.readRange 0 1)] := by
  rw [copyToOrdinaryProjection]
  apply ExecuteOwnership.seq (a := [.access 0 (.readRange 0 1)]) (b := [])
    executeCopyToOrdinary (.lit .unit)
  have operands : ExecuteOwnership copyValues noCalls managedSource (atoms [.var "dst", i 0])
      (state [i 99, i 17] 0 #[i 99] [unitValue]) (state [i 99, i 17] 0 #[i 99] [unitValue])
      0 0 (.tuple [.loc 0, i 0]) [] := by
    apply argsOfAtoms
    · rfl
    · intro p h
      simp at h
      rcases h with rfl | rfl <;> cbv
    · intro v h
      simp at h
      rcases h with rfl | rfl <;> constructor
  refine .ordinary operands (.tuple ?_) rfl ?_
  · intro v h
    simp at h
    rcases h with rfl | rfl <;> constructor
  · cbv

private def copyBefore := state [i 7, i 17] 0 #[i 99] [] [("dst", #[i 7])]
private def copyAfter := state [i 7, i 17] 0 #[i 99] [unitValue, unitValue] [("dst", #[i 99])]
private def copyBetweenActions : List OwnershipAction :=
  [.pending 0 "dst" (.copyRange 0 0 1 #[i 99]), .access 0 (.readRange 0 1)]

private theorem executeCopyToStaged :
    ExecuteOwnership copyValues noCalls managedBoth copyBetweenManaged copyBefore copyAfter
      0 0 unitValue copyBetweenActions := by
  apply ExecuteOwnership.primitive (middle := copyBefore) (actual := copyActual 0 0)
    (argumentActions := []) (actions := copyBetweenActions)
  · exact executeCopyArgs managedBoth rfl copyBefore 0 0
  · exact copyArgValues 0 0
  · apply ResolveOwnershipOperands.staged (name := "dst") (old := 0) rfl
    · simp only [primitiveResolved, copyBuiltin, copyActual]
      refine ⟨#[i 99], ?_, ?_⟩
      · cbv
      · simp [containerPrimitive, copyBuiltin]
        rfl
    · exact .alias (name := "src") (old := 0) rfl (copySourceLeg 0 0) .nil

example : ExecuteOwnership copyValues noCalls managedBoth
    (copyProjected [⟨"src", 0, false⟩, ⟨"dst", 0, true⟩]) copyBefore
    (state [i 7, i 17] 0 #[i 99] [i 99, unitValue, unitValue] [("dst", #[i 99])])
    0 0 (i 99) (copyBetweenActions ++ [.pending 0 "dst" (.load 0)]) := by
  rw [copyToStagedProjection]
  apply ExecuteOwnership.seq (a := copyBetweenActions) (b := [.pending 0 "dst" (.load 0)])
    executeCopyToStaged (.lit .unit)
  apply ExecuteOwnership.primitive (middle := copyAfter) (actual := [.loc 0, i 0])
    (argumentActions := []) (actions := [.pending 0 "dst" (.load 0)])
  · apply argsOfAtoms
    · rfl
    · intro p h
      simp at h
      rcases h with rfl | rfl <;> cbv
    · intro v h
      simp at h
      rcases h with rfl | rfl <;> constructor
  · apply IsValue.tuple
    intro v h
    simp at h
    rcases h with rfl | rfl <;> constructor
  · apply ResolveOwnershipOperands.staged (name := "dst") (old := 0) rfl _ .nil
    simp [primitiveResolved, containerPrimitive, byteAtBuiltin]
    rfl

private def copyBoundsState := state [i 7, i 17] 0 #[i 99]

-- The source range is checked before the ordinary write. Destination
-- failure is also recorded in the action list, so replay sees the trap.
example : ExecuteOwnership copyValues noCalls managedSource (copyFromManaged 0 1)
    copyBoundsState copyBoundsState 0 0 (.trap .hostTrap) [.access 0 (.readRange 1 1)] := by
  exact .primitive (executeCopyArgs managedSource rfl _ 0 1) (copyArgValues 0 1)
    (.alias (name := "src") (old := 0) rfl (copySourceLeg 0 1) .nil)

example : ExecuteOwnership copyValues noCalls managedSource (copyFromManaged 1 0)
    copyBoundsState copyBoundsState 0 0 (.trap .hostTrap) [.access 0 (.readRange 0 1), .hostTrap] := by
  exact .primitive (executeCopyArgs managedSource rfl _ 1 0) (copyArgValues 1 0)
    (.alias (name := "src") (old := 0) rfl (copySourceLeg 1 0) .nil)

example (heap : Bool) :
    runOwnership heap false copyBoundsState.owned [.access 0 (.readRange 1 1)] =
      .error (.inr .hostTrap) ∧
    runOwnership heap false copyBoundsState.owned [.access 0 (.readRange 0 1), .hostTrap] =
      .error (.inr .hostTrap) := by cases heap <;> exact ⟨rfl, rfl⟩

example (heap : Bool) :
    (runOwnership heap false copyBefore.owned
      (copyBetweenActions ++ [.pending 0 "dst" (.load 0)])).map (fun memory => memory.observed) =
    .ok [i 99, unitValue, unitValue] := by cases heap <;> rfl

private def ordinarySource : OwnershipVariables := ⟨copyBindings, [("dst", (0, true))]⟩

-- Without a managed source operand, a managed destination still reads
-- the ordinary store and leaves that store untouched.
example : ExecuteOwnership copyValues noCalls ordinarySource
    (.primitive copyName [(some "dst", 0)] (atoms (copyArgs 0 0)))
    copyBefore (state [i 7, i 17] 0 #[i 99] [unitValue] [("dst", #[i 17])])
    0 0 unitValue [.pending 0 "dst" (.copyRange 0 0 1 #[i 17])] := by
  apply ExecuteOwnership.primitive (middle := copyBefore) (actual := copyActual 0 0)
    (argumentActions := []) (actions := [.pending 0 "dst" (.copyRange 0 0 1 #[i 17])])
  · exact executeCopyArgs ordinarySource rfl copyBefore 0 0
  · exact copyArgValues 0 0
  · apply ResolveOwnershipOperands.staged (name := "dst") (old := 0) rfl _ .nil
    simp only [primitiveResolved, copyBuiltin, copyActual]
    refine ⟨#[i 17], ⟨1, i 17, rfl, rfl, rfl⟩, ?_⟩
    simp [containerPrimitive, copyBuiltin]
    rfl

set_option maxRecDepth 4096 in
example : copyProjected [] = .seq (.ordinary (.applyDir copyName) (atoms (copyArgs 0 0)))
    ordinaryByteRead := by cbv

-- Regression checks for scopeBuiltin epoch stability in ContainerOwnership.lean:
-- (a) a scope builtin with no buffer operands (e.g. printLn) allows an argument
--     that calls a borrower and advances the container's epoch;
-- (b) a scope builtin with a buffer operand (e.g. arrayGet) rejects a sibling
--     argument that advances the container's epoch.
private def borrowTouchSpec : ContainerSpec :=
  ⟨"$gs$owned$0$0$touch", some (0, some 0), [], [], [], []⟩

private def scopeEpochInput : OwnershipInput :=
  ⟨[borrowTouchSpec], [], [], some "record"⟩

#guard (checkOwnedExpr 16 scopeEpochInput layout 0 false
  (.applyDir "$gs$scope$printLn" [.applyDir "$gs$owned$0$0$touch" [.var "record"]])).isSome

#guard (checkOwnedExpr 16 scopeEpochInput layout 0 false
  (.applyDir readName [.var "snapshot", .applyDir "$gs$owned$0$0$touch" [.var "record"]])).isNone

-- First-class join / joinrec / jump regression checks:
-- `OwnershipFlow` / `ExecuteOwnership` preserves Core `Step` semantics exactly rather
-- than projecting joins into `seq` or `loop`, and rejects stale aliases across jumps.
private def joinNonRecUnusedExpr : Expr :=
  .join false "$unused" [] (i 99) (i 7)
private def joinRecUnusedExpr : Expr :=
  .join true "$unused" [] (.lit (.bool true)) (.lit (.bool false))
private def joinJumpArgExpr : Expr :=
  .join false "$j" ["x"] (.var "x") (.jump "$j" [i 42])

#guard (checkOwnedExpr 16 input layout 0 false joinNonRecUnusedExpr).isSome
#guard (checkOwnedExpr 16 input layout 0 false joinRecUnusedExpr).isSome
#guard (checkOwnedExpr 16 input layout 0 false joinJumpArgExpr).isSome

-- Stale alias rejection across join/joinrec replacement boundaries:
#guard (checkOwnershipFlow [("fresh", true), ("snapshot", false)]
  (.join false "$j" [] lengthFlow (.replace "fresh"))).isNone
#guard (checkOwnershipFlow [("fresh", true), ("snapshot", false)]
  (.join true "$loop" [] (.seq (.replace "fresh") lengthFlow) .pure)).isNone

private def joinNonRecUnusedFlow : OwnershipFlow :=
  .join false "$unused" [] (.atom (i 99)) (.atom (i 7))
private def joinRecUnusedFlow : OwnershipFlow :=
  .join true "$unused" [] (.atom (.lit (.bool true))) (.atom (.lit (.bool false)))
private def joinJumpArgFlow : OwnershipFlow :=
  .join false "$j" ["x"] (.atom (.var "x")) (.jump "$j" (.args [.atom (i 42)]))

example : Steps (fun _ => none) (fun _ => none) joinNonRecUnusedExpr [] (i 7) [] :=
  (runSteps_sound (fuel := 32) (by cbv)).2

example : Steps (fun _ => none) (fun _ => none) joinRecUnusedExpr [] (.lit (.bool false)) [] :=
  (runSteps_sound (fuel := 32) (by cbv)).2

example : Steps (fun _ => none) (fun _ => none) joinJumpArgExpr [] (i 42) [] :=
  (runSteps_sound (fuel := 32) (by cbv)).2

example : ExecuteOwnership coreValues noCalls ⟨[], []⟩ joinNonRecUnusedFlow
    (state [] 0 #[i 1]) (state [] 0 #[i 1]) 0 0 (i 7) [] :=
  .joinVal (.atom (evalLiteral [] [] (.int 7))) (.lit (.int 7))

example {finish m actions} :
    ¬ ExecuteOwnership coreValues noCalls ⟨[], []⟩ joinNonRecUnusedFlow
      (state [] 0 #[i 1]) finish 0 m (i 99) actions := by
  intro run
  cases run with
  | joinVal h _ => cases h with
    | atom hev =>
      have h0 := evalLiteral [] [] (.int 7)
      have eq := h0.symm.trans hev
      cases eq
  | joinJumpHitNonRec h _ _ _ => cases h with
    | atom hev =>
      have h0 := evalLiteral [] [] (.int 7)
      have eq := h0.symm.trans hev
      cases eq

example : ExecuteOwnership coreValues noCalls ⟨[], []⟩ joinRecUnusedFlow
    (state [] 0 #[i 1]) (state [] 0 #[i 1]) 0 0 (.lit (.bool false)) [] :=
  .joinVal (.atom (evalLiteral [] [] (.bool false))) (.lit (.bool false))

example {finish m actions} :
    ¬ ExecuteOwnership coreValues noCalls ⟨[], []⟩ joinRecUnusedFlow
      (state [] 0 #[i 1]) finish 0 m unitValue actions := by
  intro run
  cases run with
  | joinVal h _ => cases h with
    | atom hev =>
      have h0 := evalLiteral [] [] (.bool false)
      have eq := h0.symm.trans hev
      cases eq
  | joinJumpHitRec h _ _ _ => cases h with
    | atom hev =>
      have h0 := evalLiteral [] [] (.bool false)
      have eq := h0.symm.trans hev
      cases eq

example : ExecuteOwnership coreValues noCalls ⟨[], []⟩ joinJumpArgFlow
    (state [] 0 #[i 1]) (state [] 0 #[i 1]) 0 0 (i 42) [] := by
  apply ExecuteOwnership.joinJumpHitNonRec (actual := [i 42]) (first := []) (rest := [])
    (middle := state [] 0 #[i 1])
  · exact .jump
      (.argsCons (a := []) (b := []) (.atom (evalLiteral [] [] (.int 42))) (.lit _) .argsNil)
      (.tuple (by intro v mem; simp at mem; subst v; exact .lit _))
  · exact .tuple (by intro v mem; simp at mem; subst v; exact .lit _)
  · rfl
  · exact .atom (by cbv)
