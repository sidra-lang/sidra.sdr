import CoreSidra

open CoreSidra

private def splitChunks {α : Type} (numChunks : Nat) (xs : List α) : List (List α) :=
  let arr := xs.toArray
  let n := arr.size
  if n == 0 || numChunks <= 1 then [xs]
  else
    let k := min numChunks n
    let chunkSize := max 1 ((n + k - 1) / k)
    Id.run do
      let mut out : Array (List α) := #[]
      let mut idx : Nat := 0
      while idx < n do
        let stop := min (idx + chunkSize) n
        out := out.push (arr.extract idx stop).toList
        idx := stop
      return out.toList

private def awaitAllOk (tasks : List (Task (Except String Unit))) : Except String Unit :=
  tasks.foldl (fun acc t =>
    match acc with
    | .error err => .error err
    | .ok () => t.get) (.ok ())

/-- Parallel whole-program verifier using `buildFirstMap` (proven extensionally equal to
    `Program.toAdtEnv` / `Program.toFunEnv` via `toFastAdtEnv_eq` / `toFastFunEnv_eq` and
    `checkProgramEscapeSpecsFast_eq`) and `Task.spawn` across independent function chunks. -/
private def checkProgramParallel (prog : Program) : IO (Except String Unit) := do
  let allFuns := prog.allFuns
  if allFuns.length < 64 then
    return checkProgram prog
  let adtMap := buildFirstMap AdtDef.name prog.adts
  let funMap := buildFirstMap FunDef.name allFuns
  let Δ : AdtEnv := fun name => adtMap[name]?
  let Φ : FunEnv := fun name => funMap[name]?
  let sendAdts := computeSendAdts prog.adts
  if !checkSendAdtsClosed Δ sendAdts then
    return .error "internal error: computed Send ADT set is not closed"
  let numWorkers : Nat := 8
  let funChunks := splitChunks numWorkers prog.funs
  let allFunChunks := splitChunks numWorkers allFuns
  let typeTasks := funChunks.map (fun chunk =>
    Task.spawn (prio := .dedicated) fun () => checkFunList Δ Φ sendAdts chunk)
  let exhTasks := allFunChunks.map (fun chunk =>
    Task.spawn (prio := .dedicated) fun () => checkProgramExhaustive Δ chunk)
  let escBodyTasks := allFunChunks.map (fun chunk =>
    Task.spawn (prio := .dedicated) fun () =>
      if chunk.all (fun fd => exprHasNoLocs fd.body && exprClosedUnderParams fd.params fd.body) then
        .ok ()
      else
        .error "program contains invalid static function body (runtime loc or unbound variable)")
  let escSpecTask := Task.spawn (prio := .dedicated) fun () =>
    if !(noDupIdents (prog.stackAllocs.map FnStackSpec.fnName)) then
      .error "duplicate function entry in stack-allocs specifications"
    else
      checkProgramEscapeSpecsFast funMap prog.stackAllocs
  let gcTask := Task.spawn (prio := .dedicated) fun () =>
    match checkEmittedGcMasks prog.layoutAdts prog.hasGcMasks prog.gcMasks with
    | .error err => .error err
    | .ok () =>
      if checkProgramGcLayouts prog.adts then .ok ()
      else .error "GC pointer-mask layout verification failed"
  return awaitAllOk (typeTasks ++ exhTasks ++ escBodyTasks ++ [escSpecTask, gcTask])

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--verify-vcg"] =>
    match runVcgSelfCheck with
    | .error err =>
      IO.eprintln s!"VCG SELF-CHECK ERROR: {err}"
      return 1
    | .ok msg =>
      IO.println msg
      return 0
  | ["--verify-vcg", path] =>
    let src ← IO.FS.readFile path
    match Parser.parseProgram src with
    | .error err =>
      IO.eprintln s!"PARSE ERROR ({path}): {err}"
      return 1
    | .ok prog =>
      let jcs := prog.joinContracts.map (fun jc =>
        (jc.fnName, jc.label, jc.invariants, jc.decreases, jc.brkLabel, jc.paramTys))
      match verifySdrcoreProgram prog.funs prog.externs prog.vcgFormat jcs with
      | .error err =>
        IO.eprintln s!"VCG ERROR ({path}): {err}"
        return 1
      | .ok (fnCount, obs) =>
        let mut closedProved : Nat := 0
        let mut smtProved : Nat := 0
        for (fnName, ob) in obs do
          if !sformHasSym ob then
            match evalSFormClosed ob with
            | some true => closedProved := closedProved + 1
            | some false =>
              IO.eprintln s!"VCG REFUTED (Lean kernel) in '{fnName}': obligation evaluated to false"
              return 1
            | none =>
              IO.eprintln s!"VCG UNKNOWN (Lean kernel) in '{fnName}': closed obligation could not be decided"
              return 1
          else
            match emitObSmt2 ob with
            | none =>
              IO.eprintln s!"VCG FAIL-CLOSED in '{fnName}': obligation could not be exported to SMT-LIB2"
              return 1
            | some smtScript =>
              let child ← IO.Process.spawn {
                cmd := "z3"
                args := #["-in"]
                stdin := .piped
                stdout := .piped
                stderr := .piped
              }
              let (stdin, child) ← child.takeStdin
              stdin.putStr smtScript
              stdin.flush
              let stdout ← child.stdout.readToEnd
              let stderr ← child.stderr.readToEnd
              let exitCode ← child.wait
              let firstLine := (stdout.splitOn "\n").headD "" |>.trimAscii.toString
              if exitCode == 0 && firstLine == "unsat" then
                smtProved := smtProved + 1
              else
                IO.eprintln s!"VCG REFUTED/UNKNOWN (Z3: '{firstLine}', exit {exitCode}) in '{fnName}': {stderr.trimAscii.toString}"
                return 1
        IO.println s!"VERIFIED VCG SDRCORE OK ({fnCount} functions, {obs.length} VCs proved: {closedProved} in Lean kernel, {smtProved} via Z3): {path}"
        return 0
  | [path] =>
    let src ← IO.FS.readFile path
    match Parser.parseProgram src with
    | .error err =>
      IO.eprintln s!"PARSE ERROR ({path}): {err}"
      return 1
    | .ok prog =>
      match ← checkProgramParallel prog with
      | .error err =>
        IO.eprintln s!"VERIFICATION ERROR ({path}): {err}"
        return 1
      | .ok () =>
        let stackVarCount := prog.stackAllocs.foldl (fun acc s => acc + s.vars.length) 0
        let gcMaskCount := prog.gcMasks.foldl (fun acc s => acc + s.variants.length) 0
        IO.println s!"VERIFIED OK: {path} ({prog.adts.length} ADTs, {prog.funs.length} functions, {prog.externs.length} externs, {stackVarCount} stack-promoted cells, {prog.scopedAllocs} checked scoped allocations, {gcMaskCount} LP64 GC variant masks — guaranteed ¬IsStuck, ¬MatchFailure, ¬HasDataRace across Task/MVar/Chan/Actor, ¬DanglingStackAccess, & exact LP64 40-bit GC pointer masks)"
        return 0
  | ["--eval", fnName, path] =>
    let src ← IO.FS.readFile path
    match Parser.parseProgram src with
    | .error err =>
      IO.eprintln s!"PARSE ERROR ({path}): {err}"
      return 1
    | .ok prog =>
      match ← checkProgramParallel prog with
      | .error err =>
        IO.eprintln s!"VERIFICATION ERROR ({path}): {err}"
        return 1
      | .ok () =>
        match prog.funs.find? (·.name == fnName) with
        | none =>
          IO.eprintln s!"EVAL ERROR ({path}): unknown function '{fnName}'"
          return 1
        | some fd =>
          if !fd.params.isEmpty then
            IO.eprintln s!"EVAL ERROR ({path}): function '{fnName}' must take 0 parameters"
            return 1
          else
            match runSteps prog.toAdtEnv prog.toFunEnv 1000000 fd.body [] with
            | .error err =>
              IO.eprintln s!"EVAL ERROR ({path}): {err}"
              return 1
            | .ok (val, _) =>
              IO.println (formatEvalValue val)
              return 0
  | _ =>
    IO.eprintln "Usage: sidra-check [--eval <fn> | --verify-vcg [program.sdrcore]] <program.sdrcore>"
    return 2
