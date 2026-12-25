import Lean.Replay

/-!
Run after building Goal with `lake env lean --run checks/Replay.lean`.
Recheck the project in an environment containing only its external imports.
The standard Lean replayer skips unsafe and partial declarations, so count
these separately and check that every safe project declaration was restored.
-/

open Lean

private def project (n : Name) : Bool :=
  [`Werner, `Dichotomy, `Merge, `Goal].any (·.isPrefixOf n)

-- Lean's kernel replayer compares regenerated constructors and recursors.
-- Also require every safe, nonpartial entry to be present with its original type.
private def recheck (cs : Std.HashMap Name ConstantInfo) (env : Environment) : IO Unit := do
  let checked ← env.toKernelEnv.replay cs
  for (n, c) in cs do
    unless c.isUnsafe || c.isPartial do
      let some rebuilt := checked.find? n
        | throw <| IO.userError s!"Missing after replay: {n}"
      unless c.type == rebuilt.type && c.levelParams == rebuilt.levelParams do
        throw <| IO.userError s!"Type mismatch after replay: {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Goal}] {}
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for mod in source.header.moduleNames, data in source.header.moduleData do
    if project mod then
      modules := modules + 1
      for i in data.imports do
        unless project i.module || imports.any (·.module == i.module) do
          imports := imports.push i
      for c in data.constants do
        if let .axiomInfo a := c then
          unless a.isUnsafe do throw <| IO.userError s!"Project axiom {c.name}"
        -- Generated equation and congruence theorems can occur in multiple modules.
        if let some prev := constants[c.name]? then
          unless prev == c do throw <| IO.userError s!"Conflicting declarations: {c.name}"
        else
          constants := constants.insert c.name c
  unless modules > 0 && constants.contains `Werner.Merge.Lending.Pooled do
    throw <| IO.userError "Missing project declarations"
  let external ← importModules imports {}
  if external.header.moduleNames.any project then
    throw <| IO.userError "Unexpected project module in the external environment"
  let mut skipped := 0
  let mut thms := 0
  let mut unsafeAxioms := 0
  for (name, c) in constants do
    if c.isUnsafe || c.isPartial then
      skipped := skipped + 1
      if c matches .axiomInfo _ then
        unsafeAxioms := unsafeAxioms + 1
    else
      if (external.toKernelEnv.find? name).isSome then
        throw <| IO.userError s!"Declaration already present before replay: {name}"
      if c matches .thmInfo _ then thms := thms + 1
  IO.println s!"Excluded {skipped} unsafe or partial entries including {unsafeAxioms} unsafe axioms."
  IO.println s!"Rechecking {modules} project modules over {imports.size} direct external imports."
  recheck constants external
  IO.println s!"Kernel replay passed for {constants.size - skipped} declarations ({thms} theorems)."
