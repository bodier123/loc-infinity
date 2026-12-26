import Lean.Replay

/-!
Run after `make build` with `lake env lean --run checks/Replay.lean`.
Recheck the project in an environment containing only its external imports.
The standard Lean replayer skips unsafe and partial declarations, so count
these separately and check that every safe project declaration was restored.
-/

open Lean

-- Derive the structural comparisons missing in Lean 4.33 for this script.
deriving instance BEq for Lean.QuotKind, Lean.QuotVal, Lean.InductiveVal
deriving instance BEq for Lean.ConstantInfo

private def project (n : Name) : Bool :=
  [`Werner, `Dichotomy, `Merge, `Goal, `Solution].any (·.isPrefixOf n)

-- Lean's kernel replayer compares regenerated constructors and recursors.
-- Also require every safe, nonpartial entry to be present with its original type.
private def recheck (cs : Std.HashMap Name ConstantInfo) (env : Environment) : IO Unit := do
  let checked := (← Environment.replay cs env).toKernelEnv
  for (n, c) in cs do
    unless c.isUnsafe || c.isPartial do
      let some rebuilt := checked.find? n
        | throw <| IO.userError s!"Missing after replay: {n}"
      unless c.type == rebuilt.type && c.levelParams == rebuilt.levelParams do
        throw <| IO.userError s!"Type mismatch after replay: {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Walk only the project files. Importing Goal into a second environment
  -- would load Mathlib twice. The private part includes all theorem bodies.
  let mut todo := [`Goal, `Solution]
  -- The submission imports only its own proof. Replay other research too.
  for file in ← System.FilePath.walkDir "Solution" do
    if file.extension == some "lean" then
      todo := (String.intercalate "." (file.withExtension "").components).toName :: todo
  let mut seen : NameSet := ∅
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut modules : Nat := 0
  let mut repeats : Nat := 0
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    unless seen.contains mod do
      seen := seen.insert mod
      let path ← findOLean mod
      let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
        OLeanLevel.private.adjustFileName path]
      let some (data, _) := parts[2]? | throw <| IO.userError s!"Missing private part for {mod}"
      modules := modules + 1
      for i in data.imports do
        if project i.module then
          todo := i.module :: todo
        else if !imports.any (·.module == i.module) then
          imports := imports.push i
      for c in data.constants do
        if let .axiomInfo a := c then
          unless a.isUnsafe do throw <| IO.userError s!"Project axiom {c.name}"
        -- Repeated generated declarations must agree before de-duplication.
        if let some prev := constants[c.name]? then
          unless prev == c do throw <| IO.userError s!"Conflicting declarations: {c.name}"
          repeats := repeats + 1
        else
          constants := constants.insert c.name c
  unless modules > 0 && constants.contains `Werner.Merge.Lending.Pooled &&
      constants.contains `AllCopies.scale do
    throw <| IO.userError "Missing project declarations"
  let external ← importModules imports {}
  if external.header.moduleNames.any project then
    throw <| IO.userError "Unexpected project module in the external environment"
  let mut skipped : Nat := 0
  let mut thms : Nat := 0
  let mut unsafeAxioms : Nat := 0
  for (name, c) in constants do
    if c.isUnsafe || c.isPartial then
      skipped := skipped + 1
      if c matches .axiomInfo _ then
        unsafeAxioms := unsafeAxioms + 1
    else
      if (external.toKernelEnv.find? name).isSome then
        throw <| IO.userError s!"Declaration already present before replay: {name}"
      if c matches .thmInfo _ then thms := thms + 1
  IO.println s!"Checked {repeats} repeated declarations for equality."
  IO.println s!"Excluded {skipped} unsafe or partial entries including {unsafeAxioms} unsafe axioms."
  IO.println s!"Rechecking {modules} project modules over {imports.size} direct external imports."
  recheck constants external
  IO.println s!"Kernel replay passed for {constants.size - skipped} declarations ({thms} theorems)."
