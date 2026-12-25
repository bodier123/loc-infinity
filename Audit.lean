import Goal
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` at the project root. -/

open Lean

-- A new proof file must be reachable from the default build.
run_cmd do
  let env ← getEnv
  let dirs := ["Werner", "Dichotomy", "Merge"]
  for dir in dirs do
    for file in ← System.FilePath.walkDir dir do
      if file.extension == some "lean" then
        let mod := (String.intercalate "." (file.withExtension "").components).toName
        unless env.header.moduleNames.contains mod do
          throwError "Missing import for {file} in the Goal dependency tree"

-- Check all theorems, including generated ones, and safe definitions.
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms := 0
  let libs := [`Werner, `Dichotomy, `Merge, `Goal]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if libs.any (·.isPrefixOf mod) then
        match info with
        | .axiomInfo a => unless a.isUnsafe do throwError "Project axiom {name}"
        | .thmInfo _ =>
          thms := thms + 1
          roots := roots.push name
        | .defnInfo _ | .opaqueInfo _ =>
          unless info.isUnsafe do roots := roots.push name
        | _ => pure ()
  let check : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, report) := (check.run env).run {}
  for a in report.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected transitive axiom {a}"
  logInfo m!"Checked {thms} theorem declarations. Axioms {report.axioms}"

-- In the paper, each Lean reference is relative to Werner.Merge.
run_cmd do
  let env ← getEnv
  let paper ← IO.FS.readFile "paper/main.tex"
  let refs := (paper.splitOn "\\lean{").drop 1
  if refs.isEmpty then throwError "No Lean references in paper/main.tex"
  for ref in refs do
    let name := ("Werner.Merge." ++ (ref.takeWhile (· != '}'))).toName
    unless env.contains name do throwError "Unknown declaration in paper/main.tex: {name}"
  logInfo m!"Checked {refs.length} references in the paper"

-- Check types as well as names. Extra hypotheses would break these examples.
open Werner Werner.Merge

example : density candidate ∧ swapMean candidate = -1/181 ∧ ¬ separable candidate := witness
example (n : ℕ) (hn : n ≤ 5) : AllMeasurementsLocal n := Lending.through_five hn
example (n : ℕ) (hn : n ≤ 5) : Lending.Pooled n := Lending.pooled_through_five hn
example (n : ℕ) (hn : 27 ≤ n) : ¬ Lending.PairSafe n := Lending.Probe.pair_failure hn
example (n : ℕ) (hn : 0 < n) : Lending.Probe.pairValue n < 0 ↔ 27 ≤ n :=
  Lending.Probe.probe_iff hn
example (n : ℕ) (hn : 0 < n) (z : Lending.Seeds n) :
    let p := Lending.Probe.row hn z
    let r := Lending.Probe.scores hn z
    0 ≤ ∑ i, ∑ j, p i * p j * |r i - r j| := Lending.Probe.pooled hn z
example (h : ∀ n, 6 ≤ n → Lending.Pooled n) : ¬ LocEqSep8 :=
  (Lending.via_pooling h).2.2.2

-- Combined charges, the full-pool obstruction and its exact positive row.
example (n : ℕ) (hn : n ≤ 11) : AllMeasurementsLocal n := Lending.through_eleven hn
example (n : ℕ) (hn : n ≤ 11) : Lending.Pooled n := Lending.pooled_through_eleven hn
example (n : ℕ) : Lending.Wheel.fullValue n < 0 ↔ 76 ≤ n := Lending.Wheel.full_iff n
example (n : ℕ) (hn : 76 ≤ n) : ¬ Lending.Pooled n := Lending.pooled_failure hn
example : ¬ (∀ n, 6 ≤ n → Lending.Pooled n) := Lending.pooling_route_fails
example (n : ℕ) (r : ListFn (Lending.Seeds n) (Lending.Wheel.Label n))
    (hr : r ∈ Lending.testSpace n (Lending.Wheel.Label n)) :
    value (Lending.law n) (Lending.signedRow (Lending.Wheel.measure n)) r ≤
      ceiling (Lending.law n) r := Lending.Wheel.below_ceiling r hr

-- The convex third score and its pointwise versus averaged guarantees.
open Lending.Probe in
example (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    meanMix hn t = meanMix hn (1/2) ∧ 0 ≤ meanMix hn t ∧
      ((∀ z, 0 ≤ mix hn t z) ↔ inRange n t) :=
  ⟨mean_convex hn ht ht', mean_nonnegative hn t, pointwise_iff hn ht ht'⟩
open Lending.Probe in
example (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ n (hn : 0 < n) z, 0 ≤ mix hn t z) ↔ t = 1/2 := uniform_iff ht ht'

example (n : ℕ) (hn : n ≤ 14) : AllMeasurementsLocal n := Lending.through_fourteen hn
example (n : ℕ) (hn : n ≤ 14) : Lending.Pooled n := Lending.pooled_through_fourteen hn
example : (∀ n, 15 ≤ n → AllMeasurementsLocal n) ↔ localPowers candidate :=
  Lending.from_fifteen_iff

-- The improvement at 15 uses normalization across labels.
example (n : ℕ) (hn : n ≤ 15) : Lending.Pooled n := Lending.pooled_through_fifteen hn
example (n : ℕ) (hn : n ≤ 15) : AllMeasurementsLocal n := Lending.through_fifteen hn
example : (∀ n, 16 ≤ n → AllMeasurementsLocal n) ↔ localPowers candidate :=
  Lending.from_sixteen_iff
