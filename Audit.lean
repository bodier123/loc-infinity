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

-- Pin the quantifiers and the actual prior, including the complete ordered sum.
open Werner.Merge.Lending

example (n : ℕ) : Pooled n ↔
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : POVM n A)
      (r : ListFn (Seeds n) A), r ∈ testSpace n A →
        0 ≤ (law n).E (signedTotal (signedRow M) r) := Iff.rfl
example (n : ℕ) (hn : n ≤ 14) : PairSafe n := JointFlip.safe hn
example (n : ℕ) (hn : n ≤ 14) : Pooled n := pooled_through_fourteen hn
example (n : ℕ) (hn : 4911135 ≤ n) : ¬ Pooled n := not_pooled hn
example : ¬ ∀ n, Pooled n := not_all_pooled
example : ¬ ∀ n, 6 ≤ n → Pooled n := not_via_pooling_input
example (n : ℕ) (hn : 4911135 ≤ n) :
    Angular.scores n ∈ testSpace n Bool ∧
    (law n).E (signedTotal (signedRow (Angular.binary n)) (Angular.scores n)) < 0 :=
  ⟨Angular.admissible n, Angular.negative hn⟩
example (n : ℕ) (hn : 4911135 ≤ n) :
    ∃ D : POVM n Bool, (law n).E (signedTotal (signedRow (Angular.binary n))
      (fun b => response (bob n) (D.op b))) < 0 := Angular.negative_binary hn
example (n : ℕ) :
    ∃ J : Joint (law n) Bool, ∀ r ∈ testSpace n Bool,
      J.law r = value (law n) (signedRow (Angular.binary n)) r := Angular.simulated n
example : ∃ j k : ℕ, 15 ≤ j ∧ j ≤ 27 ∧ j ≤ k ∧ k ≤ 4911135 ∧
    (∀ n, PairSafe n ↔ n < j) ∧ (∀ n, Pooled n ↔ n < k) := failure_windows
example (n : ℕ) (hn : 0 < n) (t : ℝ) :
    0 ≤ (law n).E (Probe.payout hn t) := Probe.affine_nonnegative hn t
example (t : ℝ) :
    (∀ n, ∀ h : 0 < n, ∀ z, 0 < mass z → 0 ≤ Probe.payout h t z) ↔ t = 1/2 :=
  Probe.all_pointwise_iff t

-- Keep the statements about the state separate from statements about a prior.
example (n : ℕ) (hn : n ≤ 29) : AllMeasurementsLocal n := through_twenty_nine hn
example : ¬ PairSafe 27 ∧ AllMeasurementsLocal 27 :=
  pair_failure_with_locality le_rfl (by decide)
example : localPowers candidate ↔ ∀ n, 30 ≤ n → AllMeasurementsLocal n :=
  from_thirty_iff
example : localPowers candidate ↔ ∀ m, ∃ n, m ≤ n ∧ AllMeasurementsLocal n :=
  cofinal_iff

-- These obstructions concern the older frame construction.
example {Ω : Type} [TopologicalSpace Ω] [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (F : Frame Ω 1) (size : Fintype.card Ω ≤ 5000000000) :
    ¬ WeightedPairs F ∧ ∃ M : POVM 1 Bool, ¬ RayProof F M :=
  HeavyAtom.small_support F size
example (z : Six.Seed) : ¬ WeightedPairs Six.frame ∧
    ¬ RayProof Six.frame (HeavyAtom.binary Six.frame z) ∧
    Exact Six.frame (HeavyAtom.binary Six.frame z) := HeavyAtom.six_failure z
example : ∃ N : ℕ, ∀ n ≥ N, ∃ (M : POVM n Bool) (r : ListFn (Six.BlockSeed n) Bool),
    r ∈ tests (Six.finiteFrame n) Bool ∧
    (Six.prior n).E (signedTotal (signed (Six.finiteFrame n) M) r) < 0 :=
  FiniteObstruction.six_eventual
