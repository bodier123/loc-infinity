import Goal
import Solution
import Solution.Barrier
import Solution.ExclusionBell
import Solution.SpinSeparation
import Solution.SpinTail
import Solution.Matching.Spin
import Solution.Repetition.Powers
import Solution.Steering.Local
import Solution.Marginals.Menus
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` at the project root. -/

open Lean

-- Check both the pinned Goal library and the separately built Solution modules.
run_cmd do
  let env ← getEnv
  let dirs := ["Werner", "Dichotomy", "Merge", "Solution"]
  for dir in dirs do
    for file in ← System.FilePath.walkDir dir do
      if file.extension == some "lean" then
        let mod := (String.intercalate "." (file.withExtension "").components).toName
        unless env.header.moduleNames.contains mod do
          throwError "Missing import for {file} in the audit dependency tree"

-- Check all theorems, including generated ones, and safe definitions.
run_cmd do
  let env ← getEnv
  -- Generated declarations may be shared by multiple modules.
  let mut roots : NameSet := ∅
  let mut thms : Nat := 0
  let libs := [`Werner, `Dichotomy, `Merge, `Goal, `Solution]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if libs.any (·.isPrefixOf mod) then
      for info in data.constants do
        let name := info.name
        match info with
        | .axiomInfo a => unless a.isUnsafe do throwError "Project axiom {name}"
        | .thmInfo _ =>
          unless roots.contains name do thms := thms + 1
          roots := roots.insert name
        | .defnInfo _ | .opaqueInfo _ =>
          unless info.isUnsafe do roots := roots.insert name
        | _ => pure ()
  let mut used : NameSet := ∅
  for n in roots do
    unless (env.toKernelEnv.find? n).isSome do
      throwError "Missing project declaration {n}"
    for a in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected transitive axiom {a} in {n}"
      used := used.insert a
  logInfo m!"Checked {thms} theorem declarations. Axioms {used.toList}"

-- Resolve full names and the namespace local to each note.
run_cmd do
  let env ← getEnv
  for (path, ns) in [("paper/main.tex", "Werner.Merge."),
                     ("paper/pairs.tex", "Werner.Merge."),
                     ("paper/judge.tex", "Werner.AllN."),
                     ("paper/Alignment.tex", "Werner.Alignment.")] do
    let paper ← IO.FS.readFile path
    let refs := (paper.splitOn "\\lean{").drop 1
    if refs.isEmpty then throwError "No Lean references in {path}"
    for ref in refs do
      let raw := ref.takeWhile (· != '}')
      let name := (if raw.startsWith "Werner." then raw else ns ++ raw).toName
      unless env.contains name do throwError "Unknown declaration in {path}: {name}"
    logInfo m!"Checked {refs.length} references in {path}"

-- Check types as well as names. Extra hypotheses would break these examples.
open Werner Werner.Merge

example : wernerState.m = candidate ∧ swapMean candidate = -1/181 ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState := witness
example : ¬ MState.IsSeparable wernerState := entangled_physlib

-- Check the original conjecture and the finite reduction on raw matrices.
open scoped ComplexOrder Kronecker in
example : LocEqSep8 ↔ ∀ R : PairMatrix, R.PosSemidef ∧ R.trace = 1 →
    (matrixLocalPowers R ↔ R ∈ convexHull ℝ
      {T | ∃ P Q : Single, (P.PosSemidef ∧ P.trace = 1) ∧
        (Q.PosSemidef ∧ Q.trace = 1) ∧ T = P ⊗ₖ Q}) := locEqSep8_iff_matrices
example (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    localParameter t ↔ matrixLocalPowers (family t) := localParameter_iff_matrices lo hi
example : matrixLocalPowers candidate ↔ ∀ n, 120 ≤ n → AllMeasurementsLocal n := by
  rw [← wernerState_matrix, matrixLocalPowers_iff, Lending.from_120_iff]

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

-- Pin the physical target, rate, endpoints and the independent direct route.
section
open Werner.AllN Filter
example (g : Gate) : g.Claim ↔ g.Intent := Gate.claim_iff_intent g
example (h : ¬ LocEqSep8) :
    ∃ ρ : MState Pair, localPowers ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ :=
  n12_iff_counterexample.mp h
example (h : ¬ LocEqSep) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
      (ρ : MState (ι × κ)), localPowersOn ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ :=
  any_iff_counterexample.mp h
example (s : ℕ → ℝ) : Scaling s ↔ (∀ n, 0 < n → Safe n (s n)) ∧
    ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C ≤ (n:ℝ)*s n := Iff.rfl
example (s : ℕ → ℝ) : SomeWerner s ↔ Certified s ∧ 0 < limsup s atTop := Iff.rfl
example (s : ℕ → ℝ) : FixedW s ↔ Certified s ∧ 1 ≤ limsup s atTop := Iff.rfl
example : (∃ s, SomeWerner s) ↔ ∃ t ∈ Set.Ioc (0:ℝ) 1, localParameter t := someWerner_iff
example : (∃ s, FixedW s) ↔ localPowers wernerState := fixedW_iff
example : localPowers wernerState ↔
    ∀ t ∈ Set.Ioo (0:ℝ) (1/181), ∀ m : ℕ, 120 ≤ m → ∃ n ≥ m, LocalAt n t :=
  cofinal_below_iff
example {s : ℕ → ℝ} (h : SomeWerner s) : ¬ LocEqSep8 := h.refutes
example {ρ : MState Pair} (h : localPowers ρ) (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep8 :=
  refute_of_state h e
example {ρ : MState (Fin 9 × Fin 17)} (h : localPowersOn ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep := refute_any h e
example : (¬ LocEqSep8) → ¬ LocEqSep := refute_of_eight
example (ρ : MState Pair) : localPowersOn ρ ↔ localPowers ρ := Iff.rfl
end

-- Pin the quantifiers and the actual prior, including the complete ordered sum.
open Werner.Merge.Lending

example (n : ℕ) : Pooled n ↔
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A)
      (r : ListFn (Seeds n) A), r ∈ testSpace n A →
        0 ≤ (law n).E (signedTotal (signedRow M) r) := Iff.rfl
example (n : ℕ) (hn : n ≤ 11) : PairSafe n := safe_eleven hn
example (n : ℕ) (hn : n ≤ 11) : Pooled n := pooled_through_eleven hn
example (n : ℕ) (hn : n ≤ 14) : PairSafe n := safe_fourteen hn
example (n : ℕ) (hn : n ≤ 14) : Pooled n := pooled_through_fourteen hn
example (n : ℕ) (hn : n ≤ 15) : Pooled n := pooled_through_fifteen hn
example (n : ℕ) (hn : n ≤ 15) : AllMeasurementsLocal n := through_fifteen hn
example (n : ℕ) : Pooled n ↔
    ∀ {A : Type} [Fintype A] [Nonempty A] (M D : WordPOVM n A),
      0 ≤ (law n).E (signedTotal (signedRow M) (fun i => response (bob n) (D.effects i))) :=
  pooled_iff_matching
example (n : ℕ) : Wheel.fullValue n < 0 ↔ 76 ≤ n := Wheel.full_iff n
example (n : ℕ) (hn : 76 ≤ n) : ¬ Pooled n := pooled_failure hn
example (n : ℕ) (r : ListFn (Seeds n) (Wheel.Label n)) (hr : r ∈ testSpace n (Wheel.Label n)) :
    value (law n) (signedRow (Wheel.measure n)) r ≤ ceiling (law n) r :=
  Wheel.below_ceiling r hr
example (n : ℕ) :
    (law n).E (signedTotal (signedRow (Wheel.measure n))
      (fun x => response (bob n) ((Wheel.measure n).effects x))) =
      (1/12:ℝ)*Wheel.fullValue n := Wheel.recorded_matching n
example (n : ℕ) (hn : 76 ≤ n) (i : Fin n) :
    ∃ d, (law n).E (signedTotal (signedRow (Wheel.basis i d))
      (fun x => response (bob n) ((Wheel.basis i d).effects x))) < 0 :=
  Wheel.same_basis_failure hn i
example {n : ℕ} (i : Fin n) (d : Wheel.Dial) (x : Word n) :
    let E := (Wheel.basis i d).effects x
    E * E = E ∧ E.trace = 1 ∧ Damped.Admissible E :=
  ⟨Wheel.projective i d x,Wheel.trace_basis i d x,Wheel.basis_admissible i d x⟩
example (n : ℕ) (hn : 4911135 ≤ n) : ¬ Pooled n := binary_failure hn
example : ¬ ∀ n, Pooled n := not_all_pooled
example : ¬ ∀ n, 6 ≤ n → Pooled n := pooling_route_fails
example (n : ℕ) (hn : 4911135 ≤ n) :
    Angular.scores n ∈ testSpace n Bool ∧
    (law n).E (signedTotal (signedRow (Angular.binary n)) (Angular.scores n)) < 0 :=
  ⟨Angular.admissible n, Angular.negative hn⟩
example (n : ℕ) (hn : 4911135 ≤ n) :
    ∃ D : WordPOVM n Bool, (law n).E (signedTotal (signedRow (Angular.binary n))
      (fun b => response (bob n) (D.effects b))) < 0 := Angular.negative_binary hn
example (n : ℕ) :
    ∃ J : Joint (law n) Bool, ∀ r ∈ testSpace n Bool,
      J.law r = value (law n) (signedRow (Angular.binary n)) r := Angular.simulated n
example : ∃ j k : ℕ, 15 ≤ j ∧ j ≤ 27 ∧ j ≤ k ∧ 16 ≤ k ∧ k ≤ 76 ∧
    (∀ n, PairSafe n ↔ n < j) ∧ (∀ n, Pooled n ↔ n < k) := failure_windows
example (n : ℕ) (hn : 0 < n) (t : ℝ) :
    0 ≤ (law n).E (Probe.payout hn t) := Probe.affine_nonnegative hn t
example (t : ℝ) :
    (∀ n, ∀ h : 0 < n, ∀ z, 0 < mass z → 0 ≤ Probe.payout h t z) ↔ t = 1/2 :=
  Probe.all_pointwise_iff t

example (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (law n).E (Probe.payout hn t) ≤ (law n).E (Probe.payout hn (1/2)) ↔ 0 ≤ t ∧ t ≤ 1 :=
  Probe.minimum_iff hn t
example (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∀ z, 0 ≤ Probe.payout hn t z) ↔ Probe.inRange n t :=
  Probe.convex_pointwise_iff hn ht hu

-- Keep the statements about the state separate from statements about a prior.
example (n : ℕ) (hn : n ≤ 30) : AllMeasurementsLocal n := through_thirty hn
example (n : ℕ) (lo : 27 ≤ n) (hi : n ≤ 119) : ¬ PairSafe n ∧ AllMeasurementsLocal n :=
  pair_failure_with_locality lo hi
example (n : ℕ) (lo : 76 ≤ n) (hi : n ≤ 119) : ¬ Pooled n ∧ AllMeasurementsLocal n :=
  pooled_failure_with_locality lo hi
example (n : ℕ) (hn : n ≤ 119) : AllMeasurementsLocal n := Pairs.through_119 hn
example : localPowers wernerState ↔ ∀ n, 120 ≤ n → AllMeasurementsLocal n :=
  from_120_iff
example : localPowers wernerState ↔ ∀ m, ∃ n, m ≤ n ∧ AllMeasurementsLocal n :=
  cofinal_iff

example : ¬ localPowers wernerState ↔
    ∃ k, 120 ≤ k ∧ ∀ n, AllMeasurementsLocal n ↔ n < k := violation_iff

section
local instance : TopologicalSpace Sphere.Seed := ⊥
example {n : ℕ} {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A) (h : n ≤ 30) :
    ∃ J : Joint (Sphere.law n) A, (∀ r ∈ Sphere.testSpace n A,
      J.law r = value (Sphere.law n) (Sphere.signedRow M) r) ∧
      ∀ r, (∀ i z, 0 ≤ r i z) → 2/401*value (Sphere.law n)
        (clip (Sphere.signedRow M) (response_sum _ M (fun _ _ => Sphere.K_unit _))) r ≤
          J.law r := Sphere.repair h M
end

example {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (hm : ∀ x a, Damped.Admissible ((M x).effects a)) : InLocalHull (experiment M D) :=
  Damped.local_of_admissible M D hm

example {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (h : ∀ x, Fresh.Protocol 30 (M x)) : InLocalHull (experiment M D) :=
  Sphere.local_protocol M D h

-- The larger bound in Lean has an analytic premise.
example {n : ℕ} {Ω : Type} [TopologicalSpace Ω] (F : Frame Ω n) (h : n ≤ 1026)
    (est : ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A),
      PairEstimate F M (Haar.error n)) : AllMeasurementsLocal n :=
  Haar.local_of_estimates F h est
example {n : ℕ} (h : n ≤ 1026) : 178/1000 < retained (Haar.error n) := Haar.retention1026 h
example {n : ℕ} (h : n ≤ 1024) : 29/100 < retained (Haar.error n) := Haar.retention1024 h
example {n : ℕ} (hn : 0 < n) (h : n ≤ 725) : Haar.error n < WernerAudit725.error n :=
  Haar.improves hn h

-- These obstructions concern the older frame construction.
example {Ω : Type} [TopologicalSpace Ω] [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (F : Frame Ω 1) (size : Fintype.card Ω ≤ 5950000000) :
    ¬ WeightedPairs F ∧ ∃ M : WordPOVM 1 Bool, ¬ RayProof F M :=
  HeavyAtom.small_support F size
example {Ω : Type} [TopologicalSpace Ω] [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (F : Frame Ω 1) (size : Fintype.card Ω ≤ 9720000000) :
    ∃ M : WordPOVM 1 Bool, ¬ RayProof F M := HeavyAtom.small_725 F size
example {Ω : Type} [TopologicalSpace Ω] [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (F : Frame Ω 1) (size : Fintype.card Ω ≤ 22380000000) :
    ∃ M : WordPOVM 1 Bool, ¬ PairEstimate F M (Haar.error 1) := HeavyAtom.small_haar F size
example (z : Six.Seed) : ¬ WeightedPairs Six.frame ∧
    ¬ RayProof Six.frame (HeavyAtom.binary Six.frame z) ∧
    Exact Six.frame (HeavyAtom.binary Six.frame z) := HeavyAtom.six_failure z
example : ∃ N : ℕ, ∀ n ≥ N, ∃ (M : WordPOVM n Bool) (r : ListFn (Six.BlockSeed n) Bool),
    r ∈ tests (Six.finiteFrame n) Bool ∧
    (Six.prior n).E (signedTotal (signed (Six.finiteFrame n) M) r) < 0 :=
  FiniteObstruction.six_eventual

-- Intermediate scalar lemmas. The unconditional quantum statements follow below.
example {M G : ℝ} (step : ∀ h : ℝ, 0 < h → h < 1 →
    0 ≤ (1-Werner.Alignment.coeffZC h)*M + Werner.Alignment.coeffZC h*G) : 0 ≤ G :=
  Werner.Alignment.endpointZC step

example {ι : Type} [DecidableEq ι] {b : Finset ι → ℝ}
    (hb : Werner.Alignment.Tests b) (s : Finset ι) (m : ℕ) (hm : 1 ≤ m)
    (hn : s.card ≤ 50*m) :
    (∑ t ∈ s.powerset with m ≤ t.card, |Werner.Alignment.term b t|) ≤ b ∅/2 :=
  Werner.Alignment.half_gap hb s m hm hn

-- The typed Bell statement for the original state, including all joint POVMs.
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {n : ℕ} (hu : n ≤ 30)
    (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)) :
    QIT.Bell.IsLocal (measured (onWords wernerState n) M D) := by
  rw [← local_iff, ← experiment_eq]
  exact through_thirty hu M D

example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {n : ℕ} (hn : n ≤ 50)
    (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)) :
    QIT.Bell.IsLocal (measured (onWords wernerState n) M D) :=
  Alignment.local_fifty hn M D

-- No alignment, sector, analytic or pooling hypothesis is allowed here.
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {n : ℕ} (hn : n ≤ 119)
    (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)) :
    QIT.Bell.IsLocal (measured (onWords wernerState n) M D) :=
  Pairs.local_119 hn M D

open Classical Finset in
open scoped ComplexOrder in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (hn : n ≤ 119)
    (M : X → A → Op n) (D : Y → B → Op n)
    (hm : ∀ x a, (M x a).PosSemidef) (hd : ∀ y b, (D y b).PosSemidef)
    (sm : ∀ x, ∑ a, M x a = 1) (sd : ∀ y, ∑ b, D y b = 1) :
    ∃ p : ((X → A) × (Y → B)) → ℝ, (∀ t, 0 ≤ p t) ∧ (∑ t, p t = 1) ∧
      ∀ x a y b, born (M x a) (D y b) =
        ∑ t, p t * if a = t.1 x then (if b = t.2 y then 1 else 0) else 0 :=
  Pairs.raw_119 hn M D hm hd sm sd

example : (∀ i : Fin 120, 0 < Pairs.g i.val) ∧ Pairs.g 120 < 0 := Pairs.signs
example {n : ℕ} (hn : n ≤ 119) : (3/400:ℝ) < (Pairs.g n:ℝ) / (55 * 1448^n) :=
  Pairs.margin hn

open Werner.Alignment Finset in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (hn : n ≤ 119) (m : ℕ) (hm : 1 ≤ m) (hk : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (experiment M D + ((Pairs.g n:ℝ) / (55 * 1448^n)) •
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) :=
  Pairs.perturb M D hn m hm hk ξ hξ

-- The base law precedes every choice of multipliers, even at W itself.
open Werner.Alignment Finset in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (hn : n ≤ 119) (m : ℕ) (hm : 1 ≤ m) (hk : n ≤ 50*m) :
    let δ := fun S : Finset (Fin n) => readout M D (patch S (candidate - family 0) (family 0))
    let H := (univ : Finset (Fin n)).powerset.filter fun S => m ≤ S.card
    let c := (Pairs.g n:ℝ) / (55 * 1448^n)
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,experiment M D) ∧
      ∀ ξ : Finset (Fin n) → ℝ, (∀ S ∈ H, |ξ S| ≤ 1) → ∃ q : Table X Y A B → ℝ,
        0 ≤ q ∧ decode q = (1,experiment M D + c • ∑ S ∈ H, ξ S • δ S) ∧
        ∀ t, p t/2 ≤ q t ∧ q t ≤ 3*p t/2 :=
  Pairs.shared M D hn m hm hk

open Werner.Alignment Finset in
example {ι : Type} [DecidableEq ι] {b : Finset ι → ℝ}
    (s : Finset ι) (hs : s.card = 104) (h : Tests b) :
    b ∅ / 500 ≤ ∑ t ∈ s.powerset, (-1/161:ℝ)^t.card * b t :=
  Fixed.fixed_gap s hs h

open Werner.Alignment Finset in
example : ∃ b : Finset (Fin 105) → ℝ, Tests b ∧ b ∅ = 1 ∧
    (∑ t ∈ (univ : Finset (Fin 105)).powerset, (-1/161:ℝ)^t.card * b t) < 0 :=
  Obstruction.obstruction_105

open Werner.Alignment in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → POVM A (Word n)) (D : Y → POVM B (Word n))
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (readout M D (patch ∅ scaledFlip (family 0)) +
      ∑ S ∈ Finset.univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) :=
  masked M D m hm hn ξ hξ

example {ι X Y A B : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] (M : X → POVM A ι) (D : Y → POVM B ι) :
    QIT.Bell.IsLocal (measured (Alignment.endpoint ι) M D) :=
  Alignment.endpoint_local M D

-- In (6) the reference distribution precedes the choice of all the signs.
open Werner.Alignment Finset Classical in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m) :
    let P := readout M D (patch ∅ scaledFlip (family 0))
    let δ := fun S : Finset (Fin n) => readout M D (patch S (candidate - family 0) (family 0))
    let H := (univ : Finset (Fin n)).powerset.filter fun S => m ≤ S.card
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,P) ∧
      ∀ ξ : Finset (Fin n) → ℝ, (∀ S ∈ H, |ξ S| ≤ 1) → ∃ q : Table X Y A B → ℝ,
        0 ≤ q ∧ decode q = (1,P + ∑ S ∈ H, ξ S • δ S) ∧
        ∀ t, p t/2 ≤ q t ∧ q t ≤ 3*p t/2 :=
  shared M D m hm hn

open Werner.Alignment Finset in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (k : ℕ) (hk : k+1 ≤ n)
    (aligned : ∀ j, 1 ≤ j → j ≤ k+1 →
      0 ≤ ∑ T ∈ powersetCard j univ, changeScore M D f T)
    (pos : 0 < u - baseline M D f) (hit : u - baseline M D f ≤ activeGain M D f (k+1)) :
    activeGain M D f (k+1) - activeGain M D f k < activeGain M D f (k+1)/50 :=
  step_of_alignment M D f u hu k hk aligned pos hit

open Werner.Alignment Finset in
example {X Y A B C : Type} [Fintype C] [DecidableEq C] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (c : Letter → C) (r : Letter → Fin 6)
    (inj : Function.Injective (fun i => (c i,r i))) (hM : respects c M)
    (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (m : ℕ) (low : ∀ j ∈ range (n+1), orderScore M D f j ≠ 0 → m ≤ j)
    (pos : ∀ j ∈ range (n+1), 0 ≤ orderScore M D f j) :
    score (experiment M D) f - baseline M D f ≤ (47/362)^m * (u - baseline M D f) :=
  fixed_sector_gain M D f c r inj hM u hu m low pos

-- Removing the order cutoff would make the common-law guarantee false.
open Werner.Alignment Werner.Alignment.MaskLimit in
example {n : ℕ} (hn : 74 ≤ n) :
    ¬ ∃ p q : Table Unit Unit (Word n) (Word n) → ℝ,
      decode p = (1, base n) ∧ decode q = (1, allOrders n 1) ∧
      ∀ t, p t / 2 ≤ q t := no_shared hn

open Werner.Alignment.MaskLimit in
example {n : ℕ} (hn : 74 ≤ n) : ¬ InLocalHull (allOrders n 2) := doubled hn

open Werner.Alignment.MaskLimit in
example {n : ℕ} (hn : 126 ≤ n) : ¬ InLocalHull (allOrders n 1) := unit_signs hn

-- The scale proof allows the parameter to depend on the length.
example (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ C / n ≤ 1 ∧ AllN.LocalAt n (C/n) :=
  Triad.eventually_local C hC

-- The signed obstruction needs slice relations. The Bell obstruction needs
-- the one-sided exclusion hypotheses, with every failure still recorded.
open Werner.Probes in
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] {T : Probes.Mat (ι × κ)}
    (ht : T ∈ density (ι × κ)) (he : T ∉ convexHull ℝ (productSet ι κ)) :
    ∃ (V : Finset (Probes.Vec ι)) (W : Finset (Probes.Vec κ)), V.Nonempty ∧ W.Nonempty ∧
      ∃ r : ℝ, 1 < r ∧ Costly (probe V) (probe W) T r := barrier ht he

example {H K Y Z : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
    [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z] {ρ : MState (H × K)}
    (p : Exclusion.Program K Y Z) {r : ℕ} (hit : p.Hits ρ.m r)
    (gap : ∑ y, p.error ρ.m y < r) : ¬ localPowersOn ρ := p.nonlocal hit gap

-- Keep the spin candidate, its restricted Alice theorem, and the two
-- different conclusions for the same finite menus visible separately.
example : Spin.candidate.m = Spin.state (21/100) := Spin.matrix
open scoped ComplexOrder in
example : (Spin.pt Spin.candidate.m).PosSemidef := Spin.candidate_ppt
example : ¬ QIT.IsSeparable.{0,0,0} Spin.candidate := Spin.candidate_entangled

open Werner.Spin in
example {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {Ω C : X → Type} [∀ x, Fintype (Ω x)] [∀ x, Fintype (C x)]
    (M : X → POVM A (Reg (Fin n))) (D : Y → POVM B (Reg (Fin n)))
    (P : ∀ x, Ω x → Fin n → Perturb (C x)) (w : ∀ x, Ω x → ℝ)
    (g : ∀ x, Ω x → (Fin n → C x) → A → ℝ)
    (hw : ∀ x v, 0 ≤ w x v) (hg : ∀ x v b a, 0 ≤ g x v b a)
    (hn : ∀ x v b, ∑ a, g x v b a = 1)
    (eq : ∀ x, (M x).effects = correlated (P x) (w x) (g x)) :
    QIT.Bell.IsLocal (measured (onWords Spin.candidate n) M D) :=
  correlated_local M D P w g hw hg hn eq

open scoped ComplexOrder in
open Werner.Spin.Energy in
example {I : Type} [Fintype I] [DecidableEq I] {R : Spin.Mat (Spin.Reg I)}
    (hR : R.PosSemidef) (e : R.trace = 1) (c : Letters I → ℝ)
    {m : ℕ} (hm : Fintype.card I = 10*m) {B : ℝ}
    (hb : coeffSq c ≤ (16/9) ^ Fintype.card I * B ^ 2) :
    (∑ x, tail (9*m) R x * c x)^2 ≤ Spin.Energy.rate ^ m * B ^ 2 ∧ Spin.Energy.rate < 1 :=
  ⟨tail_scaled hR e c hm hb, rate_lt⟩

open Filter Werner.Spin Werner.Spin.Two in
example {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) (hc : 1 < 15*t^2)
    {ρ : MState Spin.Joint} (hm : ρ.m = Spin.state t) :
    (∀ n, QIT.Bell.IsLocal (Two.table ρ n)) ∧
      ∀ᶠ n : ℕ in atTop, momentsOf (Two.table ρ n) ∉ Limit.honest (Fin n) :=
  separation ht hu hc hm

-- The size threshold for hiding a fixed sample of coupled inputs is
-- independent of the alphabet of inputs and of the list strategies.
open Werner.Matching in
example (Y : Type) [Fintype Y] [Nonempty Y] (r : ℕ) {C ε : ℝ}
    (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ m, Table.Replacement Y r m C ε := Table.replacement Y r hc he

open Werner.Matching in
example {I Ω X Y : Type} [Fintype I] [Fintype Ω] [Fintype X] [Fintype Y]
    [DecidableEq I] [Nonempty I] [Nonempty X] {m r : ℕ} {C ε : ℝ}
    (h : Table.Replacement Y r m C ε) (hi : m ≤ Fintype.card I)
    (x z : Ω → Fin r → X) (hx : Uniform x) (hz : Uniform z)
    (G : Ω → (Fin r → Y) → (Fin r → Y) → ℝ) (hG : ∀ w a b, |G w a b| ≤ C)
    {B : ℝ} (hB : ∀ p q : X → Y → ℝ, (∀ i, Prob (p i)) → (∀ i, Prob (q i)) →
        pay (responses p ∘ x) (responses q ∘ z) G ≤ B)
    (S T : (I → X) → I → Y) :
    pay (Table.active S ∘ x) (Table.active T ∘ z) G ≤ B + 2*ε :=
  Table.both h hi x z hx hz G hG hB S T

-- Product tests control the score of uniformly matched rows. Both score
-- tensors and their common alphabet may depend on the number of rows.
open scoped BigOperators in
open Filter Werner.Matching in
example (k : ℕ) {W V : ℝ} (hw : 0 ≤ W) (h : W < V) (R : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {K : Type} [Fintype K] (T S : (Fin k → K) → ℝ),
      Bound (liftReal T) W → (∑ a, T a ^ 2) ≤ R →
      Bound (liftReal S) W → (∑ a, S a ^ 2) ≤ R →
      (𝔼 σ : Fin k → Equiv.Perm (Fin r), ∑ b : Fin r → Fin k → K,
        (∏ j, T (shuffle σ b j)) * ∏ j, S (b j)) ≤ V^r :=
  shuffle_eventually k hw h R

-- Actual Bell nonlocality follows from a sufficient score inequality
-- on just one finite menu, independent of the dimension and state.
open Werner.Matching.Game Werner.Exclusion in
example {H C X Y : Type} [Fintype H] [DecidableEq H] [Fintype C]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq Y]
    {k : ℕ} {F : Score k X Y C} {M : Menu k X Y H} {A : C → Exclusion.Mat H}
    (h : Decodes F M A) {ρ : MState (H × H)} {v W : ℝ}
    (hv : ∑ c, value ρ.m (A c) (A c) = (v:ℂ)) (hw : 0 ≤ W)
    (hF : ProductBound F W) (gap : W < v^k) : ¬ Merge.localPowersOn ρ :=
  h.nonlocal hv hw hF gap

-- A two-sided Bell obstruction, with the original all-powers quantifiers.
example {t : ℝ} {ρ : MState Spin.Joint} (eq : ρ.m = Spin.state t)
    (loc : Merge.localPowersOn ρ) : t ≤ 385088920 / 1162261467 :=
  Spin.Detector.ceiling eq loc

open scoped ComplexOrder in
open Werner.Spin.Detector in
example : exampleState.m = Spin.state (83/250) ∧ exampleState.m.rank = 16 ∧
    (Spin.pt exampleState.m).PosSemidef ∧ ¬ QIT.IsSeparable.{0,0,0} exampleState ∧
    ¬ Merge.localPowersOn exampleState :=
  ⟨example_matrix,example_ppt_nonlocal⟩

-- Uniform questions suffice. L may be any mixture of tables from whole
-- question words to whole answer words, freshly chosen at each length.
open Werner.Repetition in
example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    {P : QIT.Bell.Behavior X Y A B} (h : ¬ QIT.Bell.IsLocal P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (N : ℕ) (L : Repeated X Y A B N),
      QIT.Bell.IsLocal L → overlap P L ≤ 2*r^N :=
  exponential_of_nonlocal h

example {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : MState (ι × κ)} (h : Repetition.SlowPowers ρ)
    (ent : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ Merge.LocEqSep :=
  Repetition.refute_any_of_slow h ent

example : Repetition.FixedTest Spin.Detector.exampleState := Repetition.ppt_exponential
example (h : Repetition.SlowPowers Spin.candidate) : ¬ Merge.LocEqSep :=
  Repetition.candidate_suffices h

-- If a steering inequality fails at some power, the center of a finite
-- star supplies a new auxiliary operator with negative swap trace.
open Werner.Steering in
example {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {ρ : MState (H × K)} (loc : Merge.localPowersOn ρ) (h : ¬ Simple ρ.m) :
    HasNegative :=
  switch_lab loc h

-- The two cases together apply to unrestricted local models.
-- The first conclusion is an auxiliary Hermitian matrix.
example (h : ¬ Merge.LocEqSep) : Steering.HasNegative :=
  Steering.negative_of_counterexample h

example {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {ρ : MState (H × K)} (s : Repetition.SlowPowers ρ)
    (he : ¬ QIT.IsSeparable.{0,0,0} ρ) : Steering.HasNegative :=
  Steering.negative_of_slow s he

-- Product states are normalized and the table and ensemble index are
-- chosen after fixing the whole measurement menu.
open Werner.Steering in
example {D X A : Type} [Fintype D] [DecidableEq D]
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A]
    {ρ : MState (D × D)} (h : Witness ρ) (n : ℕ) [NeZero n]
    (M : X → POVM A (Fin n → D)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (d : Ω → X → A)
        (R : Ω → Fin n → Probes.density D),
      Matching.Prob w ∧ ∀ x a, induced (onWords ρ n).m ((M x).effects a) =
        ∑ j, w j • (if a = d j x then Exclusion.box (fun i => (R j i).val) else 0) :=
  h.stable.ensemble n M

example : (¬ Merge.LocEqSep) ↔ Steering.HasWerner :=
  Steering.counterexample_iff_werner

example {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {ρ : MState (H × H)} (h : Steering.Witness ρ)
    {U : Matrix D H ℂ} (hu : U.conjTranspose * U = 1) :
    ∃ σ : MState (D × D), Steering.Witness σ ∧ Steering.swapValue σ.m = Steering.swapValue ρ.m :=
  h.embed hu

-- The same coefficient in all dimensions and at every positive length.
example (h : ¬ Merge.LocEqSep) :
    ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, 0 < p → p ≤ s → Marginals.Universal p :=
  Marginals.universal_of_counterexample h

open scoped ComplexOrder in
open Werner.Marginals in
example (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 0 < p ∧ p ≤ ε ∧
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (n : ℕ) (_ : NeZero n)
      (X G : Exclusion.Mat (Fin n → D)), X.PosSemidef ∧ Steering.BlockPositive G ∧
      Probes.eval G (alternating p X) < 0) :
    Merge.LocEqSep := of_witnesses h


example {D : Type} [Fintype D] [DecidableEq D] {p : ℝ}
    (h : Marginals.MenuLift D p) (hp : 1 < p * Fintype.card D) :
    ¬ Merge.LocEqSep := h.refute hp
