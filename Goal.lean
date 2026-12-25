import Merge

/-!
Can an entangled state stay Bell local at every tensor power?

The candidate W is entangled (`witness`). A 24-direction construction
proves Bell locality through 29 copies (`through_twenty_nine`).
The all-copy question is still open (`from_thirty_iff`).

The older finite prior has two distinct tests. The pairwise test fails
from 27 copies. The pooled test below holds through 14 copies and fails
for every n ≥ 4,911,135. Neither counterexample is a Bell violation.
-/

open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending

/-- One proposed sufficient condition. Alice's measurement acts on all n
copies. Each score in r is a real matrix test on Bob's hidden product ray. -/
def Pooled (n : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (M : POVM n A)
    (r : ListFn (Seeds n) A), r ∈ testSpace n A →
      0 ≤ (law n).E (signedTotal (signedRow M) r)

variable {n : ℕ}

/-- The stronger pairwise condition already supplies the initial cases. -/
theorem pooled_of_pairs (h : PairSafe n) : Pooled n := by
  intro A _ _ M r hr
  simp only [signedTotal, map_sum]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have a : r i ∈ LinearMap.range (testMap n) := hr i (Set.mem_univ _)
  have b : r j ∈ LinearMap.range (testMap n) := hr j (Set.mem_univ _)
  obtain ⟨D, hd⟩ := (LinearMap.range (testMap n)).sub_mem a b
  rw [← hd]
  exact (pair_eq (M.op i) (M.op j) D).symm ▸ h _ _ D (M.positive i) (M.positive j)

theorem pooled_through_five (hn : n ≤ 5) : Pooled n :=
  pooled_of_pairs (safe (by omega))

theorem local_of_pooled (h : Pooled n) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_rows _ (law n) (answers D)
  intro g x
  let p := signedRow (M x)
  let r := answerScore (answers D) g x
  have hr : r ∈ testSpace n A := by
    intro a _
    apply Submodule.sum_mem
    intro y _
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ ⟨(D y).op b, rfl⟩
  have hp : ∀ z, ∑ i, p i z = 1 :=
    response_sum (alice n) (M x) (fun _ _ => K_unit _)
  have ub := (law n).mono (show signedTotal p r ≤
      (2:ℝ) • (best (answers D) g x - ∑ i, p i*r i) from by
    apply ContinuousMap.le_def.mpr
    intro z
    simpa only [signedTotal, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      using threshold (fun i => p i z) (fun i => r i z) (best (answers D) g x z)
        (hp z) (fun i => answer_le_best (answers D) g x i z))
  rw [map_smul, smul_eq_mul, map_sub] at ub
  rw [score_identity _ (law n) (answers D) (fun y => signedRow (M y))
    (fun u a y b => reproduce _ _ ((M u).positive a).isHermitian)]
  change (law n).E (∑ i, p i*r i) ≤ _
  have nonneg : 0 ≤ (law n).E (signedTotal p r) := h (M x) r hr
  linarith only [ub, nonneg]

/-- Historical implication. Its premise is false by `not_via_pooling_input`. -/
theorem via_pooling (more : ∀ n, 6 ≤ n → Pooled n) :
    density candidate ∧ ¬ separable candidate ∧ localPowers candidate ∧ ¬ LocEqSep8 :=
  current_from_six fun n hn => local_of_pooled (more n hn)

theorem pooled_through_fourteen (hn : n ≤ 14) : Pooled n :=
  pooled_of_pairs (JointFlip.safe hn)

/-- The full-prior binary test violates the ordered sum. This gives an
upper bound on the first failure, with no minimality claim. -/
theorem not_pooled (hn : 4911135 ≤ n) : ¬ Pooled n :=
  fun h => not_lt.mpr (h (Angular.binary n) (Angular.scores n) (Angular.admissible n))
    (Angular.negative hn)

theorem not_all_pooled : ¬ ∀ n, Pooled n :=
  fun h => not_pooled (n := 4911135) le_rfl (h _)

/-- The hypothesis of via_pooling is false. The Bell question remains open. -/
theorem not_via_pooling_input : ¬ ∀ n, 6 ≤ n → Pooled n :=
  fun h => not_pooled (n := 4911135) le_rfl (h _ (by decide))

/-- Ignoring an extra site preserves every score and both responses. -/
theorem pooled_step (h : Pooled (n+1)) : Pooled n := by
  intro A _ _ M r hr
  rw [← Padding.pooled]
  exact h _ _ (Padding.test hr)

theorem pooled_down {m : ℕ} (le : m ≤ n) (h : Pooled n) : Pooled m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (pooled_step h)

theorem pairs_down {m : ℕ} (le : m ≤ n) (h : PairSafe n) : PairSafe m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (Padding.pairs h)

theorem local_down {m : ℕ} (le : m ≤ n) (h : AllMeasurementsLocal n) : AllMeasurementsLocal m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (Padding.local_step h)

private theorem threshold_exists {P : ℕ → Prop} {l u : ℕ}
    (down : ∀ {m n}, m ≤ n → P n → P m) (lo : P l) (hi : ¬ P u) :
    ∃ k, l < k ∧ k ≤ u ∧ ∀ n, P n ↔ n < k := by
  classical
  have ex : ∃ k, ¬ P k := ⟨u,hi⟩
  refine ⟨Nat.find ex, ?_, Nat.find_min' ex hi, fun n => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun e => Nat.find_spec ex (down e lo)
  · exact fun h => lt_of_not_ge fun e => Nat.find_spec ex (down e h)
  · exact fun e => not_not.mp (Nat.find_min ex e)

/-- Each criterion has a first and permanent failure. These are bounds,
with no assertion that either endpoint is sharp. -/
theorem failure_windows :
    ∃ j k : ℕ, 15 ≤ j ∧ j ≤ 27 ∧ j ≤ k ∧ k ≤ 4911135 ∧
      (∀ n, PairSafe n ↔ n < j) ∧ (∀ n, Pooled n ↔ n < k) := by
  obtain ⟨j,l,r,p⟩ := threshold_exists (P := PairSafe) (l := 14) (u := 27)
    pairs_down (JointFlip.safe le_rfl) (Probe.pair_failure le_rfl)
  obtain ⟨k,_,s,q⟩ := threshold_exists (P := Pooled) (l := 14) (u := 4911135)
    pooled_down (pooled_through_fourteen le_rfl) (not_pooled le_rfl)
  exact ⟨j,k,l,r,le_of_not_gt fun e => lt_irrefl k ((q k).mp
    (pooled_of_pairs ((p k).mpr e))),s,p,q⟩

/-- For the actual Bell target, proving locality on any cofinal collection
of lengths suffices, with no signed inequality as a hypothesis. -/
theorem cofinal_iff : localPowers candidate ↔
    ∀ m, ∃ n, m ≤ n ∧ AllMeasurementsLocal n := by
  rw [powers_iff]
  constructor
  · exact fun h m => ⟨m+1, Nat.le_succ _, h _ (Nat.succ_pos _)⟩
  · intro h m _
    obtain ⟨n,e,p⟩ := h m
    exact local_down e p

/-- A different finite prior establishes actual Bell locality past the
length where the original representation's pair test fails. -/
theorem through_twenty_nine (hn : n ≤ 29) : AllMeasurementsLocal n :=
  local_down hn Sphere.local_29

theorem pair_failure_with_locality (lo : 27 ≤ n) (hi : n ≤ 29) :
    ¬ PairSafe n ∧ AllMeasurementsLocal n :=
  ⟨Probe.pair_failure lo,through_twenty_nine hi⟩

/-- The remaining Bell problem, independent of either signed criterion. -/
theorem from_thirty_iff : localPowers candidate ↔
    ∀ n, 30 ≤ n → AllMeasurementsLocal n := by
  rw [powers_iff]
  constructor
  · exact fun h n hn => h n (by omega)
  · intro h n _
    by_cases e : n ≤ 29
    · exact through_twenty_nine e
    · exact h n (by omega)

end Werner.Merge.Lending
