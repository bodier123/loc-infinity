import Merge

/-!
Can an entangled state stay Bell local at every tensor power?

The candidate W is entangled (`witness`). Lean covers the first fifteen
powers (`Lending.through_fifteen`). The proposed input in `via_pooling`
fails at 76 copies. A separate paper proof with an integer certificate
covers Bell locality through 1024 (paper/haar.tex). This leaves the
all-power Bell question open.

The signs refer to different tests. Requiring each pair separately
fails by `Probe.pair_failure`. Summing all pairs still fails by
`pooled_failure`, using a different measurement.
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

theorem pooled_through_eleven (hn : n ≤ 11) : Pooled n :=
  pooled_of_pairs (safe_eleven hn)

theorem pooled_through_fourteen (hn : n ≤ 14) : Pooled n :=
  pooled_of_pairs (safe_fourteen hn)

/-- Uses normalization across the whole POVM at the fifteenth copy. -/
theorem pooled_through_fifteen (hn : n ≤ 15) : Pooled n :=
  fun M r hr => row_fifteen M r hr hn

/-- An explicit legal full list. The threshold 76 is for this family. -/
theorem pooled_failure (hn : 76 ≤ n) : ¬ Pooled n := by
  intro h
  exact not_lt.mpr (h (Wheel.measure n) (Wheel.scores n) (Wheel.allowed n))
    ((Wheel.full_iff n).mpr hn)

theorem pooling_route_fails : ¬ (∀ n, 6 ≤ n → Pooled n) :=
  fun h => pooled_failure (n:=76) le_rfl (h _ (by decide))

/-- Reduction using just the separate-pair result through fourteen. -/
theorem from_fifteen_iff :
    (∀ n, 15 ≤ n → AllMeasurementsLocal n) ↔ localPowers candidate := by
  rw [powers_iff]
  constructor
  · intro h k _
    by_cases e : k ≤ 14
    · exact through_fourteen e
    · exact h k (by omega)
  · exact fun h k hk => h k (by omega)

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

theorem through_fifteen (hn : n ≤ 15) : AllMeasurementsLocal n :=
  local_of_pooled (pooled_through_fifteen hn)

/-- What remains after using the stronger, full-row comparison. -/
theorem from_sixteen_iff :
    (∀ n, 16 ≤ n → AllMeasurementsLocal n) ↔ localPowers candidate := by
  rw [← from_fifteen_iff]
  constructor
  · intro h n _
    by_cases e : n ≤ 15
    · exact through_fifteen e
    · exact h n (by omega)
  · exact fun h n hn => h n (by omega)

/-- Historical sufficient condition. Its premise is false by `pooling_route_fails`. -/
theorem via_pooling (more : ∀ n, 6 ≤ n → Pooled n) :
    density candidate ∧ ¬ separable candidate ∧ localPowers candidate ∧ ¬ LocEqSep8 :=
  current_from_six fun n hn => local_of_pooled (more n hn)

end Werner.Merge.Lending
