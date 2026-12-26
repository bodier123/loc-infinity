module

public import Merge.HaarSchedule
public import Merge.ReplayAudit
public import Merge.Current

@[expose] public section
/-! The schedule is a theorem. The estimate for the physical Haar frame is
an input here. Its proof, including the integer certificates, is in paper/haar.tex. -/

noncomputable section
namespace Werner.Merge.Haar
variable {n : ℕ} {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]

/-- Quantifier order matters. A single frame must work for all Alice settings. -/
def Estimates (F : Frame Ω n) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A), PairEstimate F M (error n)

theorem retention1024 (hn : n ≤ 1024) : 29/100 < retained (error n) := by
  have t := (errors hn).2
  exact (lt_div_iff₀ (by linarith only [t] : 0 < 1-error n)).mpr (by linarith only [t])

theorem retention1026 (hn : n ≤ 1026) : 178/1000 < retained (error n) := by
  have t : error n < 45095/100000 :=
    (ErrorSchedule.mono rows hn).trans_lt schedule1026.2.2
  exact (lt_div_iff₀ (by linarith only [t] : 0 < 1-error n)).mpr (by linarith only [t])

variable (F : Frame Ω n)

theorem repair (M : WordPOVM n A) (hn : n ≤ 1026) (h : PairEstimate F M (error n)) :
    ∃ J : Joint F.μ A, (∀ r ∈ tests F A, J.law r = value F.μ (signed F M) r) ∧
      ∀ r, (∀ i z, 0 ≤ r i z) →
        retained (error n)*value F.μ
          (clip (signed F M) (response_sum _ M F.trace_kernel)) r ≤ J.law r :=
  pair_repair F M (extended_errors hn).1 (extended_errors hn).2 h

theorem exact_row (M : WordPOVM n A) (hn : n ≤ 1026) (h : PairEstimate F M (error n)) :
    Exact F M := by
  obtain ⟨J,he,_⟩ := repair F M hn h
  exact ⟨J,he⟩

theorem local_of_estimates (hn : n ≤ 1026) (h : Estimates F) : AllMeasurementsLocal n :=
  all_of_exact F fun M => exact_row F M hn (h M)

/-- Through 725, dominance gives the earlier replay, including its repair
bound, without any new identification of the intermediate slices. -/
theorem to_finiteInput (pos : 0 < n) (hn : n ≤ 725) (h : Estimates F) : FiniteInput n := by
  refine ⟨Ω, inferInstance, F, ?_⟩
  intro A _ _ M
  apply (ray_proof_iff pos hn F M).mpr
  intro i j D
  apply le_trans _ (h M i j D)
  apply mul_le_mul_of_nonneg_right (by linarith only [improves pos hn])
  exact F.μ.nonneg _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The majority formulation uses the sampling assumption explicitly. -/
theorem to_block (hn : n ≤ 1026) (h : Estimates F) (sample : Sampling F.μ) : Block n := by
  refine ⟨Ω, inferInstance, F, ?_⟩
  intro A _ _ M
  exact Or.inr ((majority_iff F sample M).mpr (exact_row F M hn (h M)))

end Werner.Merge.Haar
