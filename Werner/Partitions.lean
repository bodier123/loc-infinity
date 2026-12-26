module

public import Werner.Transfer

@[expose] public section
/-! A signed product is negative only if a negative factor has positive
complement. This argument takes place in a *single* correlated law. -/
noncomputable section
open Finset
namespace Werner

variable {I Ω : Type} [Fintype I] [DecidableEq I] [TopologicalSpace Ω]

def rest (f : I → C(Ω,ℝ)) (i : I) := ∏ j ∈ univ.erase i, f j

private theorem parts (f : I → C(Ω,ℝ)) (i : I) (z : Ω) :
    f i z * rest f i z = (∏ j, f j) z := by
  simpa only [ContinuousMap.mul_apply,rest] using
    congrArg (fun g : C(Ω,ℝ) => g z) (mul_prod_erase univ f (mem_univ i))

theorem negative_cover (f : I → C(Ω,ℝ)) (z : Ω) :
    neg (∏ i, f i) z ≤ ∑ i, neg (f i) z * pos (rest f i) z := by
  have h0 (i : I) (_ : i ∈ univ) : 0 ≤ neg (f i) z * pos (rest f i) z :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  change max (-((∏ i, f i) z)) 0 ≤ _
  by_cases hn : 0 ≤ (∏ i, f i) z
  · rw [max_eq_right (neg_nonpos.mpr hn)]
    exact sum_nonneg h0
  have h : ∃ i, f i z < 0 := by
    by_contra! hh
    apply hn
    rw [ContinuousMap.prod_apply]
    exact prod_nonneg fun i _ => hh i
  obtain ⟨i,hi⟩ := h
  have hrest : 0 ≤ rest f i z := by
    by_contra! h'
    exact hn ((parts f i z) ▸ mul_nonneg_of_nonpos_of_nonpos hi.le h'.le :
      0 ≤ (∏ i, f i) z)
  apply le_trans _ (single_le_sum h0 (mem_univ i))
  change max _ 0 ≤ max (-f i z) 0 * max (rest f i z) 0
  rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hn)),max_eq_left (neg_nonneg.mpr hi.le),
    max_eq_left hrest,neg_mul,parts]

theorem positive_edge (f : I → C(Ω,ℝ)) (i : I) (z : Ω) :
    pos (f i) z * pos (rest f i) z ≤ pos (∏ j, f j) z := by
  change max (f i z) 0 * max (rest f i z) 0 ≤ max _ 0
  rcases le_total (f i z) 0 with h | h
  · rw [max_eq_right h,zero_mul]; exact le_max_right _ _
  rcases le_total (rest f i z) 0 with h' | h'
  · rw [max_eq_right h',mul_zero]; exact le_max_right _ _
  rw [max_eq_left h,max_eq_left h',parts]
  exact le_max_left _ _

theorem crossing_rates (μ : Mean Ω) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (f : I → C(Ω,ℝ))
    (w : C(Ω,ℝ)) (h0 : ∀ z, 0 ≤ w z)
    (h : ∀ i, SignBound μ (r i) (f i) (pos (rest f i)*w)) :
    SignBound μ (∑ i, r i) (∏ i, f i) w := by
  unfold SignBound
  have hh := μ.mono (show neg (∏ i, f i)*w ≤
      ∑ i, neg (f i)*(pos (rest f i)*w) from by
    apply ContinuousMap.le_def.mpr
    intro z
    simpa only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,sum_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (negative_cover f z) (h0 z))
  rw [map_sum] at hh
  apply hh.trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply (h i).trans
  apply mul_le_mul_of_nonneg_left _ (hr i)
  apply μ.mono
  apply ContinuousMap.le_def.mpr
  intro z
  simpa only [ContinuousMap.mul_apply,mul_assoc] using
    mul_le_mul_of_nonneg_right (positive_edge f i z) (h0 z)

theorem crossing (μ : Mean Ω) (sizes : I → ℕ) (f : I → C(Ω,ℝ))
    (w : C(Ω,ℝ)) (h0 : ∀ z, 0 ≤ w z)
    (h : ∀ i, SignBound μ (rate (sizes i)) (f i) (pos (rest f i)*w)) :
    SignBound μ (∑ i, rate (sizes i)) (∏ i, f i) w :=
  crossing_rates μ (fun i => rate (sizes i)) (fun _ => rate_nonneg _) f w h0 h

theorem crossing_at_cap (μ : Mean Ω) (sizes : I → ℕ) (f : I → C(Ω,ℝ))
    (w : C(Ω,ℝ)) (h0 : ∀ z, 0 ≤ w z)
    {b : ℕ} (hb : 0 < b) (hle : b ≤ 231) (cap : ∀ i, sizes i ≤ b)
    (fit : ∑ i, sizes i ≤ copies b)
    (cert : ∀ i, Certified μ (sizes i) (f i) (pos (rest f i)*w)) :
    SignBound μ (1/3) (∏ i, f i) w := by
  have h := crossing μ sizes f w h0 (fun i => (cert i).bound ((cap i).trans hle))
  exact h.trans (mul_le_mul_of_nonneg_right (partition_budget sizes hb hle cap fit).le
    (μ.nonneg _ fun z => mul_nonneg (le_max_right _ _) (h0 z)))

end Werner
