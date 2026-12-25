import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed sum of absolute distances is piecewise affine. It is enough
to check the knots, provided at least two of them are distinct. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.JointFlip

variable {ι : Type} [Fintype ι]

theorem knots_slope (w t : ι → ℝ) (a b : ι) (ne : t a ≠ t b)
    (h : ∀ j, 0 ≤ ∑ i, w i * |t j - t i|) :
    0 ≤ ∑ i, w i := by
  obtain ⟨l,_,hl⟩ := exists_min_image univ t ⟨a, mem_univ _⟩
  obtain ⟨r,_,hr⟩ := exists_max_image univ t ⟨a, mem_univ _⟩
  have d : t l < t r := by
    by_contra! c
    exact ne (by linarith [hl a (mem_univ _),hl b (mem_univ _),hr a (mem_univ _),hr b (mem_univ _)])
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr d)
  rw [sum_mul]
  apply (add_nonneg (h l) (h r)).trans_eq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [abs_of_nonpos (sub_nonpos.mpr (hl i (mem_univ _))),
    abs_of_nonneg (sub_nonneg.mpr (hr i (mem_univ _)))]
  ring

theorem knots (w t : ι → ℝ) (a b : ι) (ne : t a ≠ t b)
    (h : ∀ j, 0 ≤ ∑ i, w i * |t j - t i|) (x : ℝ) :
    0 ≤ ∑ i, w i * |x - t i| := by
  have s := knots_slope w t a b ne h
  by_cases e : ∃ i, t i = x
  · obtain ⟨i,rfl⟩ := e
    exact h i
  by_cases u : ∃ i, t i < x
  · obtain ⟨i,hi⟩ := u
    obtain ⟨l,hl,ml⟩ := exists_max_image (univ.filter fun i => t i < x) t
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have ltx := (mem_filter.mp hl).2
    by_cases v : ∃ i, x < t i
    · obtain ⟨j,hj⟩ := v
      obtain ⟨r,hr,mr⟩ := exists_min_image (univ.filter fun i => x < t i) t
        ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      have xtr := (mem_filter.mp hr).2
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (lt_trans ltx xtr))
      apply (add_nonneg (mul_nonneg (sub_nonneg.mpr xtr.le) (h l))
        (mul_nonneg (sub_nonneg.mpr ltx.le) (h r))).trans_eq
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rcases lt_or_gt_of_ne (show t k ≠ x from fun o => e ⟨k,o⟩) with d|d
      · have f := ml k (mem_filter.mpr ⟨mem_univ _,d⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr f), abs_of_nonneg (sub_nonneg.mpr (d.trans xtr).le),
          abs_of_nonneg (sub_nonneg.mpr d.le)]
        ring
      · have f := mr k (mem_filter.mpr ⟨mem_univ _,d⟩)
        rw [abs_of_nonpos (sub_nonpos.mpr (ltx.trans d).le), abs_of_nonpos (sub_nonpos.mpr f),
          abs_of_nonpos (sub_nonpos.mpr d.le)]
        ring
    · push_neg at v
      apply (add_nonneg (h l) (mul_nonneg s (sub_nonneg.mpr ltx.le))).trans_eq
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have c := ml k (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (v k) (fun o => e ⟨k,o⟩)⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr c),abs_of_nonneg (sub_nonneg.mpr (v k))]
      ring
  · push_neg at u
    obtain ⟨r,_,hr⟩ := exists_min_image univ t ⟨a,mem_univ _⟩
    apply (add_nonneg (h r) (mul_nonneg s (sub_nonneg.mpr (u r)))).trans_eq
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [abs_of_nonpos (sub_nonpos.mpr (hr k (mem_univ _))),abs_of_nonpos (sub_nonpos.mpr (u k))]
    ring

/-- Homogeneous version. The vertical direction uses the slope bound. -/
theorem knots_hom (w t : ι → ℝ) (a b : ι) (ne : t a ≠ t b)
    (h : ∀ j, 0 ≤ ∑ i, w i * |t j - t i|) (x y : ℝ) :
    0 ≤ ∑ i, w i * |x - y * t i| := by
  by_cases e : y = 0
  · subst y
    simp only [zero_mul, sub_zero, ← sum_mul]
    exact mul_nonneg (knots_slope w t a b ne h) (abs_nonneg _)
  apply (mul_nonneg (knots w t a b ne h (x/y)) (abs_nonneg y)).trans_eq
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← abs_mul, sub_mul, div_mul_cancel₀ _ e, mul_comm (t i)]

end Werner.Merge.Lending.JointFlip
