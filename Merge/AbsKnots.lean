module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Positivity of a signed sum of distances can be checked at its
knots and at infinity. This reduces the dodecagon estimate twice. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending.Twelve

theorem knots {ι : Type} [Fintype ι] [Nonempty ι] (c x : ι → ℝ)
    (at_infinity : 0 ≤ ∑ i, c i)
    (at_knots : ∀ j, 0 ≤ ∑ i, c i * |x i - x j|) (t : ℝ) :
    0 ≤ ∑ i, c i * |x i - t| := by
  classical
  by_cases l : ∃ i, x i ≤ t
  · by_cases r : ∃ i, t ≤ x i
    · have a : (univ.filter (fun i => x i ≤ t)).Nonempty := by
        obtain ⟨i,h⟩ := l; exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      have b : (univ.filter (fun i => t ≤ x i)).Nonempty := by
        obtain ⟨i,h⟩ := r; exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      obtain ⟨j,hj,hj'⟩ := exists_max_image _ x a
      obtain ⟨k,hk,hk'⟩ := exists_min_image _ x b
      have u := (mem_filter.mp hj).2
      have v := (mem_filter.mp hk).2
      rcases u.eq_or_lt with e|e
      · subst t; exact at_knots j
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (e.trans_le v))
      have eq (i) : (x k - x j) * (c i * |x i - t|) =
          (x k-t) * (c i * |x i - x j|) + (t-x j) * (c i * |x i - x k|) := by
        rcases le_total (x i) t with h|h
        · have w := hj' i (mem_filter.mpr ⟨mem_univ _,h⟩)
          rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr w),
            abs_of_nonpos (sub_nonpos.mpr (h.trans v))]; ring
        · have w := hk' i (mem_filter.mpr ⟨mem_univ _,h⟩)
          rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (u.trans h)),
            abs_of_nonneg (sub_nonneg.mpr w)]; ring
      rw [mul_sum]
      simp only [eq,sum_add_distrib,← mul_sum]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr v) (at_knots j))
        (mul_nonneg (sub_nonneg.mpr u) (at_knots k))
    · push Not at r
      obtain ⟨j,_,u⟩ := exists_max_image univ x univ_nonempty
      have e (i) : c i * |x i-t| = c i * |x i-x j| + c i*(t-x j) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (r i).le),
          abs_of_nonpos (sub_nonpos.mpr (u i (mem_univ _)))]; ring
      simp only [e,sum_add_distrib,← sum_mul]
      exact add_nonneg (at_knots _) (mul_nonneg at_infinity (sub_nonneg.mpr (r _).le))
  · push Not at l
    obtain ⟨j,_,u⟩ := exists_min_image univ x univ_nonempty
    have e (i) : c i * |x i-t| = c i * |x i-x j| + c i*(x j-t) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (l i).le),
        abs_of_nonneg (sub_nonneg.mpr (u i (mem_univ _)))]; ring
    simp only [e,sum_add_distrib,← sum_mul]
    exact add_nonneg (at_knots _) (mul_nonneg at_infinity (sub_nonneg.mpr (l _).le))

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

/-- With distinct knots the tests at infinity follow from the two extrema. -/
theorem distinct_knots (w t : ι → ℝ) (a b : ι) (ne : t a ≠ t b)
    (h : ∀ j, 0 ≤ ∑ i, w i * |t j - t i|) (x : ℝ) :
    0 ≤ ∑ i, w i * |x - t i| := by
  let _ : Nonempty ι := ⟨a⟩
  have q (j : ι) : 0 ≤ ∑ i, w i * |t i - t j| := by
    simpa only [abs_sub_comm (t j)] using h j
  simpa only [abs_sub_comm x] using knots w t (knots_slope w t a b ne h) q x

end Werner.Merge.Lending.Twelve
