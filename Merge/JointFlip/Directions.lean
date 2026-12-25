import Merge.JointFlip.Circle

/-! Exact evaluation at the six representative second zeros. The
multipliers 1, 2 and 6 clear the small denominators in the moments. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.JointFlip
variable {r x y u v : ℝ}

set_option maxHeartbeats 3200000 in
theorem directions (h : Root r) (hx : UnitDisk x y) (hu : UnitDisk u v)
    (t : ℝ) (ht : t ∈ ({2+r,r,1,r/3,2-r,0} : Finset ℝ)) :
    0 ≤ direction r x y u v t 1 := by
  have h2 := h.sq
  have h3 : r ^ 3 = 3 * r := by rw [pow_succ,h2]
  have h4 : r ^ 4 = 9 := by rw [show 4 = 2*2 by rfl,pow_mul,h2]; norm_num
  obtain ⟨lo,hi⟩ := h.bounds
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  apply (h.first.apply hx hu).trans_eq
  rotate_left
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  apply (h.second.apply hx hu).trans_eq
  rotate_left
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  apply (h.third.apply hx hu).trans_eq
  rotate_left
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 6 by norm_num)
  apply (h.fourth.apply hx hu).trans_eq
  rotate_left
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  apply (h.fifth.apply hx hu).trans_eq
  rotate_left
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  apply (h.sixth.apply hx hu).trans_eq
  all_goals
    norm_num [direction, Fin.sum_univ_succ, cosine, sine]
    repeat first | rw [abs_of_nonneg]; swap; linarith only [h2,lo,hi]
                 | rw [abs_of_nonpos]; swap; linarith only [h2,lo,hi]
    unfold weightGap
    ring_nf
    simp only [h4,h3,h2]
    ring

end Werner.Merge.Lending.JointFlip
