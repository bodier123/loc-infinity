import Merge.JointFlip.Quadratic

/-! The six directions of a second zero, up to reflection, when the
first is at 1. Each certificate has small coefficients in ℚ(√3).
The integer at the end is a freely chosen multiplier, checked here. -/

noncomputable section
namespace Werner.Merge.Lending.JointFlip

variable {r : ℝ}

structure Root (r : ℝ) : Prop where
  sq : r^2 = 3
  pos : 0 ≤ r

theorem Root.bounds (h : Root r) :
    1.73205080756887729 < r ∧ r < 1.73205080756887730 := by
  constructor <;> nlinarith only [h.sq, h.pos]

section
set_option maxHeartbeats 2000000
local macro "certify " h:ident r:ident : tactic =>
  `(tactic| (
    have h2 := ($h).sq
    have h3 : $r ^ 3 = 3 * $r := by rw [pow_succ,h2]
    have h4 : $r ^ 4 = (9:ℝ) := by rw [show 4 = 2*2 by rfl,pow_mul,h2]; norm_num
    have h5 : $r ^ 5 = 9 * $r := by rw [pow_succ,h4]
    have h6 : $r ^ 6 = (27:ℝ) := by rw [show 6 = 2*3 by rfl,pow_mul,h2]; norm_num
    obtain ⟨lo,hi⟩ := ($h).bounds
    unfold Certificate Pivots
    refine ⟨?_,?_,by norm_num,?_,?_,?_⟩
    all_goals linarith only [h2,h3,h4,h5,h6,lo,hi]))

lemma Root.first (h : Root r) : Certificate (12*r+24) (-12-6*r) (-6)
    (6*r+12) 0 (6*r+12) 374000 := by certify h r

lemma Root.second (h : Root r) : Certificate (8+20*r) (-8*r-6) (-8-2*r)
    (6+9*r) (-3+2*r) (2+11*r) 320000 := by certify h r

lemma Root.third (h : Root r) : Certificate (4*r+20) (-10) (-10)
    (2*r+10) (3-r) (2*r+10) 124000 := by certify h r

lemma Root.fourth (h : Root r) : Certificate (24+20*r) (-4*r-6) (-12-6*r)
    (9+10*r) (3*r) (15+10*r) 722000 := by certify h r

lemma Root.fifth (h : Root r) : Certificate 16 (-8+4*r) (-4)
    (11-3*r) (3-r) (5+3*r) 77600 := by certify h r

lemma Root.sixth (h : Root r) : Certificate (4*r+8) 0 0
    (r+3) 0 (5+3*r) 78000 := by certify h r

end
end Werner.Merge.Lending.JointFlip
