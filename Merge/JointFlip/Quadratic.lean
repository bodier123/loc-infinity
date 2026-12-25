import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A certificate for nonnegative bilinear forms on two unit disks.
After minimizing in the second vector by Cauchy–Schwarz, subtract a
nonnegative multiple of 1 − x² − y² and complete the two squares. -/

noncomputable section
namespace Werner.Merge.Lending.JointFlip

def UnitDisk (x y : ℝ) := x^2 + y^2 ≤ 1

private lemma dot {u v x y l : ℝ} (h : UnitDisk x y) (hl : 0 ≤ l)
    (d : u^2+v^2 ≤ l^2) : 0 ≤ l + u*x + v*y := by
  have e : (u*x+v*y)^2+(u*y-v*x)^2 = (u^2+v^2)*(x^2+y^2) := by ring
  have a : (u*x+v*y)^2 ≤ l^2 := by
    linarith only [sq_nonneg (u*y-v*x), e, d,
      mul_le_of_le_one_right (show 0 ≤ u^2+v^2 by positivity) h]
  nlinarith only [hl,a]

/-- Positive first two pivots, nonnegative determinant. -/
def Pivots (p r q a b c : ℝ) :=
  0 < p ∧ 0 < p*q-r^2 ∧
  0 ≤ (p*q-r^2)*c - (q*a^2-2*r*a*b+p*b^2)

theorem Pivots.nonneg {p r q a b c : ℝ} (h : Pivots p r q a b c) (x y : ℝ) :
    0 ≤ p*x^2 + 2*r*x*y + q*y^2 + 2*a*x + 2*b*y + c := by
  obtain ⟨hp,hq,hd⟩ := h
  apply nonneg_of_mul_nonneg_right _ (mul_pos hp hq)
  have e := mul_nonneg hp.le hd
  linarith only [e, mul_nonneg hq.le (sq_nonneg (p*x+r*y+a)),
    sq_nonneg ((p*q-r^2)*y+p*b-r*a)]

/-- Coefficients in order are the constant, two first moments, three
second moments (including the mixed one), and a disk multiplier. -/
def Certificate (w d e a b c m : ℝ) :=
  0 ≤ 19*w ∧ (23*d)^2+(23*e)^2 ≤ (19*w)^2 ∧ 0 ≤ m ∧
  Pivots ((23*d)^2-(27*a)^2-(27*b)^2+m)
    (23^2*d*e - 27^2*b*(a+c)) ((23*e)^2-(27*b)^2-(27*c)^2+m)
    (19*23*w*d-23*27*(d*a+e*b)) (19*23*w*e-23*27*(d*b+e*c))
    ((19*w)^2-(23*d)^2-(23*e)^2-m)

theorem Certificate.apply {w d e a b c m x y u v : ℝ} (h : Certificate w d e a b c m)
    (hx : UnitDisk x y) (hu : UnitDisk u v) :
    0 ≤ 19*w + 23*(d*(x+u) + e*(y+v)) +
        27*(a*x*u + b*(x*v+y*u) + c*y*v) := by
  obtain ⟨hw,h₀,hm,hp⟩ := h
  have z := dot hx hw h₀
  have t : (23*d+27*(a*x+b*y))^2+(23*e+27*(b*x+c*y))^2 ≤
      (19*w+23*d*x+23*e*y)^2 := by
    linarith only [hp.nonneg x y, mul_nonneg hm (sub_nonneg.mpr hx)]
  linarith only [dot hu z t]

end Werner.Merge.Lending.JointFlip
