module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! A shared three-variable quadratic test for the dodecagon and the sphere. -/
noncomputable section
namespace Werner.Merge.Lending.Twelve

def form (A B C D E F a b t : ℝ) :=
  A*a^2 + 2*B*a*b + 2*C*a*t + D*b^2 + 2*E*b*t + F*t^2

theorem form_nn {A B C D E F : ℝ} (a b t : ℝ) (h₁ : 0 < A)
    (h₂ : 0 < A*D-B^2) (h₃ : 0 ≤ A*D*F + 2*B*C*E - C^2*D - A*E^2 - B^2*F) :
    0 ≤ form A B C D E F a b t := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos h₁ h₂)
  unfold form
  linarith only [mul_nonneg h₂.le (sq_nonneg (A*a+B*b+C*t)),
    sq_nonneg ((A*D-B^2)*b + (A*E-B*C)*t),mul_nonneg (mul_nonneg h₁.le h₃) (sq_nonneg t)]

end Werner.Merge.Lending.Twelve
