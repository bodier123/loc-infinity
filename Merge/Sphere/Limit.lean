module

public import Merge.PhaseLimit
public import Merge.Sphere.Budget

@[expose] public section
/-! The two scalar comparisons suffice through 30. At every larger length
they admit an abstract negative table, even with the forward constant
strengthened to 6.18. -/
noncomputable section
open Finset
namespace Werner.Merge.Sphere
open Lending (Mask toggle)

private theorem total (n : ℕ) : ∑ f : Mask n, amp f = 1 := by
  unfold amp
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => coeff b)]
  norm_num [Fintype.sum_bool,coeff]

private theorem mass_abs (n : ℕ) : ∑ f : Mask n, |amp f| = (183/181:ℝ)^n := by
  simp only [amp,abs_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => |coeff b|)]
  norm_num [Fintype.sum_bool,coeff]
  norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/181),abs_of_pos (by norm_num : (0:ℝ)<182/181),div_pow]

theorem loan_limit {n : ℕ} (hn : 31 ≤ n) :
    ∃ T : Mask n → Mask n → ℝ, (∀ f g, 0 ≤ T f g) ∧ Loan T ∧
      (∀ f g i, T (toggle i f) g + T f (toggle i g) ≤ 309/50 * T f g) ∧
      (∑ f, ∑ g, amp f * amp g * T f g) < 0 := by
  obtain ⟨T,h,neg⟩ := Lending.stress_failure amp hn (r:=309/100) (by norm_num)
    (by norm_num) (total n) (mass_abs n) (by norm_num)
  refine ⟨T,fun f g => zero_le_one.trans (h f g).1,?_,?_,neg⟩
  · intro f g i
    constructor <;> linarith only [h f g,h (toggle i f) g,h f (toggle i g)]
  · intro f g i
    linarith only [(h f g).1,(h (toggle i f) g).2,(h f (toggle i g)).2]

end Werner.Merge.Sphere
