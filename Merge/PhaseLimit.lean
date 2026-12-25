import Merge.Charges

/-! Sharp limitation of the scalar charging rule. The examples are
abstract tables. No physical realizability is claimed. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending
variable {n : ℕ}

def stress (f g : Mask n) : ℝ := if 0 ≤ factor f * factor g then 1 else 15

theorem stress_range (f g : Mask n) : 1 ≤ stress f g ∧ stress f g ≤ 15 := by
  unfold stress; split <;> norm_num

theorem factor_sum (n : ℕ) : ∑ f : Mask n, factor f = 1 := by
  unfold factor
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => coef b)]
  norm_num [Fintype.sum_bool,coef]

theorem abs_factor_sum (n : ℕ) : ∑ f : Mask n, |factor f| = (81/80:ℝ)^n := by
  simp only [factor,abs_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => |coef b|)]
  norm_num [Fintype.sum_bool,coef]
  norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/160),abs_of_pos (by norm_num : (0:ℝ)<161/160)]

theorem stress_value (n : ℕ) :
    (∑ f : Mask n, ∑ g : Mask n, factor f * factor g * stress f g)
      = 8 - 7 * ((81/80:ℝ)^n)^2 := by
  have e (f g : Mask n) : factor f * factor g * stress f g =
      8*(factor f * factor g) - 7*(|factor f| * |factor g|) := by
    rw [← abs_mul,stress]
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (not_le.mp h)]; ring
  simp only [e,sum_sub_distrib,← mul_sum,← sum_mul,factor_sum,abs_factor_sum]
  ring

theorem charging_fails (n : ℕ) (hn : 6 ≤ n) :
    ∃ T : Mask n → Mask n → ℝ, (∀ f g, 0 ≤ T f g) ∧
      (∀ f g i, f i = true → T f g ≤ 15 * T (toggle i f) g) ∧
      (∀ f g i, g i = true → T f g ≤ 15 * T f (toggle i g)) ∧
      (∑ f, ∑ g, factor f * factor g * T f g) < 0 := by
  refine ⟨stress,fun f g => by linarith [(stress_range f g).1],?_,?_,?_⟩
  · intro f g i _
    linarith [(stress_range f g).2,(stress_range (toggle i f) g).1]
  · intro f g i _
    linarith [(stress_range f g).2,(stress_range f (toggle i g)).1]
  · rw [stress_value]
    have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 81/80) hn
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (81/80)^6) t 2
    linarith

end Werner.Merge.Lending
