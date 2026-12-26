module

public import Merge.Charges

@[expose] public section
/-!
What can follow from scalar comparisons alone? A common two-valued
table shows the limitations of the single-flip, joint and row estimates.
The tables have no asserted realization by physical effects.
-/
noncomputable section
open Finset
namespace Werner.Merge.Lending
variable {n : ℕ}

/-- The more expensive entry occurs exactly on terms with negative sign. -/
def stress {ι : Type} (p : ι → ℝ) (r : ℝ) (f g : ι) : ℝ :=
  if 0 ≤ p f * p g then 1 else r

/-- With only bounds on the entries this example minimizes the signed sum. -/
theorem stress_minimum {ι : Type} [Fintype ι] (p : ι → ℝ) (r : ℝ)
    (T : ι → ι → ℝ) (range : ∀ f g, 1 ≤ T f g ∧ T f g ≤ r) :
    (∑ f, ∑ g, p f * p g * stress p r f g) ≤ ∑ f, ∑ g, p f * p g * T f g := by
  apply sum_le_sum
  intro f _
  apply sum_le_sum
  intro g _
  rw [stress]
  split
  next h => exact mul_le_mul_of_nonneg_left (range f g).1 h
  next h => exact mul_le_mul_of_nonpos_left (range f g).2 (le_of_not_ge h)

theorem stress_value {ι : Type} [Fintype ι] (p : ι → ℝ) (r : ℝ) (hp : ∑ i, p i = 1) :
    (∑ f, ∑ g, p f * p g * stress p r f g) =
      (1+r-(r-1)*(∑ i, |p i|)^2)/2 := by
  have e (f g : ι) : p f * p g * stress p r f g =
      ((1+r)/2)*(p f * p g) - ((r-1)/2)*(|p f| * |p g|) := by
    rw [← abs_mul,stress]
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (not_le.mp h)]; ring
  simp only [e,sum_sub_distrib,← mul_sum,← sum_mul,hp]
  ring

theorem stress_failure (p : Mask n → ℝ) {r b : ℝ} {m : ℕ} (hn : m ≤ n)
    (hr : 1 ≤ r) (hb : 1 ≤ b) (total : ∑ f, p f = 1)
    (mass : ∑ f, |p f| = b^n) (large : 1+r < (r-1)*(b^m)^2) :
    ∃ T : Mask n → Mask n → ℝ, (∀ f g, 1 ≤ T f g ∧ T f g ≤ r) ∧
      (∑ f, ∑ g, p f * p g * T f g) < 0 := by
  refine ⟨stress p r, fun f g => ?_, ?_⟩
  · unfold stress; split <;> simp [hr]
  rw [stress_value _ _ total,mass]
  have t := pow_le_pow_right₀ hb hn
  have v := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hb) m) t 2
  linarith only [large,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hr)]

theorem factor_sum (n : ℕ) : ∑ f : Mask n, factor f = 1 := by
  unfold factor
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => coef b)]
  norm_num [Fintype.sum_bool,coef]

theorem abs_factor_sum (n : ℕ) : ∑ f : Mask n, |factor f| = (81/80:ℝ)^n := by
  simp only [factor,abs_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => |coef b|)]
  norm_num [Fintype.sum_bool,coef]
  norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/160),abs_of_pos (by norm_num : (0:ℝ)<161/160),div_pow]

theorem charging_fails (n : ℕ) (hn : 6 ≤ n) :
    ∃ T : Mask n → Mask n → ℝ, (∀ f g, 0 ≤ T f g) ∧
      (∀ f g i, f i = true → T f g ≤ 15 * T (toggle i f) g) ∧
      (∀ f g i, g i = true → T f g ≤ 15 * T f (toggle i g)) ∧
      (∑ f, ∑ g, factor f * factor g * T f g) < 0 := by
  obtain ⟨T,h,neg⟩ := stress_failure factor hn (r:=15) (by norm_num) (by norm_num)
    (factor_sum n) (abs_factor_sum n) (by norm_num)
  refine ⟨T,fun f g => zero_le_one.trans (h f g).1,?_,?_,neg⟩
  · intro f g i _
    linarith only [(h f g).2,(h (toggle i f) g).1]
  · intro f g i _
    linarith only [(h f g).2,(h f (toggle i g)).1]

/-- The comparison even holds on all mask pairs and in every orientation. -/
def Insufficient (n : ℕ) (C : ℝ) : Prop :=
  ∃ T : Mask n → Mask n → ℝ, (∀ f g, 0 ≤ T f g) ∧
    (∀ f g i, T (toggle i f) g + T f (toggle i g) ≤ C * T f g) ∧
    (∑ f, ∑ g, factor f * factor g * T f g) < 0

private theorem limitation {C : ℝ} {m : ℕ} (hn : m ≤ n) (hc : 1 ≤ C/2)
    (bad : 1+C/2 < (C/2-1)*((81/80:ℝ)^m)^2) : Insufficient n C := by
  obtain ⟨T,h,neg⟩ := stress_failure factor hn hc (by norm_num)
    (factor_sum n) (abs_factor_sum n) bad
  refine ⟨T,fun f g => zero_le_one.trans (h f g).1,?_,neg⟩
  intro f g i
  linarith only [(h (toggle i f) g).2,(h f (toggle i g)).2,
    mul_le_mul_of_nonneg_left (h f g).1 (show 0 ≤ C by linarith only [hc])]

theorem hex_limit (hn : 12 ≤ n) : Insufficient n (29/2) :=
  limitation hn (by norm_num) (by norm_num)

theorem twelve_limit (hn : 15 ≤ n) : Insufficient n (23/2) :=
  limitation hn (by norm_num) (by norm_num)

theorem row_limit (hn : 16 ≤ n) : Insufficient n (161/15) :=
  limitation hn (by norm_num) (by norm_num)

end Werner.Merge.Lending
