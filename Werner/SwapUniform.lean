module

public import Werner.SwapBounds

/-! Explicit support price at every scale. The row's question probability
has been absorbed in `mass`. For overlap, the weights in Trials are the
sorted site oscillation bounds, rather than the original term weights. -/
@[expose] public noncomputable section
open Finset
namespace Werner.Swap

theorem exp14_bound : Real.exp 14 < 2000000 := by
  exact exp_14

theorem scale_oscillation {m : ℕ} {d : ℝ} (hd : 0 < d) (hm : (m:ℝ) ≤ d) :
    (m:ℝ)*(1+14/d)^m ≤ 2000000*d := by
  have hh : 1+(14:ℝ)/d ≤ Real.exp (14/d) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have h : (1+(14:ℝ)/d)^m ≤ Real.exp 14 := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hh m)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hd]
    linarith
  rw [mul_comm 2000000 d]
  exact mul_le_mul hm (h.trans exp14_bound.le) (by positivity) hd.le

theorem scale_margin {d : ℝ} (hd : 1000000 ≤ d) :
    8/9 + 1/(10*d) < (8+1/d)/9 - 2470*(1/d)^4*(2000000*d) := by
  have hp : 0 < d := by linarith
  have hl : 1000000^2 ≤ d^2 := by nlinarith
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ d^3 by positivity),show 0 < d^3 by positivity]

variable {Ω X Y A B : Type} [TopologicalSpace Ω] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- A complete game-level implication from the row-scale analytic inputs.
Each row may use a different number of sites and a different ordering. -/
theorem uniform_game (P g : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    {d ε c : ℝ} (hd : 1000000 ≤ d)
    (n : X → ℕ) (w : X → ℕ → ℝ) (M : X → ℝ)
    (hw : ∀ x i, 0 ≤ w x i)
    (desc : ∀ x i, w x (i+1) ≤ w x i)
    (osc : ∀ x, ∑ i ∈ range (n x), w x i ≤ 2000000*d*M x)
    (mass : ∑ x, M x ≤ 1)
    (rows : ∀ x, Trials (w x) (n x) (rowScore P g x) (μ.E (best R g x))
      (1030*(1/d)^4) (1440*(1/d)^4) (rate (1/d)) 1)
    (target : (8+1/d)/9 ≤ score P g + ε)
    (classical : ClassicalBound g c) :
    8/9 + 1/(10*d) < c + ε := by
  have hp : 0 < d := by linarith
  have hrow (x : X) := overlap_bound (one_div_pos.mpr hp) (hw x) (desc x) (osc x) (rows x)
  have h := game_bound P g μ R _ target hrow classical
  simp only [← mul_sum] at h
  apply (scale_margin hd).trans_le
  apply le_trans _ h
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (by simpa using mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2000000*d))
    (by positivity)) _

/-- Equivalent usable form for approximation: only the gap between two
*row deficits* is paid. No uniform operator norm approximation is required. -/
theorem approximate_game (P g : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    {d ε c : ℝ} (hd : 1000000 ≤ d)
    (Q L E : X → ℝ)
    (n : X → ℕ) (w : X → ℕ → ℝ)
    (hw : ∀ x i, 0 ≤ w x i)
    (desc : ∀ x i, w x (i+1) ≤ w x i)
    (osc : ∑ x, ∑ i ∈ range (n x), w x i ≤ 2000000*d)
    (rows : ∀ x, Trials (w x) (n x) (Q x) (L x)
      (1030*(1/d)^4) (1440*(1/d)^4) (rate (1/d)) 1)
    (err : ∀ x, (rowScore P g x - Q x) + (L x - μ.E (best R g x)) ≤ E x)
    (target : (8+1/d)/9 ≤ score P g + ε)
    (classical : ClassicalBound g c) :
    8/9 + 1/(10*d) - ∑ x, E x < c + ε := by
  have hp : 0 < d := by linarith
  have hrow (x : X) := change_menu
    (price (rows x) (overlap_rates (one_div_pos.mpr hp)) (hw x) (desc x)) (err x)
  have h := game_bound P g μ R _ target hrow classical
  rw [sum_add_distrib,← mul_sum] at h
  have ho := mul_le_mul_of_nonneg_left osc (by positivity : 0 ≤ 2470*(1/d)^4)
  linarith only [h,ho,scale_margin hd]

end Werner.Swap
