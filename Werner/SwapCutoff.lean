module

public import Werner.SwapLimit

@[expose] public section
/-! Long terms may have unbounded support. Keep the short terms together
and pay the total mass of the rest. The numerical implications below
only require trial certificates for the retained terms. -/
noncomputable section
open Finset
namespace Werner.Swap

/-- Costs for the retained terms at the cutoff k*d. -/
theorem cutoff_power {k m : ℕ} {d : ℝ} (hd : d = 2000000^k)
    (hm : (m:ℝ) ≤ k*d) : (1+14/d)^m ≤ d := by
  have hp : 0 < d := hd.symm ▸ (by positivity : (0:ℝ) < 2000000^k)
  have a : 1+14/d ≤ Real.exp (14/d) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  apply le_trans (pow_le_pow_left₀ (by positivity) a m)
  rw [← Real.exp_nat_mul]
  apply le_trans (b:=Real.exp ((k:ℝ)*14))
  · rw [Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  · rw [Real.exp_nat_mul,hd]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_14.le k

theorem cutoff_size {k : ℕ} (hk : 2 ≤ k) : 88920*(k:ℝ) ≤ 2000000^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    push_cast
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith

variable {J : Type} [Fintype J]

/-- Markov's inequality for a finite list of nonnegative weights.
The weights need not sum to one. -/
theorem discarded (s : J → ℕ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    {k d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (avg : ∑ j, w j*(s j:ℝ) ≤ k/36) :
    (∑ j, if k*d < (s j:ℝ) then w j else 0) ≤ 1/(36*d) := by
  apply le_of_mul_le_mul_right _ (mul_pos hk hd)
  rw [sum_mul,show 1/(36*d)*(k*d) = k/36 by field_simp; ring]
  apply le_trans _ avg
  apply sum_le_sum
  intro j _
  split
  next h => exact mul_le_mul_of_nonneg_left h.le (hw j)
  next => rw [zero_mul]; exact mul_nonneg (hw j) (by positivity)

/-- Use either the total weight bound or a direct upper bound on
the retained weighted sum of support sizes. -/
theorem retained (s : J → ℕ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    {k : ℕ} {d : ℝ} (hd : d = 2000000^k)
    (short : ∀ j, (s j:ℝ) ≤ k*d)
    (mass : ∑ j, w j*(s j:ℝ) ≤ k*d) :
    ∑ j, w j*(s j:ℝ)*(1+14/d)^(s j) ≤ (k:ℝ)*d*d := by
  apply le_trans _ (mul_le_mul_of_nonneg_right mass (show 0 ≤ d by rw [hd]; positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (cutoff_power hd (short j))
    (mul_nonneg (hw j) (by positivity))

theorem cutoff_rate {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : d = 2000000^k) :
    2470*(1/d)^4*((k:ℝ)*d*d) ≤ 1/(36*d) := by
  have hp : 0 < d := hd.symm ▸ (by positivity : (0:ℝ) < 2000000^k)
  calc
    _ = (2470*(k:ℝ))/d^2 := by field_simp; ring
    _ ≤ 1/(36*d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right ((cutoff_size hk).trans_eq hd.symm) hp.le]

/-- If an adjusted cost is near 8/9, the omitted positive terms must
carry nontrivial weight, even after optimizing the representation. -/
theorem tail_needed {k : ℕ} {d z fee : ℝ} (hk : 2 ≤ k) (hd : d = 2000000^k)
    (cert : ApproxGame d ((k:ℝ)*d*d) fee z) :
    8/9 + 1/(12*d) - z ≤ fee := by
  have hp : 0 < d := hd.symm ▸ (by positivity : (0:ℝ) < 2000000^k)
  have e : 1/(12*d) = 1/d/9 - 1/(36*d) := by field_simp; ring
  linarith only [cert.lower hp,cutoff_rate hk hd,e]

theorem parameter_from_cutoff {k : ℕ} {d s : ℝ} {w : ℕ → ℝ}
    (upper : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+s)/9 + η)
    (hk : 2 ≤ k) (hd : d = 2000000^k)
    (near : ApproxSequence w d ((k:ℝ)*d*d) (1/(36*d))) :
    0 < 1/(2*d) ∧ 1/(2*d) ≤ s := by
  have hp : 0 < d := hd.symm ▸ (by positivity : (0:ℝ) < 2000000^k)
  have e : 1/(2*d) = 1/d - 9*(1/(36*d)+1/(36*d)) := by field_simp; ring
  exact ⟨by positivity, by linarith only [parameter_lower upper hp near,cutoff_rate hk hd,e]⟩

end Werner.Swap
