module

public import Werner.SwapStop
public import Werner.Quantum

/-! Rational bounds, a support count with arbitrary overlaps, and reduction
to the limiting scalar question. The analytic moment bound, the generation
of Trials by a physical measurement, and the identification of the limit
are not imported as axioms. Their uses are explicit hypotheses. -/
@[expose] public noncomputable section
open Finset
namespace Werner.Swap

/-- The one-site estimate in the note is E S² ≤ (1 + rate t)^k. -/
def rate (t : ℝ) := 49/10*t*(7*t/(1+8*t))^7

theorem rate_le {t : ℝ} (ht : 0 < t) :
    rate t ≤ (49/10)*7^7*t^8 := by
  have hu : 7*t/(1+8*t) ≤ 7*t := div_le_self (by positivity) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 7)
    (show 0 ≤ (49:ℝ)/10*t by positivity))
  exact le_of_eq (by ring)

theorem overlap_rates {t : ℝ} (ht : 0 < t) :
    Rates (rate t) 1 (1030*t^4) (1440*t^4) (10000*t^8) := by
  have h := rate_le ht
  constructor
  · positivity
  · positivity
  · positivity
  · norm_num
  · linarith only [h,show 0 < t^8 by positivity]
  · linarith only [h,show 0 < t^8 by positivity]

/-- No disjointness is used in this count. -/
theorem incidence {J : Type} [Fintype J] {n m : ℕ} {V D : ℝ} (s : J → Finset ℕ)
    (w : J → ℝ) (touch : ℕ → ℝ)
    (hs : ∀ j, (s j).card ≤ m) (hw : ∀ j, 0 ≤ w j)
    (hd : 0 ≤ D) (mass : ∑ j, w j ≤ V)
    (site : ∀ i ∈ range n, touch i ≤ ∑ j, if i ∈ s j then w j * D else 0) :
    ∑ i ∈ range n, touch i ≤ (m:ℝ)*D*V := by
  apply (sum_le_sum site).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (show 0 ≤ m*D by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hsub : ((range n).filter (fun i => i ∈ s j)) ⊆ s j := by
    intro i hi; exact (mem_filter.mp hi).2
  have hle := (card_le_card hsub).trans (hs j)
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
    (mul_nonneg (hw j) hd))
  exact le_of_eq (by ring)

theorem overlap_bound {n : ℕ} {c : ℕ → ℝ} {t Q L V : ℝ}
    (ht : 0 < t) (hc : ∀ i, 0 ≤ c i) (desc : ∀ i, c (i+1) ≤ c i)
    (mass : ∑ i ∈ range n, c i ≤ V)
    (runs : Trials c n Q L (1030*t^4) (1440*t^4) (rate t) 1) :
    Q-L ≤ 2470*t^4*V := by
  apply (price runs (overlap_rates ht) hc desc).trans
  rw [show 1030*t^4+1440*t^4 = 2470*t^4 by ring]
  exact mul_le_mul_of_nonneg_left mass (by positivity)

/-- Oscillation bound for m sites at t = 10^-6. -/
theorem exp_14 : Real.exp 14 < 2000000 := by
  have h1 : Real.exp (1/16) ≤ 16/15 := by
    have h := Real.add_one_le_exp (-(1/16))
    rw [Real.exp_neg] at h
    rw [← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have h : Real.exp 1 < 281/100 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le h1 16
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    linarith
  rw [show (14:ℝ) = (↑(14:ℕ) : ℝ)*1 by norm_num,Real.exp_natCast_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h.le 14)
  norm_num

theorem million_oscillation {m : ℕ} (hm : m ≤ 1000000) :
    (m:ℝ)*(1+14/1000000)^m ≤ 2000000000000 := by
  have hm' : (m:ℝ) ≤ 1000000 := by exact_mod_cast hm
  have h : (1+(14:ℝ)/1000000)^m ≤ Real.exp 14 := by
    have hh : 1+(14:ℝ)/1000000 ≤ Real.exp (14/1000000) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    apply le_trans (pow_le_pow_left₀ (by norm_num) hh m)
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    linarith
  have hh := mul_le_mul hm' (h.trans exp_14.le) (by positivity) (by norm_num)
  norm_num at hh ⊢
  exact hh

theorem million_gap {c ε V : ℝ} (hv : V ≤ 2000000000000)
    (score : (8+1/1000000)/9 - 2470*(1/1000000)^4*V ≤ c+ε) :
    8/9 + 1/10000000 < c+ε := by linarith

/-- Explicit margins permit a positive slack in each concentration test. -/
theorem disjoint_135 : Rates (3000*rate (1/135)) 134 (12/10^6) (193/10^6) (1/10^10) := by
  constructor <;> norm_num [rate]
theorem disjoint_160 : Rates (1600*rate (1/160)) 159 (5/10^6) (74/10^6) (1/10^10) := by
  constructor <;> norm_num [rate]
theorem disjoint_365 : Rates (10^6*rate (1/365)) 364 (3/10^6) (75/10^6) (1/10^11) := by
  constructor <;> norm_num [rate]
theorem fixed_price : (161:ℝ)/181 < (8+1/135)/9-(12/10^6+193/10^6) ∧
    (161:ℝ)/181 < (8+1/160)/9-(5/10^6+74/10^6) ∧
    (8:ℝ)/9 + 22/100000 < (8+1/365)/9-(3/10^6+75/10^6) := by norm_num

/-- The sparse uniform bound would give a nonzero parameter. The upper
approximation hypothesis is the physical amplification/cover step. -/
theorem positive_parameter {s δ : ℝ} {w : ℕ → ℝ}
    (upper : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+s)/9 + η)
    (hδ : 0 < δ) (lower : ∀ N, ∃ n ≥ N, 8/9 + δ ≤ w n) :
    0 < s := by
  obtain ⟨N,hN⟩ := upper (δ/2) (by positivity)
  obtain ⟨n,hn,h⟩ := lower N
  linarith only [hδ,h,hN n hn]

/-- The fixed t question cannot be recovered by a vanishing positive price. -/
theorem no_vanishing_target {s : ℝ} {w : ℕ → ℝ}
    (upper : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+s)/9 + η)
    (hs : s = 0) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ n ≥ N, w n < 8/9 + δ := by
  obtain ⟨M,hM⟩ := upper (δ/2) (by positivity)
  exact ⟨max N M, le_max_left _ _, by linarith [hM (max N M) (le_max_right _ _)]⟩

theorem overlap_135 : Rates (rate (1/135)) 1 (25/10^7) (36/10^7) (1/10^13) := by
  constructor <;> norm_num [rate]
theorem overlap_160 : Rates (rate (1/160)) 1 (14/10^7) (19/10^7) (1/10^13) := by
  constructor <;> norm_num [rate]
theorem small_support :
    (161:ℝ)/181 < (8+1/135)/9-(25/10^7+36/10^7)*11*(1+14/135)^11 ∧
    (161:ℝ)/181 < (8+1/160)/9-(14/10^7+19/10^7)*10*(1+14/160)^10 := by
  norm_num

end Werner.Swap
