module

public import Werner.Recurrence
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
/-!
An exact optimization result about the scalar recurrence, with the fixed
constants tau, delta and fee of this project. No upper bound on Bell locality
is inferred. The proof gives even the hypothetical best reserve to every step.
-/
noncomputable section
namespace Werner.Schedule

def ceilingP : ℝ := tau + (1-tau)*(4/7)
def denominator : ℝ := ceilingP - delta + fee

theorem reserve_le (l : ℕ) : reserve l ≤ ceilingP := by
  have h : 1 ≤ (7:ℝ)*(l+1) := by linarith [(Nat.cast_nonneg (α:=ℝ) l)]
  have h1 : 1 / (7*((l:ℝ)+1)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 := pow_le_one₀ (sub_nonneg.mpr h1)
    (sub_le_self (1:ℝ) (by positivity : 0 ≤ 1 / (7*((l:ℝ)+1)))) (n:=6)
  unfold reserve ceilingP tau
  linarith only [h2]

/-- Even a relaxed move that uses the best possible reserve has this cost. -/
def Necessary (a b : ℝ) : Prop := a * ceilingP + fee ≤ b * denominator

theorem necessary {a b : ℝ} {l : ℕ} (step : Move a b l) : Necessary a b := by
  unfold Necessary denominator
  have h := mul_le_mul_of_nonneg_left (reserve_le l) (sub_nonneg.mpr step.inc.le)
  linarith only [step.balance,h]

theorem lower {a : ℕ → ℝ} {n : ℕ} (start : a 0 = 0)
    (steps : ∀ i, i < n → Necessary (a i) (a (i+1))) :
    (ceilingP/denominator)^n * fee ≤ (delta-fee)*a n+fee := by
  have hp : 0 < denominator := by norm_num [denominator,ceilingP,delta,fee,tau]
  have hd : 0 < delta-fee := by norm_num [delta,tau,fee]
  have h0 : 0 < ceilingP := by norm_num [ceilingP,tau]
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hh := ih (fun i hi => steps i (by omega))
    have hm := mul_le_mul_of_nonneg_left (steps n (by omega)) hd.le
    rw [pow_succ,mul_right_comm,mul_div_assoc',div_le_iff₀ hp]
    unfold denominator at hm hh ⊢
    linarith only [hm,mul_le_mul_of_nonneg_right hh h0.le]

private theorem exact_power :
    ((34/100)*(delta-fee)+fee)/fee < (ceilingP/denominator)^232 := by
  rw [show ((34/100)*(delta-fee)+fee)/fee = 3769240006237/9450 by
        norm_num [delta,fee,tau],
      show ceilingP/denominator = 2709720000000/2488000000189 by
        norm_num [denominator,ceilingP,delta,fee,tau]]
  have aux {a b u v : ℕ} (hb : 0 < b) (hv : 0 < v)
      (h : a*v^232 < u^232*b) : (a:ℝ)/b < ((u:ℝ)/v)^232 := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  exact_mod_cast aux (a:=3769240006237) (b:=9450)
    (u:=2709720000000) (v:=2488000000189)
    (by decide) (by decide) (by decide +kernel)

theorem exceeds_at_232 {a : ℕ → ℝ} (start : a 0 = 0)
    (steps : ∀ i, i < 232 → Necessary (a i) (a (i+1))) : 34/100 < a 232 := by
  have h := ((div_lt_iff₀ fee_pos).mp exact_power).trans_le (lower start steps)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ delta-fee by norm_num [delta,fee,tau])
  linarith only [h]

def Feasible (n : ℕ) : Prop :=
  ∃ (a : ℕ → ℝ) (ell : ℕ → ℕ), a 0 = 0 ∧
    ∀ i, i < n → Move (a i) (a (i+1)) (ell i)

/-- Any choice of ell at each step, with the same reserve formula and
the same fixed delta and fee, works through at most 231 steps. -/
theorem feasible_iff (n : ℕ) : Feasible n ↔ n ≤ 231 := by
  constructor
  · rintro ⟨a,l,h0,moves⟩
    by_contra! hn
    have h := exceeds_at_232 h0 (fun i hi => necessary (moves i (by omega)))
    have h' := (moves 231 hn).safe
    change a 232 < 1/3 at h'
    linarith
  · intro hn
    exact ⟨rate, fun i => (row (i+1)).ell, rate_zero,
      fun i hi => (transfer_at (show i < 231 by omega)).1⟩

end Werner.Schedule
