import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Independent scalar replay for the addendum to Correcting Werner probabilities.
The one-ray inequality (7) is NOT proved here. This file checks its schedule.
The verifier uses delta in the slice bounds. It does not enter the error update.
-/
namespace WernerAudit725

structure Stage where
  delta : ℕ  -- units 10^-4
  rate : ℕ   -- units 10^-4
  cap : ℕ    -- units 10^-6
  fee : ℕ    -- units 10^-13

/-- i counts completed copies. A new step uses the error after i copies. -/
def row (i : ℕ) : Stage :=
  if i < 476 then ⟨331,256,300,465⟩
  else if i < 523 then ⟨331,257,1000,510⟩
  else if i < 550 then ⟨330,260,2000,510⟩
  else if i < 566 then ⟨330,263,3000,510⟩
  else if i < 585 then ⟨330,268,5000,510⟩
  else if i < 611 then ⟨330,273,10000,510⟩
  else if i < 636 then ⟨330,282,20000,510⟩
  else if i < 660 then ⟨330,298,40000,510⟩
  else if i < 679 then ⟨330,323,75000,510⟩
  else if i < 688 then ⟨325,333,100000,510⟩
  else if i < 700 then ⟨320,355,150000,510⟩
  else if i < 707 then ⟨320,390,200000,510⟩
  else if i < 713 then ⟨300,420,250000,510⟩
  else if i < 717 then ⟨290,448,300000,510⟩
  else if i < 720 then ⟨270,475,350000,510⟩
  else if i < 723 then ⟨270,490,400000,510⟩
  else ⟨265,510,435000,510⟩

/-- The represented error is num / (10^9 * den). -/
structure Fr where
  num : ℕ
  den : ℕ

def step (r : Stage) (x : Fr) : Fr :=
  ⟨(10000 + r.rate) * x.num + r.fee * x.den, 10000*x.den⟩

def checkFrom : ℕ → ℕ → Fr → Bool
  | 0, _, x =>
    decide (0 < x.den) &&
    decide (44898 * 10000 * x.den < x.num) &&
    decide (x.num < 44899 * 10000 * x.den) &&
    decide ((200000-18515)*x.num < (100000-18515)*1000000000*x.den)
  | n+1, i, x =>
    decide (0 < x.den) &&
    decide (x.num ≤ (row i).cap * 1000 * x.den) &&
    decide (2*(step (row i) x).num < 1000000000*(step (row i) x).den) &&
    checkFrom n (i+1) (step (row i) x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem scheduleChecked : checkFrom 725 0 ⟨0,1⟩ = true := by decide +kernel

noncomputable section
def value (x : Fr) : ℝ := x.num / (1000000000 * (x.den : ℝ))
def update (r : Stage) (e : ℝ) : ℝ :=
  (1 + (r.rate : ℝ)/10000)*e + (r.fee : ℝ)/10000000000000
def error : ℕ → ℝ
  | 0 => 0
  | i+1 => update (row i) (error i)

theorem step_value (r : Stage) (x : Fr) (h : 0 < x.den) :
    value (step r x) = update r (value x) := by
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast h
  simp only [value, step, update, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

def passes (i : ℕ) : Prop :=
  0 ≤ error i ∧ error i ≤ (row i).cap / (1000000:ℝ) ∧ error (i+1) < 1/2

def endpoint (i : ℕ) : Prop :=
  44898/100000 < error i ∧ error i < 44899/100000 ∧
    18515/100000 < (1 - 2*error i)/(1-error i)

theorem replay {n i : ℕ} {x : Fr} (hx : value x = error i)
    (hc : checkFrom n i x = true) :
    (∀ j, i ≤ j → j < i+n → passes j) ∧ endpoint (i+n) := by
  induction n generalizing i x with
  | zero =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hd,hl⟩,hu⟩,ha⟩
    have hp : 0 < (x.den : ℝ) := by exact_mod_cast hd
    have hl' : 44898 * 10000 * (x.den : ℝ) < x.num := by exact_mod_cast hl
    have hu' : (x.num : ℝ) < 44899 * 10000 * (x.den : ℝ) := by exact_mod_cast hu
    have ha' : 181485 * (x.num : ℝ) < 81485 * 1000000000 * (x.den : ℝ) := by
      exact_mod_cast ha
    refine ⟨by intro j hj hj'; omega, ?_⟩
    simp only [Nat.add_zero, endpoint, ← hx, value]
    have h1 : (x.num : ℝ) / (1000000000 * (x.den : ℝ)) < 44899/100000 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨?_, h1, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · rw [lt_div_iff₀ (by linarith)]
      have hc : 181485 * ((x.num : ℝ) / (1000000000 * (x.den : ℝ))) < 81485 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
      linarith
  | succ n ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hd,hcap⟩,hlt⟩,hr⟩
    have hp : 0 < (x.den : ℝ) := by exact_mod_cast hd
    have he : value (step (row i) x) = error (i+1) := by
      rw [step_value _ _ hd, hx, error]
    have hp' : 0 < ((step (row i) x).den : ℝ) := by
      simp only [step, Nat.cast_mul, Nat.cast_ofNat]
      positivity
    have hc' : (x.num : ℝ) ≤ (row i).cap * 1000 * (x.den : ℝ) := by exact_mod_cast hcap
    have hl' : 2 * ((step (row i) x).num : ℝ) < 1000000000 * ((step (row i) x).den : ℝ) := by
      exact_mod_cast hlt
    have h0 : passes i := by
      simp only [passes, ← hx, ← he, value]
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        linarith
    obtain ⟨hrest, hend⟩ := ih he hr
    rw [show i + (n+1) = (i+1)+n by omega]
    refine ⟨?_,hend⟩
    intro j lj hj
    by_cases h : j = i
    · exact h ▸ h0
    exact hrest j (by omega) hj

theorem schedule725 : (∀ i < 725, passes i) ∧ endpoint 725 := by
  have hx : value ⟨0,1⟩ = error 0 := by norm_num [value,error]
  obtain ⟨h,e⟩ := replay hx scheduleChecked
  exact ⟨fun i hi => h i (Nat.zero_le i) hi, e⟩

end
#print axioms scheduleChecked
#print axioms schedule725
end WernerAudit725
