module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
The same affine error update occurs in the two ray comparisons.
This checker proves the bounds on the incoming and outgoing error
and a strict bracket for the terminal value. It makes no assertion
about the comparison on a physical slice.
-/
@[expose] public section

namespace Werner.Merge.ErrorSchedule

structure Step where
  growth : ℕ  -- units of 10⁻⁵, above one
  cap : ℕ     -- 10⁻⁹
  fee : ℕ     -- 10⁻¹³

/-- The value represented is num / (10⁸ den). -/
structure Fr where
  num : ℕ
  den : ℕ

def advance (r : Step) (x : Fr) : Fr :=
  ⟨(100000 + r.growth) * x.num + r.fee * x.den, 100000*x.den⟩

variable (rows : ℕ → Step) (lo hi : ℕ)

def checkFrom : ℕ → ℕ → Fr → Bool
  | 0, _, x =>
    decide (0 < x.den) &&
    decide (lo * 1000 * x.den < x.num) &&
    decide (x.num < hi * 1000 * x.den)
  | n+1, i, x =>
    decide (0 < x.den) &&
    decide (10 * x.num ≤ (rows i).cap * x.den) &&
    decide (2*(advance (rows i) x).num < 100000000*(advance (rows i) x).den) &&
    checkFrom n (i+1) (advance (rows i) x)

noncomputable section

def value (x : Fr) : ℝ := x.num / (100000000 * (x.den : ℝ))

def update (r : Step) (e : ℝ) :=
  (1 + (r.growth : ℝ)/100000)*e + (r.fee : ℝ)/10000000000000

def error : ℕ → ℝ
  | 0 => 0
  | i+1 => update (rows i) (error i)

theorem advance_value (r : Step) (x : Fr) (h : 0 < x.den) :
    value (advance r x) = update r (value x) := by
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast h
  simp only [value, advance, update, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

def passes (i : ℕ) : Prop :=
  0 ≤ error rows i ∧ error rows i ≤ (rows i).cap / (1000000000:ℝ) ∧ error rows (i+1) < 1/2

def endpoint (i : ℕ) : Prop :=
  lo/100000 < error rows i ∧ error rows i < hi/100000

theorem replay {n i : ℕ} {x : Fr} (hx : value x = error rows i)
    (hc : checkFrom rows lo hi n i x = true) :
    (∀ j, i ≤ j → j < i+n → passes rows j) ∧ endpoint rows lo hi (i+n) := by
  induction n generalizing i x with
  | zero =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hd,hl⟩,hu⟩
    have hp : 0 < (x.den : ℝ) := by exact_mod_cast hd
    have hl' : lo * 1000 * (x.den : ℝ) < x.num := by exact_mod_cast hl
    have hu' : (x.num : ℝ) < hi * 1000 * (x.den : ℝ) := by exact_mod_cast hu
    refine ⟨by intro j hj hj'; omega, ?_⟩
    simp only [Nat.add_zero, endpoint, ← hx, value]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      linarith
  | succ n ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hd,hcap⟩,hlt⟩,hr⟩
    have hp : 0 < (x.den : ℝ) := by exact_mod_cast hd
    have he : value (advance (rows i) x) = error rows (i+1) := by
      rw [advance_value _ _ hd, hx, error]
    have hp' : 0 < ((advance (rows i) x).den : ℝ) := by
      simp only [advance, Nat.cast_mul, Nat.cast_ofNat]
      positivity
    have hc' : 10 * (x.num : ℝ) ≤ (rows i).cap * (x.den : ℝ) := by exact_mod_cast hcap
    have hl' : 2 * ((advance (rows i) x).num : ℝ) <
        100000000 * ((advance (rows i) x).den : ℝ) := by exact_mod_cast hlt
    have h0 : passes rows i := by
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

theorem checked {n : ℕ} (hc : checkFrom rows lo hi n 0 ⟨0,1⟩ = true) :
    (∀ j < n, passes rows j) ∧ endpoint rows lo hi n := by
  have hx : value ⟨0,1⟩ = error rows 0 := by norm_num [value,error]
  obtain ⟨h,e⟩ := replay rows lo hi hx hc
  rw [zero_add] at h e
  exact ⟨fun j hj => h j (Nat.zero_le j) hj,e⟩

theorem mono : Monotone (error rows) := by
  have nn (i : ℕ) : 0 ≤ error rows i := by
    induction i with
    | zero => simp [error]
    | succ i ih => rw [error,update]; positivity
  apply monotone_nat_of_le_succ
  intro i
  rw [error,update,add_mul,one_mul]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (nn i)))
    (le_add_of_nonneg_right (by positivity))

end
end Werner.Merge.ErrorSchedule
