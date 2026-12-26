module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! A two-term recurrence for extending a set of active positions. -/
@[expose] public noncomputable section
namespace Werner.Pairs

/-- Consecutive values of the integer recurrence. The ratio g(k+1)/g(k)
is the lower bound for one insertion of 1448 W, relative to the reference. -/
def run : ℕ → ℤ × ℤ
  | 0 => (55, 79128)
  | k + 1 =>
    let (a,b) := run k
    (b, 2898*b - 2099664*a)

def g (k : ℕ) := (run k).1

theorem step (k : ℕ) : g (k+2) = 2898 * g (k+1) - 2099664 * g k := by
  simp only [g, run]

-- The kernel reduces all 120 signs, including g(0), and the negative value at 120.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem signs :
    (∀ i : Fin 120, 0 < g i.val) ∧ g 120 < 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem margin_int : ∀ i : Fin 120, 3 * (55 * (1448:ℤ)^i.val) < 400 * g i.val := by
  decide +kernel

/-- Every certified length retains more than 0.75% of each reference gap. -/
theorem margin {n : ℕ} (hn : n ≤ 119) : (3/400:ℝ) < (g n:ℝ) / (55 * 1448^n) := by
  have h : (3:ℝ) * (55 * 1448^n) < 400 * (g n:ℝ) := by
    exact_mod_cast margin_int ⟨n, by omega⟩
  rw [div_lt_div_iff₀ (by norm_num) (by positivity), mul_comm _ (400:ℝ)]
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem margin_lt_one {n : ℕ} (hn : n ≤ 119) (h : n ≠ 0) :
    (g n:ℝ) / (55 * 1448^n) < 1 := by
  have cert : ∀ i : Fin 120, i.val ≠ 0 → g i.val < 55 * (1448:ℤ)^i.val := by
    decide +kernel
  rw [div_lt_one (by positivity)]
  exact_mod_cast cert ⟨n,by omega⟩ h

theorem pos (k : ℕ) (hk : k ≤ 119) : (0:ℝ) < g k := by
  exact_mod_cast signs.1 ⟨k, by omega⟩

/-- Only used for a comparison when the denominator has been proved positive. -/
def ratio (k : ℕ) : ℝ := (g (k+1) : ℝ) / g k

theorem first : ratio 0 = 79128 / 55 := by
  norm_num [ratio, g, run]

theorem ratio_pos {k : ℕ} (hk : k < 119) : 0 < ratio k :=
  div_pos (pos _ hk) (pos _ (by omega))

theorem next {k : ℕ} (hk : k < 119) : ratio (k+1) = 2898 - 2099664 / ratio k := by
  have p := (pos (k+1) hk).ne'
  have q := (pos k (by omega)).ne'
  unfold ratio
  rw [step]
  push_cast
  field_simp

theorem ratio_le {k : ℕ} (hk : k ≤ 119) : ratio k ≤ 1449 := by
  induction k with
  | zero => rw [first]; norm_num
  | succ k ih =>
    rw [next hk]
    have e := ih (by omega)
    have p := ratio_pos hk
    rw [sub_le_comm, le_div_iff₀ p]
    linarith

/-- The two child gaps need not be equal. The conclusion is relative to
either child, so the same estimate can be iterated in any order. -/
theorem four_gaps {k : ℕ} (hk : k < 119) {a b c d : ℝ}
    (b₀ : ratio k * a ≤ b) (c₀ : ratio k * a ≤ c)
    (pair : 0 ≤ d - 1449 * (b+c) + 2099664 * a) :
    ratio (k+1) * b ≤ d := by
  have p := ratio_pos hk
  have u := ratio_le (show k ≤ 119 by omega)
  have e := mul_le_mul_of_nonneg_left b₀
    (show 0 ≤ 2099664 - 1449*ratio k by linarith)
  have f := mul_le_mul_of_nonneg_left c₀ p.le
  have w := mul_nonneg p.le pair
  rw [next hk, sub_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ p]
  linarith only [e, f, w]

end Werner.Pairs
