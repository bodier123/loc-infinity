module

public import Solution.Comparison
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the grid and the error schedule

First fix a budget for the total parameter. This fixes the initial
tolerance and hence the number of points in the second grid. Only then
do we need a small enough parameter for each step.
-/
@[expose] public noncomputable section
namespace Werner.Triad

structure Schedule (m n : ℕ) (t : ℝ) where
  e : ℕ → ℝ
  start : 0 ≤ e 0
  finish : e n ≤ 1
  steps : ∀ k < n, Move m t (e k) (e (k+1))

def cap (m : ℕ) := min (min 1 (cut m)) (min ((cut m)^3 / 60) (1 / (2 * rate)))

theorem cap_pos (m : ℕ) : 0 < cap m := by
  have := cut_pos m
  have := rate_pos
  unfold cap
  positivity

theorem schedule (C : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ {n : ℕ} {t : ℝ},
      0 ≤ t → t ≤ cap m → n*t ≤ C → Nonempty (Schedule m n t) := by
  let δ := (1/2) / Real.exp (2*rate*C)
  have hd : 0 < δ := div_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨m,hm⟩ := exists_nat_gt (36 / δ)
  have hm' : 0 < (m:ℝ) := (div_pos (by norm_num) hd).trans hm
  refine ⟨m,by exact_mod_cast hm',?_⟩
  intro n t ht hc hn
  obtain ⟨⟨ht1,htr⟩,ht3,hts⟩ := (show (t ≤ 1 ∧ t ≤ cut m) ∧
    t ≤ (cut m)^3/60 ∧ t ≤ 1/(2*rate) by simpa only [cap, le_min_iff] using hc)
  let q := 2*rate*t + 1
  have hr := rate_pos
  have hq : 1 ≤ q := le_add_of_nonneg_left (by positivity)
  have hq' : q ≤ 2 := by
    unfold q
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*rate)).mp hts]
  let e := fun k : ℕ => δ * q^k
  have lo (k : ℕ) : δ ≤ e k := le_mul_of_one_le_right hd.le (one_le_pow₀ hq)
  have hi (k : ℕ) (hk : k ≤ n) : e k ≤ 1/2 := by
    have hkn : (k:ℝ)*t ≤ C :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ n) ht).trans hn
    have u : (k:ℝ) * (2*rate*t) ≤ 2*rate*C := by
      linarith only [mul_le_mul_of_nonneg_left hkn (by positivity : 0 ≤ 2*rate)]
    calc
      e k ≤ δ * Real.exp (2*rate*t)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hq)
          (Real.add_one_le_exp _) _) hd.le
      _ ≤ δ * Real.exp (2*rate*C) := by
        rw [← Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr u) hd.le
      _ = 1/2 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨⟨e,hd.le.trans (lo _),(hi n le_rfl).trans (by norm_num),?_⟩⟩
  intro k hk
  refine ⟨ht,ht1,hd.le.trans (lo _),hi _ hk,htr,by linarith only [ht3],?_,?_⟩
  · exact ((div_lt_iff₀ hd).mp hm).le.trans (mul_le_mul_of_nonneg_left (lo _) hm'.le)
  · have eq : e (k+1) = e k * q := by simp only [e,pow_succ,mul_assoc]
    have he := hd.le.trans (lo k)
    have h2 : e (k+1) ≤ e k * 2 := eq.le.trans (mul_le_mul_of_nonneg_left hq' he)
    have heq : e (k+1) - e k = rate * (e k * 2) * t := by
      rw [eq]; unfold q; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr.le) ht

theorem eventually_schedule (C : ℝ) (hC : 0 ≤ C) :
    ∃ m N : ℕ, 0 < m ∧ ∀ n : ℕ, N ≤ n →
      0 < n ∧ C / n ≤ 1 ∧ Nonempty (Schedule m n (C/n)) := by
  obtain ⟨m,hm,h⟩ := schedule C
  obtain ⟨N,hN⟩ := exists_nat_gt (C / cap m)
  refine ⟨m,N,hm,fun n hn => ?_⟩
  have hc := cap_pos m
  have hn' := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have hn0 : 0 < (n:ℝ) := (div_nonneg hC hc.le).trans_lt hn'
  have ht : C / n ≤ cap m := by
    rw [div_le_iff₀ hn0,mul_comm]
    exact ((div_lt_iff₀ hc).mp hn').le
  have h1 : cap m ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  exact ⟨by exact_mod_cast hn0,ht.trans h1,h (div_nonneg hC hn0.le) ht
    (mul_div_cancel₀ _ hn0.ne').le⟩

end Werner.Triad
