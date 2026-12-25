module

public import Merge.Angular.Variation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
Seven real values suffice for the chosen test. The weight at zero is
negative. Multiplication by x and rescaling produce a true probability.
The variance, including the centering term, is computed exactly.
-/

noncomputable section
open Finset Real
namespace Werner.Merge.Lending.Angular

/-- The signed distribution of the one-site test in units of 1/15204. -/
def bin : Fin 7 → ℝ := ![0, 2, 1, 1/2, 3/2, 1-√3/2, 1+√3/2]
def count : Fin 7 → ℝ := ![-1, 161, 761/2, 349, 331, 340+9*√3, 340-9*√3]

def offset (t : ℝ) := (4053 - 3803*t)/2
def scaled (i : Fin 7) := count i / (4053/2)

/-- Applying a one-site distributional identity at independent sites.
No positivity is needed, so the weights may have either sign. -/
theorem push_product {S T : Type} [Fintype S] [Fintype T]
    (w : S → ℝ) (x : S → ℝ) (v : T → ℝ) (t : T → ℝ)
    (h : ∀ f : ℝ → ℝ, ∑ s, w s * f (x s) = ∑ i, v i * f (t i))
    (n : ℕ) (F : (Fin n → ℝ) → ℝ) :
    ∑ z : Fin n → S, (∏ i, w (z i)) * F (x ∘ z) =
    ∑ z : Fin n → T, (∏ i, v (z i)) * F (t ∘ z) := by
  induction n with
  | zero =>
    have e (z : Fin 0 → ℝ) : z = Fin.elim0 := funext fun i => i.elim0
    simp only [e (x ∘ _), e (t ∘ _)]
    simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))
      (fun z => (∏ i, w (z i)) * F (x ∘ z)),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => T))
      (fun z => (∏ i, v (z i)) * F (t ∘ z)),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have cons {U : Type} (g : U → ℝ) (a : U) (z : Fin n → U) :
        g ∘ Fin.consEquiv (fun _ : Fin (n+1) => U) (a,z) = Fin.cons (g a) (g ∘ z) :=
      Fin.comp_cons g a z
    simp only [cons, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.comp_cons, mul_assoc, ← mul_sum]
    rw [h (fun a => ∑ z : Fin n → S, (∏ i, w (z i)) * F (Fin.cons a (x ∘ z)))]
    exact sum_congr rfl fun i _ => congrArg (v i * ·) (ih fun z => F (Fin.cons (t i) z))

private theorem upper_sqrt : √3 < 2 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem lower_bin : 0 < 1 - √3/2 := by linarith [upper_sqrt]
private theorem upper_bin : 0 < 1 + √3/2 := by linarith [sqrt_nonneg 3]

private theorem bin_nonneg (i : Fin 7) : 0 ≤ bin i := by
  fin_cases i <;> norm_num [bin] <;> linarith [upper_sqrt, sqrt_nonneg 3]

private theorem tilted_nonneg (i : Fin 7) : 0 ≤ tilt scaled bin i := by
  rw [tilt, abs_of_nonneg (bin_nonneg i)]
  fin_cases i
  · norm_num [bin]
  all_goals
    apply mul_nonneg _ (bin_nonneg _)
    unfold scaled
    apply div_nonneg _ (by norm_num)
    norm_num [count] <;> linarith [upper_sqrt, sqrt_nonneg 3]

private theorem moments :
    (∑ i, count i * bin i) = 4053/2 ∧
    (∑ i, if bin i = 0 then count i else 0) = -1 ∧
    (∑ i, if bin i = 0 then 0 else count i) = 3803/2 ∧
    (∑ i, count i / bin i) = 12623/3 := by
  have e : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have v : (1 - √3/2)⁻¹ = 4 + 2 * √3 := by
    apply inv_eq_of_mul_eq_one_right
    linarith
  have u : (1 + √3/2)⁻¹ = 4 - 2 * √3 := by
    apply inv_eq_of_mul_eq_one_right
    linarith
  norm_num [Fin.sum_univ_succ, count, bin, lower_bin.ne', upper_bin.ne']
  constructor
  · linarith
  · rw [div_eq_mul_inv (340+9*√3),v,div_eq_mul_inv (340-9*√3),u]
    linarith

private theorem stats :
    (∑ i, tilt scaled bin i) = 1 ∧
    (∑ i, atom scaled bin (offset ∘ bin) i) = -1 ∧
    (∑ i, tilt scaled bin i * (offset (bin i) / bin i)) = 0 ∧
    (∑ i, tilt scaled bin i * (offset (bin i) / bin i)^2) = 19644537/4 := by
  obtain ⟨a, b, c, d⟩ := moments
  have h (i) : tilt scaled bin i = count i * bin i / (4053/2) := by
    rw [tilt, abs_of_nonneg (bin_nonneg _), scaled]
    ring
  have p : ∑ i, tilt scaled bin i = 1 := by
    simp only [h,div_eq_mul_inv,← sum_mul,a]
    norm_num
  have k (i) : atom scaled bin (offset ∘ bin) i =
      if bin i = 0 then count i else 0 := by
    unfold atom
    split
    next e =>
      rw [Function.comp_apply,e]
      norm_num [scaled,offset,abs_of_pos (show (0:ℝ) < 4053/2 by norm_num)]
    · rfl
  have m (i) : tilt scaled bin i * (offset (bin i) / bin i) =
      (if bin i = 0 then 0 else count i) - 3803/2 * tilt scaled bin i := by
    rw [h, offset]
    split
    next e => simp [e]
    next e => field_simp
  have s (i) : tilt scaled bin i * (offset (bin i) / bin i)^2 =
      4053/2 * (count i / bin i) - 3803 * (if bin i = 0 then 0 else count i) +
      (3803/2)^2 * tilt scaled bin i := by
    rw [h, offset]
    split
    next e => simp [e]
    next e => field_simp; ring
  refine ⟨p, ?_, ?_, ?_⟩
  · simp only [k,b]
  · simp only [m, sum_sub_distrib, ← mul_sum, p, c]
    ring
  · simp only [s, sum_add_distrib, sum_sub_distrib, ← mul_sum, p, c, d]
    ring

theorem bins_negative (n : ℕ) (hn : 4911135 ≤ n) :
    (∑ z : Fin n → Fin 7, (∏ i, scaled (z i)) *
      |variation bin (offset ∘ bin) z|) < 0 := by
  obtain ⟨p, a, m, v⟩ := stats
  apply variation_negative _ _ _ tilted_nonneg p a m (by omega)

  have l : (4911135:ℝ) ≤ n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  linarith

end Werner.Merge.Lending.Angular
