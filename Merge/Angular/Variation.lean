module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
For a signed one-site weight w, let p = w |x| be a probability. Take the
coefficient of t in the product of x + t y over all sites. On a word with
one zero of x this keeps the contribution from that zero. With no zeros
it is the product of x times a sum of independent centered variables.
Everything below is finite, including the second-moment estimate.
-/

@[expose] public noncomputable section
open Finset
namespace Werner.Merge.Lending.Angular

variable {S : Type} {n : ℕ}

/-- First variation of a real product test. -/
def variation (x y : S → ℝ) (z : Fin n → S) : ℝ :=
  ∑ i, y (z i) * ∏ j ∈ univ.erase i, x (z j)

def tilt (w x : S → ℝ) (s : S) := w s * |x s|
def atom (w x y : S → ℝ) (s : S) := if x s = 0 then w s * |y s| else 0

private theorem split_word (w x y : S → ℝ) (z : Fin n → S) :
    (∏ i, w (z i)) * |variation x y z| =
      (∏ i, tilt w x (z i)) * |∑ i, y (z i) / x (z i)| +
      ∑ i, atom w x y (z i) * ∏ j ∈ univ.erase i, tilt w x (z j) := by
  by_cases h : ∀ i, x (z i) ≠ 0
  · have e : variation x y z = (∏ i, x (z i)) * ∑ i, y (z i) / x (z i) := by
      rw [variation, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← mul_prod_erase _ (fun j => x (z j)) hi]
      field_simp [h i]
    simp only [e, atom, ite_eq_right (h _), zero_mul, sum_const_zero, add_zero,
      tilt, prod_mul_distrib, abs_mul, abs_prod, mul_assoc]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hp : tilt w x (z i) = 0 := by simp [tilt, hi]
    rw [prod_eq_zero (f := fun k => tilt w x (z k)) (mem_univ i) hp, zero_mul, zero_add, variation,
      sum_eq_single_of_mem i (mem_univ i), sum_eq_single_of_mem i (mem_univ i)]
    · rw [← mul_prod_erase _ (fun j => w (z j)) (mem_univ i)]
      simp only [atom, hi, ite_true, tilt, prod_mul_distrib, abs_mul, abs_prod]
      ring
    · intro j _ ne
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne, mem_univ i⟩) hp, mul_zero]
    · intro j _ ne
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne, mem_univ i⟩) hi, mul_zero]

variable [Fintype S]

private theorem marginal (p f : S → ℝ) (hp : ∑ s, p s = 1) (i : Fin n) :
    (∑ z : Fin n → S, f (z i) * ∏ j ∈ univ.erase i, p (z j)) = ∑ s, f s := by
  let g (j : Fin n) (s : S) := if j = i then f s else p s
  have e (z : Fin n → S) : (∏ j, g j (z j)) = f (z i) * ∏ j ∈ univ.erase i, p (z j) := by
    rw [← mul_prod_erase _ (fun j => g j (z j)) (mem_univ i)]
    simp only [g, ite_true]
    congr 1
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  simp_rw [← e]
  rw [← Fintype.prod_sum g, prod_eq_single_of_mem i (mem_univ i)]
  · simp [g]
  · intro j _ ne
    simp [g, ne, hp]

private theorem cross (p u : S → ℝ) (hu : ∑ s, p s * u s = 0)
    (i j : Fin n) (hij : i ≠ j) :
    (∑ z : Fin n → S, (∏ k, p (z k)) * (u (z i) * u (z j))) = 0 := by
  let g (k : Fin n) (s : S) :=
    p s * ((if k = i then u s else 1) * (if k = j then u s else 1))
  have e (z : Fin n → S) :
      (∏ k, g k (z k)) = (∏ k, p (z k)) * (u (z i) * u (z j)) := by
    simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  simp_rw [← e]
  rw [← Fintype.prod_sum g]
  exact prod_eq_zero (mem_univ i) (by simp [g, hij, hu])

private theorem second (p u : S → ℝ) (hp : ∑ s, p s = 1) (hu : ∑ s, p s * u s = 0) (n : ℕ) :
    (∑ z : Fin n → S, (∏ k, p (z k)) * (∑ i, u (z i)) ^ 2) =
      n * ∑ s, p s * u s ^ 2 := by
  have diag (i : Fin n) :
      (∑ z : Fin n → S, (∏ k, p (z k)) * (u (z i) * u (z i))) = ∑ s, p s * u s ^ 2 := by
    rw [← marginal p (fun s => p s * u s ^ 2) hp i]
    apply sum_congr rfl
    intro z _
    rw [← mul_prod_erase _ (fun j => p (z j)) (mem_univ i)]
    ring
  conv_lhs => simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  suffices ∀ i : Fin n, (∑ z : Fin n → S, ∑ j, (∏ k, p (z k)) * (u (z j) * u (z i))) =
      ∑ s, p s * u s ^ 2 by simp only [this,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  intro i
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ i)]
  · exact diag i
  · exact fun j _ ne => cross p u hu j i ne

private theorem deviation_lt (p u : S → ℝ) (pos : ∀ s, 0 ≤ p s)
    (hp : ∑ s, p s = 1) (hu : ∑ s, p s * u s = 0)
    (hn : 0 < n) (hv : (∑ s, p s * u s ^ 2) < n) :
    (∑ z : Fin n → S, (∏ k, p (z k)) * |∑ i, u (z i)|) < n := by
  let P (z : Fin n → S) := ∏ k, p (z k)
  let U (z : Fin n → S) := ∑ i, u (z i)
  have one : ∑ z, P z = 1 := by
    unfold P
    rw [← Fintype.prod_sum (fun (_ : Fin n) s => p s)]
    simp [hp]
  have avg : (∑ z, P z * (U z) ^ 2) = n * ∑ s, p s * u s ^ 2 := second p u hp hu n
  have sqbound (z) : 0 ≤ P z * U z ^ 2 - 2 * n * (P z * |U z|) + P z * (n:ℝ) ^ 2 := by
    have nn : 0 ≤ P z := prod_nonneg fun _ _ => pos _
    have h := mul_nonneg nn (sq_nonneg (|U z| - n))
    rw [sub_sq, sq_abs] at h
    linarith only [h]
  have h := sum_nonneg (s := univ) fun z _ => sqbound z
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, one, avg] at h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  change (∑ z, P z * |U z|) < n
  apply lt_of_mul_lt_mul_left _ np.le
  linarith only [h, mul_lt_mul_of_pos_left hv np]

/-- The linear loss on the zero set dominates the centered fluctuation. -/
theorem variation_negative (w x y : S → ℝ) (pos : ∀ s, 0 ≤ tilt w x s)
    (hp : ∑ s, tilt w x s = 1)
    (ha : ∑ s, atom w x y s = -1)
    (hu : ∑ s, tilt w x s * (y s / x s) = 0)
    (hn : 0 < n)
    (hv : (∑ s, tilt w x s * (y s / x s) ^ 2) < n) :
    (∑ z : Fin n → S, (∏ i, w (z i)) * |variation x y z|) < 0 := by
  have h := deviation_lt (tilt w x) (fun s => y s / x s) pos hp hu hn hv
  simp only [split_word, sum_add_distrib]
  rw [sum_comm (f := fun (z : Fin n → S) (i : Fin n) => atom w x y (z i) * ∏ j ∈ univ.erase i, tilt w x (z j))]
  simp only [marginal _ _ hp, ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [h]

end Werner.Merge.Lending.Angular
