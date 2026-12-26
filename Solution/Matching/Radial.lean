module

public import Solution.Matching.Predict
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite distribution with the required radial moments

The moments through degree r of a mean-one exponential variable are
realized by a finite Jacobi matrix. Only these moments are used later.
-/
@[expose] public noncomputable section

open Finset Matrix
open scoped BigOperators Matrix
namespace Werner.Matching

namespace Radial

private abbrev Idx (r : ℕ) := Fin (r+1)

private def factor (r : ℕ) : Matrix (Idx r) (Idx r) ℝ :=
  Matrix.of fun i j =>
    (if j = i then Real.sqrt (j.val+1) else 0) +
    (if j.val+1 = i.val then Real.sqrt (j.val+1) else 0)

private def jac (r : ℕ) := factor r * (factor r)ᴴ

variable {r n : ℕ}

private theorem step1 (h : n < r) (j : Idx r) :
    (∑ i, (factor r)ᴴ j i * (n.choose i.val : ℝ)) =
      Real.sqrt (j.val+1) * ((n+1).choose (j.val+1) : ℝ) := by
  simp only [factor,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial,
    add_mul,ite_mul,zero_mul,sum_add_distrib,Fintype.sum_ite_eq,
    Nat.choose_succ_succ',Nat.cast_add,mul_add]
  by_cases b : j.val+1 < r+1
  · let k : Idx r := ⟨j.val+1,b⟩
    simp only [show ∀ i : Idx r, j.val+1 = i.val ↔ k = i from fun i => by rw [Fin.ext_iff],
      Fintype.sum_ite_eq]
    rfl
  · rw [Nat.choose_eq_zero_of_lt (show n < j.val+1 by omega),Nat.cast_zero,mul_zero]
    have e (i : Idx r) : j.val+1 ≠ i.val := by omega
    simp [e]

private theorem step2 (n : ℕ) (i : Idx r) :
    (∑ j, factor r i j * (Real.sqrt (j.val+1) *
        ((n+1).choose (j.val+1) : ℝ))) =
      (n+1:ℝ) * ((n+1).choose i.val : ℝ) := by
  have e (j : Idx r) :
      Real.sqrt (j.val+1) * (Real.sqrt (j.val+1) * ((n+1).choose (j.val+1) : ℝ)) =
      (n+1:ℝ) * (n.choose j.val : ℝ) := by
    rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq n j.val).symm
  simp only [factor,Matrix.of_apply,add_mul,ite_mul,zero_mul,sum_add_distrib,
    Fintype.sum_ite_eq',e]
  rcases i with ⟨_|i,hi⟩
  · simp
  · let k : Idx r := ⟨i,by omega⟩
    have f (j : Idx r) : j.val + 1 = i+1 ↔ k = j := by
      rw [Fin.ext_iff]
      change j.val + 1 = i+1 ↔ i = j.val
      omega
    simp only [f,Fintype.sum_ite_eq,Nat.choose_succ_succ,Nat.cast_add,k]
    ring

private theorem col {r n : ℕ} (h : n ≤ r) (i : Idx r) :
    (jac r ^ n) i 0 = (n.factorial : ℝ) * n.choose i.val := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    by_cases e : i = 0
    · simp [e]
    · rw [if_neg e,Nat.choose_eq_zero_of_lt (by
        have := mt Fin.ext e
        simp only [Fin.val_zero] at this
        omega)]
      simp
  | succ n ih =>
    rw [pow_succ',jac,Matrix.mul_assoc]
    have f (j : Idx r) :
        ((factor r)ᴴ * jac r^n) j 0 =
          Real.sqrt (j.val+1) * ((n+1).choose (j.val+1) : ℝ) * n.factorial := by
      rw [Matrix.mul_apply,← step1 h j]
      simp only [sum_mul,ih (Nat.le_of_succ_le h)]
      exact sum_congr rfl fun _ _ => by ring
    change (factor r * ((factor r)ᴴ * jac r^n)) i 0 = _
    rw [Matrix.mul_apply]
    simp only [f,← mul_assoc _ _ (n.factorial:ℝ),← sum_mul]
    rw [step2 n i,Nat.factorial_succ]
    push_cast
    ring

private theorem spectral {A : Matrix (Idx r) (Idx r) ℝ} (h : A.PosSemidef) (n : ℕ) :
    (A^n) 0 0 = ∑ j, (h.1.eigenvectorUnitary.val 0 j)^2 * h.1.eigenvalues j ^ n := by
  conv_lhs => rw [h.1.spectral_theorem,← map_pow,Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    star_trivial,Pi.pow_apply,Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq]
  exact sum_congr rfl fun _ _ => by ring

/-- Finite quadrature for the moments of squared complex Gaussian length. -/
theorem exists_law (r : ℕ) : ∃ p a : Fin (r+1) → ℝ, Prob p ∧ (∀ i, 0 ≤ a i) ∧
    ∀ n ≤ r, ∑ i, p i * a i ^ n = (n.factorial : ℝ) := by
  have h : (jac r).PosSemidef := posSemidef_self_mul_conjTranspose _
  refine ⟨fun j => (h.1.eigenvectorUnitary.val 0 j)^2,h.1.eigenvalues,
    ⟨fun _ => sq_nonneg _,?_⟩,h.eigenvalues_nonneg,fun n hn => ?_⟩
  · simpa only [pow_zero,Matrix.one_apply_eq,mul_one] using (spectral h 0).symm
  · rw [← spectral h,col hn]
    simp

end Radial
end Werner.Matching
