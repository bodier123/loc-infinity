module

public import Solution.Marginals.Products
import Mathlib.Tactic.Ring

/-!
# Powerwise product decompositions are preserved by local filters

The input and output filters may be unrelated. This is used for a
single positive input at a time. On a whole menu the input filter may
change the sum of the effects.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators Kronecker
namespace Werner.Marginals
open Exclusion (Mat box value)
open Steering

variable {I H K D L : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]

def applyFilters (A : Matrix D H ℂ) (B : Matrix L K ℂ) (T : Mat (H × K)) : Mat (D × L) :=
  (A ⊗ₖ B) * T * (A ⊗ₖ B)ᴴ

omit [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]
    [DecidableEq H] [DecidableEq K] in
theorem filters_tensor (A : Matrix D H ℂ) (B : Matrix L K ℂ) (T : Mat (H × K)) :
    Exclusion.copies I (applyFilters A B T) =
      applyFilters (arrows (fun _ : I => A)) (arrows (fun _ : I => B))
        (Exclusion.copies I T) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [applyFilters,Matrix.mul_apply,conjTranspose_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Exclusion.copies,arrows,Fintype.prod_sum,prod_mul_distrib,star_prod,
    star_mul']

omit [DecidableEq D] [DecidableEq L] [DecidableEq H] [DecidableEq K] in
theorem value_filters (A : Matrix D H ℂ) (B : Matrix L K ℂ)
    (T : Mat (H × K)) (X : Mat D) (Y : Mat L) :
    value (applyFilters A B T) X Y = value T (pull A X) (pull B Y) := by
  simp only [value,applyFilters,pull,mul_kronecker_mul,conjTranspose_kronecker,← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc]

omit [DecidableEq D] [DecidableEq H] [DecidableEq K] in
theorem induced_filters (A : Matrix D H ℂ) (B : Matrix L K ℂ)
    (T : Mat (H × K)) (X : Mat D) :
    induced (applyFilters A B T) X = B * induced T (pull A X) * Bᴴ := by
  ext i j : 1
  let Y : Mat L := Matrix.single j i 1
  have h := value_filters A B T X Y
  rw [value_induced,value_induced,show pull B Y = Bᴴ * Y * B from rfl,
    Matrix.mul_assoc Bᴴ,Matrix.mul_assoc Bᴴ,Matrix.trace_mul_comm Bᴴ] at h
  simpa [Y,Matrix.trace_single_mul,Matrix.mul_assoc] using h

omit [DecidableEq H] [DecidableEq K] [DecidableEq D] [DecidableEq L] in
theorem Splits.filter {T : Mat (H × K)} (h : Splits T)
    (A : Matrix D H ℂ) (B : Matrix L K ℂ) : Splits (applyFilters A B T) := by
  classical
  intro n _ X hx
  rw [filters_tensor,induced_filters]
  exact (h n _ (hx.conjTranspose_mul_mul_same _)).filter (fun _ => B)

omit [Fintype K] [DecidableEq H] [DecidableEq K] in
theorem Splits.scale {T : Mat (H × K)} (h : Splits T) {c : ℝ} (hc : 0 ≤ c) :
    Splits (c • T) := by
  intro n _ X hx
  have e : induced (Exclusion.copies (Fin n) (c • T)) X =
      c^n • induced (Exclusion.copies (Fin n) T) X := by
    ext i j : 1
    simp only [induced,Exclusion.copies,Matrix.smul_apply,Complex.real_smul,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,Complex.ofReal_pow,Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e]
  exact (h n X hx).scale (pow_nonneg hc n)

end Werner.Marginals
