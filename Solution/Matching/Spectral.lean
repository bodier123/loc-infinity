module

public import Solution.Matching.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotation of a single tensor leg

Only finite-dimensional spectral decompositions are needed. We use ordinary
functions as vectors, the sum of squared moduli as squared length, and the
bilinear dot product to evaluate polynomials.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate Matrix BigOperators ComplexOrder

namespace Werner.Matching

variable {K J : Type} [Fintype K] [Fintype J]

def sizeSq (v : K → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem sizeSq_nonneg (v : K → ℂ) : 0 ≤ sizeSq v :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sizeSq_dot (v : K → ℂ) : (sizeSq v : ℂ) = star v ⬝ᵥ v := by
  simp only [sizeSq,Complex.ofReal_sum,dotProduct,Pi.star_apply,Complex.star_def,
    ← Complex.mul_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sizeSq_star (v : K → ℂ) : sizeSq (star v) = sizeSq v := by
  simp [sizeSq]

theorem sizeSq_dot_le (v w : K → ℂ) :
    Complex.normSq (v ⬝ᵥ w) ≤ sizeSq v * sizeSq w := by
  rw [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [sizeSq,Complex.normSq_eq_norm_sq,norm_mul] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖w i‖)

theorem modulus_add_le {δ : ℝ} (hd : 0 < δ) (a b : ℂ) :
    Complex.normSq (a+b) ≤ (1+δ)*Complex.normSq a + (1+δ⁻¹)*Complex.normSq b := by
  simp only [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,mul_assoc (1+δ⁻¹),mul_left_comm (1+δ⁻¹),add_mul 1 (δ⁻¹),inv_mul_cancel₀ hd.ne']
  nlinarith only [sq_nonneg (δ * ‖a‖ - ‖b‖)]

variable [DecidableEq K]

theorem rotate_size (U : unitaryGroup K ℂ) (v : K → ℂ) :
    sizeSq (U.val *ᵥ v) = sizeSq v := by
  apply Complex.ofReal_injective
  rw [sizeSq_dot,sizeSq_dot,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self,one_mulVec]

theorem vec_rotate_size (U : unitaryGroup K ℂ) (v : K → ℂ) :
    sizeSq (v ᵥ* U.val) = sizeSq v := by
  rw [← sizeSq_star (v ᵥ* U.val),star_vecMul,← Matrix.star_eq_conjTranspose]
  exact (rotate_size (star U) (star v)).trans (sizeSq_star v)

/-- Squared singular values for the map from a single leg to all others. -/
theorem spectral (A : Matrix J K ℂ) :
    ∃ (U : unitaryGroup K ℂ) (s : K → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∑ i, s i) = (∑ j, sizeSq (A j)) ∧
      ∀ v : K → ℂ, sizeSq (A *ᵥ U.val *ᵥ v) =
        ∑ i, s i * Complex.normSq (v i) := by
  have hp := posSemidef_conjTranspose_mul_self A
  let U := hp.1.eigenvectorUnitary
  let s := hp.1.eigenvalues
  refine ⟨U,s,hp.eigenvalues_nonneg,?_,fun v => ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    refine hp.1.trace_eq_sum_eigenvalues.symm.trans ?_
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.mul_conj,sizeSq,Complex.ofReal_sum]
  · have eq : U.valᴴ * (Aᴴ * A) * U.val = Matrix.diagonal (fun i => (s i:ℂ)) := by
      have e := hp.1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,Matrix.star_eq_conjTranspose] at e
      exact e
    apply Complex.ofReal_injective
    rw [sizeSq_dot,star_mulVec,star_mulVec,← dotProduct_mulVec,← dotProduct_mulVec]
    simp only [mulVec_mulVec,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc U.valᴴ Aᴴ A,eq]
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Matrix.mulVec_diagonal,
      Complex.ofReal_sum,Complex.ofReal_mul,← Complex.mul_conj]
    exact sum_congr rfl fun _ _ => by ring

end Werner.Matching
