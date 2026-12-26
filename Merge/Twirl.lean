module

public import Merge.State
public import QuantumLib.LeanQIT.Symmetry.UnitaryTwirl

@[expose] public section
/-! Recover the two reference operators from the normalized Haar integral in
QuantumLib. The same unitary acts on both factors, without conjugating Bob. -/
noncomputable section
open QIT
open scoped Matrix
namespace Werner.Merge

variable {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Computational product inputs for the two-copy unitary twirl. -/
def pairRay (i j : α) : CMatrix (TensorPower α 2) :=
  Matrix.single (twoCopyTensorWord i j) (twoCopyTensorWord i j) 1

omit [Fintype α] [Nontrivial α] in
theorem flip_entry (i j k l : α) :
    tensorPowerSwapMatrixTwo (twoCopyTensorWord i j) (twoCopyTensorWord k l) =
      if j = k ∧ i = l then 1 else 0 := by
  simp [tensorPowerSwapMatrixTwo,permutationMatrix,Equiv.Perm.permMatrix,
    PEquiv.toMatrix,permEquiv_twoCopySwapPerm_twoCopyTensorWord]

theorem same_ray (i : α) :
    unitaryTwirl 2 (pairRay i i) =
      (((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) + 1))⁻¹) •
        (1 + tensorPowerSwapMatrixTwo (a:=α)) := by
  rw [unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition,
    symmetricProjectionMatrix_two_trace, antisymmetricProjectionMatrix_two_trace,
    symmetricProjectionMatrix_two_eq_half_one_add_swap,
    antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  unfold pairRay
  rw [Matrix.trace_mul_single, Matrix.trace_mul_single]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    flip_entry, eq_self, and_self, if_true, smul_eq_mul, sub_self, mul_zero,
    smul_zero,zero_div,zero_smul,add_zero]
  rw [smul_smul]
  congr 1
  simp [div_eq_mul_inv]
  ring

theorem orthogonal_rays {i j : α} (h : i ≠ j) :
    unitaryTwirl 2 (pairRay i j) =
      (((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) + 1))⁻¹) •
        symmetricProjectionMatrix (a:=α) 2 +
      (((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) - 1))⁻¹) •
        antisymmetricProjectionMatrixTwo (a:=α) := by
  rw [unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition,
    symmetricProjectionMatrix_two_trace, antisymmetricProjectionMatrix_two_trace]
  unfold pairRay
  rw [Matrix.trace_mul_single,Matrix.trace_mul_single]
  rw [symmetricProjectionMatrix_two_eq_half_one_add_swap,
    antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  congr 2 <;> simp [permEquiv_twoCopySwapPerm_twoCopyTensorWord,h,div_eq_mul_inv]

/-- Orthogonal rays give exactly the separable reference at t = 0. -/
theorem twirl_reference {i j : Letter} (h : i ≠ j) :
    (unitaryTwirl 2 (pairRay i j)).submatrix
      (fun x : Pair => twoCopyTensorWord x.1 x.2)
      (fun x : Pair => twoCopyTensorWord x.1 x.2) = family 0 := by
  rw [orthogonal_rays h,symmetricProjectionMatrix_two_eq_half_one_add_swap,
    antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply, flip_entry, twoCopyTensorWord_eq_iff, family, flipOp, Prod.swap_prod_mk,
    Prod.mk.injEq,Complex.real_smul, smul_eq_mul, Fintype.card_fin,Letter,
    and_comm (a:=b=c) (b:=a=d)]
  push_cast
  split_ifs <;> norm_num

end Werner.Merge
