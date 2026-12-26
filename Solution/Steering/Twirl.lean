module

public import Solution.Steering.Swap
public import Solution.Compact

/-!
# A finite mixture with Werner symmetry

Apply QuantumLib's two-copy Haar twirl to an arbitrary Hermitian input.
A finite convex combination gives the same matrix. The mixture and the
normalization both preserve the inequalities at every power.
-/

@[expose] public noncomputable section
open Finset Matrix QIT MeasureTheory
open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Steering
open Exclusion (Mat)
open Werner.Alignment (exchange pairCoordinates)
open Werner.Merge (flip_entry)

variable {H : Type} [Fintype H] [DecidableEq H]

private def pairWord (H : Type) : (H × H) ≃ TensorPower H 2 where
  toFun p := twoCopyTensorWord p.1 p.2
  invFun x := (tensorPowerEquiv 2 x 0,tensorPowerEquiv 2 x 1)
  left_inv _ := by ext <;> simp
  right_inv := twoCopyTensorWord_coords

private def wordMatrix (T : Mat (H × H)) : Mat (TensorPower H 2) :=
  T.submatrix (pairWord H).symm (pairWord H).symm

private theorem rotated (T : Mat (H × H)) (U : Matrix.unitaryGroup H ℂ) :
    pairCoordinates H (unitaryTwirlIntegrand 2 (wordMatrix T) U) = move U.val T := by
  let V : Mat (TensorPower H 2) := unitaryTensorPowerMatrix U 2
  have e : V.submatrix (pairWord H) (pairWord H) = U.val ⊗ₖ U.val := by
    ext ⟨i,j⟩ ⟨a,b⟩ : 1
    simp [V,pairWord,unitaryTensorPowerMatrix_apply_eq_fin_prod,Fin.prod_univ_two]
  have f : (wordMatrix T).submatrix (pairWord H) (pairWord H) = T := by
    ext i j : 1
    simp [wordMatrix]
  change (V * wordMatrix T * star V).submatrix (pairWord H) (pairWord H) = _
  rw [Matrix.star_eq_conjTranspose,← Matrix.submatrix_mul_equiv _ _ _ (pairWord H),
    ← Matrix.submatrix_mul_equiv _ _ _ (pairWord H),← Matrix.conjTranspose_submatrix,e,f]
  rfl

private def average [Nonempty H] (T : Mat (H × H)) :=
  pairCoordinates H (unitaryTwirl 2 (wordMatrix T))

private theorem finite_average [Nonempty H] (T : Mat (H × H)) :
    ∃ (X : Type) (_ : Fintype X) (w : X → ℝ) (U : X → Matrix.unitaryGroup H ℂ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • move (U i).val T = average T := by
  let A := wordMatrix T
  let F := unitaryTwirlIntegrand 2 A
  have hv : unitaryTwirl 2 A ∈ convexHull ℝ (Set.range F) :=
    (convex_convexHull ℝ _).integral_mem
      (Triad.closed_hull (unitaryTwirl_integrand_continuous 2 A))
      (Filter.Eventually.of_forall fun U => subset_convexHull ℝ _ (Set.mem_range_self U))
      (unitaryTwirl_integrand_integrable 2 A)
  obtain ⟨X,_,w,z,hw,ht,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose U hu using hz
  refine ⟨X,inferInstance,w,U,hw,ht,?_⟩
  have e := congrArg (pairCoordinates H) he
  simp only [← hu,F,A,map_sum,map_smul,rotated] at e
  exact e

private theorem complex_form [Nontrivial H] (T : Mat (H × H)) :
    ∃ a b : ℂ, average T = a • (1 : Mat (H × H)) + b • exchange H := by
  let A := wordMatrix T
  let s := (symmetricProjectionMatrix (a:=H) 2 * A).trace /
    (symmetricProjectionMatrix (a:=H) 2).trace
  let t := (antisymmetricProjectionMatrixTwo (a:=H) * A).trace /
    (antisymmetricProjectionMatrixTwo (a:=H)).trace
  refine ⟨s * (2:ℂ)⁻¹ + t * (2:ℂ)⁻¹,s * (2:ℂ)⁻¹ - t * (2:ℂ)⁻¹,?_⟩
  rw [average,unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition]
  change pairCoordinates H (s • symmetricProjectionMatrix 2 + t • antisymmetricProjectionMatrixTwo) = _
  rw [symmetricProjectionMatrix_two_eq_half_one_add_swap,
    antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  have e : pairCoordinates H (1 : Mat (TensorPower H 2)) = 1 := by
    ext ⟨i,j⟩ ⟨a,b⟩ : 1
    simp [Werner.Alignment.pairCoordinates_apply,Matrix.one_apply,twoCopyTensorWord_eq_iff]
  have sm (c : ℂ) (M : Mat (TensorPower H 2)) :
      pairCoordinates H (c • M) = c • pairCoordinates H M := rfl
  rw [map_add,sm,sm,sm,sm,map_add,map_sub,e,
    ← Werner.Alignment.exchange_eq]
  module

private theorem real_form {T : Mat (H × H)} (ht : T.IsHermitian)
    (h : ∃ a b : ℂ, T = a • (1 : Mat (H × H)) + b • exchange H) :
    SymmetricForm T := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re,b.re,?_⟩
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • T = (2:ℝ) • (a.re • 1 + b.re • exchange H)
  conv_lhs => rw [two_smul]; rhs; rw [← ht.eq]
  rw [h,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,
    exchange_adj.eq,add_add_add_comm,← add_smul,← add_smul,Complex.star_def,
    Complex.add_conj,Complex.add_conj,smul_add,smul_smul,smul_smul]
  ext i j : 1
  simp [Complex.real_smul]

theorem Negative.twirl {T : Mat (H × H)} (h : Negative T) :
    ∃ R : Mat (H × H), Negative R ∧ SymmetricForm R ∧ R.trace = T.trace ∧
      swapValue R = swapValue T := by
  let _ := h.nontrivial
  obtain ⟨X,_,w,U,hw,ht,he⟩ := finite_average T
  have hu (i) : (U i).valᴴ * (U i).val = 1 := (U i).property.1
  have e := h.orbit hw ht hu
  rw [he] at e
  exact ⟨average T,e.1,real_form e.1.1 (complex_form T),e.2⟩

end Werner.Steering
