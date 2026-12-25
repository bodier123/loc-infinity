module

public import Merge.Ancilla

@[expose] public section
/-! The prior for the dual form of the block comparison. Average all
columns of a Haar unitary, so the first moment follows basis by basis. -/
noncomputable section
open QIT MeasureTheory Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Alignment

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev col (U : Matrix.unitaryGroup ι ℂ) (j : ι) (i : ι) := U.val i j

omit [Nonempty ι] in
theorem col_unit (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    star (col U j) ⬝ᵥ col U j = 1 := by
  have e := congrArg (fun M : Matrix ι ι ℂ => M j j) (Matrix.mem_unitaryGroup_iff'.mp U.property)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,dotProduct,col] using e

omit [Nonempty ι] in
theorem col_sum (U : Matrix.unitaryGroup ι ℂ) : ∑ j, ray (col U j) = (1 : CMatrix ι) := by
  rw [← Matrix.mem_unitaryGroup_iff.mp U.property]
  ext i k : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,col,ray,Matrix.vecMulVec]

omit [DecidableEq ι] [Nonempty ι] in
theorem ray_trace {v : ι → ℂ} (h : star v ⬝ᵥ v = 1) : (ray v).trace = 1 := by
  rw [ray,Matrix.trace_vecMulVec,dotProduct_comm]
  exact h

omit [Nonempty ι] in
theorem ray_split (M : CMatrix ι) (h : M.PosSemidef) :
    ∃ (w : ι → ℝ) (v : ι → ι → ℂ), (∀ j, 0 ≤ w j) ∧
      (∀ j, star (v j) ⬝ᵥ v j = 1) ∧ M = ∑ j, w j • ray (v j) := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let x (j i : ι) := star (B j i)
  have column (j : ι) : ∃ (r : ℝ) (u : ι → ℂ), 0 ≤ r ∧ star u ⬝ᵥ u = 1 ∧
      ray (x j) = r • ray u := by
    by_cases hx : x j = 0
    · exact ⟨0,_,le_rfl,col_unit 1 j,by simp [hx,ray]⟩
    exact unit_multiple _ hx
  choose w v hw hv he using column
  refine ⟨w,v,hw,hv,?_⟩
  simp_rw [← he]
  ext i j : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,x,ray,Matrix.vecMulVec]

def uniform (ι : Type) [Fintype ι] [DecidableEq ι] : CMatrix ι :=
  (Fintype.card ι : ℝ)⁻¹ • (1 : CMatrix ι)

def onBasis (f : C(CMatrix ι,ℝ)) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, f (ray (col U j))

theorem int_onBasis (f : C(CMatrix ι,ℝ)) :
    Integrable (onBasis f) (unitaryHaarMeasure (a := ι)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold onBasis
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  apply f.continuous.comp
  apply continuous_matrix
  intro i k
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,col]
  have hv : Continuous fun U : Matrix.unitaryGroup ι ℂ => U.val := continuous_subtype_val
  exact (hv.matrix_elem i j).mul (hv.matrix_elem k j).star

def rayAvg (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    C(CMatrix ι,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ U, onBasis f U ∂unitaryHaarMeasure
  map_add' f g := by
    rw [← integral_add (int_onBasis f) (int_onBasis g)]
    simp [onBasis,sum_add_distrib,mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    simp [onBasis,← mul_sum,mul_left_comm]

theorem avg_bound (f : C(CMatrix ι,ℝ)) (u : ℝ)
    (h : ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → f (ray v) ≤ u) : rayAvg ι f ≤ u := by
  have hi := integral_mono (int_onBasis f) (integrable_const u) (show onBasis f ≤ fun _ => u from by
    intro U
    have hp : 0 < (Fintype.card ι : ℝ) := by positivity
    rw [onBasis,inv_mul_le_iff₀ hp]
    simpa using (sum_le_sum (s := univ) fun j _ => h _ (col_unit U j)))
  change (∫ U, onBasis f U ∂unitaryHaarMeasure) ≤ u
  simpa using hi

theorem avg_lower (f : C(CMatrix ι,ℝ)) (u : ℝ)
    (h : ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → u ≤ f (ray v)) : u ≤ rayAvg ι f := by
  simpa using avg_bound (-f) (-u) (fun v hv => neg_le_neg (h v hv))

def linearFn (L : CMatrix ι →ₗ[ℝ] ℝ) : C(CMatrix ι,ℝ) :=
  ⟨L,L.continuous_of_finiteDimensional⟩

theorem first_moment (L : CMatrix ι →ₗ[ℝ] ℝ) :
    rayAvg ι (linearFn L) = L (uniform ι) := by
  have he : onBasis (linearFn L) = fun _ => L (uniform ι) := by
    funext U
    change (Fintype.card ι : ℝ)⁻¹ * ∑ j, L (ray (col U j)) = _
    rw [← map_sum,col_sum,uniform,map_smul,smul_eq_mul]
  change (∫ U, onBasis (linearFn L) U ∂unitaryHaarMeasure) = _
  simp [he]

end Werner.Alignment
