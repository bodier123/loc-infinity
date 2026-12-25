module

public import Merge.Slices

@[expose] public section
/-! The distribution of a random column can also be integrated radially. -/
noncomputable section
open QIT Finset MeasureTheory Metric
open scoped Matrix Matrix.Norms.L2Operator QIT.MatrixL2 InnerProductSpace
namespace Werner.Alignment.Area

variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem column_exists (x : Space ι) (hx : ‖x‖ = 1) (j : ι) :
    ∃ U : Matrix.unitaryGroup ι ℂ, col U j = x.ofLp := by
  have o : Orthonormal ℂ (({j} : Set ι).domRestrict (fun _ => x)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hx)
  obtain ⟨b,e⟩ := o.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨⟨_,(EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩,?_⟩
  funext i
  change (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b i j = x i
  rw [Module.Basis.toMatrix_apply,e j (Set.mem_singleton _)]
  exact EuclideanSpace.basisFun_repr ι ℂ x i

def act (U : Matrix.unitaryGroup ι ℂ) (x : Space ι) := Matrix.toLpLin 2 2 U.val x

theorem act_norm (U : Matrix.unitaryGroup ι ℂ) (x : Space ι) : ‖act U x‖ = ‖x‖ := by
  have e : ⟪act U x,act U x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      act,Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.star_mulVec,
      dotProduct_comm,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,← Matrix.star_eq_conjTranspose,Matrix.mem_unitaryGroup_iff'.mp U.property,
      Matrix.one_mulVec,dotProduct_comm]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast e)

def actionIso (U : Matrix.unitaryGroup ι ℂ) : Space ι ≃ₗᵢ[ℝ] Space ι :=
  let T : Space ι →ₗᵢ[ℂ] Space ι :=
    { Matrix.toLpLin 2 2 U.val with norm_map' := act_norm U }
  let E := LinearIsometryEquiv.ofSurjective T (by
    intro v
    refine ⟨U.valᴴ.toEuclideanLin v,?_⟩
    change Matrix.toLpLin 2 2 U.val (Matrix.toLpLin 2 2 U.valᴴ v) = _
    rw [Matrix.toLpLin_apply,Matrix.toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec,← Matrix.star_eq_conjTranspose,Matrix.mem_unitaryGroup_iff.mp U.property,Matrix.one_mulVec,
      WithLp.toLp_ofLp])
  { E.toLinearEquiv.restrictScalars ℝ with norm_map' := E.norm_map }

variable [Nonempty ι]

theorem avg_orbit (x : Space ι) (hx : ‖x‖ = 1) (f : C(CMatrix ι,ℝ)) :
    (∫ U, f (ray (act U x).ofLp) ∂unitaryHaarMeasure) = rayAvg ι f := by
  let F := fun j (U : Matrix.unitaryGroup ι ℂ) => f (ray (col U j))
  have hi (j) : Integrable (F j) unitaryHaarMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply f.continuous.comp
    apply continuous_matrix
    intro i k
    have hv : Continuous fun U : Matrix.unitaryGroup ι ℂ => U.val := continuous_subtype_val
    exact (hv.matrix_elem i j).mul (hv.matrix_elem k j).star
  have e (j : ι) : (∫ U, F j U ∂unitaryHaarMeasure) =
      ∫ U, f (ray (act U x).ofLp) ∂unitaryHaarMeasure := by
    obtain ⟨V,hv⟩ := column_exists x hx j
    rw [← integral_mul_right_eq_self (F j) V]
    apply integral_congr_ae
    filter_upwards with U
    change f (ray (col (U*V) j)) = f (ray (U.val *ᵥ x.ofLp))
    rw [← hv]
    rfl
  change _ = ∫ U, (Fintype.card ι:ℝ)⁻¹ * ∑ j, F j U ∂unitaryHaarMeasure
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- A radial cutoff supported away from zero avoids all exceptional values. -/
def density (x : Space ι) := max 0 (1-|‖x‖^2-2|)

def direction (x : Space ι) : CMatrix ι := (max 1 (‖x‖^2))⁻¹ • ray x.ofLp
def shell (f : C(CMatrix ι,ℝ)) (x : Space ι) := density x * f (direction x)

omit [Nonempty ι] [DecidableEq ι] in
theorem density_cont : Continuous (density (ι:=ι)) := by unfold density; fun_prop

omit [Nonempty ι] [DecidableEq ι] in
theorem density_zero {x : Space ι} (h : 4 ≤ ‖x‖^2) : density x = 0 :=
  max_eq_left (by linarith [le_abs_self (‖x‖^2-2)])

omit [Nonempty ι] [DecidableEq ι] in
theorem shell_cont (f : C(CMatrix ι,ℝ)) : Continuous (shell f) := by
  apply density_cont.mul
  apply f.continuous.comp
  refine Continuous.smul (f := fun x : Space ι => (max 1 (‖x‖^2))⁻¹)
    (g := fun x : Space ι => ray x.ofLp) ?_ ?_
  · exact Continuous.inv₀ (by fun_prop) fun _ => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply continuous_matrix
  intro i k
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply]
  fun_prop

omit [Nonempty ι] [DecidableEq ι] in
theorem shell_zero (f : C(CMatrix ι,ℝ)) (x : Space ι) (h : 4 ≤ ‖x‖^2) : shell f x = 0 := by
  rw [shell,density_zero h,zero_mul]

omit [Nonempty ι] [DecidableEq ι] in
theorem shell_int (f : C(CMatrix ι,ℝ)) : Integrable (shell f) := by
  apply (shell_cont f).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space ι) 2)
  intro x hx
  simp [mem_closedBall] at hx
  exact shell_zero f x (by nlinarith)

omit [Nonempty ι] [DecidableEq ι] in
theorem density_pos {x : Space ι} (hx : ‖x‖ = 1) : 0 < ∫ y : Space ι, density y := by
  refine density_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_
    (fun _ => le_max_left _ _) (x := (Real.sqrt 2) • x) ?_
  · apply HasCompactSupport.intro (isCompact_closedBall (0:Space ι) 2)
    intro z hz
    simp [mem_closedBall] at hz
    exact density_zero (by nlinarith)
  · norm_num [density,norm_smul,hx,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]

omit [Nonempty ι] in
theorem act_cont : Continuous (fun p : Space ι × Matrix.unitaryGroup ι ℂ => act p.2 p.1) := by
  simp only [act, Matrix.toLpLin_apply]
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finsetSum
  intro j _
  have hv : Continuous fun p : Space ι × Matrix.unitaryGroup ι ℂ => p.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact (hv.matrix_elem i j).mul (by fun_prop)

theorem orbit_shell (x : Space ι) (f : C(CMatrix ι,ℝ)) :
    (∫ U, shell f (act U x) ∂unitaryHaarMeasure) = density x * rayAvg ι f := by
  have e (U) : density (act U x) = density x := by simp only [density,act_norm]
  simp only [shell,e,integral_const_mul]
  by_cases z : density x = 0
  · simp [z]
  have low : 1 ≤ ‖x‖^2 := by
    by_contra! h
    exact z (max_eq_left (by linarith [neg_le_abs (‖x‖^2-2)]))
  have hp : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  let v := ‖x‖⁻¹ • x
  have h : ‖v‖ = 1 := by simp [v,norm_smul,inv_mul_cancel₀ hp.ne']
  rw [← avg_orbit v h f]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  have eq : act U v = ‖x‖⁻¹ • act U x := map_smul (actionIso U) _ _
  rw [eq,direction,act_norm,max_eq_right low]
  congr 1
  ext i j : 1
  simp [ray,Matrix.vecMulVec,Complex.real_smul]
  ring

theorem shell_integral (f : C(CMatrix ι,ℝ)) :
    (∫ x, shell f x) = (∫ x : Space ι, density x) * rayAvg ι f := by
  have hi : Integrable (Function.uncurry fun (x : Space ι) U => shell f (act U x))
      (volume.prod unitaryHaarMeasure) := by
    apply ((shell_cont f).comp act_cont).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0:Space ι) 2).prod isCompact_univ)
    rintro ⟨x,U⟩ h
    simp [mem_closedBall] at h
    apply shell_zero
    rw [act_norm]
    nlinarith
  have h (U) : (∫ x, shell f (act U x)) = ∫ x, shell f x :=
    (actionIso U).measurePreserving.integral_comp
      (actionIso U).toHomeomorph.measurableEmbedding (shell f)
  have e := integral_integral_swap hi
  simpa only [orbit_shell,integral_mul_const,h,integral_const,probReal_univ,one_smul] using e.symm

end Werner.Alignment.Area
