module

public import Merge.RayOrbit
public import Merge.TwoPhases
public import Merge.PhaseArea

@[expose] public section
/-! A contraction of a random pure state toward one projector. Its two
phase completions live on a cap with Haar mass (1-h)^(d-1). -/
noncomputable section
open QIT MeasureTheory
open scoped Matrix.Norms.L2Operator QIT.MatrixL2 InnerProductSpace
namespace Werner.Alignment
namespace Area

variable {ι : Type} [Fintype ι]

theorem shell_midpoint (x z a b : Space ι) (h : ℝ)
    (f : C(CMatrix ι,ℝ)) (cv : ConvexOn ℝ Set.univ f)
    (ha : ‖a‖^2 = ‖z‖^2) (hb : ‖b‖^2 = ‖z‖^2)
    (e : (1/2:ℝ) • ray a.ofLp + (1/2:ℝ) • ray b.ofLp =
      (1-h) • ray z.ofLp + (h*‖z‖^2) • ray x.ofLp) :
    shell (push (ray x.ofLp) h f) z ≤ (shell f a + shell f b)/2 := by
  have da : density a = density z := by simp only [density,ha]
  have db : density b = density z := by simp only [density,hb]
  simp only [shell,da,db,← mul_add,mul_div_assoc]
  by_cases hz : 1 ≤ ‖z‖^2
  · have he : (1/2:ℝ) • direction a + (1/2:ℝ) • direction b =
        (1-h) • direction z + h • ray x.ofLp := by
      simp only [direction,ha,hb,max_eq_right hz]
      rw [smul_comm (1/2:ℝ),smul_comm (1/2:ℝ),← smul_add,e,smul_add,
        smul_comm _ (1-h),smul_smul _ (h*‖z‖^2),mul_comm h,inv_mul_cancel_left₀ (by linarith : ‖z‖^2 ≠ 0)]
    have hc := cv.2 (Set.mem_univ (direction a)) (Set.mem_univ (direction b))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [he,smul_eq_mul,smul_eq_mul] at hc
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    change f ((1-h) • direction z + h • ray x.ofLp) ≤ _
    linarith
  · have h0 : density z = 0 := max_eq_left (by linarith [neg_le_abs (‖z‖^2-2)])
    simp [h0]

theorem phase_estimate {x : Space ι} (hx : ‖x‖ = 1) (y : Tail x)
    (f : C(CMatrix ι,ℝ)) (cv : ConvexOn ℝ Set.univ f)
    (h t : ℝ) (hp : 0 ≤ h) (ht : t^2 = 1-h) (r : ℝ) (hr : 0 ≤ r) :
    ∃ a b : ℂ, ‖a‖^2 = r + h*‖y‖^2 ∧ ‖b‖^2 = r + h*‖y‖^2 ∧
    ∀ u : Circle, slice (shell (push (ray x.ofLp) h f)) y (Real.sqrt r * (u:ℂ)) ≤
      (slice (shell f) (t • y) (a * u) + slice (shell f) (t • y) (b * u))/2 := by
  let k := Real.sqrt (h*(r+‖y‖^2))
  have hk : k^2 = h*(r+‖y‖^2) := Real.sq_sqrt (by positivity)
  have ep : ‖phase t r k‖^2 = r + h*‖y‖^2 := by rw [phase_norm _ _ _ hr,ht,hk]; ring
  have em : ‖phase t r (-k)‖^2 = r + h*‖y‖^2 := by
    rw [phase_norm _ _ _ hr,neg_sq,ht,hk]; ring
  refine ⟨_,_,ep,em,?_⟩
  intro u
  have hz : ‖(Real.sqrt r * (u:ℂ)) • x + (y : Space ι)‖^2 = r + ‖y‖^2 := by
    rw [split_norm hx,norm_mul,u.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt hr]
  apply shell_midpoint x _ _ _ h f cv
  · rw [hz,split_norm hx,norm_mul,u.norm_coe,mul_one,ep,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,ht]
    ring
  · rw [hz,split_norm hx,norm_mul,u.norm_coe,mul_one,em,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,ht]
    ring
  · rw [phase_join,phase_diff,mean_rays,ht,hz,norm_mul,u.norm_coe,mul_one,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,hk]

theorem slice_shift {x : Space ι} (hx : ‖x‖ = 1) (y : Tail x)
    (f : C(CMatrix ι,ℝ)) (nn : ∀ R, 0 ≤ f R) (cv : ConvexOn ℝ Set.univ f)
    (h t : ℝ) (hp : 0 ≤ h) (ht : t^2 = 1-h) :
    (∫ z, slice (shell (push (ray x.ofLp) h f)) y z) ≤
    ∫ z, slice (shell f) (t • y) z := by
  have co (g : C(CMatrix ι,ℝ)) (w : Tail x) : Continuous (slice (shell g) w) :=
    (shell_cont g).comp (by fun_prop)
  have van (g : C(CMatrix ι,ℝ)) (w : Tail x) (z : ℂ) (ez : 4 ≤ ‖z‖^2) :
      slice (shell g) w z = 0 := by
    apply shell_zero
    rw [split_norm hx]
    exact ez.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact compare (co _ _) (co _ _) (van _ _) (van _ _)
    (fun _ => mul_nonneg (le_max_left _ _) (nn _)) (by positivity)
    (phase_estimate hx y f cv h t hp ht)

end Area
open Area

theorem haar_shift (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ShiftLaw ι := by
  intro v hv f nn cv h hp hu
  let x : Space ι := WithLp.toLp 2 v
  have hx : ‖x‖ = 1 := by
    have e : ⟪x,x⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      exact hv
    rw [inner_self_eq_norm_sq_to_K] at e
    have eq : ‖x‖^2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_one]
      exact e
    nlinarith [norm_nonneg x]
  let t := Real.sqrt (1-h)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t^2 = 1-h := Real.sq_sqrt (by linarith)
  have e : t ^ Module.finrank ℝ (Tail x) = (1-h)^(Fintype.card ι - 1) := by
    rw [tail_dim hx,pow_mul,ht2]
  obtain ⟨hi,ei⟩ := slice_integral hx (shell_int (push (ray v) h f))
  obtain ⟨hj,ej⟩ := slice_integral hx (shell_int f)
  let G := fun y : Tail x => ∫ z, slice (shell f) y z
  have hk := (integrable_comp_smul_iff volume G ht.ne').mpr hj
  have b := integral_mono hi hk (fun y => slice_shift hx y f nn cv h t hp.le ht2)
  rw [ei,Measure.integral_comp_smul_of_nonneg volume G t (hR := ht.le),e,
    smul_eq_mul,show (∫ y, G y) = _ from ej,shell_integral,shell_integral] at b
  apply le_of_mul_le_mul_left _ (density_pos hx)
  rw [← mul_assoc,mul_comm _ ((1-h)^_),mul_assoc]
  exact (le_inv_mul_iff₀ (by positivity : 0 < (1-h)^(Fintype.card ι-1))).mp b

end Werner.Alignment
