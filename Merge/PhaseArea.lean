module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

@[expose] public section
/-! Squared radius has constant area density in one complex coordinate. -/
noncomputable section
open MeasureTheory Metric Set
namespace Werner.Alignment.Area

scoped instance : MeasurableSpace Circle := borel Circle
scoped instance : BorelSpace Circle := ⟨rfl⟩

abbrev phaseMeasure : Measure Circle :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

local instance : IsProbabilityMeasure phaseMeasure :=
  ⟨by simpa [phaseMeasure] using (Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle)))⟩

def angular (g : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ u : Circle, g (Real.sqrt r * (u : ℂ)) ∂phaseMeasure

theorem int_angle {g : ℂ → ℝ} (hg : Continuous g) (r : ℝ) :
    Integrable (fun u : Circle => g (Real.sqrt r * (u : ℂ))) phaseMeasure :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

theorem angular_cont {g : ℂ → ℝ} (hg : Continuous g) : Continuous (angular g) := by
  simpa using! (continuous_parametric_integral_of_continuous (μ:=phaseMeasure)
    (f := fun r : ℝ => fun u : Circle => g (Real.sqrt r * (u : ℂ)))
    (by unfold Function.uncurry; fun_prop) isCompact_univ)

theorem angular_eq {z : ℂ} {r : ℝ} (hz : ‖z‖^2 = r) (g : ℂ → ℝ) :
    (∫ u : Circle, g (z * (u : ℂ)) ∂phaseMeasure) = angular g r := by
  subst r
  unfold angular
  rw [Real.sqrt_sq (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  have ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  let v : Circle := ⟨z / ‖z‖,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]⟩
  have e : (‖z‖ : ℂ) * v = z := mul_div_cancel₀ z ne
  rw [← integral_mul_left_eq_self (fun u : Circle => g (‖z‖ * (u : ℂ))) v]
  simp only [Circle.coe_mul,← mul_assoc,e]

def rotate (u : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z * u
  invFun z := z / u
  left_inv z := mul_div_cancel_right₀ z u.coe_ne_zero
  right_inv z := div_mul_cancel₀ z u.coe_ne_zero
  map_add' x y := add_mul _ _ _
  map_smul' c x := by simp [Complex.real_smul,mul_assoc]
  norm_map' z := (norm_mul z (u:ℂ)).trans (by rw [u.norm_coe,mul_one])

theorem radial {g : ℂ → ℝ} (hg : Continuous g) (van : ∀ z, 4 ≤ ‖z‖^2 → g z = 0) :
    (∫ z, g z) = volume.real (ball (0:ℂ) 1) * ∫ r in Ioi (0:ℝ), angular g r := by
  have hi : Integrable (Function.uncurry (fun (z : ℂ) (u : Circle) => g (z * u)))
      (volume.prod phaseMeasure) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
    apply HasCompactSupport.intro ((isCompact_closedBall (0:ℂ) 2).prod
      (isCompact_univ (X:=Circle)))
    rintro ⟨z,u⟩ h
    simp [mem_closedBall] at h
    apply van
    simp only [norm_mul,Circle.norm_coe,mul_one]
    nlinarith
  have hr (u : Circle) : (∫ z : ℂ, g (z * u)) = ∫ z, g z :=
    (rotate u).measurePreserving.integral_comp (rotate u).toHomeomorph.measurableEmbedding g
  have e := integral_integral_swap hi
  simp only [hr,integral_const,probReal_univ,one_smul] at e
  rw [← e]
  simp_rw [show ∀ z : ℂ, (∫ u : Circle, g (z * u) ∂phaseMeasure) =
    angular g (‖z‖^2) from fun z => angular_eq rfl g]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => angular g (r^2))]
  have sub := integral_comp_rpow_Ioi_of_pos (g := angular g) (p := 2) (by norm_num)
  norm_num [Complex.finrank_real_complex,smul_eq_mul,Real.rpow_two] at sub ⊢
  rw [← sub]
  simp only [mul_assoc,integral_const_mul]
  ring

theorem int_radial {g : ℂ → ℝ} (hg : Continuous g) (van : ∀ z, 4 ≤ ‖z‖^2 → g z = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun r => angular g (r+c)) (Ioi 0) := by
  have hi := (angular_cont hg).comp (continuous_id'.add (continuous_const (y:=c)))
  have hI : Integrable ((Icc (0:ℝ) 4).indicator (fun r : ℝ => angular g (r+c))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hi.continuousOn.integrableOn_compact isCompact_Icc)
  refine hI.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  by_cases e : r ≤ 4
  · rw [indicator_of_mem (show r ∈ Icc (0:ℝ) 4 from ⟨(mem_Ioi.mp hr).le,e⟩)]
  rw [indicator_of_notMem (show r ∉ Icc (0:ℝ) 4 from fun h => e h.2)]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards with u
  apply van
  simp only [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (show 0 ≤ r+c by linarith)]
  linarith

theorem compare {g f : ℂ → ℝ} (hg : Continuous g) (hf : Continuous f)
    (vg : ∀ z, 4 ≤ ‖z‖^2 → g z = 0) (vf : ∀ z, 4 ≤ ‖z‖^2 → f z = 0)
    (nn : ∀ z, 0 ≤ g z) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ r : ℝ, 0 ≤ r → ∃ a b : ℂ, ‖a‖^2 = r+c ∧ ‖b‖^2 = r+c ∧
      ∀ u : Circle, f (Real.sqrt r * (u:ℂ)) ≤ (g (a * u) + g (b * u))/2) :
    (∫ z, f z) ≤ ∫ z, g z := by
  have fi : IntegrableOn (angular f) (Ioi 0) := by simpa using int_radial hf vf le_rfl
  have gi : IntegrableOn (angular g) (Ioi 0) := by simpa using int_radial hg vg le_rfl
  rw [radial hf vf,radial hg vg]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  refine (setIntegral_mono_on fi (int_radial hg vg hc) measurableSet_Ioi ?_).trans ?_
  · intro r hr
    obtain ⟨a,b,ha,hb,e⟩ := step r (mem_Ioi.mp hr).le
    have ig (z : ℂ) : Integrable (fun u : Circle => g (z * u)) phaseMeasure :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have h := integral_mono (int_angle hf r) (((ig a).add (ig b)).div_const 2) e
    change (∫ u : Circle, f (Real.sqrt r * (u:ℂ)) ∂phaseMeasure) ≤
      ∫ u : Circle, (g (a*u) + g (b*u))/2 ∂phaseMeasure at h
    rw [integral_div,integral_add (ig a) (ig b),angular_eq ha,angular_eq hb] at h
    rwa [add_self_div_two] at h
  · have pre : (fun r : ℝ => r+c) ⁻¹' Ioi c = Ioi 0 := by ext; simp
    have eq := (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (Homeomorph.addRight c).measurableEmbedding (angular g) (Ioi c)
    rw [pre] at eq
    rw [eq]
    exact setIntegral_mono_set gi (ae_of_all _ fun _ => integral_nonneg fun _ => nn _)
      (ae_of_all _ fun _ h => hc.trans_lt h)

end Werner.Alignment.Area
