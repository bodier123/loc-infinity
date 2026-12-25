module

public import Merge.JointCost
public import Merge.PhasePool

@[expose] public section
/-! Simultaneous comparison on the actual phase table.
The same nonnegative x and y occur in both terms on the left. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending
open Six JointCost

theorem unit_wave {x : ℂ → ℝ} (hx : Wave x)
    (px : ∀ z, ‖z‖ = 1 → 0 ≤ x z) :
    ∃ (t : ℝ) (c : ℂ), 0 ≤ t ∧ ‖c‖ ≤ 1 ∧
      ∀ z, ‖z‖ = 1 → x z = t * (1 + (z*c).re) := by
  obtain ⟨t,c,e⟩ := hx
  have cap := wave_cap e px
  have nt := (norm_nonneg _).trans cap
  rcases nt.eq_or_lt with h|h
  · subst t
    have zero : c = 0 := norm_le_zero_iff.mp cap
    exact ⟨0,0,le_rfl,by simp,fun z hz => by simp [e _ hz,zero]⟩
  refine ⟨t,c/(t:ℂ),nt,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact (div_le_one h).mpr cap
  intro z hz
  rw [e z hz,← mul_div_assoc,Complex.div_ofReal_re,mul_add,mul_one,mul_div_cancel₀ _ h.ne']

private theorem wave_values {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ((third 0*c).re)^2 + ((third 1*c).re)^2 + ((third 2*c).re)^2 ≤ 3/2 := by
  have d : c.re^2 + c.im^2 ≤ 1 := by
    have e := Complex.sq_norm c
    rw [Complex.normSq_apply] at e
    nlinarith [norm_nonneg c]
  have s : (Real.sqrt 3)^2 * c.im^2 = 3 * c.im^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  simp +decide [third,Axis,Complex.mul_re]
  linarith only [s,d]

private theorem wave_zero (c : ℂ) :
    (third 0*c).re + (third 1*c).re + (third 2*c).re = 0 := by
  have e := third_sum
  rw [Fin.sum_univ_three] at e
  rw [← Complex.add_re, ← Complex.add_re, ← add_mul, ← add_mul, e, zero_mul, Complex.zero_re]

private theorem wave_range (k : Axis) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    |(third k*c).re| ≤ 1 := by
  have h : ‖third k‖ = 1 := point_unit (k,true)
  apply (Complex.abs_re_le_norm _).trans
  rwa [norm_mul,h,one_mul]

private theorem h_abs {h : ℂ → ℝ} (hh : Wave h) :
    ∃ (t : ℝ) (c : ℂ), 0 ≤ t ∧ ∀ z, ‖z‖ = 1 → |h z| = |t + (z*c).re| := by
  obtain ⟨t,c,f⟩ := hh
  rcases le_total 0 t with h|h
  · exact ⟨t,c,h,fun z hz => by rw [f _ hz]⟩
  · refine ⟨-t,-c,neg_nonneg.mpr h,fun z hz => ?_⟩
    rw [f _ hz,mul_neg,Complex.neg_re,← neg_add,abs_neg]

theorem phase_joint (x y h : ℂ → ℝ) (hx : Wave x) (hy : Wave y) (hh : Wave h)
    (px : ∀ z, ‖z‖ = 1 → 0 ≤ x z) (py : ∀ z, ‖z‖ = 1 → 0 ≤ y z) :
    (∑ p, (x (-point p)*y (point p)*|h (point p)| +
      x (point p)*y (-point p)*|h (point p)|)) ≤
    29/2 * ∑ p, x (point p)*y (point p)*|h (point p)| := by
  obtain ⟨a,u,ha,hu,X⟩ := unit_wave hx px
  obtain ⟨b,v,hb,hv,Y⟩ := unit_wave hy py
  obtain ⟨t,w,ht,H⟩ := h_abs hh
  let d (k : Axis) : AxisData :=
    ⟨(third k*u).re,(third k*v).re,(third k*w).re,
      (abs_le.mp (wave_range k hu)).1,(abs_le.mp (wave_range k hu)).2,
      (abs_le.mp (wave_range k hv)).1,(abs_le.mp (wave_range k hv)).2⟩
  have gd : Good (d 0) (d 1) (d 2) :=
    ⟨wave_zero u,wave_zero v,wave_zero w,wave_values hu,wave_values hv⟩
  let L (p : Hex) := 29/2*(x (point p)*y (point p)*|h (point p)|) -
    (x (-point p)*y (point p)*|h (point p)| + x (point p)*y (-point p)*|h (point p)|)
  have pt (k : Axis) : (∑ j, L (k,j)) = a*b/2 * term (d k) t := by
    rw [Fintype.sum_bool]
    have op (j : Bool) : ‖-point (k,j)‖ = 1 := by simp [point_unit]
    simp only [L,X _ (point_unit _),Y _ (point_unit _),H _ (point_unit _),
      X _ (op _),Y _ (op _)]
    simp only [term,A,B,d,point,angle,ite_true,Bool.false_eq_true,
      ite_false, neg_mul,Complex.neg_re,sub_eq_add_neg]
    ring
  apply sub_nonneg.mp
  rw [mul_sum,← sum_sub_distrib]
  change 0 ≤ ∑ p, L p
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,pt,pt,pt,← mul_add,← mul_add]
  exact mul_nonneg (div_nonneg (mul_nonneg ha hb) (by norm_num)) (JointCost.bound gd ht)

variable {n : ℕ}

theorem add_bit (f : Mask n) (z : Seeds n) (s : Fin n) (hf : f s = false)
    (c : Scene) (p : Hex) :
    selectRay (toggle s f) (Function.update z s (c,p)) =
      Function.update (selectRay f z) s (u c (-point p)) := by
  funext j
  by_cases e : j=s
  · subst j; simp [selectRay,rayAt,at_toggle,hf]
  · simp [selectRay,Function.update_of_ne e,away_toggle e]

theorem table_joint (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (s : Fin n) (hf : f s = false) (hg : g s = false) :
    table M N D (toggle s f) g + table M N D f (toggle s g) ≤
    29/2 * table M N D f g := by
  simp only [table,← sum_add_distrib,← mul_add]
  apply conditional_sum s (fun z => integrand M N D (toggle s f) g z +
    integrand M N D f (toggle s g) z) (integrand M N D f g)
  intro z c
  have t := phase_joint _ _ _ (pure_wave M (selectRay f z) s (line_u c))
    (pure_wave N (selectRay g z) s (line_u c)) (pure_wave D (selectBob z) s (line_w c))
    (fun _ _ => pure_nn _ hm _) (fun _ _ => pure_nn _ hn _)
  simp only [integrand,X,H,add_bit f z s hf,add_bit g z s hg,chosen,observed,
    hf,hg,Bool.false_eq_true,ite_false]
  exact t

end Werner.Merge.Lending
