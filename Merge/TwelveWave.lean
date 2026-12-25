module

public import Merge.TwelveChord
public import Merge.JointWave

@[expose] public section
/-! The second reduction to knots, followed by a two-dimensional
identity. We use the same argument for a pair and for the normalized row. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Twelve
open Wheel

variable {P : Prices}

def cost (P : Prices) (w : ℂ) (t : ℝ) (z : ℂ) :=
  (P.base+P.move)*(2*(z*w).re)^2 - 8*P.move*Complex.normSq w +
    4*(P.base-P.refund)*t*(2*(z*w).re) + 4*(P.base+P.move-2*P.refund)*t^2

theorem cost_tick (w : ℂ) (t : ℝ) (d : Dial) :
    cost P w t (tick d) = q P w.re (-w.im) t (X d) (Y d) := by
  simp only [q,cost,X,Y,Complex.normSq_apply,Complex.mul_re]
  ring

theorem uniform (cert : Certified P) (w : ℂ) (t : ℝ) :
    0 ≤ ∑ d, cost P w t (tick d) := by
  simp only [cost_tick]
  rw [sum_twelve]
  have e (a b : ℝ) (t : ℝ) : twelve (√3) (q P a b t) =
      24*(P.base-3*P.move)*(a^2+b^2) + 48*(P.base+P.move-2*P.refund)*t^2 := by
    unfold twelve q
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [e]
  have := sub_nonneg.mpr cert.even
  have := sub_nonneg.mpr cert.fixed
  positivity

theorem anchored (cert : Certified P) (w : ℂ) (t : ℝ) (v : ℂ) :
    0 ≤ ∑ d, cost P w t (tick d) * |(tick d * v).re - v.re| := by
  have e (d) : cost P w t (tick d) * |(tick d * v).re - v.re| =
      (1/2) * (q P w.re (-w.im) t (X d) (Y d) * |v.re * (2-X d) + v.im * Y d|) := by
    rw [cost_tick,show v.re*(2-X d)+v.im*Y d = -2*((tick d * v).re - v.re) by
      simp only [X,Y,Complex.mul_re]; ring,abs_mul]
    norm_num; ring
  simp only [e,← mul_sum]
  apply mul_nonneg (by norm_num)
  rw [sum_twelve (fun x y => q P w.re (-w.im) t x y * |v.re * (2-x) + v.im * y|)]
  exact chord_sum cert _ _ _ _ _

theorem tick_sq (d : Dial) : Complex.normSq (tick d) = 1 := by
  rw [Complex.normSq_apply]
  linarith only [norm_tick d]

theorem change_origin (d : Dial) (w : ℂ) (t : ℝ) (z : ℂ) :
    cost P w t (z * tick d) = cost P (tick d * w) t z := by
  simp only [cost,Complex.normSq_mul,tick_sq,one_mul,mul_assoc]

theorem weighted (cert : Certified P) (w : ℂ) (t : ℝ) (v : ℂ) (c : ℝ) :
    0 ≤ ∑ d, cost P w t (tick d) * |c+(tick d * v).re| := by
  have e (j : Dial) :
      0 ≤ ∑ d, cost P w t (tick d) * |(tick d*v).re-(tick j*v).re| := by
    have u : Stable (tick j) := (stable_third _).mul (stable_ph _)
    rw [← u (fun z => cost P w t z * |(z*v).re-(tick j*v).re|)]
    simp only [change_origin,mul_assoc]
    exact anchored cert _ _ _
  have a := knots (fun d => cost P w t (tick d)) (fun d => (tick d*v).re) (uniform cert w t) e (-c)
  simpa only [sub_neg_eq_add,add_comm c] using a

def bonus (u v z : ℂ) := 1 + (u*conj v).re + ((z*u).re + (z*v).re)

def diff (P : Prices) (u v z : ℂ) :=
  (P.base-P.move) + P.base*((z*u).re+(z*v).re) +
    (P.base+P.move)*(z*u).re*(z*v).re - P.refund * bonus u v z

private theorem cross (a b : ℂ) : 2*a.re*b.re = (a*b).re + (a*conj b).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem identity (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    let l := Complex.normSq (a+b)
    l*a.re*b.re = (a+b).re^2+l^2/4-l := by
  let l := Complex.normSq (a+b)
  have s : (l:ℂ)*(a*b) = (a+b)*(a+b) := by
    have x : a*conj a = 1 := by rw [Complex.mul_conj,ha,Complex.ofReal_one]
    have y : b*conj b = 1 := by rw [Complex.mul_conj,hb,Complex.ofReal_one]
    unfold l
    rw [← Complex.mul_conj,map_add]
    linear_combination (a+b)*b*x + (a+b)*a*y
  have r : ((a+b)*(a+b)).re = l*(a*b).re := by rw [← s]; simp [Complex.mul_re]
  have m : l = 1+1+2*(a*conj b).re := by unfold l; rw [Complex.normSq_add,ha,hb]
  have g := cross (a+b) (a+b)
  rw [Complex.mul_conj,Complex.ofReal_re,r] at g
  change l*a.re*b.re = (a+b).re^2+l^2/4-l
  change 2*(a+b).re*(a+b).re = l*(a*b).re+l at g
  linarith only [g,congrArg (fun x => l*x) m,congrArg (fun x => l*x) (cross a b)]

private theorem unit_diff (cert : Certified P) (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (p : ℂ) (c : ℝ) :
    0 ≤ ∑ d, diff P u v (tick d) * |c+(tick d*p).re| := by
  by_cases h : u+v=0
  · have eq (d) : cost P (Complex.I*u) 0 (tick d) = 4 * diff P u v (tick d) := by
      have r : Complex.normSq (tick d*u) = 1 := by rw [Complex.normSq_mul,tick_sq,hu,one_mul]
      rw [Complex.normSq_apply] at r
      rw [cost,diff,bonus,eq_neg_of_add_eq_zero_right h,mul_neg,Complex.neg_re,
        mul_left_comm (tick d) Complex.I,Complex.I_mul_re,Complex.normSq_mul,Complex.normSq_I,hu,
        map_neg,mul_neg u (conj u),Complex.neg_re,Complex.mul_conj,hu,Complex.ofReal_re]
      linear_combination 4*(P.base+P.move)*r
    have e := weighted cert (Complex.I*u) 0 p c
    simp only [eq,mul_assoc,← mul_sum] at e
    linarith
  · let l := Complex.normSq (u+v)
    have e (d : Dial) : cost P (u+v) (l/2) (tick d) = 4*l*diff P u v (tick d) := by
      have r := identity (tick d*u) (tick d*v) (by rw [Complex.normSq_mul,tick_sq,hu,one_mul])
        (by rw [Complex.normSq_mul,tick_sq,hv,one_mul])
      simp only [← mul_add,Complex.normSq_mul,tick_sq,one_mul] at r
      have s : l = 1+1+2*(u*conj v).re := by unfold l; rw [Complex.normSq_add,hu,hv]
      change l*(tick d*u).re*(tick d*v).re = (tick d*(u+v)).re^2 + l^2/4-l at r
      rw [mul_add (tick d),Complex.add_re] at r
      rw [cost,diff,bonus,mul_add (tick d),Complex.add_re]
      change (P.base+P.move)*(2*((tick d*u).re+(tick d*v).re))^2 - 8*P.move*l + _ + _ = _
      linear_combination -4*(P.base+P.move)*r - 2*l*P.refund*s
    have m := weighted cert (u+v) (l/2) p c
    simp only [e,mul_assoc,← mul_sum] at m
    have lpos : 0 < l := Complex.normSq_pos.mpr h
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right m (by norm_num : (0:ℝ)<4)) lpos

private theorem radial (F : ℂ → ℝ)
    (lin : ∀ (w : ℂ) (r : ℝ), 2*F ((r:ℂ)*w) = (1+r)*F w + (1-r)*F (-w))
    (unit : ∀ w, Complex.normSq w = 1 → 0 ≤ F w) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    0 ≤ F u := by
  obtain ⟨w,hw,e⟩ : ∃ w : ℂ, Complex.normSq w = 1 ∧ (‖u‖:ℂ)*w = u := by
    by_cases h : u = 0
    · exact ⟨1,Complex.normSq_one,by simp [h]⟩
    have a : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    refine ⟨u/(‖u‖:ℂ),?_,mul_div_cancel₀ _ a⟩
    rw [← Complex.sq_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h),one_pow]
  have l := lin w ‖u‖
  rw [e] at l
  have pos := add_nonneg (mul_nonneg (show 0 ≤ 1+‖u‖ by positivity) (unit _ hw))
    (mul_nonneg (sub_nonneg.mpr hu) (unit (-w) (by rw [Complex.normSq_neg,hw])))
  linarith only [pos,l]

def price (P : Prices) (p : ℂ) (c : ℝ) (v u : ℂ) :=
  ∑ d, diff P u v (tick d) * |c+(tick d*p).re|

theorem price_linear (p : ℂ) (c : ℝ) (v w : ℂ) (r : ℝ) :
    2 * price P p c v ((r:ℂ)*w) = (1+r)*price P p c v w + (1-r)*price P p c v (-w) := by
  unfold price
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [diff,bonus,mul_left_comm (tick d) (r:ℂ),Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_neg,Complex.neg_re,Complex.neg_im,Complex.mul_im,zero_add]
  ring

theorem price_symm (p : ℂ) (c : ℝ) (v u : ℂ) : price P p c v u = price P p c u v := by
  unfold price diff
  apply sum_congr rfl; intro d _
  simp only [bonus,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem price_nn (cert : Certified P) (p : ℂ) (c : ℝ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 ≤ price P p c v u := by
  refine radial _ (price_linear (P:=P) p c v) ?_ u hu
  intro w hw
  rw [price_symm]
  refine radial _ (price_linear (P:=P) p c w) ?_ v hv
  exact fun w' hw' => unit_diff cert w' w hw' hw p c

theorem phase_twelve (x y h : ℂ → ℝ) (hx : Wave x) (hy : Wave y) (hh : Wave h)
    (px : ∀ z, ‖z‖ = 1 → 0 ≤ x z) (py : ∀ z, ‖z‖ = 1 → 0 ≤ y z) :
    (∑ d, (x (-tick d)*y (tick d)*|h (tick d)| +
      x (tick d)*y (-tick d)*|h (tick d)|)) ≤
    23/2 * ∑ d, x (tick d)*y (tick d)*|h (tick d)| := by
  obtain ⟨a,u,ha,hu,Xu⟩ := unit_wave hx px
  obtain ⟨b,v,hb,hv,Yv⟩ := unit_wave hy py
  obtain ⟨c,p,H⟩ := hh
  have e (d) : ‖tick d‖ = 1 := by
    have s := tick_sq d
    rw [← Complex.sq_norm] at s
    nlinarith [norm_nonneg (tick d)]
  apply sub_nonneg.mp
  apply le_of_le_of_eq (mul_nonneg (div_nonneg (mul_nonneg ha hb) (by norm_num : (0:ℝ) ≤ 2))
    (price_nn pair_certified p c hu hv))
  unfold price
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have g : ‖-tick d‖ = 1 := by rw [norm_neg,e]
  rw [Xu _ (e d),Yv _ (e d),H _ (e d),Xu _ g,Yv _ g]
  simp only [diff,pairPrice,neg_mul,Complex.neg_re]
  ring

end Werner.Merge.Lending.Twelve
