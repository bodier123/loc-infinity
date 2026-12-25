import Merge.Hexagon
import Merge.Charges
import Merge.JointFlip.Directions

/-! A hexagon and its quarter turn give the twelve vertices. Rotate
one zero of the test to 1, then use the real two-zero estimates. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.JointFlip

abbrev Index := Hex × Bool
def vertex (i : Index) : ℂ := if i.2 then point i.1 else Complex.I * point i.1

theorem unit (i : Index) : ‖vertex i‖ = 1 := by
  unfold vertex
  split <;> simp [norm_mul,point_unit]

theorem double (F : ℂ → ℝ) : (∑ i, F (vertex i)) =
    ∑ p : Hex, (F (point p) + F (Complex.I * point p)) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, vertex]

private theorem turn_point (p : Hex) (F : ℂ → ℝ) :
    (∑ q, F (point q * point p)) = ∑ q, F (point q) := by
  have e (i j : Six.Axis) : Six.third (i+j) = Six.third i * Six.third j := by
    have t : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp +decide [Six.third, Six.Axis, Complex.mul_re, Complex.mul_im] <;> linarith
  let b : Equiv.Perm Bool := if p.2 then Equiv.refl _ else bneg
  let u := (Equiv.addRight p.1).prodCongr b
  suffices h : ∀ q, point q * point p = point (u q) by
    simp_rw [h]
    exact Equiv.sum_comp u (fun q => F (point q))
  intro q
  change point q * point p = point (q.1 + p.1, b q.2)
  simp only [point, Six.angle, e]
  cases hp : p.2 <;> cases hq : q.2 <;> simp [b, hp, hq, bneg]

private theorem times_point (p : Hex) (F : ℂ → ℝ) :
    (∑ i, F (vertex i * point p)) = ∑ i, F (vertex i) := by
  rw [double (fun z => F (z * point p)), double F, sum_add_distrib, sum_add_distrib,
    turn_point p F]
  simp_rw [mul_assoc]
  rw [turn_point p (fun z => F (Complex.I*z))]

private theorem quarter (F : ℂ → ℝ) :
    (∑ i, F (vertex i * Complex.I)) = ∑ i, F (vertex i) := by
  rw [double (fun z => F (z * Complex.I)), double F, sum_add_distrib, sum_add_distrib]
  have h (p : Hex) : Complex.I * point p * Complex.I = point p * point (0,false) := by
    change _ = point p * (-1)
    rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
  simp_rw [h, mul_comm (point _) Complex.I]
  rw [turn_point (0,false) F, add_comm]

theorem rotate (j : Index) (F : ℂ → ℝ) :
    (∑ i, F (vertex i * vertex j)) = ∑ i, F (vertex i) := by
  rcases j with ⟨p,b⟩
  cases b
  · change (∑ i, F (vertex i * (Complex.I * point p))) = _
    simp_rw [← mul_assoc]
    rw [quarter (fun z => F (z * point p)), times_point]
  · exact times_point p F

private theorem coords (F : ℝ → ℝ → ℝ) :
    (∑ i, F (vertex i).re (vertex i).im) =
      ∑ i, F (cosine (Real.sqrt 3) i) (sine (Real.sqrt 3) i) := by
  rw [double (fun z => F z.re z.im)]
  simp +decide [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, point,
    Six.angle, Six.third, Six.Axis, cosine, sine, Complex.I_mul_re, Complex.I_mul_im, neg_div]
  ring

def coeff (c d z : ℂ) : ℝ :=
  19 + 23*((z*c).re + (z*d).re) + 27*(z*c).re*(z*d).re

private theorem disk {c : ℂ} (h : ‖c‖ ≤ 1) : UnitDisk c.re (-c.im) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  unfold UnitDisk
  linarith

private theorem anchored {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (e : ℂ) :
    0 ≤ ∑ i, coeff c d (vertex i) * |(-e.re) + (vertex i*e).re| := by
  let f (p q : ℝ) := weightGap c.re (-c.im) d.re (-d.im) p q *
    |(-e.re)*(1-p) - e.im*q|
  have h : Root (Real.sqrt 3) := ⟨Real.sq_sqrt (by norm_num),Real.sqrt_nonneg 3⟩
  have u := from_knots h (disk hc) (disk hd) (directions h) (-e.re) e.im
  change 0 ≤ ∑ i, f (cosine (Real.sqrt 3) i) (sine (Real.sqrt 3) i) at u
  rw [← coords] at u
  apply u.trans_eq
  apply sum_congr rfl
  intro i _
  simp only [f, weightGap, coeff, Complex.mul_re]
  ring_nf

private theorem zero_at {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (e : ℂ) (j : Index) :
    0 ≤ ∑ i, coeff c d (vertex i) * |-(vertex j*e).re - -(vertex i*e).re| := by
  rw [← rotate j (fun z => coeff c d z * |-(vertex j*e).re - -(z*e).re|)]
  have p := anchored (c := vertex j * c) (d := vertex j * d)
    (by simpa [norm_mul,unit] using hc) (by simpa [norm_mul,unit] using hd) (vertex j * e)
  simpa only [coeff,mul_assoc,sub_neg_eq_add] using p

theorem full {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (a : ℝ) (e : ℂ) :
    0 ≤ ∑ i, coeff c d (vertex i) * |a + (vertex i*e).re| := by
  let w := fun i => coeff c d (vertex i)
  let t := fun (e : ℂ) i => -(vertex i*e).re
  suffices 0 ≤ ∑ i, w i * |a - t e i| by simpa only [w,t,sub_neg_eq_add] using this
  by_cases h : ∃ i j, t e i ≠ t e j
  · obtain ⟨i,j,ne⟩ := h
    exact knots w _ i j ne (zero_at hc hd e) a
  push_neg at h
  have u := knots_slope w (t 1) ((0,true),true) ((0,false),true)
    (by norm_num [t,vertex,point,Six.angle,Six.third]) (zero_at hc hd 1)
  simp_rw [h _ ((0,true),true),← sum_mul]
  exact mul_nonneg u (abs_nonneg _)

private theorem normalize {f : ℂ → ℝ} (h : Wave f) (pos : ∀ z, ‖z‖ = 1 → 0 ≤ f z) :
    ∃ (t : ℝ) (c : ℂ), 0 ≤ t ∧ ‖c‖ ≤ 1 ∧
      ∀ z, ‖z‖ = 1 → f z = t*(1+(z*c).re) := by
  obtain ⟨t,c,h⟩ := h
  by_cases hc : c = 0
  · subst c
    refine ⟨t,0,by simpa [h 1 norm_one] using pos 1 norm_one, by simp, ?_⟩
    intro z hz
    simp [h z hz]
  have hn := norm_ne_zero_iff.mpr hc
  have cap : ‖c‖ ≤ t := by
    let z := -conj c / (‖c‖ : ℂ)
    have hz : ‖z‖ = 1 := by simp [z,norm_div,hn]
    have e : z*c = -(‖c‖:ℂ) := by
      rw [show z*c = -(c*conj c)/(‖c‖:ℂ) by unfold z; ring,Complex.mul_conj']
      rw [neg_div, sq, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
    have p := pos z hz
    rw [h z hz, e, Complex.neg_re, Complex.ofReal_re] at p
    linarith
  have ht := lt_of_lt_of_le (norm_pos_iff.mpr hc) cap
  refine ⟨t, c/t, ht.le, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (div_le_one ht).mpr cap
  intro z hz
  rw [h z hz, ← mul_div_assoc, Complex.div_ofReal_re]
  field_simp

/-- For normalized waves the coefficients 19,23,27 are the expansion
of 23 times the unchanged product less twice each singly flipped one. -/
theorem comparison (x y h : ℂ → ℝ) (hx : Wave x) (hy : Wave y) (hh : Wave h)
    (px : ∀ z, ‖z‖ = 1 → 0 ≤ x z) (py : ∀ z, ‖z‖ = 1 → 0 ≤ y z) :
    (∑ i, (2 * (x (-vertex i) * y (vertex i) * |h (vertex i)| +
      x (vertex i) * y (-vertex i) * |h (vertex i)|) -
      23 * (x (vertex i) * y (vertex i) * |h (vertex i)|))) ≤ 0 := by
  obtain ⟨t,c,pt,hc,xc⟩ := normalize hx px
  obtain ⟨s,d,ps,hd,yd⟩ := normalize hy py
  obtain ⟨a,e,he⟩ := hh
  rw [← neg_nonneg,← sum_neg_distrib]
  apply (mul_nonneg (mul_nonneg pt ps) (full hc hd a e)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hneg : ‖-vertex i‖ = 1 := by simp [unit]
  rw [xc _ (unit i), xc _ hneg, yd _ (unit i), yd _ hneg, he _ (unit i),
    neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, coeff]
  ring

end Werner.Merge.Lending.JointFlip
