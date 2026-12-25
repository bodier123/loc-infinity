import Merge.AbsKnots
import Merge.Dial
import Merge.TwelveForms

/-! First reduction to knots. An affine wave vanishing at 1 is a
linear combination of 1 - cos θ and sin θ. Its possible second zeros
give exactly the chord certificates of TwelveForms. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Twelve
open Wheel Six

def X (d : Dial) := 2*(tick d).re
def Y (d : Dial) := 2*(tick d).im
def cot (d : Dial) := Y d / (2-X d)

theorem sum_twelve (f : ℝ → ℝ → ℝ) :
    (∑ d, f (X d) (Y d)) = twelve (√3) f := by
  simp +decide [Fintype.sum_prod_type,Axis,Fin.sum_univ_three,Fin.sum_univ_four,tick,third,ph,
    Complex.mul_re,Complex.mul_im,X,Y,twelve,neg_div]
  ring_nf

theorem norm_tick (d : Dial) : (tick d).re^2+(tick d).im^2 = 1 := by
  have s := congrArg Complex.re (unit_tick d)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at s
  linarith

theorem circle (d : Dial) : X d ^ 2 + Y d ^ 2 = 4 := by
  unfold X Y
  linarith only [norm_tick d]

theorem X_le (d : Dial) : X d ≤ 2 := by nlinarith [circle d,sq_nonneg (Y d)]

theorem recover (d : Dial) : (2-X d)*cot d = Y d := by
  by_cases e : 2-X d = 0
  · rw [e,zero_mul]; nlinarith [circle d]
  exact mul_div_cancel₀ _ e

theorem abscissae (d : Dial) :
    X d = -2 ∨ X d = -√3 ∨ X d = -1 ∨ X d = 0 ∨ X d = 1 ∨ X d = √3 ∨ X d = 2 := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp +decide [X,tick,third,ph,Axis,Complex.mul_re] <;>
    ring_nf <;> simp

theorem cot_values (d : Dial) :
    |cot d| = 0 ∨ |cot d| = 2-√3 ∨ |cot d| = 1/√3 ∨ |cot d| = 1 ∨
    |cot d| = √3 ∨ |cot d| = 2+√3 := by
  have p := Real.sqrt_nonneg (3:ℝ)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have r : √3 < 2 := by nlinarith
  have u := circle d
  rw [cot,abs_div,abs_of_nonneg (sub_nonneg.mpr (X_le d))]
  have root (x : ℝ) (hx : 0 ≤ x) (sq : Y d ^ 2 = x^2) : |Y d|=x := by
    nlinarith [sq_abs (Y d), abs_nonneg (Y d)]
  rcases abscissae d with e|e|e|e|e|e|e <;> rw [e] at u ⊢
  · left; rw [root 0 le_rfl (by linarith),zero_div]
  · right; left; rw [root 1 zero_le_one (by linarith)]
    apply (div_eq_iff (by linarith : 2- -√3 ≠ 0)).mpr; linarith
  · right; right; left; rw [root _ p (by linarith)]
    apply (div_eq_div_iff (by norm_num) (by positivity)).mpr; linarith
  · right; right; right; left; rw [root 2 (by norm_num) (by linarith)]; norm_num
  · right; right; right; right; left; rw [root _ p (by linarith)]; norm_num
  · right; right; right; right; right; rw [root 1 zero_le_one (by linarith)]
    apply (div_eq_iff (by linarith : 2-√3 ≠ 0)).mpr; linarith
  · left; rw [sub_self,div_zero]

theorem reflect (r u a b t : ℝ) :
    chord r (-u) 1 a b t = chord r u 1 a (-b) t := by
  have e (x y : ℝ) : q a b t x y * |(-u)*(2-x)+1*y| =
      q a (-b) t x (-y) * |u*(2-x)+1*(-y)| := by
    rw [show (-u)*(2-x)+1*y = -(u*(2-x)+1*(-y)) by ring,abs_neg]
    unfold q; ring
  simp only [chord,twelve,e,neg_neg,neg_zero]
  ring

theorem scale_chord (r k u v a b t : ℝ) :
    chord r (k*u) (k*v) a b t = |k| * chord r u v a b t := by
  have e (x y : ℝ) : q a b t x y * |k*u*(2-x)+k*v*y| =
      |k| *(q a b t x y * |u*(2-x)+v*y|) := by
    rw [show k*u*(2-x)+k*v*y = k*(u*(2-x)+v*y) by ring,abs_mul]; ring
  simp only [chord,twelve,e,mul_add]

private theorem bounds : (√3)^2 = 3 ∧ 17/10 ≤ √3 ∧ √3 ≤ 18/10 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  exact ⟨h,by nlinarith [Real.sqrt_nonneg (3:ℝ)],by nlinarith⟩

theorem knot_value (d : Dial) (a b t : ℝ) : 0 ≤ chord (√3) (-cot d) 1 a b t := by
  obtain ⟨h,l,u⟩ := bounds
  have e (b' : ℝ) : 0 ≤ chord (√3) |cot d| 1 a b' t := by
    rcases cot_values d with w|w|w|w|w|w <;> rw [w]
    · exact case1 h l u _ _ _
    · exact case2 h l u _ _ _
    · apply nonneg_of_mul_nonneg_right _ (show 0 < |√3| by positivity)
      rw [← scale_chord,mul_one,mul_div_cancel₀ _ (by positivity : √3 ≠ 0)]
      exact case3 h l u _ _ _
    · exact case4 h l u _ _ _
    · exact case5 h l u _ _ _
    · rw [add_comm 2]; exact case6 h l u _ _ _
  rcases le_total 0 (cot d) with g|g
  · rw [reflect]; simpa only [abs_of_nonneg g] using e (-b)
  · simpa only [abs_of_nonpos g] using e b

theorem chord_sum (u v a b t : ℝ) : 0 ≤ chord (√3) u v a b t := by
  obtain ⟨h,l,k⟩ := bounds
  have base := case0 h l k a b t
  by_cases e : v = 0
  · subst v
    simpa using (show 0 ≤ chord (√3) (u*1) (u*0) a b t by
      rw [scale_chord]; exact mul_nonneg (abs_nonneg _) base)
  let c (d : Dial) := q a b t (X d) (Y d) * (2-X d)
  have zero : 0 ≤ ∑ d, c d := by
    rw [chord,← sum_twelve] at base
    simpa only [one_mul,zero_mul,add_zero,abs_of_nonneg (sub_nonneg.mpr (X_le _))] using base
  have eq (w : ℝ) : ∑ d, c d * |cot d - w| = chord (√3) (-w) 1 a b t := by
    rw [chord,← sum_twelve]
    apply sum_congr rfl
    intro d _
    unfold c
    rw [mul_assoc,← abs_of_nonneg (sub_nonneg.mpr (X_le d)),← abs_mul, mul_sub,recover,
      abs_of_nonneg (sub_nonneg.mpr (X_le d))]
    congr 2; ring
  have pos (j : Dial) : 0 ≤ ∑ d, c d * |cot d - cot j| := by
    rw [eq]; exact knot_value j a b t
  have res := knots c cot zero pos (-(u/v))
  rw [eq,neg_neg] at res
  have bound := mul_nonneg (abs_nonneg v) res
  rwa [← scale_chord,mul_div_cancel₀ _ e,mul_one] at bound

end Werner.Merge.Lending.Twelve
