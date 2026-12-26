module

public import Solution.Twirl
public import Solution.Replace

/-!
# The signed law and the one-site comparison

Draw a frame once, choose the grid indices and the axis independently,
then keep the other two rays for the two independent replacements.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate
namespace Werner.Triad
open Werner.Merge Werner.Alignment

def IsRay (M : Single) : Prop := ∃ v : Vec, M = ray v

structure Actual {Ω : Type} [Fintype Ω] (d : Draw Ω Single IsRay) (t : ℝ) : Prop where
  leftTrace : ∀ z, (d.K z).trace = 1
  rightTrace : ∀ z, (d.Q z).trace = 1
  herm : ∀ z i j, conj (d.K z i j) = d.K z j i
  exactMean : ∀ a b c e, (∑ z, (d.w z:ℂ) * (d.K z a c * d.Q z b e)) =
    family t (a,b) (c,e)

abbrev Point (m : ℕ) := Fin 72 × Fin m × Fin 3
variable {J : Type} [Fintype J] {m : ℕ}

def spoke (U : Frame) (p : Point m) (j : Fin 3) :=
  R U (grid p.1 p.2.1 * Six.third j)

theorem spoke_trace (U : Frame) (p : Point m) (j : Fin 3) : (spoke U p j).trace = 1 :=
  ray_trace (vec_unit U (grid_unit _ _) j)

theorem spoke_star (U : Frame) (p : Point m) (j : Fin 3) (i k : Letter) :
    conj (spoke U p j i k) = spoke U p j k i := by
  simp only [spoke,R,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    map_mul,starRingEnd_self_apply,mul_comm]

def right (U : Frame) (p : Point m) := spoke U p p.2.2

def alt (U : Frame) (p : Point m) (b : Bool) :=
  if b then spoke U p (p.2.2+1) else spoke U p (p.2.2+2)

def left (t : ℝ) (U : Frame) (p : Point m) :=
  ((1+t)/2) • (spoke U p (p.2.2+1) + spoke U p (p.2.2+2)) - t • right U p

theorem left_trace (t : ℝ) (U : Frame) (p : Point m) : (left t U p).trace = 1 := by
  rw [left,trace_sub,trace_smul,trace_add,trace_smul,right,spoke_trace,spoke_trace,spoke_trace]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem left_star (t : ℝ) (U : Frame) (p : Point m) (i k : Letter) :
    conj (left t U p i k) = left t U p k i := by
  simp only [left,right,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,
    map_sub,map_mul,Complex.conj_ofReal,map_add,spoke_star]

private theorem next_ne (j : Fin 3) : j+1 ≠ j ∧ j+2 ≠ j := by
  fin_cases j <;> decide

namespace Design
variable (D : Design J)

theorem signed_mean (t : ℝ) (p : Point m) (a b c d : Letter) :
    (∑ s, (D.w s:ℂ) * (left t (D.U s) p a c * right (D.U s) p b d)) =
      family t (a,b) (c,d) := by
  let f (j : Fin 3) := ∑ s, (D.w s:ℂ) *
    (spoke (D.U s) p j a c * right (D.U s) p b d)
  have e (j : Fin 3) : f j =
      if j = p.2.2 then family (-1) (a,b) (c,d) else family 0 (a,b) (c,d) :=
    D.rays (grid_unit p.1 p.2.1) _ _ _ _ _ _
  calc
    _ = (((1+t)/2:ℝ):ℂ) * (f (p.2.2+1) + f (p.2.2+2)) - ↑t * f p.2.2 := by
      simp only [f,← sum_add_distrib,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      simp only [left,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,right]
      ring
    _ = _ := by
      rw [e,e,e,if_neg (next_ne _).1,if_neg (next_ne _).2,if_pos rfl]
      simp only [family,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
      push_cast
      ring

def scale (m : ℕ) := (Fintype.card (Point m):ℝ)⁻¹

theorem scale_nn (m : ℕ) : 0 ≤ scale m := by unfold scale; positivity

theorem scale_mul (hm : 0 < m) : (Fintype.card (Point m):ℝ) * scale m = 1 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def law (t : ℝ) (hm : 0 < m) : Draw (J × Point m) Single IsRay where
  w z := D.w z.1 * scale m
  nonneg z := mul_nonneg (D.nn _) (scale_nn _)
  total := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,D.total,one_mul,sum_const,card_univ,nsmul_eq_mul]
    exact scale_mul hm
  K z := left t (D.U z.1) z.2
  Q z := right (D.U z.1) z.2
  P z := alt (D.U z.1) z.2
  pure z := ⟨vec (D.U z.1) (grid z.2.1 z.2.2.1 * Six.third z.2.2.2),rfl⟩
  alt z b := by unfold alt; split <;> unfold spoke R <;> exact ⟨_,rfl⟩

theorem actual (t : ℝ) (hm : 0 < m) : Actual (D.law t hm) t where
  leftTrace _ := left_trace _ _ _
  rightTrace _ := spoke_trace _ _ _
  herm _ := left_star _ _ _
  exactMean a b c d := by
    rw [Fintype.sum_prod_type,sum_comm]
    have e (p : Point m) :
        (∑ s, ((D.w s * scale m : ℝ):ℂ) *
          (left t (D.U s) p a c * right (D.U s) p b d)) =
        (scale m : ℂ) * family t (a,b) (c,d) := by
      rw [← D.signed_mean t p, mul_sum]
      exact sum_congr rfl fun s _ => by rw [Complex.ofReal_mul]; ring
    simp only [law,e,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, scale_mul hm, Complex.ofReal_one,one_mul]

private theorem read_left (L : Single →ₗ[ℝ] ℝ) (U : Frame) (p : Point m) (t : ℝ) :
    L (left t U p) = move t (L ∘ spoke U p) p.2.2 := by
  simp only [left,right,map_sub,map_add,map_smul,smul_eq_mul,move,mid,Function.comp_apply]
  ring

private theorem read_alt (L F H : Single →ₗ[ℝ] ℝ) (U : Frame) (p : Point m) (a : ℝ) :
    alternatives a (L ∘ alt U p) (F ∘ alt U p) (H (right U p)) =
      before a (L ∘ spoke U p) (F ∘ spoke U p) (H ∘ spoke U p) p.2.2 := by
  simp only [alternatives,before,mag,mid,debt,fee,Fintype.sum_bool,Function.comp_apply,
    alt,right,if_true, Bool.false_eq_true,if_false,abs_mul]
  ring

private theorem on_frame (L F H : Single →ₗ[ℝ] ℝ) (U : Frame) {t a b : ℝ} (h : Move m t a b) :
    (∑ p : Point m, (debt b (L (left t U p)) (F (left t U p)) (H (right U p)) -
      (1+t)^2 * alternatives a (L ∘ alt U p) (F ∘ alt U p) (H (right U p)))) ≤ 0 := by
  have h' := comparison (ray_line U L) (ray_line U F) (ray_line U H) third_norm h
  simp only [change,result,bill,mul_sum,← sum_sub_distrib] at h'
  simp only [Fintype.sum_prod_type,read_left,read_alt]
  exact h'

theorem compare (hm : 0 < m) {t a b : ℝ} (h : Move m t a b) :
    (D.law t hm).Compare a b ((1+t)^2) := by
  intro L F H
  rw [← sub_nonpos,mul_sum,← sum_sub_distrib,Fintype.sum_prod_type]
  refine sum_nonpos fun s _ => le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (D.nn s) (scale_nn m)) (on_frame L F H (D.U s) h))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro p _
  simp only [law]
  ring

end Design
end Werner.Triad
