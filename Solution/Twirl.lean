module

public import Solution.Design

/-!
# Contraction of the design with a pair of input vectors

There are two terms, the product of the squared norms and the squared
overlap. In particular, orthogonal inputs give family 0, and equal unit
inputs give family (-1).
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix
namespace Werner.Triad
open Werner.Merge Werner.Alignment

private def coeff (x y : Vec) (p : Pair) := x p.1 * y p.2

private def link (U : Frame) (a b : Letter) (p : Pair) :=
  U.val a p.1 * U.val b p.2

private theorem expand (U : Frame) (x y : Vec) (a b : Letter) :
    (U.val *ᵥ x) a * (U.val *ᵥ y) b =
      ∑ p, coeff x y p * link U a b p := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, sum_mul,coeff,link]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem expand_two (U : Frame) (x y : Vec) (a b c d : Letter) :
    ray (U.val *ᵥ x) a c * ray (U.val *ᵥ y) b d =
      ∑ p, ∑ q, coeff x y p * star (coeff x y q) *
        (link U a b p * star (link U c d q)) := by
  simp only [ray,vecMulVec_apply,Pi.star_apply]
  rw [mul_mul_mul_comm,← star_mul',expand,expand,star_sum]
  simp only [star_mul',sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

private theorem diagonal (x y : Vec) :
    ∑ p, coeff x y p * star (coeff x y p) = (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
  rw [Fintype.sum_prod_type]
  simp only [coeff,dotProduct,Pi.star_apply,star_mul',sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem exchanged (x y : Vec) :
    ∑ p, coeff x y p * star (coeff x y p.swap) = (star y ⬝ᵥ x) * (star x ⬝ᵥ y) := by
  rw [Fintype.sum_prod_type]
  simp only [coeff,Prod.swap_prod_mk,dotProduct,Pi.star_apply,star_mul',sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace Design
variable {J : Type} [Fintype J] (D : Design J)

private theorem links (a b c d : Letter) (p q : Pair) :
    (∑ s, (D.w s : ℂ) * (link (D.U s) a b p * star (link (D.U s) c d q))) =
      (if p = q then family 0 (a,b) (c,d) else 0) +
      (if p.swap = q then family (-1) (a,b) (c,d) - family 0 (a,b) (c,d) else 0) := by
  have e := D.fourth a b c d p.1 p.2 q.1 q.2
  rw [show (∑ s, (D.w s : ℂ) * (link (D.U s) a b p * star (link (D.U s) c d q))) =
    ∑ s, (D.w s : ℂ) * ((D.U s).val a p.1 * star ((D.U s).val c q.1) *
      ((D.U s).val b p.2 * star ((D.U s).val d q.2))) from
    sum_congr rfl (fun s _ => by rw [link,link,star_mul',mul_mul_mul_comm
      ((D.U s).val a p.1) ((D.U s).val b p.2)])]
  rw [e]
  have hs : p = q.swap ↔ p.swap = q := by
    constructor
    · intro h; rw [h,Prod.swap_swap]
    · intro h; rw [← h,Prod.swap_swap]
  simp only [family,scaledFlip,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    flipOp,hs,Complex.real_smul]
  push_cast
  split_ifs <;> ring

theorem integrate (x y : Vec) (a b c d : Letter) :
    (∑ s, (D.w s : ℂ) *
      (ray ((D.U s).val *ᵥ x) a c * ray ((D.U s).val *ᵥ y) b d)) =
      (star x ⬝ᵥ x) * (star y ⬝ᵥ y) * family 0 (a,b) (c,d) +
      (star y ⬝ᵥ x) * (star x ⬝ᵥ y) * (family (-1) (a,b) (c,d) - family 0 (a,b) (c,d)) := by
  simp_rw [expand_two,mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ p : Pair, (∑ s, ∑ q, (D.w s : ℂ) * (coeff x y p * star (coeff x y q) *
        (link (D.U s) a b p * star (link (D.U s) c d q)))) =
      ∑ q, coeff x y p * star (coeff x y q) *
        ∑ s, (D.w s : ℂ) * (link (D.U s) a b p * star (link (D.U s) c d q)) from by
    intro p
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _]
  simp only [D.links,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,
    ite_true,← sum_mul,diagonal,exchanged]

theorem rays {z : ℂ} (hz : ‖z‖ = 1) (i j : Fin 3) (a b c d : Letter) :
    (∑ s, (D.w s : ℂ) * (R (D.U s) (z * Six.third i) a c * R (D.U s) (z * Six.third j) b d)) =
      if i = j then family (-1) (a,b) (c,d) else family 0 (a,b) (c,d) := by
  unfold R vec
  rw [D.integrate]
  have e (i j : Fin 3) : star (v (z * Six.third i)) ⬝ᵥ v (z * Six.third j) =
      if i=j then 1 else 0 := by
    simpa only [vec, Matrix.UnitaryGroup.one_val,one_mulVec] using vec_inner 1 hz i j
  by_cases h : i = j
  · simp [e,h]
  · simp [e,h,Ne.symm h]

end Design
end Werner.Triad
