module

public import Solution.Resolution
import Mathlib.Tactic.Linarith

/-!
# Probabilities on products and sums of effects

Any collision forces a zero factor at its selected site. This extends
to positive sums, even when summands use different spectator effects.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix Kronecker ComplexOrder
namespace Werner.Exclusion
variable {H K I : Type} [Fintype H] [Fintype K] [Fintype I] [DecidableEq I]

def bilinear (T : Mat (H × K)) : Mat H →ₗ[ℝ] Mat K →ₗ[ℝ] ℂ where
  toFun A := {
    toFun := fun B => value T A B
    map_add' := by
      intros
      rw [value,kronecker_add,Matrix.add_mul,trace_add]
      rfl
    map_smul' := by
      intros
      rw [value,kronecker_smul,Matrix.smul_mul,trace_smul,RingHom.id_apply]
      rfl }
  map_add' := by
    intro A B
    ext D : 1
    change value T (A + B) D = value T A D + value T B D
    rw [value,add_kronecker,Matrix.add_mul,trace_add]; rfl
  map_smul' := by
    intro c A
    ext D : 1
    change value T (c • A) D = c • value T A D
    rw [value,smul_kronecker,Matrix.smul_mul,trace_smul]; rfl

theorem vanishes {T : Mat (H × K)} {p : I → Mat H → Prop} {q : I → Mat K → Prop}
    {M N} (hm : Piece p M) (hn : Piece q N)
    (zero : ∀ i j A B, p i A → q j B → i=j ∧ value T A B = 0) :
    value (copies I T) M N = 0 := by
  change bilinear (copies I T) M N = 0
  induction hm with
  | zero => simp
  | add _ _ x y => rw [map_add,LinearMap.add_apply,x,y,add_zero]
  | smul r _ _ ih => rw [map_smul,LinearMap.smul_apply,ih,smul_zero]
  | term u _ i hi =>
    induction hn with
    | zero => simp
    | add _ _ x y => rw [map_add,x,y,add_zero]
    | smul r _ _ ih => rw [map_smul,ih,smul_zero]
    | term v _ j hj =>
      change value (copies I T) (box u) (box v) = 0
      rw [box_value]
      obtain ⟨rfl,e⟩ := zero i j _ _ hi hj
      exact prod_eq_zero (mem_univ i) e

open scoped MatrixOrder in
theorem value_pos {T : Mat (H × K)} {A : Mat H} {B : Mat K}
    (ht : T.PosSemidef) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ value T A B := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  have hp : (R * (A ⊗ₖ B) * Rᴴ).PosSemidef :=
    (ha.kronecker hb).mul_mul_conjTranspose_same R
  rw [value,hR,Matrix.star_eq_conjTranspose,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  exact hp.trace_nonneg

variable [DecidableEq H] [DecidableEq K]

theorem value_one (T : Mat (H × K)) (ht : T.trace = 1) :
    value T (1 : Mat H) (1 : Mat K) = 1 := by
  rw [value,one_kronecker_one,Matrix.one_mul,ht]

def marginal (T : Mat (H × K)) : Mat K →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (bilinear T 1)

omit [DecidableEq K] in
theorem marginal_pos {T : Mat (H × K)} (ht : T.PosSemidef) {B : Mat K} (hb : B.PosSemidef) :
    0 ≤ marginal T B :=
  (Complex.nonneg_iff.mp (value_pos ht PosSemidef.one hb)).1

theorem marginal_one (T : Mat (H × K)) (ht : T.trace = 1) : marginal T 1 = 1 := by
  change (value T 1 1).re = 1
  rw [value_one _ ht,Complex.one_re]

omit [DecidableEq K] in
theorem marginal_box {T : Mat (H × K)} (ht : T.PosSemidef) {B : I → Mat K}
    (hb : ∀ i, (B i).PosSemidef) :
    marginal (copies I T) (box B) = ∏ i, marginal T (B i) := by
  have e (i) : value T 1 (B i) = ↑(marginal T (B i)) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact (Complex.nonneg_iff.mp (value_pos ht PosSemidef.one (hb i))).2.symm
  change (value (copies I T) 1 (box B)).re = _
  rw [← box_one,box_value]
  simp only [e,← Complex.ofReal_prod,Complex.ofReal_re]

end Werner.Exclusion
