module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Products of local effects

Use an arbitrary finite set of sites. In the game the sites are pairs
of a row and a column. The tensor powers of the state group the sites
by laboratory, matching the order in the Bell problem.
-/
@[expose] public noncomputable section
open Finset Function Matrix
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
namespace Werner.Exclusion

abbrev Mat (H : Type) := Matrix H H ℂ
variable {H K I : Type} [Fintype I]

def box (A : I → Mat H) : Mat (I → H) :=
  fun i j => ∏ s, A s (i s) (j s)

theorem box_psd [Fintype H] {A : I → Mat H} (h : ∀ s, (A s).PosSemidef) : (box A).PosSemidef := by
  suffices ∀ t : Finset I, (show Mat (I → H) from
      fun i j => ∏ s ∈ t, A s (i s) (j s)).PosSemidef from this univ
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    convert posSemidef_vecMulVec_self_star (fun _ : I → H => (1:ℂ)) using 1
    ext i j : 1
    simp [Matrix.vecMulVec_apply]
  | @insert s t hs ih =>
    have hp := (h s).submatrix (fun i : I → H => i s)
    have e : (show Mat (I → H) from fun i j => ∏ k ∈ insert s t, A k (i k) (j k)) =
        (A s).submatrix (fun i : I → H => i s) (fun i => i s) ⊙
        (show Mat (I → H) from fun i j => ∏ k ∈ t, A k (i k) (j k)) := by
      ext i j : 1
      simp [prod_insert hs]
      rfl
    rw [e]
    exact hp.hadamard ih

variable [DecidableEq I]

omit [DecidableEq I] in
theorem box_one [DecidableEq H] : box (fun _ : I => (1 : Mat H)) = 1 := by
  ext i j : 1
  simp [box,Matrix.one_apply,Finset.prod_ite_zero,funext_iff]

theorem slot_entry (A : I → Mat H) (s : I) (B : Mat H) (i j : I → H) :
    box (update A s B) i j = B (i s) (j s) * ∏ t ∈ univ.erase s, A t (i t) (j t) := by
  rw [box,← mul_prod_erase _ _ (mem_univ s),update_self]
  congr 1
  exact prod_congr rfl fun t ht => by rw [update_of_ne (mem_erase.mp ht).1]

def slot (A : I → Mat H) (s : I) : Mat H →ₗ[ℝ] Mat (I → H) where
  toFun B := box (update A s B)
  map_add' B C := by
    ext i j : 1
    simp only [slot_entry,Matrix.add_apply,add_mul]
  map_smul' c B := by
    ext i j : 1
    simp only [slot_entry,RingHom.id_apply,Matrix.smul_apply,Complex.real_smul,mul_assoc]

@[simp] theorem slot_self (A : I → Mat H) (s : I) : slot A s (A s) = box A := by
  change box (update A s (A s)) = _
  rw [update_eq_self]

theorem box_expand (S : Finset I) (A B D : I → Mat H) :
    box (fun i => if i ∈ S then A i + B i else D i) =
    ∑ t ∈ S.powerset, box (fun i => if i ∈ t then A i else if i ∈ S then B i else D i) := by
  ext i j : 1
  let f (s) := A s (i s) (j s)
  let g (s) := B s (i s) (j s)
  let h (s) := D s (i s) (j s)
  have split (w : I → ℂ) : ∏ s, w s = (∏ s ∈ S, w s) * ∏ s ∈ univ \ S, w s :=
    by rw [mul_comm,prod_sdiff (subset_univ S)]
  have eq : box (fun k => if k ∈ S then A k + B k else D k) i j =
      (∏ s ∈ S, (f s + g s)) * ∏ s ∈ univ \ S, h s := by
    rw [box,split]
    congr 1
    · exact prod_congr rfl fun s hs => by rw [if_pos hs,Matrix.add_apply]
    · exact prod_congr rfl fun s hs => by rw [if_neg (mem_sdiff.mp hs).2]
  rw [eq,prod_add,sum_mul,Matrix.sum_apply]
  refine sum_congr rfl fun t ht => ?_
  have ts := mem_powerset.mp ht
  rw [box,split]
  congr 1
  · rw [mul_comm,← prod_sdiff ts]
    congr 1
    · exact prod_congr rfl fun s hs => by
        rw [if_neg (mem_sdiff.mp hs).2,if_pos (mem_sdiff.mp hs).1]
    · exact prod_congr rfl fun s hs => by rw [if_pos hs]
  · exact prod_congr rfl fun s hs => by
      rw [if_neg (mt (@ts s) (mem_sdiff.mp hs).2),if_neg (mem_sdiff.mp hs).2]

def copies (I : Type) [Fintype I] (T : Mat (H × K)) : Mat ((I → H) × (I → K)) :=
  fun i j => ∏ s, T (i.1 s,i.2 s) (j.1 s,j.2 s)

variable [Fintype H] [Fintype K]

def value (T : Mat (H × K)) (A : Mat H) (B : Mat K) : ℂ := ((A ⊗ₖ B) * T).trace

theorem box_value (T : Mat (H × K)) (A : I → Mat H) (B : I → Mat K) :
    value (copies I T) (box A) (box B) = ∏ s, value T (A s) (B s) := by
  simp only [value,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,box,copies,← prod_mul_distrib,Fintype.prod_sum]

end Werner.Exclusion
