module

public import Werner.Quantum
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
A finite protocol on unused copies. Each node chooses any subset, makes
an arbitrary joint POVM there, discards it, and chooses the continuation
on the complement according to the outcome. The type is indexed by its
actual POVM on the entire input. The choice of subset and the outcome
alphabet can change at every node.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Werner.Merge.Fresh

variable {n k m : ℕ} (e : Fin n ≃ Fin k ⊕ Fin m) {T : Type}

def split (T : Type) : (Fin n → T) ≃ (Fin k → T) × (Fin m → T) :=
  (e.arrowCongr (Equiv.refl T)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def join (x : Fin k → T) (y : Fin m → T) : Fin n → T :=
  (split e T).symm (x,y)

theorem split_join (x : Fin k → T) (y : Fin m → T) :
    split e T (join e x y) = (x,y) := Equiv.apply_symm_apply _ _

theorem sum_join [Fintype T] {R : Type} [AddCommMonoid R] (f : (Fin n → T) → R) :
    ∑ z, f z = ∑ x, ∑ y, f (join e x y) := by
  rw [← Equiv.sum_comp (split e T).symm f,Fintype.sum_prod_type]
  rfl

/-- Tensor the two operators in the order selected by e. -/
def effect (M : Op k) (N : Op m) : Op n :=
  fun i j => M (split e Letter i).1 (split e Letter j).1 *
    N (split e Letter i).2 (split e Letter j).2

theorem effect_join (M : Op k) (N : Op m) (i j : Word k) (x y : Word m) :
    effect e M N (join e i x) (join e j y) = M i j * N x y := by
  simp only [effect,split_join]

theorem positive {M : Op k} {N : Op m} (h : M.PosSemidef) (g : N.PosSemidef) :
    (effect e M N).PosSemidef := by
  obtain ⟨X,rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp h
  obtain ⟨Y,rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp g
  apply posSemidef_iff_eq_conjTranspose_mul_self.mpr
  refine ⟨effect e X Y,?_⟩
  ext i j : 1
  simp only [effect,Matrix.mul_apply,conjTranspose_apply,star_mul',sum_mul,mul_sum]
  rw [sum_comm,sum_join e (T:=Letter)]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [split_join]
  ring

variable {A I : Type} [Fintype A] [Fintype I]

def branch (M : POVM k I) (D : I → POVM m A) : POVM n A where
  op a := ∑ i, effect e (M.op i) ((D i).op a)
  positive a := by
    classical
    suffices ∀ s : Finset I, (∑ i ∈ s, effect e (M.op i) ((D i).op a)).PosSemidef from this _
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact .zero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (positive e (M.positive i) ((D i).positive a)).add ih
  total := by
    ext u v : 1
    rw [sum_comm]
    simp only [Matrix.sum_apply,effect,← mul_sum]
    simp only [← Matrix.sum_apply,(D _).total,← sum_mul,M.total]
    rw [Matrix.one_apply,Matrix.one_apply,Matrix.one_apply]
    have h : u = v ↔ (split e Letter u).1 = (split e Letter v).1 ∧
        (split e Letter u).2 = (split e Letter v).2 :=
      (split e Letter).injective.eq_iff.symm.trans Prod.ext_iff
    simp [h,ite_and]
    split_ifs <;> rfl

open scoped Classical in
def stop (n : ℕ) (a : A) : POVM n A where
  op b := if a=b then 1 else 0
  positive b := by split; exact .one; exact .zero
  total := by simp

/-- The final answer may coarse-grain any number of leaves. A zero-site
block also allows local randomization. -/
inductive Protocol (cap : ℕ) : {n : ℕ} → POVM n A → Prop where
  | finish (n : ℕ) (a : A) : Protocol cap (stop n a)
  | next {n k m : ℕ} {J : Type} [Fintype J] (e : Fin n ≃ Fin k ⊕ Fin m)
      (h : k ≤ cap) (M : POVM k J) (D : J → POVM m A)
      (tail : ∀ j, Protocol cap (D j)) : Protocol cap (branch e M D)

end Werner.Merge.Fresh
