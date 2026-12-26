module

public import Solution.Marginals.Uniform
import Mathlib.Tactic.Ring

/-!
# The alternating sum of padded marginals

Use the swap coefficient directly. This file connects the one-site
formula, its action on products, and the signed subset expansion on
arbitrary inputs.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Marginals
open Exclusion (Mat box)
open Steering
open Werner.Alignment (exchange)

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def reduce (p : ℝ) (X : Mat D) : Mat D := X.trace • (1 : Mat D) - p • X

theorem induced_kernel (p : ℝ) (X : Mat D) :
    induced (kernel D p) X = reduce p X := by
  ext i j : 1
  simp [induced,kernel,exchange,Matrix.one_apply,reduce,trace,Complex.real_smul,
    Matrix.diag_apply,mul_sub,Finset.sum_sub_distrib,mul_ite,ite_and,mul_comm]

/-- The marginal on S tensored with the identity on the omitted sites.
On S the two input indices must match the output indices. Elsewhere the
two input indices coincide for the trace, and the two output indices
coincide for the identity. -/
def padded (S : Finset I) (X : Mat (I → D)) : Mat (I → D) := fun u v =>
  ∑ i, ∑ j, if (∀ k ∈ S, j k = v k ∧ u k = i k) ∧
    (∀ k ∈ univ \ S, j k = i k ∧ u k = v k) then X i j else 0

def alternating (p : ℝ) (X : Mat (I → D)) : Mat (I → D) :=
  ∑ S ∈ (univ : Finset I).powerset, ((-p)^S.card) • padded S X

theorem expansion (p : ℝ) (X : Mat (I → D)) :
    induced (Exclusion.copies I (kernel D p)) X = alternating p X := by
  ext u v : 1
  have e (i j : I → D) (k : I) :
      kernel D p (j k,u k) (i k,v k) =
        (-↑p : ℂ) * (if j k = v k ∧ u k = i k then 1 else 0) +
          (if j k = i k ∧ u k = v k then 1 else 0) := by
    simp [kernel,exchange,Matrix.one_apply,Complex.real_smul,sub_eq_neg_add]
    split <;> simp
  simp only [induced,Exclusion.copies,e,Finset.prod_add,prod_mul_distrib,prod_const,
    prod_boole,alternating,padded,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_pow,Complex.ofReal_neg,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun S _ => ?_
  split_ifs <;> simp_all [mul_comm]

theorem alternating_box (p : ℝ) (X : I → Mat D) :
    alternating p (box X) = box (fun i => reduce p (X i)) := by
  rw [← expansion,induced_box]
  simp only [induced_kernel]

/-- Positive input can be completely entangled across the registers. -/
def Universal (p : ℝ) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) [NeZero n]
    (X : Mat (Fin n → D)), X.PosSemidef → Fully (alternating p X)

theorem universal_of_counterexample (h : ¬ Merge.LocEqSep) :
    ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, 0 < p → p ≤ s → Universal p := by
  obtain ⟨s,hs,hg⟩ := kernel_of_counterexample h
  refine ⟨s,hs,?_⟩
  intro p hp he D _ _ n _ X hx
  rw [← expansion]
  exact hg p hp he D n X hx

/-- It suffices to give failures arbitrarily close to zero. -/
theorem of_small_failures
    (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 0 < p ∧ p ≤ ε ∧ ¬ Universal p) :
    Merge.LocEqSep := by
  by_contra he
  obtain ⟨s,hs,ok⟩ := universal_of_counterexample he
  obtain ⟨p,hp,hle,bad⟩ := h s hs
  exact bad (ok p hp hle)

theorem of_witnesses
    (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 0 < p ∧ p ≤ ε ∧
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (n : ℕ) (_ : NeZero n)
        (X G : Mat (Fin n → D)), X.PosSemidef ∧ BlockPositive G ∧
          Probes.eval G (alternating p X) < 0) :
    Merge.LocEqSep := by
  apply of_small_failures
  intro ε he
  obtain ⟨p,hp,hle,D,_,_,n,_,X,G,hx,hg,neg⟩ := h ε he
  exact ⟨p,hp,hle,fun u => neg.not_ge ((u D n X hx).test hg)⟩

end Werner.Marginals
