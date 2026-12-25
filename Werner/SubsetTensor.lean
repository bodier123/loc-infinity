module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Non-identical signed factors in word coordinates. Tensor powers of states
are handled by QuantumLib. This expansion also works for traceless inputs. -/
noncomputable section
open Finset
namespace Werner.Alignment
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
abbrev PairOp (α : Type) := Matrix (α × α) (α × α) ℂ

/-- Put A on the selected subset, B on its complement. -/
def patch (S : Finset ι) (A B : PairOp α) : PairOp (ι → α) :=
  fun i k => ∏ s, (if s ∈ S then A else B) (i.1 s,i.2 s) (k.1 s,k.2 s)

theorem trace_patch [Fintype α] (S : Finset ι) (A B : PairOp α) :
    (patch S A B).trace = ∏ s, (if s ∈ S then A else B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, patch]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm _ _ fun _ => rfl

private theorem cut (S : Finset ι) (f : ι → ℂ) :
    ∏ s, f s = (∏ s ∈ S, f s) * ∏ s ∈ univ \ S, f s := by
  simpa only [univ_inter] using (prod_inter_mul_prod_sdiff univ S f).symm

theorem patch_expand (S : Finset ι) (A B : PairOp α) (a b : ℝ) :
    patch S (a • A + b • B) B =
      ∑ T ∈ S.powerset, (a^T.card * b^(S.card-T.card)) • patch T A B := by
  ext i k : 1
  let f := fun s => A (i.1 s,i.2 s) (k.1 s,k.2 s)
  let g := fun s => B (i.1 s,i.2 s) (k.1 s,k.2 s)
  have onS (T : Finset ι) (h : T ⊆ S) :
      patch T A B i k = ((∏ s ∈ T, f s) * ∏ s ∈ S \ T, g s) * ∏ s ∈ univ \ S, g s := by
    unfold patch
    rw [cut S]
    congr 1
    · have he := prod_piecewise S T f g
      rw [inter_eq_right.mpr h] at he
      rw [← he]
      apply prod_congr rfl
      intro s hs
      by_cases ht : s ∈ T <;> simp [Finset.piecewise,ht,f,g]
    · exact prod_congr rfl fun s hs => by rw [if_neg (mt (@h s) (mem_sdiff.mp hs).2)]
  have lhs : patch S (a • A + b • B) B i k =
      (∏ s ∈ S, ((a:ℂ) * f s + (b:ℂ) * g s)) * ∏ s ∈ univ \ S, g s := by
    unfold patch
    rw [cut S]
    congr 1
    · exact prod_congr rfl fun s hs => by simp [hs,f,g,Complex.real_smul]
    · exact prod_congr rfl fun s hs => by rw [if_neg (mem_sdiff.mp hs).2]
  rw [lhs, Finset.prod_add, sum_mul, Matrix.sum_apply]
  apply sum_congr rfl
  intro T hT
  have h := mem_powerset.mp hT
  rw [Matrix.smul_apply, onS T h, Complex.real_smul]
  simp only [prod_mul_distrib,prod_const,card_sdiff_of_subset h,Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring
end Werner.Alignment
