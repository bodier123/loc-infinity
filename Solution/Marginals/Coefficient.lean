module

public import Solution.Marginals.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative swap gives a dimension-independent coefficient

For a normalized Werner state a I + b F with negative swap value,
0 < -Tr(Fρ) ≤ -b/a. The lower estimate survives embedding into any
larger dimension.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Marginals
open Exclusion (Mat)
open Steering
open Werner.Alignment (exchange)

variable {H : Type} [Fintype H] [DecidableEq H]

def kernel (H : Type) [DecidableEq H] (p : ℝ) : Mat (H × H) :=
  1 - p • exchange H

omit [Fintype H] [DecidableEq H] in
private theorem diagonal_eq {x y : H} : x = y ∧ y = x ↔ x = y :=
  ⟨And.left,fun h => ⟨h,h.symm⟩⟩

theorem trace_form (a b : ℝ) :
    (a • (1 : Mat (H × H)) + b • exchange H).trace.re =
      a * Fintype.card H * Fintype.card H + b * Fintype.card H := by
  simp [trace,Matrix.diag_apply,Fintype.sum_prod_type,exchange,Complex.real_smul,
    diagonal_eq,Finset.sum_add_distrib,mul_comm,mul_left_comm]

theorem swap_form (a b : ℝ) :
    swapValue (a • (1 : Mat (H × H)) + b • exchange H) =
      a * Fintype.card H + b * Fintype.card H * Fintype.card H := by
  simp [swapValue,exchange,Complex.real_smul,Matrix.one_apply,diagonal_eq,
    Finset.sum_add_distrib,mul_comm,mul_left_comm]

theorem coefficients {ρ : MState (H × H)} (h : Witness ρ) :
    ∃ a b : ℝ, ρ.m = a • (1 : Mat (H × H)) + b • exchange H ∧
      0 < a ∧ b < 0 ∧ (-swapValue ρ.m) * a ≤ -b := by
  have hn : Negative ρ.m := ⟨ρ.psd.isHermitian,h.stable,h.swap⟩
  have := hn.nontrivial
  obtain ⟨i,j,hij⟩ := exists_pair_ne H
  obtain ⟨a,b,e⟩ := h.form
  have ha : 0 ≤ a := by
    simpa [e,Matrix.one_apply,exchange,hij,Complex.real_smul] using h.stable.diagonal i j
  have hab : 0 ≤ a+b := by
    simpa [e,Matrix.one_apply,exchange,Complex.real_smul] using h.stable.diagonal i i
  have hs := h.swap
  rw [e,swap_form] at hs
  have ht := congrArg Complex.re ρ.tr'
  rw [e,trace_form,Complex.one_re] at ht
  have hd : (0:ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
  have hb : b < 0 := by
    by_contra! hn
    exact hs.not_ge (add_nonneg (mul_nonneg ha hd)
      (mul_nonneg (mul_nonneg hn hd) hd))
  refine ⟨a,b,e,by linarith,hb,?_⟩
  rw [e,swap_form]
  have g := mul_nonneg (mul_nonneg hd hab) (show 0 ≤ a-b by linarith)
  linear_combination g - b * ht

end Werner.Marginals
