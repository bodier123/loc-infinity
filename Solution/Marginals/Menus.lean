module

public import Solution.Marginals.Alternating
import Mathlib.Tactic.Linarith

/-!
# From a common decomposition for each menu to a counterexample

Product terms may be unnormalized. Their weights and the local factors
can depend on the entire menu, and the hidden list can change with n.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Marginals
open Exclusion (Mat box)
open Steering
open Probes (eval)
open Werner.Alignment (exchange)

variable {D : Type} [Fintype D] [DecidableEq D] {p : ℝ}

def MenuLift (D : Type) [Fintype D] [DecidableEq D] (p : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] {X A : Type} [Fintype X] [Fintype A]
    [Nonempty X] [Nonempty A] [DecidableEq A] (M : X → A → Mat (Fin n → D)), Menu M →
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (d : Ω → X → A)
      (R : Ω → Fin n → Mat D), (∀ j, 0 ≤ w j) ∧ (∀ j i, (R j i).PosSemidef) ∧
      ∀ x a, alternating p (M x a) =
        ∑ j, w j • (if a = d j x then box (R j) else 0)

theorem MenuLift.stable (h : MenuLift D p) : Stable (kernel D p) := by
  intro n _ X A _ _ _ _ _ M G hm _ hg
  obtain ⟨Ω,_,w,d,R,hw,hr,e⟩ := h n M hm
  have step (x : X) (a : A) :
      (Exclusion.value (Exclusion.copies (Fin n) (kernel D p)) (M x a) (G x a)).re =
        ∑ j, if a = d j x then w j * eval (box (R j)) (G x a) else 0 := by
    rw [value_eval,expansion,e,eval_comm,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    split
    · rw [eval_comm]
    · simp
  simp only [cost,step]
  simp_rw [show ∀ x : X, (∑ a, ∑ j, if a = d j x then
      w j * eval (box (R j)) (G x a) else 0) =
      ∑ j, w j * eval (box (R j)) (G x (d j x)) by
    intro x; rw [sum_comm]; simp]
  rw [sum_comm]
  exact sum_nonneg fun j _ => by
    rw [← Finset.mul_sum,← map_sum]
    exact mul_nonneg (hw j) (hg (d j) _ (hr j))

theorem kernel_swap (D : Type) [Fintype D] [DecidableEq D] (p : ℝ) :
    swapValue (kernel D p) = (1 - p * Fintype.card D) * Fintype.card D := by
  rw [kernel,sub_eq_add_neg,← neg_smul,← one_smul ℝ (1 : Mat (D × D)),swap_form]
  ring

theorem MenuLift.refute (h : MenuLift D p) (hp : 1 < p * Fintype.card D) :
    ¬ Merge.LocEqSep := by
  apply counterexample_iff_werner.mpr
  apply HasNegative.state
  refine ⟨D,inferInstance,inferInstance,kernel D p,?_,h.stable,?_⟩
  · rw [kernel,IsHermitian,conjTranspose_sub,conjTranspose_one,
      conjTranspose_smul,star_trivial,exchange_adj.eq]
  rw [kernel_swap]
  have hd : 0 < (Fintype.card D : ℝ) := by
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _),mul_zero] at hp
    exact one_pos.not_gt hp
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) hd

end Werner.Marginals
