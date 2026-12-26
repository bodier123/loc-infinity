module

public import Solution.Matching.Shuffles
public import Solution.Matching.Coupling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Appending the index of a physical copy to each port

A player who is given an entire tuple of indices can choose a different
score tensor for each tuple. After incorporating the indices into the
alphabet, neither squared norm bound gets worse.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators

namespace Werner.Matching

variable {D C I J : Type}

def separate (I D C : Type) : (I → D × C) ≃ (I → D) × (I → C) :=
  Equiv.arrowProdEquivProdArrow I (fun _ => D) (fun _ => C)

def separateRows (J I D C : Type) : (J → I → D × C) ≃ (J → I → D) × (J → I → C) :=
  ((Equiv.refl J).arrowCongr (separate I D C)).trans (separate J _ _)

variable [Fintype I] [Fintype J] [Fintype D] [Fintype C] [DecidableEq I] [DecidableEq J]

theorem sum_separate {M : Type} [AddCommMonoid M] (F : (I → D × C) → M) :
    (∑ a, F a) = ∑ u : I → D, ∑ c : I → C, F (fun i => (u i,c i)) := by
  rw [← (separate I D C).symm.sum_comp F,Fintype.sum_prod_type]
  rfl

theorem sum_separateRows {M : Type} [AddCommMonoid M] (F : (J → I → D × C) → M) :
    (∑ a, F a) = ∑ u : J → I → D, ∑ c : J → I → C, F (fun j i => (u j i,c j i)) := by
  rw [← (separateRows J I D C).symm.sum_comp F,Fintype.sum_prod_type]
  rfl

variable {k : ℕ}

def labelled (T : (Fin k → D) → (Fin k → C) → ℝ) (a : Fin k → D × C) :=
  T (Prod.fst ∘ a) (Prod.snd ∘ a) / Real.sqrt (Fintype.card (Fin k → D))

theorem labelled_size (T : (Fin k → D) → (Fin k → C) → ℝ) :
    (∑ a, labelled T a ^ 2) = 𝔼 u, ∑ c, T u c ^ 2 := by
  rw [sum_separate,Fintype.expect_eq_sum_div_card]
  simp only [labelled,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← sum_div]
  rfl

private theorem labelled_eval (T : (Fin k → D) → (Fin k → C) → ℝ)
    (h : Fin k → D × C → ℂ) :
    ev (liftReal (labelled T)) h = (∑ u, ev (liftReal (T u))
      (fun i c => h i (u i,c))) / (Real.sqrt (Fintype.card (Fin k → D)) : ℂ) := by
  unfold ev
  rw [dotProduct,sum_separate]
  simp only [dotProduct,pureTest,liftReal,labelled,Complex.ofReal_div,div_mul_eq_mul_div,
    ← sum_div]
  rfl

theorem labelled_bound [Nonempty D] {W : ℝ} {T : (Fin k → D) → (Fin k → C) → ℝ}
    (ht : ∀ u, Bound (liftReal (T u)) W) : Bound (liftReal (labelled T)) W := by
  intro h
  let v (u : Fin k → D) := ev (liftReal (T u)) (fun i c => h i (u i,c))
  let N := Fintype.card (Fin k → D)
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  have hsum : Complex.normSq (∑ u, v u) ≤ sizeSq v * (N:ℝ) := by
    simpa [dotProduct,sizeSq,N] using sizeSq_dot_le v (fun _ => 1)
  rw [labelled_eval,Complex.normSq_div,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ((div_le_iff₀ hn).mpr hsum).trans ?_
  have sep : (∏ i, sizeSq (h i)) = ∑ u : Fin k → D, ∏ i, sizeSq (fun c => h i (u i,c)) := by
    simp only [sizeSq,Fintype.sum_prod_type,Fintype.prod_sum]
  rw [sep,mul_sum]
  exact sum_le_sum fun u _ => ht u _

theorem labelled_shuffle (T S : (Fin k → D) → (Fin k → C) → ℝ)
    (σ : Fin k → Equiv.Perm J) :
    (∑ b : J → Fin k → D × C,
        (∏ j, labelled T (shuffle σ b j)) * ∏ j, labelled S (b j)) =
      𝔼 u : J → Fin k → D, ∑ b : J → Fin k → C,
        (∏ j, T (shuffle σ u j) (shuffle σ b j)) * ∏ j, S (u j) (b j) := by
  rw [sum_separateRows,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
  simp only [labelled,prod_div_distrib,prod_const,card_univ,div_mul_div_comm,
    ← mul_pow,Real.mul_self_sqrt (Nat.cast_nonneg _),← sum_div]
  rfl

end Werner.Matching
