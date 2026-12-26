module

public import Solution.Matching.Quadrature
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Finite Wick identity

The permutations that pair two monomials are independently chosen
bijections between the fibers over every coordinate.
-/
@[expose] public noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

namespace Werner.Matching

variable {K J : Type}

private def fiberMatches (a b : J → K) :
    {σ : Equiv.Perm J // ∀ j, a j = b (σ j)} ≃
      ((i : K) → ({j // a j = i} ≃ {j // b j = i})) where
  toFun σ i := σ.val.subtypeEquiv fun j => by rw [σ.property j]
  invFun f := ⟨Equiv.ofFiberEquiv f,fun j => (Equiv.ofFiberEquiv_map f j).symm⟩
  left_inv _ := by
    apply Subtype.ext
    ext
    rfl
  right_inv f := by
    funext i
    ext ⟨j,h⟩
    subst i
    rfl

variable [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

private theorem equiv_count (U V : Type) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] :
    (Fintype.card (U ≃ V) : ℂ) = if Fintype.card U = Fintype.card V then
      ((Fintype.card U).factorial : ℂ) else 0 := by
  by_cases h : Fintype.card U = Fintype.card V
  · rw [if_pos h,Fintype.card_equiv (Fintype.equivOfCardEq h)]
  · let : IsEmpty (U ≃ V) := ⟨fun e => h (Fintype.card_congr e)⟩
    rw [if_neg h,Fintype.card_eq_zero,Nat.cast_zero]

omit [DecidableEq J] in
private theorem prod_group (a : J → K) (f : K → ℂ) :
    (∏ j, f (a j)) = ∏ i, f i ^ Fintype.card {j // a j = i} := by
  rw [← Fintype.prod_fiberwise a (fun j => f (a j))]
  refine prod_congr rfl fun i _ => ?_
  have h (j : {j // a j = i}) : f (a j.val) = f i := by rw [j.property]
  simp only [h,prod_const,card_univ]

namespace Quad

variable {G : Type} [Fintype G] {r : ℕ} (Q : Quad r G)

/-- Moments of arbitrary products of coordinates and their conjugates. -/
theorem wick (hr : Fintype.card J ≤ r) (a b : J → K) :
    (∑ u : K → G, (Q.density u : ℂ) * (∏ j, Q.draw u (a j)) *
       conj (∏ j, Q.draw u (b j))) =
    ∑ σ : Equiv.Perm J, if ∀ j, a j = b (σ j) then (1:ℂ) else 0 := by
  let A (i : K) := {j // a j = i}
  let B (i : K) := {j // b j = i}
  have ha (i : K) : Fintype.card (A i) ≤ r :=
    (Fintype.card_subtype_le (fun j => a j = i)).trans hr
  have hb (i : K) : Fintype.card (B i) ≤ r :=
    (Fintype.card_subtype_le (fun j => b j = i)).trans hr
  rw [sum_boole,← Fintype.card_subtype,Fintype.card_congr (fiberMatches a b),
    Fintype.card_pi,Nat.cast_prod]
  calc
    _ = ∑ u : K → G, ∏ i, (Q.p (u i) : ℂ) * Q.z (u i)^Fintype.card (A i) *
          conj (Q.z (u i))^Fintype.card (B i) := by
      refine sum_congr rfl fun u _ => ?_
      rw [prod_group a (Q.draw u),prod_group b (Q.draw u)]
      simp only [density,draw,Complex.ofReal_prod,map_prod,map_pow,prod_mul_distrib,A,B]
    _ = _ := by
      rw [← Fintype.prod_sum (fun i g => (Q.p g : ℂ) * Q.z g ^ Fintype.card (A i) *
        conj (Q.z g) ^ Fintype.card (B i))]
      exact prod_congr rfl fun i _ => (Q.moment _ _ (ha i) (hb i)).trans
        (equiv_count (A i) (B i)).symm

end Quad
end Werner.Matching
