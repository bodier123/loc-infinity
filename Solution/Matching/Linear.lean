module

public import Solution.Matching.Spectral
import Mathlib.Tactic.Ring

/-!
# Exact pairing of two powered linear forms

The formula also justifies changing to a singular vector basis in an
individual leg of a tensor.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace Werner.Matching

variable {D K G : Type} [Fintype D] [Fintype K] [Fintype G]

def wordProd {D J : Type} [Fintype J] (a : D → ℂ) (s : J → D) := ∏ i, a (s i)

theorem sum_pow_word (A B : D → ℂ) (r : ℕ) :
    (∑ x, A x * B x)^r = ∑ s : Fin r → D, wordProd A s * wordProd B s := by
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,wordProd] using
    Fintype.prod_sum (fun _ : Fin r => fun x => A x * B x)

theorem cross_sum (p : G → ℝ) (A B : D → ℂ) (f : G → D → ℂ) :
    (∑ g, (p g:ℂ) * (∑ a, A a * f g a) * conj (∑ b, B b * f g b)) =
    ∑ b, ∑ a, (A a * conj (B b)) * ∑ g, (p g:ℂ) * f g a * conj (f g b) := by
  calc
    _ = ∑ g, ∑ b, ∑ a, (A a * conj (B b)) * ((p g:ℂ) * f g a * conj (f g b)) := by
      refine sum_congr rfl fun g _ => ?_
      rw [map_sum,mul_sum]
      simp only [map_mul,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [mul_sum]

namespace Quad
variable {r : ℕ} (Q : Quad r G) [DecidableEq K]

theorem linear_cross (v w : K → ℂ) :
    (∑ u, (Q.density u:ℂ) * (v ⬝ᵥ Q.draw u)^r * conj ((w ⬝ᵥ Q.draw u)^r)) =
      (r.factorial : ℂ) * (v ⬝ᵥ star w)^r := by
  simp only [dotProduct,sum_pow_word]
  rw [cross_sum Q.density _ _ (fun u s => wordProd (Q.draw u) s)]
  let J := Fin r
  have eq (b : J → K) :
      (∑ a : J → K, (wordProd v a * conj (wordProd w b)) *
        ∑ u : K → G, (Q.density u:ℂ) * wordProd (Q.draw u) a * conj (wordProd (Q.draw u) b))
        = (r.factorial:ℂ) * (wordProd v b * wordProd (star w) b) := by
    simp only [wordProd,Q.wick (J:=J) (by simp [J]),mul_sum]
    rw [sum_comm]
    have h (σ : Equiv.Perm J) :
        (∑ a : J → K, ((∏ j, v (a j)) * conj (∏ j, w (b j))) *
          (if ∀ j, a j = b (σ j) then (1:ℂ) else 0)) =
            (∏ j, v (b j)) * ∏ j, star w (b j) := by
      simp only [show ∀ a : J → K, (∀ j, a j = b (σ j)) ↔ a = b ∘ σ from
        fun _ => funext_iff.symm,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',map_prod,
        Pi.star_apply,Complex.star_def]
      rw [← Equiv.prod_comp σ (fun j => v (b j))]
      rfl
    refine Eq.trans (b := ∑ _ : Equiv.Perm J,
      (∏ j, v (b j)) * ∏ j, star w (b j)) (sum_congr rfl fun σ _ => by
        refine Eq.trans ?_ (h σ)
        exact sum_congr rfl fun a _ => congrArg (_ * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))) ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,J,Fintype.card_fin]
  rw [mul_sum]
  exact sum_congr rfl fun b _ => eq b

theorem linear (v : K → ℂ) :
    (∑ u, Q.density u * Complex.normSq (v ⬝ᵥ Q.draw u)^r) =
      r.factorial * sizeSq v ^ r := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,sizeSq_dot,
    dotProduct_comm,← Q.linear_cross]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,map_pow,← mul_assoc,
    ← Complex.mul_conj,mul_pow]

theorem rotated (v : K → ℂ) (U : unitaryGroup K ℂ) :
    (∑ u, Q.density u * Complex.normSq (v ⬝ᵥ Q.draw u)^r) =
     ∑ u, Q.density u * Complex.normSq (v ⬝ᵥ U.val *ᵥ Q.draw u)^r := by
  simp only [dotProduct_mulVec,Q.linear,vec_rotate_size]

end Quad
end Werner.Matching
