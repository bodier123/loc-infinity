module

public import Solution.Matching.SpectrumBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-free bound for the matched moment

The cost per leg is a rising factorial, times an arbitrarily small
exponential loss on the product bound.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix

namespace Werner.Matching.Quad

variable {G K : Type} [Fintype G] [Fintype K] [DecidableEq K]
  {r k : ℕ} (Q : Quad r G)

theorem moment_bound {δ W : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hw : 0 ≤ W)
    {T : (Fin k → K) → ℂ} (hT : Bound T W) :
    Q.mean T ≤ rising (δ^2)⁻¹ r ^ k * ((1+δ)^k * (W+k*δ*sizeSq T))^r := by
  induction k generalizing W with
  | zero =>
    rw [mean_zero]
    simp only [pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul]
    refine pow_le_pow_left₀ (Complex.normSq_nonneg _) ?_ _
    simpa [ev,pureTest,dotProduct] using hT (fun _ _ => 0)
  | succ k ih =>
    obtain ⟨U,s,hs,ht,hsp⟩ := spectral (unfoldLeg T)
    rw [unfoldLeg_size] at ht
    let d := (δ^2)⁻¹
    let R := sizeSq T
    let M := (1+δ)*(W+(k+1)*δ*R)
    let w (i : K) := charge δ W R (s i)
    let c (i : K) := w i + k*δ*s i
    have hr : 0 ≤ R := sizeSq_nonneg _
    have hM : 0 ≤ M := by unfold M; positivity
    have hW (i : K) : 0 ≤ w i := charge_nonneg hd hw (hs i)
    have hc (i) : 0 ≤ c i :=
      add_nonneg (hW i) (mul_nonneg (by positivity) (hs i))
    have hd0 : 0 < d := by unfold d; positivity
    have hsum : ∑ i, c i ≤ d * M := charge_total hd hd' hw (Nat.cast_nonneg k) hs ht
    have hmax (i) : c i ≤ M := charge_le hd hd' hw hr (Nat.cast_nonneg k)
      ((single_le_sum (f:=s) (fun j _ => hs j) (mem_univ i)).trans_eq ht)
    let E := rising d r ^ k * ((1+δ)^k)^r
    have he : 0 ≤ E := mul_nonneg (pow_nonneg (rising_pos hd0 _).le _) (by positivity)
    have step (u : K → G) :
        Q.mean (unfoldLeg T *ᵥ U.val *ᵥ Q.draw u) ≤ E * Q.quad c u ^ r := by
      have h := hT.rotated_contract hd hsp (Q.draw u)
      refine (ih (Q.quad_nonneg hW u) h).trans_eq ?_
      have eq : Q.quad w u + k*δ*sizeSq (unfoldLeg T *ᵥ U.val *ᵥ Q.draw u) =
          Q.quad c u := by
        rw [hsp]
        simp only [quad,c,add_mul,mul_assoc,mul_sum,sum_add_distrib]
      rw [eq,mul_pow,← mul_assoc]
    rw [Q.mean_succ T U]
    calc
      _ ≤ E * ∑ u, Q.density u * Q.quad c u ^ r := by
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        rw [mul_left_comm E]
        exact mul_le_mul_of_nonneg_left (step u) (Q.density_nonneg u)
      _ ≤ E * (rising d r * M ^ r) :=
        mul_le_mul_of_nonneg_left (Q.quad_moment hc hd0 hM hmax hsum r le_rfl) he
      _ = _ := by
        simp only [E,d,M,R,Nat.cast_succ,pow_succ,mul_pow]
        ring

end Werner.Matching.Quad
