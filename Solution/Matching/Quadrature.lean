module

public import Solution.Matching.Radial
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite complex Gaussian moments

Combine the radial quadrature with roots of unity. All expectations
in the matching estimate can now be taken over finite probability laws.
-/
@[expose] public noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

namespace Werner.Matching

structure Quad (r : ℕ) (G : Type) [Fintype G] where
  p : G → ℝ
  z : G → ℂ
  prob : Prob p
  moment : ∀ a b : ℕ, a ≤ r → b ≤ r →
    ∑ i, (p i : ℂ) * z i ^ a * conj (z i) ^ b = if a = b then (a.factorial : ℂ) else 0

namespace Quad

variable {r : ℕ}

private theorem phase {ζ : ℂ} (h : IsPrimitiveRoot ζ (r+1)) (a b : ℕ)
    (ha : a ≤ r) (hb : b ≤ r) :
    ∑ i : Fin (r+1), (ζ ^ i.val) ^ a * conj (ζ ^ i.val) ^ b =
      if a = b then ((r+1:ℕ) : ℂ) else 0 := by
  have hz := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (Nat.succ_ne_zero _)
  have he : ζ^b * conj ζ ^ b = 1 := by
    rw [← mul_pow,Complex.mul_conj',hz,Complex.ofReal_one,one_pow,one_pow]
  have term (i : ℕ) : (ζ ^ i) ^ a * conj (ζ ^ i) ^ b = (ζ^a * conj ζ^b)^i := by
    rw [map_pow,mul_pow,pow_right_comm ζ,pow_right_comm (conj ζ)]
  simp only [term]
  by_cases eq : a = b
  · simp [eq,he]
  · rw [if_neg eq,Fin.sum_univ_eq_sum_range (fun i => (ζ^a * conj ζ^b)^i)]
    have hne : ζ^a * conj ζ^b ≠ 1 := by
      intro e
      have hn : conj ζ ^ b ≠ 0 := right_ne_zero_of_mul_eq_one he
      exact eq (h.pow_inj (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb)
        (mul_right_cancel₀ hn (e.trans he.symm)))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,mul_pow,pow_right_comm ζ,pow_right_comm (conj ζ),
      ← map_pow,h.pow_eq_one,map_one,one_pow,one_pow,one_mul,sub_self]

theorem exists_quad (r : ℕ) : Nonempty (Quad r (Fin (r+1) × Fin (r+1))) := by
  obtain ⟨p,t,hp,ht,hm⟩ := Radial.exists_law r
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(r+1:ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (r+1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
  let d : ℝ := (r+1:ℕ)
  have hd : d ≠ 0 := by unfold d; positivity
  refine ⟨⟨fun i => p i.1 / d,fun i => (Real.sqrt (t i.1) : ℂ) * ζ ^ i.2.val,
    ⟨fun i => div_nonneg (hp.1 _) (by unfold d; positivity),?_⟩,
    fun a b ha hb => ?_⟩⟩
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (∑ i, d * (p i / d)) = 1
    simp only [mul_div_cancel₀ _ hd,hp.2]
  · rw [Fintype.sum_prod_type]
    have term (i j : Fin (r+1)) :
        ((p i / d : ℝ) : ℂ) * ((Real.sqrt (t i) : ℂ) * ζ ^ j.val)^a *
          conj ((Real.sqrt (t i) : ℂ) * ζ ^ j.val)^b =
        ((p i / d : ℝ) : ℂ) * ((Real.sqrt (t i) : ℂ)^a * (Real.sqrt (t i) : ℂ)^b) *
          ((ζ ^ j.val)^a * conj (ζ ^ j.val)^b) := by
      rw [map_mul,Complex.conj_ofReal,mul_pow,mul_pow]
      ring
    simp only [term,← mul_sum,phase hz a b ha hb]
    by_cases e : a = b
    · subst b
      rw [if_pos rfl,if_pos rfl]
      have unit : ((r+1:ℕ) : ℂ) = (d : ℂ) := by simp [d]
      calc
        _ = ∑ i, ((p i * t i ^ a : ℝ):ℂ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_pow,← sq,← Complex.ofReal_pow,Real.sq_sqrt (ht i),unit]
          push_cast
          have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
          field_simp
        _ = _ := by rw [← Complex.ofReal_sum,hm a ha,Complex.ofReal_natCast]
    · simp [e]

variable {G K : Type} [Fintype G] [Fintype K] (Q : Quad r G)

def density (u : K → G) := ∏ i, Q.p (u i)

def draw (u : K → G) (i : K) := Q.z (u i)

theorem radial (a : ℕ) (ha : a ≤ r) :
    ∑ i, Q.p i * (Complex.normSq (Q.z i)) ^ a = (a.factorial : ℝ) := by
  apply Complex.ofReal_injective
  have h := Q.moment a a ha ha
  rw [if_pos rfl] at h
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj,mul_pow,← mul_assoc,Complex.ofReal_natCast,h]

theorem density_nonneg (u : K → G) : 0 ≤ Q.density u :=
  prod_nonneg fun _ _ => Q.prob.1 _

theorem density_total [DecidableEq K] : ∑ u : K → G, Q.density u = 1 := by
  simp only [density,← Fintype.prod_sum (fun _ : K => Q.p),Q.prob.2,prod_const_one]

end Quad
end Werner.Matching
