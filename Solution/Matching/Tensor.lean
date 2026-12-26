module

public import Solution.Matching.Linear
import Mathlib.Tactic.Ring

/-!
# Testing a tensor on products

The parameter in `Bound` is a squared norm. Contracting the first leg
with a test vector reduces the order by one. The exact Gaussian moment
is unchanged by an arbitrary change of orthonormal basis in this leg.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix

namespace Werner.Matching

theorem sum_cons {E M : Type} [Fintype E] [AddCommMonoid M] {k : ℕ}
    (f : (Fin (k+1) → E) → M) :
    (∑ x, f x) = ∑ e, ∑ y : Fin k → E, f (Fin.cons e y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => E)).sum_comp f,Fintype.sum_prod_type]
  rfl

variable {K G : Type} [Fintype K] [Fintype G] {k r : ℕ}

def pureTest (h : Fin k → K → ℂ) (a : Fin k → K) := ∏ i, h i (a i)

def ev (T : (Fin k → K) → ℂ) (h : Fin k → K → ℂ) := T ⬝ᵥ pureTest h

def Bound (T : (Fin k → K) → ℂ) (W : ℝ) : Prop :=
  ∀ h, Complex.normSq (ev T h) ≤ W * ∏ i, sizeSq (h i)

theorem pure_size (h : Fin k → K → ℂ) :
    sizeSq (pureTest h) = ∏ i, sizeSq (h i) := by
  simp only [sizeSq,pureTest,map_prod,Fintype.prod_sum]

theorem trivial_bound (T : (Fin k → K) → ℂ) : Bound T (sizeSq T) := by
  intro h
  rw [← pure_size]
  exact sizeSq_dot_le T _

theorem ev_add (T S : (Fin k → K) → ℂ) (h : Fin k → K → ℂ) :
    ev (T+S) h = ev T h + ev S h := add_dotProduct _ _ _

def unfoldLeg (T : (Fin (k+1) → K) → ℂ) : Matrix (Fin k → K) K ℂ :=
  Matrix.of fun a i => T (Fin.cons i a)

theorem unfoldLeg_size (T : (Fin (k+1) → K) → ℂ) :
    (∑ a, sizeSq (unfoldLeg T a)) = sizeSq T := by
  unfold sizeSq
  rw [sum_comm,sum_cons (fun x => Complex.normSq (T x))]
  rfl

theorem ev_cons (T : (Fin (k+1) → K) → ℂ) (v : K → ℂ) (h : Fin k → K → ℂ) :
    ev T (Fin.cons v h) = ev (unfoldLeg T *ᵥ v) h := by
  unfold ev
  rw [dotProduct,sum_cons]
  simp only [pureTest,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,dotProduct,
    Matrix.mulVec,unfoldLeg,Matrix.of_apply,sum_mul,mul_assoc]
  rw [sum_comm]

theorem ev_cons' (T : (Fin (k+1) → K) → ℂ) (v : K → ℂ) (h : Fin k → K → ℂ) :
    ev T (Fin.cons v h) = (pureTest h ᵥ* unfoldLeg T) ⬝ᵥ v := by
  rw [ev_cons,ev,dotProduct_comm,← dotProduct_mulVec]

theorem Bound.contract {T : (Fin (k+1) → K) → ℂ} {W : ℝ} (hT : Bound T W)
    (v : K → ℂ) : Bound (unfoldLeg T *ᵥ v) (W * sizeSq v) := by
  intro h
  simpa only [ev_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using
    hT (Fin.cons v h)

namespace Quad
variable (Q : Quad r G)

def weight (u : Fin k → K → G) := ∏ i, Q.density (u i)

theorem weight_nonneg (u : Fin k → K → G) : 0 ≤ Q.weight u :=
  prod_nonneg fun _ _ => Q.density_nonneg _

variable [DecidableEq K]

def mean (T : (Fin k → K) → ℂ) :=
  ∑ u, Q.weight u * Complex.normSq (ev T (Q.draw ∘ u))^r

theorem mean_zero (T : (Fin 0 → K) → ℂ) : Q.mean T = Complex.normSq (T default)^r := by
  simp [mean,weight,ev,dotProduct,pureTest]

theorem mean_succ (T : (Fin (k+1) → K) → ℂ) (U : unitaryGroup K ℂ) :
    Q.mean T = ∑ u, Q.density u * Q.mean (unfoldLeg T *ᵥ U.val *ᵥ Q.draw u) := by
  have cons (u : K → G) (x : Fin k → K → G) :
      Q.draw ∘ Fin.cons u x = (Fin.cons (Q.draw u) (Q.draw ∘ x) : Fin (k+1) → K → ℂ) := by
    funext j
    cases j using Fin.cases <;> simp
  have wt (u : K → G) (x : Fin k → K → G) :
      Q.weight (Fin.cons u x) = Q.density u * Q.weight x := by
    simp only [weight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [mean,sum_cons]
  simp only [cons,wt,ev_cons',mean,mul_sum,mul_assoc]
  rw [sum_comm,sum_comm (f:=fun u x => Q.density u * (Q.weight x *
    Complex.normSq (ev (unfoldLeg T *ᵥ U.val *ᵥ Q.draw u) (Q.draw ∘ x))^r))]
  refine sum_congr rfl fun x _ => ?_
  simp only [← ev_cons,ev_cons',mul_left_comm (Q.density _ ) (Q.weight x),← mul_sum,
    Q.rotated _ U]

end Quad
end Werner.Matching
