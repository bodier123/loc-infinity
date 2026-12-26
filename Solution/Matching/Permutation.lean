module

public import Solution.Matching.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First and second coordinate averages under a random permutation
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Werner.Matching (sizeSq)

abbrev Order := Equiv.Perm Axis

theorem avg_axis (f : Axis → ℝ) (a : Axis) :
    (𝔼 π : Order, f (π a)) = (∑ i, f i) / 5 := by
  have e (b : Axis) : (𝔼 π : Order, f (π b)) = 𝔼 π : Order, f (π a) := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun π => ?_
    change f (π b) = f (π (Equiv.swap a b a))
    rw [Equiv.swap_apply_left]
  have q : (∑ b : Axis, 𝔼 π : Order, f (π b)) = ∑ i, f i := by
    rw [← expect_sum_comm]
    simp only [Equiv.sum_comp,Fintype.expect_const]
  simp only [e,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at q
  linarith

theorem avg_two (f : Axis → Axis → ℝ) {a b : Axis} (h : a ≠ b) :
    (𝔼 π : Order, f (π a) (π b)) = ((∑ i, ∑ j, f i j) - ∑ i, f i i) / 20 := by
  let e (i : Axis) := 𝔼 π : Order, f (π a) (π i)
  have ei (i : Axis) : e i = (if i = a then e a - e b else 0) + e b := by
    by_cases hi : i = a
    · simp [hi]
    rw [if_neg hi,zero_add]
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap b i)) _ _ fun π => ?_
    change f (π a) (π i) = f (π (Equiv.swap b i a)) (π (Equiv.swap b i b))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h (Ne.symm hi)]
  have sum : (∑ i, e i) = (∑ i, ∑ j, f i j) / 5 := by
    unfold e
    rw [← expect_sum_comm]
    have v (π : Order) : (∑ i, f (π a) (π i)) = ∑ i, f (π a) i := Equiv.sum_comp π (f (π a))
    simp only [v,avg_axis (fun i => ∑ j, f i j)]
  have diag : e a = (∑ i, f i i) / 5 := avg_axis (fun i => f i i) a
  have ss : (∑ i, e i) = e a - e b + 5 * e b := by
    calc
      _ = ∑ i : Axis, ((if i = a then e a - e b else 0) + e b) :=
        sum_congr rfl fun i _ => ei i
      _ = _ := by simp [sum_add_distrib,Axis]
  change e b = _
  linarith

def diagSum (v : TestVec) := ∑ i, Complex.normSq (v i)^2

theorem avg_mass (v : TestVec) (a : Axis) :
    (𝔼 π : Order, Complex.normSq (v (π a))) = sizeSq v / 5 :=
  avg_axis (fun i => Complex.normSq (v i)) _

theorem avg_square (v : TestVec) (a : Axis) :
    (𝔼 π : Order, Complex.normSq (v (π a)) ^ 2) = diagSum v / 5 :=
  avg_axis (fun i => Complex.normSq (v i)^2) _

theorem avg_mixed (v : TestVec) {a b : Axis} (h : a ≠ b) :
    (𝔼 π : Order, Complex.normSq (v (π a)) * Complex.normSq (v (π b))) =
      (sizeSq v ^ 2 - diagSum v)/20 := by
  simpa only [sizeSq,diagSum,sq,Finset.sum_mul_sum] using
    avg_two (fun i j => Complex.normSq (v i) * Complex.normSq (v j)) h

theorem avg_cross (v : TestVec) {a b : Axis} (h : a ≠ b) :
    (𝔼 π : Order, cross v (π a) (π b) ^ 2) = (frob v - diagSum v)/20 := by
  simpa only [frob,diagSum,cross_diag] using avg_two (fun i j => cross v i j ^ 2) h

end Werner.Spin.Detector
