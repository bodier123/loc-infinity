module

public import Solution.Matching.Reflection
public import Solution.Matching.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Projection of a complex test vector on a real frame

The first moment determines all entries of the average projection.
A test vector has two real components, so its real Gram matrix has
squared length at least half the square of its trace.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators ComplexConjugate

namespace Werner.Spin.Detector
open Limit (Point Triple)
open Werner.Matching (sizeSq sizeSq_nonneg)

abbrev TestVec := Axis → ℂ
def amp (u : Point) (v : TestVec) : ℂ := ∑ i, (u i:ℂ) * v i
def projected (p : Frame) (v : TestVec) := ∑ l, Complex.normSq (amp (p l) v)

theorem projected_nonneg (p : Frame) (v : TestVec) : 0 ≤ projected p v :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem projected_sign {p q : Frame} (h : ∀ l, q l = p l ∨ q l = -p l) (v : TestVec) :
    projected q v = projected p v := by
  refine sum_congr rfl fun l _ => ?_
  rcases h l with e | e
  · rw [e]
  · simp only [e,amp,Pi.neg_apply,Complex.ofReal_neg,neg_mul,sum_neg_distrib,Complex.normSq_neg]

theorem amp_coord (i : Axis) (v : TestVec) : amp (coord i) v = v i := by
  simp [amp,coord,Pi.single_apply,apply_ite]

theorem amp_single (u : Point) (i : Axis) : amp u (Pi.single i 1) = (u i:ℂ) := by
  simp [amp,Pi.single_apply]

theorem amp_add (u : Point) (v w : TestVec) : amp u (v+w) = amp u v + amp u w := by
  simp only [amp,Pi.add_apply,mul_add,sum_add_distrib]

theorem amp_smul (t : ℝ) (u : Point) (v : TestVec) : amp (t • u) v = (t:ℂ) * amp u v := by
  simp only [amp,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,Finset.mul_sum]

theorem amp_add_left (u w : Point) (v : TestVec) : amp (u+w) v = amp u v + amp w v := by
  simp only [amp,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

def cross (v : TestVec) (i j : Axis) := (v i).re * (v j).re + (v i).im * (v j).im

theorem cross_diag (v : TestVec) (i : Axis) : cross v i i = Complex.normSq (v i) := by
  simp [cross,Complex.normSq_apply]

def frob (v : TestVec) := ∑ i, ∑ j, cross v i j ^ 2

theorem frob_lower (v : TestVec) : sizeSq v ^ 2 / 2 ≤ frob v := by
  let a := ∑ i, (v i).re^2
  let b := ∑ i, (v i).im^2
  let c := ∑ i, (v i).re*(v i).im
  have ht : sizeSq v = a+b := by simp only [a,b,sizeSq,Complex.normSq_apply,sq,sum_add_distrib]
  have hf : frob v = a^2 + b^2 + 2*c^2 := by
    simp only [a,b,c,frob,cross,sq,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ht,hf]
  nlinarith [sq_nonneg (a-b),sq_nonneg c]

variable {Z : Type} [Fintype Z] {p : Z → Frame}

def Isotropic (p : Z → Frame) : Prop :=
  ∀ i j, (𝔼 z, ∑ l, p z l i * p z l j) = if i = j then 3/5 else 0

private def unit (i : Axis) : TestVec := Pi.single i 1

private theorem unit_pair (i j : Axis) :
    sizeSq (unit i + unit j) - sizeSq (unit i) - sizeSq (unit j) =
      if i = j then 2 else 0 := by
  simp only [sizeSq,← sum_sub_distrib,Pi.add_apply,Complex.normSq_add]
  have e (a : Axis) (ha : a ≠ i) : unit i a = 0 := Pi.single_eq_of_ne ha _
  rw [sum_eq_single i]
  · by_cases h : i = j <;> simp [unit,h]
    norm_num
  · intro a _ ha
    simp [e a ha]
  · simp

theorem isotropic (h : ∀ v, (𝔼 z, projected (p z) v) = 3/5 * sizeSq v) : Isotropic p := by
  intro i j
  have e (z : Z) : projected (p z) (unit i + unit j) - projected (p z) (unit i) -
      projected (p z) (unit j) = 2 * ∑ l, p z l i * p z l j := by
    simp only [projected,amp_add,unit,amp_single,← Complex.ofReal_add,Complex.normSq_ofReal,
      ← sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have a := congrArg (fun f : Z → ℝ => 𝔼 z, f z) (funext e)
  simp only [expect_sub_distrib,h,← mul_expect,← mul_sub,unit_pair] at a
  split
  next he => rw [if_pos he] at a; linarith
  next he => rw [if_neg he] at a; linarith

end Werner.Spin.Detector
