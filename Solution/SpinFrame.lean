module

public import Solution.Spin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite sign ensemble on five spin axes

The sixteen even-parity sign vectors have only two possible mutual
inner products. There is a function peaking at each label that is
orthogonal to all the spin coordinates and to constants.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin

abbrev Label := Fin 16

def signs : Label → Axis → ℤ := ![
  ![1,1,1,1,1],
  ![-1,1,1,1,-1],
  ![1,-1,1,1,-1],
  ![-1,-1,1,1,1],
  ![1,1,-1,1,-1],
  ![-1,1,-1,1,1],
  ![1,-1,-1,1,1],
  ![-1,-1,-1,1,-1],
  ![1,1,1,-1,-1],
  ![-1,1,1,-1,1],
  ![1,-1,1,-1,1],
  ![-1,-1,1,-1,-1],
  ![1,1,-1,-1,1],
  ![-1,1,-1,-1,-1],
  ![1,-1,-1,-1,-1],
  ![-1,-1,-1,-1,1]]

def dot (x y : Axis → ℝ) : ℝ := ∑ i, x i * y i

def dir (u : Label) (i : Axis) : ℝ := signs u i / Real.sqrt 5

set_option maxHeartbeats 1000000 in
theorem raw_sum : ∀ i, (∑ u, signs u i) = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem raw_pair : ∀ i j, (∑ u, signs u i * signs u j) = if i = j then 16 else 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem raw_inner : ∀ u v, (∑ i, signs u i * signs v i) ∈
    (if u = v then ({5}:Finset ℤ) else {1,-3}) := by decide +kernel

theorem dir_sum (i : Axis) : (∑ u, dir u i) = 0 := by
  simp only [dir,← sum_div,← Int.cast_sum,raw_sum,Int.cast_zero,zero_div]

theorem dir_pair (i j : Axis) :
    (∑ u, dir u i * dir u j) = if i = j then 16/5 else 0 := by
  simp only [dir,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5),
    ← sum_div,← Int.cast_mul,← Int.cast_sum,raw_pair]
  split <;> norm_num

theorem dir_inner (u v : Label) :
    dot (dir u) (dir v) = (∑ i, signs u i * signs v i : ℤ) / (5:ℝ) := by
  simp only [dot,dir,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5),
    ← sum_div,← Int.cast_mul,← Int.cast_sum]

theorem dir_self (u : Label) : dot (dir u) (dir u) = 1 := by
  have h := raw_inner u u
  simp only [if_true,mem_singleton] at h
  rw [dir_inner,h]
  norm_num

theorem dir_sq (u : Label) : (∑ i, dir u i ^ 2) = 1 := by
  simpa only [dot,sq] using dir_self u

theorem dir_diff {u v : Label} (h : u ≠ v) :
    dot (dir u) (dir v) = 1/5 ∨ dot (dir u) (dir v) = -3/5 := by
  have e := raw_inner u v
  simp only [if_neg h,mem_insert,mem_singleton] at e
  rw [dir_inner]
  rcases e with e|e <;> rw [e] <;> norm_num

def bump (u v : Label) : ℝ :=
  ((if u = v then 16 else 0) - 1 - 5 * dot (dir u) (dir v))/10

theorem bump_self (u : Label) : bump u u = 1 := by norm_num [bump,dir_self]

theorem bump_other {u v : Label} (h : u ≠ v) :
    -(1/5) ≤ bump u v ∧ bump u v ≤ 1/5 := by
  rcases dir_diff h with e|e <;> norm_num [bump,e,h]

theorem bump_sum (u : Label) : (∑ v, bump u v) = 0 := by
  have z : (∑ v, dot (dir u) (dir v)) = 0 := by
    unfold dot
    rw [sum_comm]
    simp only [← Finset.mul_sum,dir_sum,mul_zero,sum_const_zero]
  simp [bump,← sum_div,sum_sub_distrib,← Finset.mul_sum,z,Label]

theorem bump_moment (u : Label) (i : Axis) :
    (∑ v, bump u v * dir v i) = 0 := by
  have z : (∑ v, dot (dir u) (dir v) * dir v i) = dir u i * (16/5) := by
    simp only [dot,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simp [← Finset.mul_sum,dir_pair,mul_ite]
  simp only [bump,div_mul_eq_mul_div,← sum_div,sub_mul,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,if_true,dir_sum,mul_assoc,← Finset.mul_sum,z]
  ring

end Werner.Spin
