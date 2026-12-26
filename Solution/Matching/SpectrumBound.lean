module

public import Solution.Matching.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound uniform in the number of labels

In the singular basis split the test vector at a relative threshold δ².
In large directions use the product bound, and in small directions the
sum of the squared coefficients. Charge kδ times the latter quantity
as a reserve for the k legs remaining. The resulting diagonal quadratic
form has both largest coefficient and trace under control.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix

namespace Werner.Matching

def charge (δ W R s : ℝ) := if δ^2*R < s then (1+δ)*W else (1+δ⁻¹)*s

theorem charge_nonneg {δ W R s : ℝ} (hd : 0 < δ) (hw : 0 ≤ W) (hs : 0 ≤ s) :
    0 ≤ charge δ W R s := by
  unfold charge
  split <;> positivity

private theorem small_value {δ W R k : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 ≤ W) (hr : 0 ≤ R) (hk : 0 ≤ k) :
    (1+δ⁻¹+k*δ)*(δ^2*R) ≤ (1+δ)*(W+(k+1)*δ*R) := by
  have h : δ^2 ≤ 1+δ := by nlinarith
  have e : (1+δ⁻¹+k*δ)*(δ^2*R) = (1+δ)*δ*R + k*δ*R*δ^2 := by
    have e := inv_mul_cancel₀ hd.ne'
    calc
      _ = δ^2*R + (δ⁻¹*δ)*δ*R + k*δ*R*δ^2 := by ring
      _ = _ := by rw [e]; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ k*δ*R by positivity),
    show 0 ≤ (1+δ)*W by positivity]

theorem charge_le {δ W R k s : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 ≤ W) (hr : 0 ≤ R) (hk : 0 ≤ k) (hs : s ≤ R) :
    charge δ W R s + k*δ*s ≤ (1+δ)*(W+(k+1)*δ*R) := by
  unfold charge
  split
  · linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ k*δ by positivity),
      show 0 ≤ k*δ^2*R by positivity,show 0 ≤ δ^2*R by positivity,
      show 0 ≤ δ*R by positivity]
  next h =>
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)).trans
      (small_value hd hd' hw hr hk)

variable {K : Type} [Fintype K]

theorem charge_total {δ W R k : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 ≤ W) (hk : 0 ≤ k) {s : K → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∑ i, s i = R) :
    ∑ i, (charge δ W R (s i) + k*δ*s i) ≤ (δ^2)⁻¹ * ((1+δ)*(W+(k+1)*δ*R)) := by
  have hr : 0 ≤ R := ht ▸ sum_nonneg (fun i _ => hs i)
  have hle (i) : s i ≤ R :=
    (single_le_sum (f:=s) (fun j _ => hs j) (mem_univ i)).trans_eq ht
  rcases hr.eq_or_lt with he|he
  · have hh (i) : s i = 0 := le_antisymm ((hle i).trans_eq he.symm) (hs i)
    simp only [hh,← he,charge,mul_zero,lt_self_iff_false,if_false,add_zero,sum_const_zero]
    positivity
  let M := (1+δ)*(W+(k+1)*δ*R)
  have hm : 0 ≤ M := by unfold M; positivity
  have unit (i) : (charge δ W R (s i) + k*δ*s i)*(δ^2*R) ≤ M*s i := by
    by_cases h : δ^2*R < s i
    · exact mul_le_mul (charge_le hd hd' hw hr hk (hle i)) h.le (by positivity) hm
    · simp only [charge,h,if_false,← add_mul]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (small_value hd hd' hw hr hk) (hs i)
  have sum := sum_le_sum (s:=univ) fun i _ => unit i
  rw [← sum_mul,← mul_sum,ht] at sum
  apply le_of_mul_le_mul_right _ (show 0 < δ^2*R by positivity)
  refine sum.trans_eq ?_
  rw [mul_comm ((δ^2)⁻¹),mul_assoc M,← mul_assoc ((δ^2)⁻¹),
    inv_mul_cancel₀ (by positivity : δ^2 ≠ 0),one_mul]

variable [DecidableEq K] {k : ℕ}

theorem Bound.rotated_contract {T : (Fin (k+1) → K) → ℂ} {W δ : ℝ} (hT : Bound T W)
    (hd : 0 < δ) {U : unitaryGroup K ℂ} {s : K → ℝ}
    (hsp : ∀ v, sizeSq (unfoldLeg T *ᵥ U.val *ᵥ v) =
      ∑ i, s i * Complex.normSq (v i)) (v : K → ℂ) :
    Bound (unfoldLeg T *ᵥ U.val *ᵥ v)
      (∑ i, charge δ W (sizeSq T) (s i) * Complex.normSq (v i)) := by
  let hi (i : K) := if δ^2 * sizeSq T < s i then v i else 0
  let lo (i : K) := if δ^2 * sizeSq T < s i then 0 else v i
  have split : v = hi + lo := by
    ext i
    simp only [Pi.add_apply,hi,lo]
    split <;> simp
  have eq : (∑ i, charge δ W (sizeSq T) (s i) * Complex.normSq (v i)) =
      (1+δ)*(W * sizeSq (U.val *ᵥ hi)) +
      (1+δ⁻¹)*sizeSq (unfoldLeg T *ᵥ U.val *ᵥ lo) := by
    rw [rotate_size,hsp,show sizeSq hi = ∑ i, Complex.normSq (hi i) from rfl]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      unfold hi lo charge
      split <;> simp [mul_assoc]
  intro h
  rw [eq,split,mulVec_add,mulVec_add,ev_add,add_mul,mul_assoc,mul_assoc (1+δ⁻¹)]
  exact (modulus_add_le hd _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hT.contract _ h) (by positivity))
      (mul_le_mul_of_nonneg_left (trivial_bound _ h) (by positivity)))

end Werner.Matching
