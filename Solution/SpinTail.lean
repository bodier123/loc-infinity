module

public import Solution.SpinEnergy

/-!
# A bound for all orders above a cutoff simultaneously

Use a scaled Euclidean norm of multiaffine coefficients. The geometric
constant for the top tenth is strictly below one at spin strength 21/100.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin.Energy

variable {I : Type} [Fintype I] [DecidableEq I]

def coeffSq (c : Letters I → ℝ) := ∑ x, c x ^ 2 / 4 ^ order x

def tail (m : ℕ) (R : Mat (Reg I)) (x : Letters I) : ℝ :=
  if m ≤ order x then (21/100) ^ order x * (R * W x).trace.re else 0

omit [DecidableEq I] in
private theorem factor_cost (m k : ℕ) (c : ℝ) :
    (if m ≤ k then (21/100)^k * c / Real.sqrt (2^k) else 0)^2 ≤
      (441/5000)^m * (c^2/4^k) := by
  split
  next h =>
    rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,pow_right_comm]
    have e : ((21/100:ℝ)^2)^k*c^2/2^k = (441/5000)^k * (c^2/4^k) := by
      rw [show ((21/100:ℝ)^2) = 441/5000 * 2/4 by norm_num,div_pow,mul_pow]
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  next => rw [zero_pow (by decide : 2 ≠ 0)]; positivity

theorem tail_sq {R : Mat (Reg I)} (hR : R.PosSemidef) (e : R.trace = 1)
    (m : ℕ) (c : Letters I → ℝ) :
    (∑ x, tail m R x * c x)^2 ≤ 5^Fintype.card I * ((441/5000)^m * coeffSq c) := by
  let f (x : Letters I) := Real.sqrt (2 ^ order x) * (R * W x).trace.re
  let g (x : Letters I) :=
    if m ≤ order x then (21/100) ^ order x * c x / Real.sqrt (2 ^ order x) else 0
  have hf : ∑ x, f x ^ 2 ≤ 5^Fintype.card I := by
    have p (x : Letters I) : 0 ≤ (2:ℝ)^order x := by positivity
    simpa only [f,mul_pow,Real.sq_sqrt (p _)] using weighted hR e
  have hg : ∑ x, g x ^ 2 ≤ (441/5000)^m * coeffSq c := by
    rw [coeffSq,Finset.mul_sum]
    exact sum_le_sum fun x _ => factor_cost m (order x) (c x)
  have h (x : Letters I) : tail m R x * c x = f x * g x := by
    unfold tail f g
    split
    · have p : 0 < Real.sqrt (2 ^ order x) := by positivity
      field_simp
    · simp
  simp only [h]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans <|
    mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Squared decay per ten registers. -/
def rate : ℝ := (80/9)^10 * (441/5000)^9

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_lt : rate < 1 := by norm_num [rate]

theorem tail_scaled {R : Mat (Reg I)} (hR : R.PosSemidef) (e : R.trace = 1)
    (c : Letters I → ℝ) {m : ℕ} (hm : Fintype.card I = 10*m) {B : ℝ}
    (hb : coeffSq c ≤ (16/9) ^ Fintype.card I * B ^ 2) :
    (∑ x, tail (9*m) R x * c x)^2 ≤ rate ^ m * B ^ 2 := by
  refine (tail_sq hR e (9*m) c).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity : (0:ℝ) ≤ 5^Fintype.card I)).trans_eq ?_
  rw [hm,rate,show (80/9:ℝ) = 5*(16/9) by norm_num]
  simp only [pow_mul,mul_pow]
  ring

end Werner.Spin.Energy
