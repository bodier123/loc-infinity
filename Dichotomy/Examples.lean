module

public import Dichotomy.Controls

@[expose] public section
noncomputable section
open Real Finset Topology Filter
namespace Dichotomy.Controls

def harmonic (m : ℕ) : ℝ := ∑ j ∈ range m, 1/((j:ℝ)+1)

/-- The elementary bound on the Haar prediction cost. -/
theorem harmonic_bound (n : ℕ) : harmonic (n+1) ≤ 1 + log ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [harmonic]
  | succ n ih =>
    have diff : 1/((n:ℝ)+1+1) ≤ log ((n:ℝ)+1+1) - log ((n:ℝ)+1) := by
      have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)/(n+1+1))
      rw [log_div (by positivity) (by positivity)] at h
      have eq : ((n:ℝ)+1)/(n+1+1) + 1/(n+1+1) = 1 := by
        rw [← add_div,div_self (by positivity)]
      linarith
    rw [harmonic,sum_range_succ,Nat.cast_add,Nat.cast_one]
    unfold harmonic at ih
    linarith

theorem log2_tight : log 2 < 6932/10000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤6932/10000) 7)
  norm_num [sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 4096 in
theorem qubit_gap_1224 : ceiling 2 1224 < Q 2 (182/181) 1224 := by
  have h : (8496:ℝ)/10 < Q 2 (182/181) 1224 := by
    unfold Q
    norm_num
  refine lt_trans ?_ h
  unfold ceiling
  norm_num
  linarith [log2_tight]

theorem qubit_1224 (A : Average 2 (182/181) 1224) :
    ∃ b, ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) :=
  witness A qubit_gap_1224
end Dichotomy.Controls
