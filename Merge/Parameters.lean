module

public import Merge.State

@[expose] public section
/-! Scalar reconciliation with NPT Werner states and collective Bell
tests, pp. 1 and 10. This does not prove the analytic realignment or
dimension-transfer theorems. -/
noncomputable section
namespace Werner.Merge.Archive

def negSwap (d t : ℝ) := (d*t-1)/(d-t)
def coeff (d p : ℝ) := (1+d*p)/(d+p)
def topT : ℝ := 682929845/4008096593
def topP : ℝ := 682896593/4008129845

theorem endpoint :
    negSwap 100000 topT = topP ∧ topT > topP ∧ topP > 17037/100000 ∧ topP < 1 := by
  norm_num [negSwap,topT,topP]

theorem conversion {d p : ℝ} (hd : 2 ≤ d) (hp : 0 < p) (hu : p < 1) :
    negSwap d (coeff d p) = p ∧ p ≤ coeff d p ∧ coeff d p < 1 := by
  have pos : 0 < d+p := by linarith
  have low : p ≤ coeff d p := by
    rw [coeff,le_div_iff₀ pos]
    nlinarith
  have hi : coeff d p < 1 := by
    rw [coeff,div_lt_iff₀ pos]
    nlinarith
  refine ⟨?_,low,hi⟩
  have t : 0 < d-coeff d p := by linarith
  rw [negSwap,div_eq_iff t.ne',coeff]
  field_simp
  ring

/-- Scalar coverage of the two transfers in the note. Whether the
certificates transfer is an independent, analytic statement. -/
theorem interval {d t : ℝ} (hd : 2 ≤ d) (lo : 1/d < t) (hi : t ≤ 17037/100000) :
    0 < negSwap d t ∧ t ≤ (if d ≤ 100000 then topT else coeff d topP) := by
  obtain ⟨_,l,k,u⟩ := endpoint
  have pos : 0 < d := by linarith
  have ne : 0 < topP := by linarith
  constructor
  · rw [div_lt_iff₀ pos] at lo
    exact div_pos (by nlinarith) (by linarith)
  split
  · linarith
  · exact hi.trans (k.le.trans (conversion hd ne u).2.1)

theorem candidate_parameters :
    negSwap 8 (3/23) = 1/181 ∧ coeff 8 (1/181) = 3/23 ∧
    1/8 < (3/23:ℝ) ∧ (3/23:ℝ) ≤ 17037/100000 ∧
    candidate = ((1/(8*(8-3/23)) : ℝ) • ((1 : PairMatrix) - (3/23:ℝ) • flipOp)) := by
  refine ⟨by norm_num [negSwap],by norm_num [coeff],by norm_num,by norm_num,?_⟩
  rw [candidate_eq,family,smul_sub,smul_smul]
  norm_num

end Werner.Merge.Archive
