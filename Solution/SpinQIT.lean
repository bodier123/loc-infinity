module

public import Solution.SpinState
public import Merge.AllN.Dimensions

/-!
# A fixed PPT entangled candidate for the all-copy question
-/
@[expose] public noncomputable section
open Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin

def candidate : MState Joint := MState.ofMatrix (state (21/100))
  (positive (by norm_num) (by norm_num)) (normalized _)

theorem matrix : candidate.m = state (21/100) := MState.matrix_ofMatrix _ _ _

theorem candidate_ppt : (pt candidate.m).PosSemidef := by
  rw [matrix]
  exact ppt (by norm_num) (by norm_num)

theorem candidate_entangled : ¬ QIT.IsSeparable.{0,0,0} candidate := by
  rw [separable_iff_matrices,matrix]
  exact entangled (by norm_num)

end Werner.Spin
