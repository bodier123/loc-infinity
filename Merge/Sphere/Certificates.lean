module

public import Merge.Sphere.Numbers
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

/-! The stabilizer calculation is unnecessary. Signed coordinate
permutations put the first zero at vertex 0. Check every choice of the
other two in increasing order. These reductions run in the kernel. -/

@[expose] public section

namespace Werner.Merge.Sphere

set_option maxRecDepth 4000 in
set_option maxHeartbeats 16000000 in
theorem certificates (j k : Index) : 0 < j → j < k → passes (data 0 j k) := by
  revert k
  fin_cases j <;> decide +kernel

end Werner.Merge.Sphere
