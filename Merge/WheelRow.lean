import Merge.Damped
import Merge.FullPool

/-! The counterexample to pooling has an exact positive row on the same
Bob prior. No restriction on the score list is used beyond testSpace. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending.Wheel
variable {n : ℕ}

def probabilities (n : ℕ) : ListFn (Seeds n) (Label n) :=
  fun a => response (Damped.field n) ((measure n).op a)

theorem probabilities_nonneg (a : Label n) (z : Seeds n) : 0 ≤ probabilities n a z :=
  Damped.piece_nonnegative z _ _ _ (unit_tick a.2)

theorem probabilities_sum (z : Seeds n) : ∑ a, probabilities n a z = 1 :=
  response_sum _ (measure n) (fun i y => Damped.normalized (y i)) _

theorem same_value (r : ListFn (Seeds n) (Label n)) (hr : r ∈ testSpace n (Label n)) :
    value (law n) (signedRow (measure n)) r = value (law n) (probabilities n) r := by
  change (law n).E (∑ a, signedRow (measure n) a * r a) =
    (law n).E (∑ a, probabilities n a * r a)
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  obtain ⟨D,e⟩ : r a ∈ LinearMap.range (testMap n) := hr a (Set.mem_univ _)
  rw [← e]
  exact (reproduce _ D ((measure n).positive a).isHermitian).symm.trans
    (Damped.reproduce _ D ((measure n).positive a).isHermitian)

theorem below_ceiling (r : ListFn (Seeds n) (Label n)) (hr : r ∈ testSpace n (Label n)) :
    value (law n) (signedRow (measure n)) r ≤ ceiling (law n) r := by
  rw [same_value r hr]
  apply (law n).mono
  apply ContinuousMap.le_def.mpr
  intro z
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  calc
    _ ≤ ∑ a, probabilities n a z * Swap.top r z := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (le_top r a z) (probabilities_nonneg a z)
    _ = _ := by rw [← sum_mul,probabilities_sum,one_mul]

/-- The negative pooled sum and a simultaneous positive solution coexist
for exactly this measurement, in the original seed space. -/
theorem separation (hn : 76 ≤ n) :
    fullValue n < 0 ∧
      ∃ p : ListFn (Seeds n) (Label n), (∀ a z, 0 ≤ p a z) ∧ (∀ z, ∑ a, p a z = 1) ∧
        ∀ r ∈ testSpace n (Label n), value (law n) p r =
          value (law n) (signedRow (measure n)) r :=
  ⟨(full_iff n).mpr hn, probabilities n, probabilities_nonneg, probabilities_sum,
    fun r hr => (same_value r hr).symm⟩

end Werner.Merge.Lending.Wheel
