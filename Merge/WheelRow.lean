module

public import Merge.Completion
public import Merge.FullPool

@[expose] public section
/-! The wheel and the angular obstruction share one positive response rule. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending.Wheel
variable {n : ℕ}

theorem measure_admissible (n : ℕ) (a : Label n) : Damped.Admissible ((measure n).effects a) := by
  let x := a.1
  let y := other x
  apply Damped.Admissible.piece _ (fun s i => if i=x s then 0 else 1) ((measure n).pos a)
  intro i j h s
  change piece x y (tick a.2) i j ≠ 0 at h
  have left : i=x ∨ i=y := by
    by_contra! bad
    exact h (by simp [piece,off,Probe.dyad,bad.1,bad.2])
  have right : j=x ∨ j=y := by
    by_contra! bad
    exact h (by simp [piece,off,Probe.dyad,bad.1,bad.2])
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;>
    first | exact Or.inl rfl | (dsimp; split_ifs <;> simp_all [eq_comm])

theorem below_ceiling (r : ListFn (Seeds n) (Label n)) (hr : r ∈ testSpace n (Label n)) :
    value (law n) (signedRow (measure n)) r ≤ ceiling (law n) r :=
  Damped.below_ceiling _ (measure_admissible n) r hr

/-- The negative pooled sum and a simultaneous positive solution coexist
for exactly this measurement, in the original seed space. -/
theorem separation (hn : 76 ≤ n) :
    fullValue n < 0 ∧
      ∃ p : ListFn (Seeds n) (Label n), (∀ a z, 0 ≤ p a z) ∧ (∀ z, ∑ a, p a z = 1) ∧
        ∀ r ∈ testSpace n (Label n), value (law n) p r =
          value (law n) (signedRow (measure n)) r :=
  ⟨(full_iff n).mpr hn, Damped.probabilities (measure n),
    fun a => (measure_admissible n a).nonneg, Damped.probabilities_sum _,
    Damped.same_value (measure n)⟩

end Werner.Merge.Lending.Wheel
