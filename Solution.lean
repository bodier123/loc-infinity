module

public import Goal
public import Solution.Bell

@[expose] public section

open Werner Werner.Merge
namespace AllCopies

/-- The total swap deficit can exceed any prescribed constant. -/
theorem scale : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
    C ≤ (n:ℝ) * t ∧ ∃ ρ : MState Pair, ρ.m = family t ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
        (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)),
        QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by
  intro C
  let B := max C 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  obtain ⟨n,h⟩ := Triad.eventually_local B hB
  obtain ⟨hn,ht,hl⟩ := h n le_rfl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have lo := div_nonneg hB hn'.le
  let ρ := MState.ofMatrix (family (B/n)) (family_pos lo ht) (family_trace _)
  have eq : ρ.m = family (B/n) := MState.matrix_ofMatrix _ _ _
  exact ⟨n,hn,B/n,⟨lo,ht⟩,(le_max_left _ _).trans (mul_div_cancel₀ B hn'.ne').ge,
    ρ,eq,(AllN.at_iff eq).mp hl⟩

end AllCopies
