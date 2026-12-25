module

public import Merge.AllN.Test
public import Merge.Pairs.Locality

@[expose] public section
/-! Connecting the named certificate tests, the direct questions and
the finite 119-copy proof. None of the hypotheses below is a new model. -/

namespace Werner.AllN
open Werner.Merge

/-- The physical statement in the independent scale challenge, including
all finite settings and joint measurements in both laboratories. -/
theorem scaling_iff_states : (∃ s, Scaling s) ↔
    ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
      C ≤ (n:ℝ) * t ∧ ∃ ρ : MState Pair, ρ.m = family t ∧
        ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
          [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
          (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)),
          QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by
  rw [scaling_iff]
  constructor
  · intro h C
    obtain ⟨n, hn, t, ht, loc, cap⟩ := h C
    let ρ := MState.ofMatrix (family t) (family_pos ht.1 ht.2) (family_trace t)
    have e : ρ.m = family t := MState.matrix_ofMatrix _ _ _
    exact ⟨n, hn, t, ht, cap, ρ, e, (at_iff e).mp loc⟩
  · intro h C
    obtain ⟨n, hn, t, ht, cap, ρ, e, loc⟩ := h C
    exact ⟨n, hn, t, ht, (at_iff e).mpr loc, cap⟩

/-- For every strictly weaker positive parameter, the successful lengths
may be sparse and may depend on the parameter. First discard copies to
reach a fixed length, then take the limit in each finite Bell polytope. -/
theorem cofinal_below_iff : localPowers wernerState ↔
    ∀ t ∈ Set.Ioo (0:ℝ) (1/181), ∀ m : ℕ, 120 ≤ m → ∃ n ≥ m, LocalAt n t := by
  have atW (n : ℕ) : LocalAt n (1/181) ↔ AllMeasurementsLocal n := by
    rw [← safe_iff (by constructor <;> norm_num), strength_one, safe_one]
  rw [powers_iff]
  constructor
  · intro h t ht m hm
    exact ⟨m, le_rfl, LocalAt.weaken ((atW m).mpr (h m (by omega))) ht.1.le ht.2.le⟩
  · intro h m _
    by_cases small : m ≤ 119
    · exact Pairs.through_119 small
    apply (atW m).mp
    have sub : Set.Ioo (0:ℝ) (1/181) ⊆ {t | LocalAt m t} := by
      intro t ht
      obtain ⟨n, le, loc⟩ := h t ht m (by omega)
      exact loc.down le
    apply closure_minimal sub (localAt_closed m)
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/181)]
    exact ⟨by norm_num, le_rfl⟩

end Werner.AllN
