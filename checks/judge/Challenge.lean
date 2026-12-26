import Merge.AllN.Dimensions

/- Comparator's trusted questions. These five holes belong only to the
challenge. The submission must prove the selected theorem without holes. -/

open Werner Werner.Merge

namespace AllCopies

theorem scale : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
    C ≤ (n:ℝ) * t ∧ ∃ ρ : MState Pair, ρ.m = family t ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
        (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)),
        QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by sorry

theorem werner : ∃ t ∈ Set.Ioc (0:ℝ) 1, localParameter t := by sorry

theorem w : localPowers wernerState := by sorry

theorem n12 : ¬ LocEqSep8 := by sorry

theorem any : ¬ LocEqSep := by sorry

end AllCopies
