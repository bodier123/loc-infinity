module

public import Merge.State

@[expose] public section
/-! The two finite local spaces need not have the same dimension. -/
namespace Werner.Merge

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def localPowersOn (ρ : MState (ι × κ)) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (M : X → POVM A (Fin n → ι)) (D : Y → POVM B (Fin n → κ)),
    QIT.Bell.IsLocal (measured (onWords ρ n) M D)

def LocEqSep : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : MState (ι × κ)), localPowersOn ρ ↔ QIT.IsSeparable.{0,0,0} ρ

theorem powers_eight (ρ : MState Pair) : localPowersOn ρ ↔ localPowers ρ := Iff.rfl

theorem refute_any {ρ : MState (ι × κ)} (loc : localPowersOn ρ)
    (ent : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep :=
  fun eq => ent ((eq ρ).mp loc)

theorem refute_of_eight (h : ¬ LocEqSep8) : ¬ LocEqSep :=
  fun eq => h fun ρ => eq ρ

end Werner.Merge
