module

public import Solution.Repetition.Product
public import Solution.Matching.Spin

/-!
# The repetition criterion on the original all-powers statement
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Repetition

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- First fix the number of copies and arbitrary measurement menus.
Only then take the limit in the number of repetitions. -/
def SlowPowers (ρ : MState (ι × κ)) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (M : X → POVM A (Fin k → ι)) (D : Y → POVM B (Fin k → κ)),
    Slow (measured (onWords ρ k) M D)

def FixedTest (ρ : MState (ι × κ)) : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (X Y A B : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : Fintype A) (_ : Fintype B) (_ : Nonempty X) (_ : Nonempty Y)
    (_ : Nonempty A) (_ : Nonempty B) (_ : DecidableEq A) (_ : DecidableEq B)
    (M : X → POVM A (Fin k → ι)) (D : Y → POVM B (Fin k → κ)),
    Exponential (measured (onWords ρ k) M D)

theorem powers_iff (ρ : MState (ι × κ)) : SlowPowers ρ ↔ Merge.localPowersOn ρ := by
  constructor
  · intro h k hk X Y A B _ _ _ _ _ _ _ _ M D
    by_cases e : Nonempty (X × Y)
    · let _ := e.map Prod.fst
      let _ := e.map Prod.snd
      exact local_of_slow (h k hk M D)
    let d : Table X Y A B := (fun _ => Classical.arbitrary A,fun _ => Classical.arbitrary B)
    have hl := (local_iff _).mpr (QIT.Bell.deterministic_isLocal d)
    rw [← local_iff]
    convert hl using 1
    funext ⟨_,_,x,y⟩
    exact (e ⟨(x,y)⟩).elim
  · intro h k hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ M D
    exact (slow_iff _).mpr (h k hk M D)

theorem fixed_of_nonlocal {ρ : MState (ι × κ)} (h : ¬ Merge.localPowersOn ρ) : FixedTest ρ := by
  by_contra no
  apply h
  rw [← powers_iff]
  intro k hk X Y A B iX iY iA iB nX nY nA nB dA dB M D
  rw [slow_iff]
  by_contra hn
  exact no ⟨k,hk,X,Y,A,B,iX,iY,iA,iB,nX,nY,nA,nB,dA,dB,M,D,exponential_of_nonlocal hn⟩

theorem refute_any_of_slow {ρ : MState (ι × κ)} (h : SlowPowers ρ)
    (ent : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ Merge.LocEqSep :=
  Merge.refute_any ((powers_iff _).mp h) ent

theorem spin_exponential {t : ℝ} {ρ : MState Spin.Joint}
    (eq : ρ.m = Spin.state t) (ht : 385088920 / 1162261467 < t) : FixedTest ρ :=
  fixed_of_nonlocal (Spin.Detector.nonlocal ht eq)

theorem ppt_exponential : FixedTest Spin.Detector.exampleState :=
  fixed_of_nonlocal Spin.Detector.example_ppt_nonlocal.2.2.2

theorem candidate_suffices (h : SlowPowers Spin.candidate) : ¬ Merge.LocEqSep :=
  refute_any_of_slow h Spin.candidate_entangled

end Werner.Repetition
