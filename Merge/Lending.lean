module

public import Merge.PhaseLaw
public import Merge.PhaseLimit
public import Merge.State
public import Merge.Repair

@[expose] public section
/-! The same scalar rule proves Bell locality through five copies.
All effects may act on the entire word space of their laboratory. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending
variable {n : ℕ} {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]

def testMap (n : ℕ) : Op n →ₗ[ℝ] C(Seeds n,ℝ) := responseMap (bob n)

def answers (D : Y → WordPOVM n B) : Bob (Seeds n) Y B where
  p y b := response (bob n) ((D y).effects b)
  nonneg y b := bob_nonnegative (raysB n) _ ((D y).pos b)
  norm y := response_sum _ (D y) (fun _ _ => Q_unit _)

def total (M N D : Op n) := ∑ f, ∑ g, factor f * factor g * table M N D f g
def PairSafe (n : ℕ) : Prop :=
  ∀ M N D : Op n, M.PosSemidef → N.PosSemidef → 0 ≤ total M N D

theorem safe (budget : 30*n ≤ 161) : PairSafe n :=
  fun M N D hm hn => table_bound M N D hm hn budget

def testSpace (n : ℕ) (A : Type) := matrixTests (testMap n) A
def signedRow (M : WordPOVM n A) : ListFn (Seeds n) A := fun i => response (alice n) (M.effects i)

variable [Nonempty A]

theorem row_le (h : PairSafe n) (M : WordPOVM n A)
    (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r :=
  row_of_pairs _ _ (response_sum _ M (fun _ _ => K_unit _)) (testMap n)
    (fun i j D => (pair_eq (M.effects i) (M.effects j) D).symm ▸
      h _ _ D (M.pos i) (M.pos j)) r hr

/-- A positive joint law matching all tests at once. -/
theorem common_row (budget : 30*n ≤ 161) (M : WordPOVM n A) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A, J.law r = value (law n) (signedRow M) r :=
  extend _ _ _ (row_le (safe budget) M)

theorem of_safe (h : PairSafe n) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  exact local_of_matrix_rows _ (law n) (answers D) (fun y => signedRow (M y)) (testMap n)
    (fun x a y b => reproduce _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b, rfl⟩) fun x => row_le h (M x)

theorem rule (budget : 30*n ≤ 161) : AllMeasurementsLocal n := of_safe (safe budget)

theorem through_five (hn : n ≤ 5) : AllMeasurementsLocal n := rule (by omega)
theorem two_copy : AllMeasurementsLocal 2 := through_five (by decide)
theorem three_copy : AllMeasurementsLocal 3 := through_five (by decide)
theorem four_copy : AllMeasurementsLocal 4 := through_five (by decide)
theorem five_copy : AllMeasurementsLocal 5 := through_five (by decide)

theorem necessary (bad : ¬ AllMeasurementsLocal n) :
    6 ≤ n ∧ ∃ M N D : Op n, M.PosSemidef ∧ N.PosSemidef ∧ total M N D < 0 := by
  have b : ¬ PairSafe n := fun h => bad (of_safe h)
  unfold PairSafe at b
  push Not at b
  exact ⟨by by_contra! e; exact bad (through_five (by omega)),b⟩

end Werner.Merge.Lending

namespace Werner.Merge

theorem two_verified :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ AllMeasurementsLocal 2 :=
  ⟨witness.1,witness.2.2,Lending.two_copy⟩

def FromSix := ∀ n : ℕ, 6 ≤ n → AllMeasurementsLocal n

theorem from_six_iff : FromSix ↔ localPowers wernerState := by
  rw [powers_iff]
  constructor
  · intro later n _
    by_cases e : n ≤ 5
    · exact Lending.through_five e
    · exact later n (by omega)
  · exact fun a n h => a n (by omega)

/-- Conditional. Only the finite initial segment is proved here. -/
theorem current_from_six (later : FromSix) :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ localPowers wernerState ∧ ¬ LocEqSep8 :=
  ⟨witness.1,witness.2.2,from_six_iff.mp later,
    refute_of_powers (powers_iff.mp (from_six_iff.mp later))⟩

end Werner.Merge
