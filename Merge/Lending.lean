import Merge.PhaseLaw
import Merge.PhaseLimit
import Merge.FromTwo

/-! The same scalar rule proves Bell locality through five copies.
All effects may act on the entire word space of their laboratory. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending
variable {n : ℕ} {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]

def testMap (n : ℕ) : Op n →ₗ[ℝ] C(Seeds n,ℝ) where
  toFun D := response (bob n) D
  map_add' D E := by
    ext z
    simp [response,evalC,add_smul,sum_add_distrib]
  map_smul' c D := by
    ext z
    simp only [response,reC_eval,evalC,Matrix.smul_apply,smul_assoc,← Finset.smul_sum,
      ContinuousMap.smul_apply,RingHom.id_apply,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]
    simp only [mul_smul,← Finset.smul_sum,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def answers (D : Y → POVM n B) : Bob (Seeds n) Y B where
  p y b := response (bob n) ((D y).op b)
  nonneg y b := bob_nonnegative (raysB n) _ ((D y).positive b)
  norm y := response_sum _ (D y) (fun _ _ => Q_unit _)

def total (M N D : Op n) := ∑ f, ∑ g, factor f * factor g * table M N D f g
def PairSafe (n : ℕ) : Prop :=
  ∀ M N D : Op n, M.PosSemidef → N.PosSemidef → 0 ≤ total M N D

theorem safe (budget : 30*n ≤ 161) : PairSafe n :=
  fun M N D hm hn => table_bound M N D hm hn budget

def testSpace (n : ℕ) (A : Type) := Submodule.pi (Set.univ : Set A)
  (fun _ => LinearMap.range (testMap n))
def signedRow (M : POVM n A) : ListFn (Seeds n) A := fun i => response (alice n) (M.op i)

variable [Nonempty A]

theorem row_le (h : PairSafe n) (M : POVM n A)
    (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r := by
  change (law n).E (∑ i, response (alice n) (M.op i) * r i) ≤ (law n).E (Swap.top r)
  refine Werner.support (law n) (signedRow M) r (Swap.top r) (response_sum (alice n) M (fun _ _ => K_unit _)) (le_top r) ?_
  intro i j
  have a : r i ∈ LinearMap.range (testMap n) := hr i (Set.mem_univ _)
  have b : r j ∈ LinearMap.range (testMap n) := hr j (Set.mem_univ _)
  obtain ⟨D,hd⟩ := (LinearMap.range (testMap n)).sub_mem a b
  rw [← hd]
  exact (pair_eq (M.op i) (M.op j) D).symm ▸ h _ _ D (M.positive i) (M.positive j)

/-- A positive joint law matching all tests at once. -/
theorem common_row (budget : 30*n ≤ 161) (M : POVM n A) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A, J.law r = value (law n) (signedRow M) r :=
  extend _ _ _ (row_le (safe budget) M)

theorem of_safe (h : PairSafe n) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_rows _ (law n) (answers D)
  intro g x
  rw [score_identity _ (law n) (answers D) (fun y => signedRow (M y))
    (fun x a y b => reproduce _ _ ((M x).positive a).isHermitian)]
  apply row_le h (M x) (answerScore (answers D) g x)
  intro a _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ ⟨(D y).op b, rfl⟩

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
  push_neg at b
  exact ⟨by by_contra! e; exact bad (through_five (by omega)),b⟩

end Werner.Merge.Lending

namespace Werner.Merge

theorem two_verified :
    density candidate ∧ ¬ separable candidate ∧ AllMeasurementsLocal 2 :=
  ⟨witness.1,witness.2.2,Lending.two_copy⟩

def FromSix := ∀ n : ℕ, 6 ≤ n → AllMeasurementsLocal n

theorem from_six_iff : FromSix ↔ localPowers candidate := by
  rw [powers_iff]
  constructor
  · intro later n _
    by_cases e : n ≤ 5
    · exact Lending.through_five e
    · exact later n (by omega)
  · exact fun a n h => a n (by omega)

/-- Conditional. Only the finite initial segment is proved here. -/
theorem current_from_six (later : FromSix) :
    density candidate ∧ ¬ separable candidate ∧ localPowers candidate ∧ ¬ LocEqSep8 :=
  ⟨witness.1,witness.2.2,from_six_iff.mp later,
    refute_of_powers (powers_iff.mp (from_six_iff.mp later))⟩

end Werner.Merge
