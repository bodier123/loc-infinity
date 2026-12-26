module

public import Merge.SectorScore
public import Merge.StepScore

@[expose] public section
/-! From locality at the stronger point to a bound on the original
score. Alice uses fixed coordinate sectors. Bob's menu is arbitrary. -/
noncomputable section
open Finset
namespace Werner.Alignment
open Werner.Merge

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (M : X → WordPOVM n A) (D : Y → WordPOVM n B) (f : Behavior X Y A B)

def orderScore (j : ℕ) : ℝ :=
  ∑ T ∈ powersetCard j univ, changeScore M D f T

theorem line_score (z : ℝ) :
    score (readout M D (patch univ (family (z/181)) (family 0))) f =
      baseline M D f + gain (range (n+1)) (orderScore M D f) z := by
  have e : family (z/181) = z • (candidate - family 0) + (1:ℝ) • family 0 := by
    rw [candidate_eq,family,family,family]
    module
  let L := (scoreMap f).comp (readout M D)
  let s := (univ : Finset (Fin n))
  have reindex : gain (range (n+1)) (orderScore M D f) z =
      ∑ T ∈ s.powerset, changeScore M D f T * z^T.card := by
    rw [sum_powerset]
    simp only [gain,orderScore,s,card_univ,Fintype.card_fin,sum_mul]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2]
  change L (patch s (family (z/181)) (family 0)) = _
  rw [e,patch_expand,map_sum,reindex]
  simp only [map_smul,smul_eq_mul,one_pow,mul_one,changeScore,sub_mul,
    sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_powerset,empty_subset,if_true,
    card_empty,pow_zero]
  rw [add_sub_cancel]
  exact sum_congr rfl fun T _ => mul_comm _ _

variable [Nonempty A] [Nonempty B]

def strongState : MState Pair :=
  MState.ofMatrix (family (2/47)) (family_pos (by norm_num) (by norm_num)) (family_trace _)

/-- The native locality statement for every number of copies at t = 2/47. -/
theorem sector_endpoint {C : Type} [Fintype C] [DecidableEq C] (c : Letter → C)
    (r : Letter → Fin 6) (inj : Function.Injective (fun i => (c i,r i)))
    (hM : respects c M) [DecidableEq A] [DecidableEq B]
    : QIT.Bell.IsLocal (measured (onWords strongState n) M D) := by
  have e : (onWords strongState n).m = patch (univ : Finset (Fin n)) (family (2/47)) (family 0) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [onWords_apply,strongState,MState.matrix_ofMatrix,patch]
  rw [← local_iff,← readout_state,e]
  exact sector_local c r M D inj hM

def splitSix (i : Letter) : Bool := decide (i.val < 6)

/-- The same gain estimate applies to every fixed coordinate partition
into sectors of size at most six. The code r may be reused across sectors. -/
theorem fixed_sector_gain {C : Type} [Fintype C] [DecidableEq C] (c : Letter → C)
    (r : Letter → Fin 6) (inj : Function.Injective (fun i => (c i,r i)))
    (hM : respects c M)
    (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (m : ℕ) (low : ∀ j ∈ range (n+1), orderScore M D f j ≠ 0 → m ≤ j)
    (pos : ∀ j ∈ range (n+1), 0 ≤ orderScore M D f j) :
    score (experiment M D) f - baseline M D f ≤
      (47/362)^m * (u - baseline M D f) := by
  have H := ceiling (sector_local c r M D inj hM) hu
  rw [show (2/47:ℝ) = (362/47)/181 by norm_num, line_score] at H
  let J := (range (n+1)).filter fun j => orderScore M D f j ≠ 0
  have eg (z : ℝ) : gain (range (n+1)) (orderScore M D f) z =
      gain J (orderScore M D f) z := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro j hj he
    simp only [J,mem_filter,hj,true_and,not_not] at he
    rw [he,zero_mul]
  have e : (onWords wernerState n).m =
      patch (univ : Finset (Fin n)) (family (1/181)) (family 0) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [onWords_apply,wernerState_matrix,candidate_eq,patch]
  rw [experiment_eq,← readout_state,e,line_score,add_sub_cancel_left,eg]
  rw [eg] at H
  exact six_bound (fun j hj => low j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
      (fun j hj => pos j (mem_filter.mp hj).1) H

/-- The 6+2 split of the two control experiments. -/
theorem sector_gain (hM : respects splitSix M)
    (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (m : ℕ) (low : ∀ j ∈ range (n+1), orderScore M D f j ≠ 0 → m ≤ j)
    (pos : ∀ j ∈ range (n+1), 0 ≤ orderScore M D f j) :
    score (experiment M D) f - baseline M D f ≤
      (47/362)^m * (u - baseline M D f) := by
  let r : Letter → Fin 6 := fun i => ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective (fun i => (splitSix i,r i)) := by
    unfold Function.Injective r splitSix Letter
    decide
  exact fixed_sector_gain M D f splitSix r inj hM u hu m low pos

end Werner.Alignment
