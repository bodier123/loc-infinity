module

public import Merge.Step
public import Merge.Masked

@[expose] public section
/-! Theorem 2 for arbitrary fixed menus. Activation changes the state at
a uniformly chosen set of sites and leaves the questions unchanged. -/
noncomputable section
open Finset
namespace Werner.Alignment
open Werner.Merge

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (M : X → WordPOVM n A) (D : Y → WordPOVM n B) (f : Behavior X Y A B)

def baseline : ℝ :=
  score (readout M D (patch ∅ (candidate - family 0) (family 0))) f

/-- Each signed tensor coefficient, with zero in place of the constant. -/
def changeScore (T : Finset (Fin n)) : ℝ :=
  score (readout M D (patch T (candidate - family 0) (family 0))) f -
    if T = ∅ then baseline M D f else 0

def activeGain (k : ℕ) : ℝ :=
  sampled (fun S : Finset (Fin n) =>
    score (readout M D (patch S candidate (family 0))) f - baseline M D f) k

theorem activeGain_eq {k : ℕ} (hk : k ≤ n) :
    activeGain M D f k = accumulated (sampled (changeScore M D f)) k := by
  rw [← sample_expansion _ hk,activeGain]
  congr 1
  funext S
  have h := patch_expand S (candidate - family 0) (family 0) 1 1
  simp only [one_smul,sub_add_cancel,one_pow,mul_one] at h
  simp only [changeScore,sum_sub_distrib,sum_ite_eq',mem_powerset,empty_subset,if_true]
  change scoreMap f (readout M D (patch S candidate (family 0))) - _ =
    (∑ T ∈ S.powerset, scoreMap f (readout M D (patch T (candidate - family 0) (family 0)))) - _
  rw [h,map_sum,map_sum]

variable [Nonempty A] [Nonempty B]

/-- The actual one-site increment, assuming only a classical ceiling,
a positive gap reached at k+1, and nonnegative aggregate orders up to k+1. -/
theorem step_of_alignment (u : ℝ)
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (k : ℕ) (hk : k+1 ≤ n)
    (aligned : ∀ j, 1 ≤ j → j ≤ k+1 →
      0 ≤ ∑ T ∈ powersetCard j univ, changeScore M D f T)
    (pos : 0 < u - baseline M D f)
    (hit : u - baseline M D f ≤ activeGain M D f (k+1)) :
    activeGain M D f (k+1) - activeGain M D f k < activeGain M D f (k+1)/50 := by
  rw [activeGain_eq M D f hk] at hit ⊢
  rw [activeGain_eq M D f (Nat.le_of_succ_le hk)]
  apply increment_bound _ k _ pos hit
  · intro j hj hjk
    have den : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
    refine ⟨div_nonneg (aligned j hj hjk) den.le, (div_le_iff₀ den).mpr ?_⟩
    obtain ⟨b,hb,h₀,eq⟩ := quantum_tests M D f u hu
    have hbase : b ∅ = u - baseline M D f := by
      have e : patch (∅ : Finset (Fin n)) scaledFlip (family 0) =
          patch ∅ (candidate - family 0) (family 0) := by
        ext i l : 1
        simp [patch]
      rw [h₀,e,baseline]
    apply (sum_le_sum (g := fun _ => (5/724:ℝ)^j * (6/5*b ∅)) ?_).trans
    · rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,hbase,mul_comm]
    intro T hT
    have hj' := (mem_powersetCard.mp hT).2
    have ne := card_pos.mp (hj'.symm ▸ hj : 0 < T.card)
    rw [changeScore,if_neg ne.ne_empty,sub_zero,eq T ne,← hj']
    exact (neg_le_abs _).trans (term_bound hb T)
  · simp [sampled,changeScore,baseline]

end Werner.Alignment
