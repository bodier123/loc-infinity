module

public import Merge.SheetLaw
public import Merge.Masked

@[expose] public section
/-! A common law for all choices of the mask, with bounded change of
density on every full sheet. -/
noncomputable section
open Finset Classical
namespace Werner.Alignment
open Werner.Merge

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

theorem shared (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m) :
    let P := readout M D (patch ∅ scaledFlip (family 0))
    let δ := fun S : Finset (Fin n) => readout M D (patch S (candidate - family 0) (family 0))
    let H := (univ : Finset (Fin n)).powerset.filter fun S => m ≤ S.card
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,P) ∧
      ∀ ξ : Finset (Fin n) → ℝ, (∀ S ∈ H, |ξ S| ≤ 1) → ∃ q : Table X Y A B → ℝ,
        0 ≤ q ∧ decode q = (1,P + ∑ S ∈ H, ξ S • δ S) ∧
        ∀ t, p t/2 ≤ q t ∧ q t ≤ 3*p t/2 := by
  intro P δ H
  let k := fun S : Finset (Fin n) => (5/724:ℝ)^S.card * (6/5)
  have pos (S) : 0 < k S := by unfold k; positivity
  have budget : 2 * ∑ S ∈ H, k S ≤ 1 := by
    have h : (∑ S ∈ H, (5/724:ℝ)^S.card) < 5/12 :=
      tail_weight univ m hm (by simpa using hn)
    unfold k
    rw [← sum_mul]
    linarith
  apply one_law H P δ k pos budget
  · simpa only [zero_smul,sum_const_zero,add_zero] using
      masked M D m hm hn (fun _ => 0) (by intro; norm_num)
  intro S hs t ht
  refine segment P (δ S) (pos S) ?_ t ht
  intro f u hu
  obtain ⟨b,hb,h₀,e⟩ := quantum_tests M D f u hu
  have ne := card_pos.mp (hm.trans (mem_filter.mp hs).2)
  have bnd := term_bound hb S
  change |score (readout M D (patch S (candidate - family 0) (family 0))) f| ≤
    (5/724:ℝ)^S.card * (6/5) * (u-score (readout M D (patch ∅ scaledFlip (family 0))) f)
  rw [e S ne,abs_neg,← h₀,mul_assoc]
  exact bnd

end Werner.Alignment
