module

public import Solution.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting signed resolutions into measurements

Adapt the block selection argument in Huff's pseudo-telepathy proof.
Only the selected sites need a resolution, and each resolution may be
for a different projection. All remaining sites have arbitrary positive
spectator effects. This will let Bob first test for successful sites.
-/
@[expose] public noncomputable section
open Finset Matrix Function
open scoped Matrix ComplexOrder
namespace Werner.Exclusion

variable {H I A B : Type} [Fintype I]

/-- Every summand has a site certifying the named reply. -/
inductive Piece (p : I → Mat H → Prop) : Mat (I → H) → Prop where
  | term (w : I → Mat H) (hw : ∀ i, (w i).PosSemidef) (s : I)
      (ok : p s (w s)) : Piece p (box w)
  | zero : Piece p 0
  | add {X Y} : Piece p X → Piece p Y → Piece p (X+Y)
  | smul (r : ℝ) (hr : 0 ≤ r) {X} : Piece p X → Piece p (r • X)

theorem Piece.psd [Fintype H] {p : I → Mat H → Prop} {X} (h : Piece p X) :
    X.PosSemidef := by
  induction h with
  | term _ hw _ _ => exact box_psd hw
  | zero => exact PosSemidef.zero
  | add _ _ a b => exact a.add b
  | smul _ hr _ a => exact a.smul hr

variable [Fintype A]

def Plays (p : A → I → Mat H → Prop) (T : Mat (I → H)) : Prop :=
  ∃ f : A → Mat (I → H), (∀ a, Piece (p a) (f a)) ∧ ∑ a, f a = T

namespace Plays
variable {p : A → I → Mat H → Prop} {T U : Mat (I → H)}

theorem zero : Plays p 0 :=
  ⟨fun _ => 0,fun _ => Piece.zero,by simp⟩

theorem single (a : A) (h : Piece (p a) T) : Plays p T := by
  classical
  refine ⟨fun b => if b=a then T else 0,?_,by simp⟩
  intro b
  dsimp only
  split
  · subst b; exact h
  · exact Piece.zero

theorem add (ht : Plays p T) (hu : Plays p U) : Plays p (T+U) := by
  obtain ⟨f,hf,rfl⟩ := ht
  obtain ⟨g,hg,rfl⟩ := hu
  exact ⟨fun a => f a + g a,fun a => (hf a).add (hg a),sum_add_distrib⟩

theorem smul (r : ℝ) (hr : 0 ≤ r) (ht : Plays p T) : Plays p (r • T) := by
  obtain ⟨f,hf,rfl⟩ := ht
  exact ⟨fun a => r • f a,fun a => (hf a).smul r hr,by rw [Finset.smul_sum]⟩

theorem sum {f : B → Mat (I → H)} {s : Finset B} (h : ∀ b ∈ s, Plays p (f b)) :
    Plays p (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

end Plays

/-- A signed identity after rescaling. The two decompositions are
into positive summands with the same labels. -/
structure Offer (H B : Type) [Fintype B] (r : ℕ) where
  C : Mat H
  D : Mat H
  psdC : C.PosSemidef
  psdD : D.PosSemidef
  low : B → Mat H
  high : B → Mat H
  lowPos : ∀ i, (low i).PosSemidef
  highPos : ∀ i, (high i).PosSemidef
  lowSum : ∑ i, low i = C
  highSum : ∑ i, high i = C + (r:ℝ)⁻¹ • D

variable [Fintype B] {r : ℕ}

def Offer.target (o : Offer H B r) := o.C + o.D

theorem Offer.target_pos (o : Offer H B r) : o.target.PosSemidef :=
  o.psdC.add o.psdD

def Fits (p : A → I → Mat H → Prop) (o : I → Offer H B r) (s : I) :=
  ∀ b, ∃ a, p a s ((o s).low b) ∧ p a s ((o s).high b)

variable [DecidableEq I] {p : A → I → Mat H → Prop} {o : I → Offer H B r}
  {W : I → Mat H} {s : I}

theorem split_slot (h : Fits p o s) (hw : ∀ i, (W i).PosSemidef) :
    Plays p (slot W s (o s).C) ∧
    Plays p (slot W s ((o s).C + (r:ℝ)⁻¹ • (o s).D)) := by
  rw [← (o s).highSum,← (o s).lowSum,map_sum,map_sum]
  have site {X : Mat H} (hx : X.PosSemidef) {a} (ha : p a s X) :
      Plays p (slot W s X) := by
    apply Plays.single a
    apply Piece.term (update W s X) _ s
    · rw [update_self]; exact ha
    · intro i
      by_cases e : i = s
      · subst i; rw [update_self]; exact hx
      · rw [update_of_ne e]; exact hw _
  constructor <;> apply Plays.sum <;> intro b _ <;> obtain ⟨a,hl,hh⟩ := h b
  · exact site ((o s).lowPos b) hl
  · exact site ((o s).highPos b) hh

theorem blended_slot (h : Fits p o s) (hw : ∀ i, (W i).PosSemidef)
    (hr : 0 < r) {k : ℕ} (hk : r ≤ k) :
    Plays p (slot W s ((o s).C + (k:ℝ)⁻¹ • (o s).D)) := by
  obtain ⟨lo,hi⟩ := split_slot h hw
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have kk : 0 < (k:ℝ) := by exact_mod_cast hr.trans_le hk
  let z := (r:ℝ)/k
  have hz : z ≤ 1 := (div_le_one kk).mpr (by exact_mod_cast hk)
  have eq : (o s).C + (k:ℝ)⁻¹ • (o s).D =
      (1-z) • (o s).C + z • ((o s).C + (r:ℝ)⁻¹ • (o s).D) := by
    rw [smul_add,smul_smul,← add_assoc,← add_smul,sub_add_cancel,one_smul]
    rw [show z * (r:ℝ)⁻¹ = (k:ℝ)⁻¹ by unfold z; field_simp]
  rw [eq,map_add,map_smul,map_smul]
  exact (lo.smul _ (sub_nonneg.mpr hz)).add (hi.smul _ (div_nonneg rr.le kk.le))

end Werner.Exclusion
