module

public import Merge.Pairs.Arithmetic
public import Merge.Pairs.Twirl

/-! A comparison for each named insertion. No symmetry of the menus is assumed. -/
@[expose] public noncomputable section
open Finset
namespace Werner.Pairs
open Werner.Merge Werner.Alignment

/-- Multiply W by 1448 so both the pair comparison and the recurrence
use integer coefficients. -/
def Z : PairOp Letter := (1448:ℝ) • candidate

theorem Z_eq : Z = (1449:ℝ) • family 0 - (9:ℝ) • scaledFlip := by
  rw [Z, ← sub_add_cancel candidate (family 0), difference_eq]
  module

variable {n : ℕ}

def active (s : Finset (Fin n)) : Space n := Matrix.of fun i j =>
  ∏ a ∈ s, Z (i.1 a,i.2 a) (j.1 a,j.2 a)

variable {L : Space n →ₗ[ℝ] ℝ} {s : Finset (Fin n)} {a b : Fin n}

theorem active_insert (ha : a ∉ s) : active (insert a s) = atSite a (active s) Z := by
  ext i j : 1
  simp [active, atSite, prod_insert ha, mul_comm]

/-- Rewrite the separable two-site operator as a difference involving four
choices of active sites. The coefficients are 1449 and 1449² + 63. -/
theorem insert_identity (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) :
    couple a b (active s) moment =
      active (insert a (insert b s)) -
      (1449:ℝ) • (atSite a (active (insert b s)) (family 0) +
        atSite b (active (insert a s)) (family 0)) +
      (2099664:ℝ) • atSite b (atSite a (active s) (family 0)) (family 0) := by
  rw [active_insert (a := a) (s := insert b s) (by simp [ha,hab]),
    active_insert ha, active_insert hb, Z_eq]
  ext i j : 1
  simp only [couple, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    moment_entry, atSite, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- Replacing one reference register by Z preserves at least the stated
ratio of the gap for every choice of unused local spectator rays. -/
def Increase (L : Space n →ₗ[ℝ] ℝ) (s : Finset (Fin n)) (a : Fin n) :=
  Good L (insert a s) (active (insert a s) -
    ratio s.card • atSite a (active s) (family 0))

theorem extend (hk : s.card < 119) (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (h : Good L s (active s)) (ea : Increase L s a) (eb : Increase L s b) :
    Increase L (insert b s) a := by
  have pa := Good.reference ea (a := b) (by simp [hb, Ne.symm hab])
  have pb := Good.reference eb (a := a) (by simp [ha, hab])
  rw [insert_comm b a] at pa
  have pp := h.pair ha hb
  rw [insert_identity ha hb hab] at pp
  intro x y hx hy
  specialize pa x y hx hy
  specialize pb x y hx hy
  specialize pp x y hx hy
  have linear (i : Fin n) (P Q : Space n) (r : ℝ) :
      atSite i (P - r • Q) (family 0) =
        atSite i P (family 0) - r • atSite i Q (family 0) := by
    ext j k : 1
    simp [atSite, Complex.real_smul, sub_mul, mul_assoc]
  rw [linear, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_nonneg] at pa
  rw [linear, atSite_comm a b, map_sub, map_smul, map_sub, map_smul,
    smul_eq_mul, sub_nonneg] at pb
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at pp
  rw [card_insert_of_notMem hb, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_nonneg]
  exact four_gaps hk pb pa pp

theorem preserve (hk : s.card < 119) (ha : a ∉ s) (h : Good L s (active s))
    (ea : Increase L s a) : Good L (insert a s) (active (insert a s)) := by
  intro x y hx hy
  have e := ea x y hx hy
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_nonneg] at e
  exact (mul_nonneg (ratio_pos hk).le ((h.reference ha) x y hx hy)).trans e

/-- No assumption on the relative order of activating different positions. -/
theorem propagate (h0 : Good L ∅ (active ∅)) (h1 : ∀ a, Increase L ∅ a)
    (s : Finset (Fin n)) (hs : s.card ≤ 119) :
    Good L s (active s) ∧ (∀ a ∉ s, Increase L s a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨h0, fun a _ => h1 a⟩
  | @insert b s hb ih =>
    rw [card_insert_of_notMem hb] at hs
    obtain ⟨h, e⟩ := ih (by omega)
    refine ⟨preserve hs hb h (e b hb), fun a ha => ?_⟩
    simp only [mem_insert, not_or] at ha
    exact extend hs ha.2 hb ha.1 h (e a ha.2) (e b hb)

def reference (s : Finset (Fin n)) : Space n := Matrix.of fun i j =>
  ∏ a ∈ s, family 0 (i.1 a,i.2 a) (j.1 a,j.2 a)

/-- The insertion ratios telescope. Keep the two factors of the comparison
in the same score functional, even when the reference gap vanishes. -/
theorem cumulative (h0 : Good L ∅ (active ∅)) (h1 : ∀ a, Increase L ∅ a)
    (s : Finset (Fin n)) (hs : s.card ≤ 119) :
    Good L s ((55:ℝ) • active s - (g s.card:ℝ) • reference s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : active (n:=n) ∅ = reference ∅ := by
      ext i j : 1
      simp [active, reference]
    intro x y _ _
    simp [e, g, run]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hs ⊢
    have hk : s.card ≤ 119 := by omega
    have r : reference (insert a s) = atSite a (reference s) (family 0) := by
      ext i j : 1
      simp [reference, atSite, prod_insert ha, mul_comm]
    have step := (propagate h0 h1 s hk).2 a ha
    have t := (ih hk).reference ha
    have e : atSite a ((55:ℝ) • active s - (g s.card:ℝ) • reference s) (family 0) =
        (55:ℝ) • atSite a (active s) (family 0) - (g s.card:ℝ) • reference (insert a s) := by
      rw [r]
      ext i j : 1
      simp [atSite, Complex.real_smul, sub_mul, mul_assoc]
    rw [e] at t
    intro x y hx hy
    specialize t x y hx hy
    specialize step x y hx hy
    simp only [map_sub, map_smul, smul_eq_mul, sub_nonneg] at t step ⊢
    have ht := mul_le_mul_of_nonneg_left t (ratio_pos hs).le
    rw [← mul_assoc, ratio, div_mul_cancel₀ _ (pos _ hk).ne'] at ht
    unfold ratio at step
    linarith only [ht,step]

end Werner.Pairs
