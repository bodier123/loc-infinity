module

public import Solution.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A small family of simultaneous tests

A system of sets labels the possible histories of at most three choices.
One word should perform well at every history of the given system. The
list of words works for *all* systems, although the good word in it can
depend on the system. Its length is polynomial in the number of sites.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Exclusion

private theorem sample {A W : Type} [Fintype A] [Fintype W] [Nonempty W] {L : ℕ}
    (size : Fintype.card A < 2^L) (B : A → W → ℝ) (pos : ∀ a w, 0 ≤ B a w)
    (small : ∀ a, 2 * ∑ w, B a w ≤ Fintype.card W) :
    ∃ u : Fin L → W, ∀ a, ∃ i, B a (u i) < 1 := by
  classical
  let v (a : A) (u : Fin L → W) := ∏ i, B a (u i)
  have ub (a : A) : 2^L * ∑ u, v a u ≤ (Fintype.card W:ℝ)^L := by
    have e : ∑ u, v a u = (∑ w, B a w)^L := by
      simpa only [prod_const,card_univ,Fintype.card_fin,v] using
        (Fintype.prod_sum (fun _ : Fin L => B a)).symm
    rw [e,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => pos a _))
      (small a) _
  by_contra! h
  have lower (u : Fin L → W) : 1 ≤ ∑ a, v a u := by
    obtain ⟨a,ha⟩ := h u
    exact (one_le_prod (s:=univ) (fun i _ => ha i)).trans
      (single_le_sum (f:=fun a => v a u)
        (fun i _ => prod_nonneg fun _ _ => pos i _) (mem_univ a))
  have lower' := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun u _ => lower u))
    (by positivity : 0 ≤ (2:ℝ)^L)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_one,sum_comm,mul_sum] at lower'
  have both := lower'.trans (sum_le_sum fun a _ => ub a)
  rw [sum_const,card_univ,nsmul_eq_mul] at both
  have lt : (Fintype.card A:ℝ) < 2^L := by exact_mod_cast size
  exact (mul_lt_mul_of_pos_right lt (by positivity : 0 < (Fintype.card W:ℝ)^L)).not_ge both

abbrev Stage (I Y Z : Type) := Option (I × Y × Z)
abbrev History (I Y Z : Type) := Stage I Y Z × Stage I Y Z × Stage I Y Z
abbrev Room (Y : Type) (r : ℕ) := {S : Finset Y // r ≤ S.card}
abbrev System (I Y Z : Type) (r : ℕ) := History I Y Z → I → Room Y r

variable {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq Y] [DecidableEq Z] {r : ℕ} {q : Y → ℝ} {θ : ℝ}

def length (I Y Z : Type) [Fintype I] [Fintype Y] [Fintype Z] :=
  Fintype.card Y * Fintype.card I * Fintype.card (History I Y Z) + 1

set_option synthInstance.maxSize 512 in
private theorem system_count :
    Fintype.card (System I Y Z r) < 2^(length I Y Z) := by
  have h : Fintype.card (Room Y r) ≤ 2^Fintype.card Y := by
    simpa only [Fintype.card_finset] using
      Fintype.card_subtype_le (fun S : Finset Y => r ≤ S.card)
  unfold System
  rw [Fintype.card_fun,Fintype.card_fun,length,← pow_mul]
  have h' := Nat.pow_le_pow_left h (Fintype.card I * Fintype.card (History I Y Z))
  rw [← pow_mul,← mul_assoc] at h'
  exact h'.trans_lt (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))

namespace Tilt
variable (t : Tilt q r θ)

def burden (a : System I Y Z r) (x : History I Y Z) (w : I → Y) :=
  ∏ i, t.h (w i) (decide (w i ∈ (a x i).val))

omit [Fintype Z] [DecidableEq I] [DecidableEq Z] in
theorem burden_pos (a : System I Y Z r) (x : History I Y Z) (w : I → Y) :
    0 ≤ t.burden a x w :=
  prod_nonneg fun _ _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (t.hLo _ _)

omit [Fintype Z] [DecidableEq Z] in
theorem expected (a : System I Y Z r) (x : History I Y Z) :
    ∑ w, t.burden a x w ≤ (Fintype.card (I → Y):ℝ) * θ^(Fintype.card I) := by
  let f (i : I) (y : Y) := t.h y (decide (y ∈ (a x i).val))
  change (∑ w : I → Y, ∏ i, f i (w i)) ≤ _
  rw [← Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow,← mul_pow]
  have h (i) : ∑ y, f i y ≤ Fintype.card Y * θ := t.choices _ (a x i).property
  simpa only [prod_const,card_univ] using prod_le_prod (s:=univ)
    (fun i _ => sum_nonneg (f := f i) (fun j _ =>
      (by norm_num : (0:ℝ) ≤ 1/2).trans (t.hLo _ _))) (fun i _ => h i)

set_option synthInstance.maxSize 512 in
theorem list [Nonempty Y]
    (hsmall : 128 * Fintype.card (History I Y Z) * θ^(Fintype.card I) < 1) :
    ∃ u : Fin (length I Y Z) → I → Y, ∀ a : System I Y Z r, ∃ j, ∀ x,
      64 * t.burden a x (u j) < 1 := by
  let B (a : System I Y Z r) (w : I → Y) := 64 * ∑ x, t.burden a x w
  have pos (a w) : 0 ≤ B a w :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => t.burden_pos _ _ _)
  have small (a) : 2 * ∑ w, B a w ≤ Fintype.card (I → Y) := by
    unfold B
    rw [← mul_sum,sum_comm]
    have bound := sum_le_sum (s:=univ) (fun x _ => t.expected a x)
    rw [sum_const,card_univ,nsmul_eq_mul] at bound
    have h := mul_le_mul_of_nonneg_right hsmall.le
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (I → Y)))
    nlinarith only [h,bound]
  obtain ⟨u,hu⟩ := sample system_count B pos small
  refine ⟨u,fun a => ?_⟩
  obtain ⟨i,hi⟩ := hu a
  exact ⟨i,fun x => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun x => t.burden a x (u i))
      (fun x _ => t.burden_pos _ _ _) (mem_univ x)) (by norm_num : (0:ℝ) ≤ 64)) hi⟩

end Tilt
end Werner.Exclusion
