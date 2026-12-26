module

public import Solution.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four choices against any successful answer

A single word works simultaneously against every mask with charge
less than one and at every possible history. There is always another
available site, even after excluding three previous sites.
-/
@[expose] public noncomputable section
open Finset Filter
namespace Werner.Exclusion

variable {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq Y] [DecidableEq Z] {r : ℕ} {q : Y → ℝ} {θ : ℝ}

omit [DecidableEq Y] [DecidableEq Z] in
theorem long_enough (Y Z : Type) [Fintype Y] [Fintype Z] (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ n : ℕ, 0 < n ∧ 128 * Fintype.card (History (Fin n) Y Z) * θ^n < 1 ∧
      length (Fin n) Y Z * θ^n < 1 := by
  let C : ℝ := Fintype.card Y * (Fintype.card Z:ℝ) + 1
  let B : ℝ := 128 + (Fintype.card Y:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have limit := ((tendsto_pow_const_mul_const_pow_of_lt_one 4 h0 h1).const_mul
    (B*C^3)).add (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  have h := limit.eventually (gt_mem_nhds (by simp : B*C^3*0 + 0 < 1))
  obtain ⟨n,small,hn⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : (Fintype.card (History (Fin n) Y Z):ℝ) ≤ ((n:ℝ)*C)^3 := by
    simp only [History,Stage,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have hw : n * ((Fintype.card Y:ℝ) * Fintype.card Z) + 1 ≤ n*C := by
      unfold C; linarith
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hw 3)
    exact le_of_eq (by ring)
  have bound : B*n*(Fintype.card (History (Fin n) Y Z):ℝ)*θ^n + θ^n < 1 := by
    refine lt_of_le_of_lt (add_le_add_left ?_ _) small
    calc
      _ ≤ B*n*((n:ℝ)*C)^3*θ^n := by gcongr
      _ = B*C^3*((n:ℝ)^4*θ^n) := by ring
  refine ⟨n,hn,?_,?_⟩
  · refine lt_of_le_of_lt ?_ bound
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hb' : 128 ≤ B*n := (show 128 ≤ B by unfold B; simp).trans
      (le_mul_of_one_le_right hb hN)
    gcongr
  · simp only [length,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      add_mul,one_mul]
    refine lt_of_le_of_lt ?_ bound
    have hb' : (Fintype.card Y:ℝ) ≤ B := le_add_of_nonneg_left (by norm_num)
    gcongr

namespace Tilt
variable (t : Tilt q r θ)

def charge (w : I → Y) (F : Finset I) :=
  ∏ i, t.g (w i) (decide (i ∈ F))

def Covers (u : Fin (length I Y Z) → I → Y) :=
  ∀ a : System I Y Z r, ∃ j, ∀ x : History I Y Z, ∀ F : Finset I, t.charge (u j) F < 1 →
    ∀ D : Finset I, D.card ≤ 3 → ∃ i, i ∉ D ∧ i ∉ F ∧ u j i ∈ (a x i).val

omit [Fintype Z] [DecidableEq Z] in
theorem available {a : System I Y Z r} {x : History I Y Z} {w : I → Y}
    (hw : 64 * t.burden a x w < 1)
    {F : Finset I} (hf : t.charge w F < 1) {D : Finset I} (hd : D.card ≤ 3) :
    ∃ i, i ∉ D ∧ i ∉ F ∧ w i ∈ (a x i).val := by
  by_contra! h
  let v (i : I) := t.g (w i) (decide (i ∈ F)) * t.h (w i) (decide (w i ∈ (a x i).val))
  have lo (i : I) : 1/4 ≤ v i :=
    le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)*(1/2))
      (mul_le_mul (t.gLo _ _) (t.hLo _ _) (by norm_num)
        ((by norm_num : (0:ℝ) ≤ 1/2).trans (t.gLo _ _)))
  have hi (i : I) (hD : i ∉ D) : 1 ≤ v i := by
    apply t.paired
    intro hm
    simp only [decide_eq_true_eq] at hm ⊢
    exact by_contra fun he => h i hD he hm
  have eq : t.charge w F * t.burden a x w = (∏ i ∈ univ \ D, v i) * ∏ i ∈ D, v i := by
    rw [prod_sdiff (subset_univ D),charge,burden,← prod_mul_distrib]
  have d : (1:ℝ)/64 ≤ ∏ i ∈ D, v i := by
    calc
      (1:ℝ)/64 = (1/4)^3 := by norm_num
      _ ≤ (1/4)^D.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = ∏ _i ∈ D, (1:ℝ)/4 := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) fun i _ => lo i
  have lower : 1/64 ≤ t.charge w F * t.burden a x w := by
    rw [eq]
    exact d.trans (le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 1/64).trans d)
      (one_le_prod (fun i hi' => hi i (mem_sdiff.mp hi').2)))
  linarith only [hw,lower,mul_le_of_le_one_left (t.burden_pos a x w) hf.le]

theorem cover [Nonempty Y] (Z : Type) [Fintype Z] [DecidableEq Z]
    (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ n : ℕ, 0 < n ∧ length (Fin n) Y Z * θ^n < 1 ∧
      ∃ u : Fin (length (Fin n) Y Z) → Fin n → Y, t.Covers (Z:=Z) u := by
  obtain ⟨n,hn,small,cost⟩ := long_enough Y Z h0 h1
  obtain ⟨u,hu⟩ := t.list (I:=Fin n) (Z:=Z) (by simpa only [Fintype.card_fin] using small)
  refine ⟨n,hn,cost,u,fun a => ?_⟩
  obtain ⟨j,hj⟩ := hu a
  exact ⟨j,fun x _ hf _ hd => t.available (hj x) hf hd⟩

end Tilt
end Werner.Exclusion
