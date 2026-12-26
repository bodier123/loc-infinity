module

public import Solution.Matching.Coins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Charging the three possible collisions

The verifier can disregard the exact value on bad coins in the proof
because all plays, including these, are scored in the same bounded game.
No runs are removed in the Bell experiment.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators

namespace Werner.Matching.Game

theorem remove_collisions (J : Type) [Fintype J] [DecidableEq J] {B ε : ℝ}
    (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → 0 < n →
      ∀ (f : (J → Fin n) → ℝ) (U : ℝ), (∀ s, -(B:ℝ) ≤ f s) → U ≤ B →
        (∀ s, Function.Injective s → U ≤ f s) → U ≤ (𝔼 s, f s) + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card J:ℝ)^2 * (2*B) / ε)
  refine ⟨N,fun n hn hn' f U hf hu h => ?_⟩
  let : NeZero n := ⟨hn'.ne'⟩
  have le := collision_cost (f:=fun _ => U) (g:=f) (by positivity : 0 ≤ 2*B) h
    (fun s => by linarith [hf s])
  rw [expect_const univ_nonempty,Fintype.card_fin] at le
  refine le.trans (add_le_add_right ?_ _)
  have h := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

variable {D X Y C : Type} [Fintype D] [Fintype X] [Fintype Y] [Fintype C]
  [Nonempty X] [DecidableEq Y] {k r m : ℕ} {W V U : ℝ}
  {F : Score k X Y C} {P : Law k m D X Y}

omit [Fintype D] in
theorem tested_lower (hP : Exclusion.Mixture P) {B : ℝ}
    (hB : ∀ (σ : Perms k r) x z a b, |points F σ x z a b| ≤ B)
    (d : Labels k r m D) (s t : Picks r m) : -B ≤ tested F P d s t := by
  obtain ⟨Ω,_,w,S,T,hw,ht,hp⟩ := hP
  refine le_expect univ_nonempty fun σ _ => le_expect univ_nonempty fun u _ =>
    le_expect univ_nonempty fun v _ => le_expect univ_nonempty fun x _ =>
      le_expect univ_nonempty fun z _ => ?_
  unfold scored
  rw [play_mixture hp _ _ (fun a b => points F σ x z (a ∘ s) (b ∘ t))]
  exact (abs_le.mp (Prob.sum_bound (p:=w) ⟨hw,ht⟩ (fun _ => hB _ _ _ _ _))).1

def Clean (F : Score k X Y C) (P : Law k m D X Y) (r : ℕ) (U : ℝ) :=
  ∀ (d : Labels k r m D) (s t : Picks r m),
    Function.Injective d → Function.Injective s → Function.Injective t →
    U ≤ tested F P d s t

/-- Only the disjoint-index case is required of the proposed correlations. -/
theorem ProductBound.obstruction [Nonempty Y] (hF : ProductBound F W)
    (hw : 0 ≤ W) (h : W < U) :
    ∃ (r m n : ℕ), 0 < r ∧ 0 < m ∧ 0 < n ∧
      ∀ P : Law k m (Fin n) X Y, Exclusion.Mixture P → ¬ Clean F P r (U^r) := by
  obtain ⟨V,hv,hu⟩ := exists_between h
  obtain ⟨r,hr,hl⟩ := ((eventually_gt_atTop 0).and (hF.lists hw hv)).exists
  have gap : V^r < U^r := pow_lt_pow_left₀ hu (hw.trans hv.le) hr.ne'
  let ε := (U^r-V^r)/6
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨a,ha⟩ := hl ε he
  obtain ⟨B,hb,hb'⟩ := points_bounded F r
  let M := max B (U^r)
  have hm : 0 ≤ M := hb.trans (le_max_left _ _)
  have hM : U^r ≤ M := le_max_right _ _
  obtain ⟨b,hb0⟩ := remove_collisions (Fin r) hm he
  let m := a+b+1
  have m0 : 0 < m := Nat.succ_pos _
  have ma : a ≤ m := by unfold m; omega
  have mb : b ≤ m := by unfold m; omega
  obtain ⟨c,hc⟩ := remove_collisions (Places k r m) hm he
  let n := c+1
  have n0 : 0 < n := Nat.succ_pos _
  let : NeZero n := ⟨n0.ne'⟩
  let : NeZero m := ⟨m0.ne'⟩
  refine ⟨r,m,n,hr,m0,n0,fun P hP good => ?_⟩
  have hi := mixture_bound (F:=F) hP (ha m ma m0 (Fin n))
  have low (d : Labels k r m (Fin n)) (s t : Picks r m) : -M ≤ tested F P d s t :=
    tested_lower hP (fun σ x z y w => (hb' σ x z y w).trans (le_max_left _ _)) d s t
  have ins := hb0 m mb m0
  have hgood (d : Labels k r m (Fin n)) (hd : Function.Injective d) :
      U^r - ε - ε ≤ 𝔼 s, 𝔼 t, tested F P d s t := by
    refine (sub_le_iff_le_add).mpr (ins _ _ (fun s =>
      le_expect univ_nonempty fun t _ => low d s t) (by linarith) ?_)
    exact fun s hs => (sub_le_iff_le_add).mpr (ins _ _ (low d s) hM
      (fun t ht => good d s t hd hs ht))
  have lo : U^r - ε - ε ≤ result F P r + ε :=
    hc n (Nat.le_succ _) n0 _ _ (fun d => le_expect univ_nonempty fun s _ =>
      le_expect univ_nonempty fun t _ => low d s t) (by linarith) hgood
  unfold ε at *
  linarith

end Werner.Matching.Game
