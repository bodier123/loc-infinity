module

public import Solution.Repetition.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold repetition for games with independent uniform questions

Each player answers their entire input word, without any restriction on
the dependence between coordinates.
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Repetition

abbrev Word (N : ℕ) (X : Type) := Fin N → X

variable {X Y A B : Type} {N : ℕ}

def hit (f : A × B × X × Y → ℝ) (t : ℝ) (a : Word N A) (b : Word N B)
    (x : Word N X) (y : Word N Y) : ℝ :=
  if N*t ≤ ∑ j, f (a j,b j,x j,y j) then 1 else 0

theorem hit_bounds (f : A × B × X × Y → ℝ) (t : ℝ) (a : Word N A) (b : Word N B)
    (x : Word N X) (y : Word N Y) :
    0 ≤ hit f t a b x y ∧ hit f t a b x y ≤ 1 := by
  unfold hit
  split <;> simp

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem respond (f : A × B × X × Y → ℝ)
    (s : Finset (Word N X)) (t : Finset (Word N Y))
    (a : Word N X → Word N A) (b : Word N Y → Word N B) (j : Fin N) :
    ∃ (F : X → A) (G : Y → B),
      (𝔼 w ∈ s ×ˢ t, f (a w.1 j,b w.2 j,w.1 j,w.2 j)) ≤
      (𝔼 w ∈ s ×ˢ t, f (F (w.1 j),G (w.2 j),w.1 j,w.2 j)) := by
  let u (x : X) (d : A) := 𝔼 y ∈ t, f (d,b y j,x,y j)
  have h (x : X) : ∃ d, ∀ c, u x c ≤ u x d := by
    obtain ⟨d,_,hd⟩ := exists_max_image univ (u x) univ_nonempty
    exact ⟨d, fun c => hd c (mem_univ _)⟩
  choose F hf using h
  let v (y : Y) (d : B) := 𝔼 x ∈ s, f (F (x j),d,x j,y)
  have k (y : Y) : ∃ d, ∀ c, v y c ≤ v y d := by
    obtain ⟨d,_,hd⟩ := exists_max_image univ (v y) univ_nonempty
    exact ⟨d, fun c => hd c (mem_univ _)⟩
  choose G hg using k
  refine ⟨F,G,?_⟩
  rw [expect_product,expect_product]
  refine (expect_le_expect (s:=s) fun x _ => hf (x j) (a x j)).trans ?_
  unfold u
  rw [expect_comm,expect_comm s t]
  exact expect_le_expect fun y _ => hg (y j) (b y j)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- A fixed nonnegative score and a threshold strictly above the one-shot
classical value give a uniform exponential bound, even on word strategies. -/
theorem threshold (f : A × B × X × Y → ℝ) (hf : ∀ z, 0 ≤ f z)
    {v t : ℝ} (ht : v < t)
    (hv : ∀ (F : X → A) (G : Y → B), (𝔼 x, 𝔼 y, f (F x,G y,x,y)) ≤ v) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (N : ℕ) (a : Word N X → Word N A) (b : Word N Y → Word N B),
      (𝔼 x, 𝔼 y, hit f t (a x) (b y) x y) ≤ r^N := by
  classical
  let c := (v + t) / 2
  have hc : 0 < t - c := by unfold c; linarith
  have hd : 0 < c - v := by unfold c; linarith
  obtain ⟨s,q,hs,hq,hq1,he⟩ := small_exp (fun z => f z - c) hd
  have hex (F : X → A) (G : Y → B) :
      (𝔼 x, 𝔼 y, Real.exp (s * (f (F x,G y,x,y) - c))) ≤ q := by
    refine (expect_le_expect fun x _ => expect_le_expect fun y _ => he (F x,G y,x,y)).trans ?_
    simp only [expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,← mul_expect]
    nlinarith [hv F G]
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑ z, f z) / (t - c))
  have hm' : 0 < m := by
    have : (0:ℝ) < m := lt_of_le_of_lt (div_nonneg (sum_nonneg fun i _ => hf i) hc.le) hm
    exact_mod_cast this
  have em : c ≤ t - (∑ z, f z) / m := by
    have hm'' : (0:ℝ) < m := by exact_mod_cast hm'
    rw [le_sub_comm,div_le_iff₀ hm'']
    exact (div_lt_iff₀ hc).mp hm |>.le.trans_eq (mul_comm _ _)
  obtain ⟨r,hr,hr1,er⟩ := root_constant hm' hq hq1
  refine ⟨r,hr,hr1,fun N a b => ?_⟩
  let p (w : Word N X × Word N Y) := hit f t (a w.1) (b w.2) w.1 w.2
  let z (j : Fin N) (w : Word N X × Word N Y) := (a w.1 j,b w.2 j,w.1 j,w.2 j)
  rw [← Matching.avg_pair p]
  by_cases hp : 0 < 𝔼 w, p w
  · have ha (w) : p w * (N*t) ≤ p w * ∑ j, f (z j w) := by
      unfold p hit z
      split <;> simp_all only [one_mul,zero_mul,le_refl]
    have hz (j) (d) (u : Finset (Word N X)) (w : Finset (Word N Y)) :
        ∃ (u' : Finset (Word N X)) (w' : Finset (Word N Y)),
        {i ∈ u ×ˢ w | z j i = d} = u' ×ˢ w' := by
      refine ⟨u.filter (fun x => (a x j,x j) = (d.1,d.2.2.1)),
        w.filter (fun y => (b y j,y j) = (d.2.1,d.2.2.2)),?_⟩
      ext i
      simp only [mem_filter,mem_product,z,Prod.ext_iff]
      tauto
    obtain ⟨u,w,hn,hl,havg⟩ := rectangle hm' p (fun _ => (hit_bounds _ _ _ _ _ _).1)
      (fun _ => (hit_bounds _ _ _ _ _ _).2) hp z f hf hz ha
    choose F G hFG using respond f u w a b
    have he' : 0 ≤ 𝔼 i ∈ u ×ˢ w, ∑ j, (f (F j (i.1 j),G j (i.2 j),i.1 j,i.2 j) - c) := by
      rw [expect_sum_comm] at havg
      have h := (mul_le_mul_of_nonneg_left em (Nat.cast_nonneg N)).trans
        (havg.trans (sum_le_sum fun j _ => hFG j))
      rw [expect_sum_comm]
      simp only [expect_sub_distrib,expect_const hn,sum_sub_distrib,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_nonneg]
      exact h
    have hrare := rare (u ×ˢ w) hn (fun j x y => f (F j x,G j y,x,y) - c)
      hs (fun j => hex _ _) he'
    have h := (mul_le_mul_iff_right₀ (show 0 < (Fintype.card (Word N X × Word N Y) : ℝ)
      by positivity)).mp (hl.trans hrare)
    rw [← er,pow_right_comm] at h
    exact le_of_pow_le_pow_left₀ hm'.ne' (by positivity) h
  · exact (not_lt.mp hp).trans (by positivity)

end Werner.Repetition
