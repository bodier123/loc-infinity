module

public import Solution.Matching.Empirical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inserting hidden groups into the two input lists

Fresh inputs can be planted at the active positions. A test may use any
stochastic rule for generating the other party's records conditional on the
planted inputs. Thus both laboratories can be bounded in turn, even when
there are exact matches of indices between them.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty X]

open scoped Classical in
def plant {I J X : Type} (s : J → I) (u : I → X) (x : J → X) (i : I) : X :=
  if h : ∃ j, s j = i then x (Classical.choose h) else u i

omit [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty X] in
theorem plant_at {s : J → I} (hs : Function.Injective s) (u : I → X) (x : J → X) :
    plant s u x ∘ s = x := by
  funext j
  have h : ∃ j', s j' = s j := ⟨j,rfl⟩
  exact (dif_pos h).trans (congrArg x (hs (Classical.choose_spec h)))

omit [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty X] in
theorem plant_back (s : J → I) (u : I → X) (x : J → X) :
    plant s (plant s u x) (u ∘ s) = u := by
  funext i
  simp only [plant]
  split
  next h => exact congrArg u (Classical.choose_spec h)
  next => rfl

omit [Nonempty I] [Nonempty X] in
theorem plant_equiv {s : J → I} (hs : Function.Injective s)
    (f : (I → X) → (J → X) → ℝ) :
    (𝔼 u, 𝔼 x, f (plant s u x) (u ∘ s)) = 𝔼 u, 𝔼 x, f u x := by
  let e (z : (I → X) × (J → X)) := (plant s z.1 z.2,z.1 ∘ s)
  have he : Function.Involutive e := fun z => Prod.ext
    (plant_back s z.1 z.2) (plant_at hs z.1 z.2)
  have h := Fintype.expect_equiv he.toPerm (fun z => f (e z).1 (e z).2)
    (fun z => f z.1 z.2) (fun _ => rfl)
  simpa only [e,avg_pair] using h

omit [Fintype X] [Nonempty X] in
theorem collision_pair {i j : J} (h : i ≠ j) :
    (𝔼 s : J → I, if s i = s j then (1:ℝ) else 0) = 1 / Fintype.card I := by
  rw [avg_switch {j} (fun s => if s i = s j then (1:ℝ) else 0)]
  simp only [switch,mem_singleton,h,if_false,if_true]
  refine Eq.trans ?_ (expect_const (s:=(univ : Finset (J → I))) univ_nonempty _)
  refine expect_congr rfl fun s _ => ?_
  rw [avg_eval (fun x : I => if s i = x then (1:ℝ) else 0) j,
    Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq]

omit [Fintype X] [Nonempty X] in
theorem collision_cost {C : ℝ} (hc : 0 ≤ C) {f g : (J → I) → ℝ}
    (h0 : ∀ s, Function.Injective s → f s ≤ g s) (h1 : ∀ s, f s ≤ g s + C) :
    (𝔼 s, f s) ≤ (𝔼 s, g s) + ((Fintype.card J:ℝ)^2 / Fintype.card I) * C := by
  let b (s : J → I) (i j : J) := if i ≠ j ∧ s i = s j then (1:ℝ) else 0
  have hb (s : J → I) (i j : J) : 0 ≤ b s i j := by unfold b; split <;> norm_num
  have h (s : J → I) : f s ≤ g s + (∑ i, ∑ j, b s i j) * C := by
    by_cases hs : Function.Injective s
    · exact (h0 s hs).trans (le_add_of_nonneg_right (mul_nonneg
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hb _ _ _) hc))
    unfold Function.Injective at hs
    push Not at hs
    obtain ⟨i,j,he,hij⟩ := hs
    have h2 : 1 ≤ ∑ i, ∑ j, b s i j := by
      rw [← show b s i j = 1 by simp [b,he,hij]]
      refine le_trans ?_ (single_le_sum
        (f:=fun i => ∑ j, b s i j) (fun _ _ => sum_nonneg fun _ _ => hb _ _ _) (mem_univ i))
      exact single_le_sum (f:=b s i) (fun _ _ => hb _ _ _) (mem_univ j)
    exact (h1 s).trans (add_le_add_right (le_mul_of_one_le_left hc h2) _)
  refine (expect_le_expect (fun s _ => h s)).trans ?_
  rw [expect_add_distrib,← expect_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ hc) _
  simp only [expect_sum_comm]
  calc
    _ ≤ ∑ _ : J, ∑ _ : J, 1 / (Fintype.card I:ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · simp [b,hij]
      · simpa [b,hij] using (collision_pair (I:=I) hij).le
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
      ring


def responses {X Y J : Type} [Fintype J] (p : X → Y → ℝ) (x : J → X) (y : J → Y) :=
  ∏ j, p (x j) (y j)

omit [Fintype X] [Nonempty X] in
theorem responses_prob {p : X → Y → ℝ} (hp : ∀ i, Prob (p i)) (x : J → X) :
    Prob (responses p x) := by
  refine ⟨fun y => prod_nonneg fun j _ => (hp _).1 _,?_⟩
  simp only [responses,← Fintype.prod_sum (fun j => p (x j)),(hp _).2,prod_const_one]

variable {r : ℕ}

omit [Nonempty X] in
theorem joined (F : (Fin r → X) → (Fin r → Y) → ℝ) (p : X → Y → ℝ) :
    (∑ z : Fin r → X × Y, iid (recordLaw p) z * F (Prod.fst ∘ z) (Prod.snd ∘ z)) =
        𝔼 x, ∑ y, responses p x y * F x y := by
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => X) (fun _ => Y)
  rw [← flat_sum]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun z => ?_
  simp only [iid,recordLaw,prod_mul_distrib,flat,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow,inv_pow,mul_assoc]
  rfl

namespace Table

def answers {I X Y : Type} (T : (I → X) → I → Y) (x : Fin r → X)
    (s : Fin r → I) (u : I → X) : Fin r → Y := T (plant s u x) ∘ s

variable (T : (I → X) → I → Y)

omit [Fintype Y] in
theorem insert_cost {F : (Fin r → X) → (Fin r → Y) → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (hF : ∀ x y, |F x y| ≤ C) :
    (𝔼 x, 𝔼 s, 𝔼 u, F x (answers T x s u)) ≤
      (𝔼 u, 𝔼 s : Fin r → I, F (u ∘ s) (T u ∘ s)) +
        (r^2 / (Fintype.card I:ℝ)) * (2*C) := by
  rw [expect_comm,expect_comm (f:=fun u s => F (u ∘ s) (T u ∘ s))]
  rw [← congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin r)]
  refine collision_cost (by positivity) (fun s hs => ?_) (fun s => ?_)
  · rw [expect_comm]
    have e := plant_equiv hs (fun u (_ : Fin r → X) => F (u ∘ s) (T u ∘ s))
    simp only [plant_at hs,expect_const univ_nonempty] at e
    exact e.le
  · have a : (𝔼 x, 𝔼 u, F x (answers T x s u)) ≤ C :=
      expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
        (le_abs_self _).trans (hF _ _)
    have b : |𝔼 u, F (u ∘ s) (T u ∘ s)| ≤ C :=
      (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hF _ _)
    linarith [(abs_le.mp b).1]

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X] in
/-- The full table has no information about which positions were planted.
The bound is uniform over even arbitrarily large finite input sets. -/
theorem planted (Y : Type) [Fintype Y] [Nonempty Y] (r : ℕ) {C ε : ℝ}
    (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I X : Type) [Fintype I] [Fintype X] [DecidableEq I]
      [Nonempty I] [Nonempty X], m ≤ Fintype.card I →
      ∀ (T : (I → X) → I → Y) (F : (Fin r → X) → (Fin r → Y) → ℝ) (B : ℝ),
      (∀ x y, |F x y| ≤ C) →
      (∀ p : X → Y → ℝ, (∀ x, Prob (p x)) →
        (𝔼 x, ∑ y, responses p x y * F x y) ≤ B) →
      (𝔼 x, 𝔼 s, 𝔼 u, F x (answers T x s u)) ≤ B + ε := by
  obtain ⟨a,ha⟩ := sampled Y r hc (half_pos he)
  obtain ⟨b,hb⟩ := exists_nat_gt ((r:ℝ)^2 * (2*C) / (ε/2))
  refine ⟨max a b,fun I X _ _ _ _ _ hm T F B hF hB => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  have base := ha I X h₁ T (fun z => F (Prod.fst ∘ z) (Prod.snd ∘ z)) B
    (fun _ => hF _ _) (fun p hp => (joined F p).le.trans (hB p hp))
  refine (insert_cost T hc hF).trans ((add_le_add_left base _).trans ?_)
  have e := (div_lt_iff₀ (half_pos he)).mp (hb.trans_le (Nat.cast_le.mpr h₂))
  have eb : (r^2 / (Fintype.card I:ℝ)) * (2*C) ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  linarith

end Table
end Werner.Matching
