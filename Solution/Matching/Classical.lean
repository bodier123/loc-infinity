module

public import Solution.Matching.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Classical upper bound for the finite game

The product-test hypothesis concerns just one group. The conclusion
bounds both players, with arbitrary joint answers on their entire lists.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators

namespace Werner.Matching.Game

private theorem factor {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
    (p q : X → Y → ℝ) (a b : X → Y → U → ℝ) :
    (𝔼 x, 𝔼 z, ∑ u, p x u * ∑ v, q z v * ∑ c, a x u c * b z v c) =
      ∑ c, (𝔼 x, ∑ u, p x u * a x u c) * (𝔼 z, ∑ v, q z v * b z v c) := by
  simp only [expect_mul_expect,← expect_sum_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun z _ => ?_
  conv_rhs => simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (f:=fun c u => ∑ v, p x u * a x u c * (q z v * b z v c))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun c _ => by ring

variable {D X Y C : Type} [Fintype D] [Fintype X] [Fintype Y] [Fintype C]
  {k r : ℕ} {W V : ℝ}

theorem independent (F : Score k X Y C) (p q : Question k D X → Y → ℝ) :
    pay (responses p ∘ left) (responses q ∘ right) (payoff (D:=D) (r:=r) F) =
      𝔼 σ : Perms k r, ∑ b : Fin r → Fin k → D × C,
        (∏ j, labelled (conditional F p) (shuffle σ b j)) *
          ∏ j, labelled (conditional F q) (b j) := by
  unfold pay
  simp only [Draw,avg_pair,Function.comp_apply,payoff,labelled_shuffle]
  refine expect_congr rfl fun σ _ => expect_congr rfl fun u _ => ?_
  let P (x : Fin r → X) := responses p (fun j => (shuffle σ u j,x j))
  let Q (z : Fin r → X) := responses q (fun j => (u j,z j))
  refine Eq.trans (factor P Q (fun x a c => row F x a (shuffle σ c)) (row F)) ?_
  simp only [P,Q,row_independent]

variable [Nonempty X]

theorem ProductBound.small {F : Score k X Y C} (hF : ProductBound F W)
    (hw : 0 ≤ W) (h : W < V) :
    ∀ᶠ r : ℕ in atTop, ∀ (D : Type) [Fintype D] [Nonempty D]
      (p q : Question k D X → Y → ℝ), (∀ a, Prob (p a)) → (∀ a, Prob (q a)) →
        pay (responses p ∘ left) (responses q ∘ right) (payoff (D:=D) (r:=r) F) ≤ V^r := by
  obtain ⟨R,hR⟩ := decode_bound F
  refine (shuffle_eventually k hw h R).mono ?_
  intro r hr D _ _ p q hp hq
  rw [independent]
  refine hr _ _ (labelled_bound fun u => hF _ (fun x => hp (u,x))) ?_
    (labelled_bound fun u => hF _ (fun x => hq (u,x))) ?_
  · rw [labelled_size]
    exact expect_le univ_nonempty fun u _ => hR _ (fun x => hp (u,x))
  · rw [labelled_size]
    exact expect_le univ_nonempty fun u _ => hR _ (fun x => hq (u,x))

/-- Full classical bound. The active length r and score bound can be
fixed before choosing the requested error and both larger alphabets. -/
theorem ProductBound.lists [Nonempty Y] {F : Score k X Y C} (hF : ProductBound F W)
    (hw : 0 ≤ W) (h : W < V) :
    ∀ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → 0 < m →
      ∀ (D : Type) [Fintype D] [Nonempty D]
        (S T : (Fin m → Question k D X) → Fin m → Y),
        pay (Table.active S ∘ left) (Table.active T ∘ right) (payoff (D:=D) (r:=r) F) ≤
          V^r + 2*ε := by
  refine (hF.small hw h).mono ?_
  intro r hr ε he
  obtain ⟨B,hb,hB⟩ := points_bounded F r
  obtain ⟨m₀,hs⟩ := Table.replacement Y r hb he
  refine ⟨m₀,fun m hm hm' D _ _ S T => ?_⟩
  let : NeZero m := ⟨hm'.ne'⟩
  exact Table.both hs (by simpa using hm : m₀ ≤ Fintype.card (Fin m)) left right
    uniform_left uniform_right _ (fun w => hB w.1 w.2.2.1 w.2.2.2) (hr D) S T

end Werner.Matching.Game
