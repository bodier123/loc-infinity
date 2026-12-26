module

public import Solution.Steering.Marginal
public import Solution.Steering.Star
public import Solution.Exclusion

/-!
# The star inequality

All leaf questions are independent. Under locality of every power of the
edge, every linear test valid against separate leaves and a common center is
valid on the quantum star. No independence of the two tables is assumed.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat box copies value Tables)
open Matching (Prob)

variable {I X A Y B H K : Type} [Fintype I] [DecidableEq I]
  [DecidableEq H] [DecidableEq K] [Fintype H] [Fintype K]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype X] [Fintype Y] [Nonempty X] {n : ℕ}

def place {I J K Y B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq K] [Nonempty B] [DecidableEq B]
    (D : Y → B → Mat (J → K)) (z : (J → I) × Y) (b : B) : Mat (I → K) :=
  open scoped Classical in
  if Function.Injective z.1 then pad z.1 (D z.2 b)
    else if b = Classical.arbitrary B then 1 else 0

omit [Fintype Y] in
theorem Menu.place {D : Y → B → Mat (Fin n → K)} (hd : Menu D) :
    Menu (place (I:=I) D) := by
  classical
  refine ⟨fun z b => ?_,fun z => ?_⟩
  · unfold Steering.place
    split
    next hs => exact pad_pos hs (hd.pos _ _)
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · by_cases hs : Function.Injective z.1
    · simp only [Steering.place,if_pos hs,← map_sum,hd.total,pad_one hs]
    · simp [Steering.place,hs]

omit [Nonempty A] [Nonempty B] in
theorem sum_choices {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    {f : Ω → A} {g : Ω → B} {P : A → B → ℝ}
    (h : ∀ a b, P a b = ∑ j, w j * (if a = f j then if b = g j then 1 else 0 else 0))
    (G : A → B → ℝ) :
    (∑ a, ∑ b, P a b * G a b) = ∑ j, w j * G (f j) (g j) := by
  simp only [h,Finset.sum_mul]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (f j)]
  · simp [ite_mul,mul_ite]
  · intro a _ ha; simp [ha]
  · simp

/-- The star may have any finite number of leaves, with an arbitrary
joint menu at its center. -/
theorem star_nonneg {T : Mat (H × K)} (ht : T.trace = 1)
    (htab : ∀ (m : ℕ) [NeZero m], Tables (Exclusion.copies (Fin m) T))
    {M : X → A → Mat H} (hm : Menu M)
    {D : Y → B → Mat (Fin n → K)} (hd : Menu D)
    (G : (Fin n → X) → (Fin n → A) → Y → B → ℝ)
    (test : ∀ d : Y → B, ∀ p : Fin n → X → A → ℝ, (∀ i x, Prob (p i x)) →
      0 ≤ ∑ x, ∑ a, (∏ i, p i (x i) (a i)) * ∑ y, G x a y (d y)) :
    0 ≤ ∑ x, ∑ a, ∑ y, ∑ b,
      (value (Exclusion.copies (Fin n) T) (listMenu M x a) (D y b)).re * G x a y b := by
  classical
  let F x a (d : Y → B) := ∑ y, G x a y (d y)
  let L (x : Fin n → X) := ∑ a, ∑ y, ∑ b,
    (value (Exclusion.copies (Fin n) T) (listMenu M x a) (D y b)).re * G x a y b
  have good : 0 ≤ 𝔼 x, L x := by
    refine finite_star F test fun m _ => ?_
    obtain ⟨Ω,_,w,S,R,hw,htot,hp⟩ :=
      htab m (listMenu M) (place D) hm.list.pos hm.list.total hd.place.pos hd.place.total
    let Q (i : Ω) (s : Fin n → Fin m) (y) := R i (s,y)
    refine ⟨Ω,inferInstance,w,S,Q,⟨hw,htot⟩,fun s hs => ?_⟩
    rw [← mean_select hs L]
    refine expect_congr rfl fun u _ => ?_
    simp only [F,Finset.mul_sum]
    rw [sum_comm]
    unfold L
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have he := sum_choices (w:=w) (f:=fun i => S i u) (g:=fun i => R i (s,y))
      (hp u (s,y)) (fun a b => G (u ∘ s) (a ∘ s) y b)
    simp only [place,if_pos hs] at he
    unfold Q
    rw [← he,sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun b _ => list_payoff hm hs u ht (D y b) (fun a => G (u ∘ s) a y b)
  rw [Fintype.expect_eq_sum_div_card] at good
  rw [le_div_iff₀ (by positivity),zero_mul] at good
  exact good

end Werner.Steering
