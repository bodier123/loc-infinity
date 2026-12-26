module

public import Solution.Matching.Labels
import Mathlib.Tactic.Positivity

/-!
# The active part of the finite game

The verifier chooses the matching, physical labels and both lists of
settings. Only the labels and settings on one side are shown to that
laboratory. The same vector of real scores is used on both sides.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators

namespace Werner.Matching

theorem finiteBound {A : Type} [Finite A] (f : A → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, |f a| ≤ B := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun a => |f a|)).bddAbove
  exact ⟨max b 0,le_max_right _ _, fun a => (show |f a| ≤ b from hb ⟨a,rfl⟩).trans
    (le_max_left _ _)⟩

theorem avg_join {I U X : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype X]
    (f : (I → U × X) → ℝ) :
    (𝔼 y, f y) = 𝔼 u : I → U, 𝔼 x : I → X, f (fun i => (u i,x i)) := by
  rw [← Fintype.expect_equiv (separate I U X).symm (fun p => f ((separate I U X).symm p))
      f (fun _ => rfl),avg_pair]
  rfl

namespace Game

abbrev Score (k : ℕ) (X Y C : Type) := X → Y → (Fin k → C) → ℝ
abbrev Question (k : ℕ) (D X : Type) := (Fin k → D) × X
abbrev Perms (k r : ℕ) := Fin k → Equiv.Perm (Fin r)
abbrev Draw (k r : ℕ) (D X : Type) :=
  Perms k r × (Fin r → Fin k → D) × (Fin r → X) × (Fin r → X)

variable {k r : ℕ} {D X Y C : Type}

def left (w : Draw k r D X) : Fin r → Question k D X := fun j =>
  (shuffle w.1 w.2.1 j,w.2.2.1 j)

def right (w : Draw k r D X) : Fin r → Question k D X := fun j =>
  (w.2.1 j,w.2.2.2 j)

def row (F : Score k X Y C) (x : Fin r → X) (a : Fin r → Y) (c : Fin r → Fin k → C) :=
  ∏ j, F (x j) (a j) (c j)

variable [Fintype C]

def points (F : Score k X Y C) (σ : Perms k r) (x z : Fin r → X) (a b : Fin r → Y) :=
  ∑ c : Fin r → Fin k → C, row F x a (shuffle σ c) * row F z b c

def payoff (F : Score k X Y C) (w : Draw k r D X) :=
  points F w.1 w.2.2.1 w.2.2.2

variable [Fintype D] [Fintype X] [Fintype Y]

theorem points_bounded (F : Score k X Y C) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : Perms k r) x z a b, |points F σ x z a b| ≤ B := by
  obtain ⟨B,h,hb⟩ := finiteBound
    (fun w : Perms k r × (Fin r → X) × (Fin r → X) × (Fin r → Y) × (Fin r → Y) =>
      points F w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
  exact ⟨B,h,fun σ x z a b => hb (σ,x,z,a,b)⟩

variable [Nonempty X]

theorem uniform_left : Uniform (left (D:=D) (X:=X) (k:=k) (r:=r)) := by
  intro f
  rw [avg_join f]
  unfold left
  simp only [Draw,avg_pair,expect_const univ_nonempty]
  have h (σ : Perms k r) :=
    Fintype.expect_equiv (shuffleEquiv (K:=D) σ)
      (fun u => 𝔼 x : Fin r → X, f (fun j => (shuffle σ u j,x j)))
      (fun u => 𝔼 x : Fin r → X, f (fun j => (u j,x j))) (fun _ => rfl)
  simp only [h,expect_const univ_nonempty]

theorem uniform_right : Uniform (right (D:=D) (X:=X) (k:=k) (r:=r)) := by
  intro f
  rw [avg_join f]
  unfold right
  simp only [Draw,avg_pair,expect_const univ_nonempty]

def decode (F : Score k X Y C) (p : X → Y → ℝ) (c : Fin k → C) :=
  𝔼 x, ∑ y, p x y * F x y c

def ProductBound (F : Score k X Y C) (W : ℝ) :=
  ∀ p : X → Y → ℝ, (∀ x, Prob (p x)) → Bound (liftReal (decode F p)) W

def conditional (F : Score k X Y C) (p : Question k D X → Y → ℝ) (u : Fin k → D) :=
  decode F (fun x => p (u,x))

theorem decode_bound (F : Score k X Y C) :
    ∃ R : ℝ, ∀ p : X → Y → ℝ, (∀ x, Prob (p x)) → (∑ c, decode F p c ^ 2) ≤ R := by
  obtain ⟨B,_,hb⟩ := finiteBound (fun z : X × Y × (Fin k → C) => F z.1 z.2.1 z.2.2)
  refine ⟨∑ _ : Fin k → C, B^2,fun p hp => sum_le_sum fun c _ => ?_⟩
  have h : |decode F p c| ≤ B := (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun x _ => (hp x).sum_bound fun y => hb (x,y,c))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

omit [Nonempty X] [Fintype C] [Fintype D] in
theorem row_independent (F : Score k X Y C) (p : Question k D X → Y → ℝ)
    (u : Fin r → Fin k → D) (c : Fin r → Fin k → C) :
    (𝔼 x : Fin r → X, ∑ a, responses p (fun j => (u j,x j)) a * row F x a c) =
      ∏ j, conditional F p (u j) (c j) := by
  simp only [conditional,decode]
  rw [← avg_prod (fun j x => ∑ y, p (u j,x) y * F x y (c j))]
  simp only [responses,row,Fintype.prod_sum,prod_mul_distrib]

end Game
end Werner.Matching
