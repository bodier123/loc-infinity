module

public import Solution.Matching.Classical
public import Solution.Choices

/-!
# Coins of the verifier

Draw all physical indices first, then choose the active positions.
This order makes the event that the measurements use disjoint
registers independent of all measurement settings.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators

namespace Werner.Matching.Game

abbrev Places (k r m : ℕ) := (Fin r ⊕ Fin m ⊕ Fin m) × Fin k
abbrev Labels (k r m : ℕ) (D : Type) := Places k r m → D
abbrev Picks (r m : ℕ) := Fin r → Fin m
abbrev LabList (k m : ℕ) (D X : Type) := Fin m → Question k D X
abbrev Replies (m : ℕ) (Y : Type) := Fin m → Y

abbrev Coins (k r m : ℕ) (D X : Type) :=
  Labels k r m D × Picks r m × Picks r m × Perms k r ×
    (Fin m → X) × (Fin m → X) × (Fin r → X) × (Fin r → X)

abbrev Full (k r m : ℕ) (D X : Type) :=
  Draw k r D X × Picks r m × LabList k m D X × Picks r m × LabList k m D X

variable {k r m : ℕ} {D X Y C : Type}

def activeIndex (d : Labels k r m D) (j : Fin r) (i : Fin k) := d (.inl j,i)

def dummiesA (d : Labels k r m D) (u : Fin m → X) : LabList k m D X :=
  fun a => (fun i => d (.inr (.inl a),i),u a)

def dummiesB (d : Labels k r m D) (v : Fin m → X) : LabList k m D X :=
  fun a => (fun i => d (.inr (.inr a),i),v a)

def reorder : Coins k r m D X ≃ Full k r m D X where
  toFun
    | (d,s,t,σ,u,v,x,z) => ((σ,activeIndex d,x,z),s,dummiesA d u,t,dummiesB d v)
  invFun
    | ((σ,g,x,z),s,U,t,V) =>
      ((fun p => Sum.elim (fun j => g j p.2)
         (Sum.elim (fun a => (U a).1 p.2) (fun a => (V a).1 p.2)) p.1),
        s,t,σ,Prod.snd ∘ U,Prod.snd ∘ V,x,z)
  left_inv := by
    rintro ⟨d,s,t,σ,u,v,x,z⟩
    refine Prod.ext ?_ rfl
    funext ⟨a,i⟩
    rcases a with j|a|a <;> rfl
  right_inv := by rintro ⟨⟨σ,g,x,z⟩,s,U,t,V⟩; rfl

def listA (d : Labels k r m D) (s : Picks r m) (σ : Perms k r)
    (u : Fin m → X) (x : Fin r → X) : LabList k m D X :=
  plant s (dummiesA d u) (fun j => (shuffle σ (activeIndex d) j,x j))

def listB (d : Labels k r m D) (t : Picks r m)
    (v : Fin m → X) (z : Fin r → X) : LabList k m D X :=
  plant t (dummiesB d v) (fun j => (activeIndex d j,z j))

abbrev Law (k m : ℕ) (D X Y : Type) :=
  LabList k m D X → LabList k m D X → Replies m Y → Replies m Y → ℝ

variable [Fintype X] [Fintype C] [Fintype Y]

def scored (F : Score k X Y C) (P : Law k m D X Y) (d : Labels k r m D)
    (s t : Picks r m) (σ : Perms k r) (u v : Fin m → X) (x z : Fin r → X) :=
  ∑ a, ∑ b, P (listA d s σ u x) (listB d t v z) a b * points F σ x z (a ∘ s) (b ∘ t)

def tested (F : Score k X Y C) (P : Law k m D X Y) (d : Labels k r m D)
    (s t : Picks r m) :=
  𝔼 σ, 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 z, scored F P d s t σ u v x z

variable [Fintype D]

def result (F : Score k X Y C) (P : Law k m D X Y) (r : ℕ) :=
  𝔼 d : Labels k r m D, 𝔼 s, 𝔼 t, tested F P d s t

def fixed (F : Score k X Y C) (S T : LabList k m D X → Replies m Y) (d : Labels k r m D)
    (s t : Picks r m) (σ : Perms k r) (u v : Fin m → X) (x z : Fin r → X) :=
  points F σ x z (S (listA d s σ u x) ∘ s) (T (listB d t v z) ∘ t)

theorem fixed_eq (F : Score k X Y C) (S T : LabList k m D X → Replies m Y) :
    (𝔼 d : Labels k r m D, 𝔼 s, 𝔼 t, 𝔼 σ, 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 z, fixed F S T d s t σ u v x z) =
    pay (Table.active S ∘ left) (Table.active T ∘ right) (payoff (r:=r) F) := by
  let f : Full k r m D X → ℝ := fun ⟨w,s,U,t,V⟩ =>
    payoff F w (Table.answers S (left w) s U) (Table.answers T (right w) t V)
  have e := Fintype.expect_equiv reorder (fun p => f (reorder p)) f (fun _ => rfl)
  simp only [Coins,Full,avg_pair] at e
  simp only [pay,Function.comp_apply,Table.active_test,avg_pair]
  exact e

variable [DecidableEq Y] {P : Law k m D X Y}

omit [Fintype D] [Fintype X] [Fintype C] in
theorem play_mixture {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    {S T : Ω → LabList k m D X → Replies m Y}
    (hp : ∀ x y a b, P x y a b = ∑ i, w i *
      (if a = S i x then if b = T i y then 1 else 0 else 0))
    (x z : LabList k m D X) (G : Replies m Y → Replies m Y → ℝ) :
    (∑ a, ∑ b, P x z a b * G a b) = ∑ i, w i * G (S i x) (T i z) := by
  simp only [hp,sum_mul,sum_comm (s:=(univ : Finset (Replies m Y))) (t:=(univ : Finset Ω))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (S i x)]
  · simp [ite_mul,mul_ite]
  · intro a _ h
    simp [h]
  · simp

theorem mixture_bound {F : Score k X Y C} (hP : Exclusion.Mixture P) {B : ℝ}
    (h : ∀ S T : LabList k m D X → Replies m Y,
       pay (Table.active S ∘ left) (Table.active T ∘ right) (payoff (r:=r) F) ≤ B) :
    result F P r ≤ B := by
  obtain ⟨Ω,_,w,S,T,hw,ht,hp⟩ := hP
  have e (d : Labels k r m D) (s t : Picks r m) (σ : Perms k r)
      (u v : Fin m → X) (x z : Fin r → X) :
      scored F P d s t σ u v x z = ∑ i, w i * fixed F (S i) (T i) d s t σ u v x z := by
    exact play_mixture hp _ _ (fun a b => points F σ x z (a ∘ s) (b ∘ t))
  simp only [result,tested,e,expect_sum_comm,← mul_expect,fixed_eq]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (S i) (T i)) (hw i)).trans_eq ?_
  rw [← sum_mul,ht,one_mul]

end Werner.Matching.Game
