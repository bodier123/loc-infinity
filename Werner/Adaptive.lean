module

public import Werner.Bell

@[expose] public section
/-!
Fresh adaptive blocks. This is a score-level composition theorem.
Every split must disintegrate the *same* root prior. A branch's signed
score is evaluated only after averaging its continuations over the rest.
The induction must not multiply a continuation inequality by a signed p.
-/
noncomputable section
open Finset
namespace Werner

/-- A split of a prior into the next fresh block and the remaining sites.
Only the tower identity on continuous test functions is required. -/
structure Split {Ω U V : Type} [TopologicalSpace Ω] [TopologicalSpace U]
    [TopologicalSpace V] (μ : Mean Ω) (ν : Mean U) (ρ : Mean V) where
  join : U → C(V,Ω)
  avg : C(Ω,ℝ) → C(U,ℝ)
  slice : ∀ f z, avg f z = ρ.E (f.comp (join z))
  tower : ∀ f, ν.E (avg f) = μ.E f

/-- This property can be established once for a cap and used at arbitrary depth. -/
def Handles (cap : ℕ) : Prop :=
  ∀ {Ω I : Type} [TopologicalSpace Ω] [Fintype I] (μ : Mean Ω)
    (p r : I → C(Ω,ℝ)) (n : ℕ), n ≤ cap → PairData μ n p r →
    (∀ z, ∑ i, p i z = 1) → ∀ g : C(Ω,ℝ), (∀ i z, r i z ≤ g z) →
    μ.E (∑ i, p i*r i) ≤ μ.E g

theorem handles231 : Handles 231 := by
  intro Ω I _ _ μ p r n hn h hp g hg
  exact certified_support hn μ p r g hp hg h

/-- A derivation of a score by a finite adaptive protocol. The last argument
is an envelope on the original seed, such as the maximum terminal reward.
There is no common partition requirement across subtrees or questions.
The size cap governs the reserve constructor. Direct pair estimates can
use their own range on each branch. -/
inductive Play (cap : ℕ) :
    {Ω : Type} → [TopologicalSpace Ω] → Mean Ω → ℝ → C(Ω,ℝ) → Prop
  | finish {Ω : Type} [TopologicalSpace Ω] (μ : Mean Ω) (reward f : C(Ω,ℝ))
      (bounded : reward ≤ f) : Play cap μ (μ.E reward) f
  | block {Ω U V I : Type} [TopologicalSpace Ω] [TopologicalSpace U]
      [TopologicalSpace V] [Fintype I] {μ : Mean Ω} {ν : Mean U} {ρ : Mean V}
      (split : Split μ ν ρ) (f : C(Ω,ℝ)) (p r : I → C(U,ℝ))
      (size : ℕ) (small : size ≤ cap) (mass : ∀ z, ∑ i, p i z = 1)
      (cert : PairData ν size p r)
      (rest : ∀ i z, Play cap ρ (r i z) (f.comp (split.join z))) :
        Play cap μ (ν.E (∑ i, p i*r i)) f
  | pairs {Ω U V I : Type} [TopologicalSpace Ω] [TopologicalSpace U]
      [TopologicalSpace V] [Fintype I] {μ : Mean Ω} {ν : Mean U} {ρ : Mean V}
      (split : Split μ ν ρ) (f : C(Ω,ℝ)) (p r : I → C(U,ℝ))
      (mass : ∀ z, ∑ i, p i z = 1)
      (cert : ∀ i j, 0 ≤ ν.E (p i*p j * |r i-r j|))
      (rest : ∀ i z, Play cap ρ (r i z) (f.comp (split.join z))) :
        Play cap μ (ν.E (∑ i, p i*r i)) f

theorem Play.sound {cap : ℕ} (ok : Handles cap) {Ω : Type} [TopologicalSpace Ω]
    {μ : Mean Ω} {v : ℝ} {f : C(Ω,ℝ)} (tree : Play cap μ v f) : v ≤ μ.E f := by
  induction tree with
  | finish μ _ _ h => exact μ.mono h
  | block split f p r n hn mass cert _ ih =>
    rw [← split.tower f]
    apply ok _ p r n hn cert mass
    intro i z
    rw [split.slice]
    exact ih i z
  | pairs split f p r mass cert _ ih =>
    rw [← split.tower f]
    refine Werner.support _ p r (split.avg f) mass ?_ cert
    intro i z
    rw [split.slice]
    exact ih i z

variable {Ω X Y A B : Type} [TopologicalSpace Ω]
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem adaptive_local {cap : ℕ} (ok : Handles cap)
    (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (tree : ∀ (g : Behavior X Y A B) (x : X),
      Play cap μ (rowScore P g x) (best R g x)) : InLocalHull P :=
  local_of_rows P μ R fun g x => (tree g x).sound ok

/-- No depth or total-site bound. The input is a derivation for each reward
and row. Physical realization of these derivations is an additional obligation. -/
theorem adaptive231 (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (tree : ∀ (g : Behavior X Y A B) (x : X),
      Play 231 μ (rowScore P g x) (best R g x)) : InLocalHull P :=
  adaptive_local handles231 P μ R tree

end Werner
