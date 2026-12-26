module

public import Solution.Drop
public import Solution.Choices
import Mathlib.Tactic.Positivity

/-!
# A one-sided exclusion test for many-copy Bell nonlocality

The program y on Bob's side comes with a signed resolution of a large
part of his space. A choice of one answer per program on Alice's side
comes with a signed resolution of the identity. Corresponding labels
are forbidden by the state. There is no bound on the coefficients in
the resolutions. Only Bob's missed probability enters the criterion.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Werner.Exclusion

variable {H K Y Z : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
  [Fintype Y] [Fintype Z] {r b : ℕ} {T : Mat (H × K)} {e q : ℝ}

def Offer.part {H B : Type} [Fintype B] (o : Offer H B r) (a : B) (U : Mat H) : Prop :=
  U = o.low a ∨ U = o.high a

structure Test (T : Mat (H × K)) (Y Z : Type) [Fintype Y] [Fintype Z]
    (r b : ℕ) (e : ℝ) where
  alice : (Y → Z) → Offer H Y r
  bob : Y → Offer K Z b
  full : ∀ f, (alice f).target = 1
  fail : Y → Mat K
  failPos : ∀ y, (fail y).PosSemidef
  norm : ∀ y, (bob y).target + fail y = 1
  cost : ∀ y, marginal T (fail y) ≤ e
  excludes : ∀ f y A B, (alice f).part y A → (bob y).part (f y) B → value T A B = 0

/-- The concrete consequence of Bell locality used by the test. -/
def Tables (T : Mat (H × K)) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (M : X → A → Mat H) (D : Y → B → Mat K),
    (∀ x a, (M x a).PosSemidef) → (∀ x, ∑ a, M x a = 1) →
    (∀ y b, (D y b).PosSemidef) → (∀ y, ∑ b, D y b = 1) →
    Mixture (fun x y a b => (value T (M x a) (D y b)).re)

namespace Test
variable (t : Test T Y Z r b e) {C : Type} [Fintype C] [DecidableEq C]

def aliceOK (x : AskA (Fin r) C Y Z) (a : ReplyA (Fin r) Y) (s : Fin r × C) (U : Mat H) :=
  s = (a.1,(x a.1).1) ∧ (t.alice (x a.1).2).part a.2 U

def bobOK (y : AskB (Fin r) C Y) (a : C × Z) (s : Fin r × C) (U : Mat K) :=
  s = (y.1,a.1) ∧ (t.bob (y.2 a.1)).part a.2 U

theorem alice_play (hr : 0 < r) (x : AskA (Fin r) C Y Z) :
    Plays (t.aliceOK x) 1 := by
  let pick (i : Fin r) := (i,(x i).1)
  have hi : Function.Injective pick := fun _ _ eq => congrArg Prod.fst eq
  have card : r ≤ (univ.image pick).card := by simp [card_image_of_injective _ hi]
  have fit : ∀ i ∈ univ.image pick, Fits (t.aliceOK x)
      (fun i : Fin r × C => t.alice (x i.1).2) i := by
    intro i hh a
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact ⟨(j,a),⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩
  simpa only [t.full,ite_self,box_one] using
    select_site _ _ (fun _ => 1) (fun _ => PosSemidef.one) fit hr card

theorem bob_play (ht : T.PosSemidef) (h1 : T.trace = 1) (hb : 0 < b)
    (he : 0 ≤ e) (hq : 0 < q) (hq' : q ≤ 1) (y : AskB (Fin r) C Y) :
    ∃ D : ReplyB C Z → Mat (Fin r × C → K), (∀ a, (D a).PosSemidef) ∧ (∑ a, D a = 1) ∧
      (∀ a, Piece (t.bobOK y a) (D (some a))) ∧
      marginal (copies (Fin r × C) T) (D none) ≤ (q^b)⁻¹ * (q+e)^(Fintype.card C) := by
  let pick (i : C) := (y.1,i)
  have hi : Function.Injective pick := fun _ _ eq => congrArg Prod.snd eq
  have card : (univ.image pick).card = Fintype.card C :=
    (card_image_of_injective _ hi).trans card_univ
  have fit : ∀ i ∈ univ.image pick, Fits (t.bobOK y)
      (fun i : Fin r × C => t.bob (y.2 i.2)) i := by
    intro i hh a
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact ⟨(j,a),⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩
  rw [← card]
  exact with_failure ht h1 _ (fun i => t.fail (y.2 i.2)) (fun _ => t.failPos _)
    (fun _ => t.norm _) (fun _ => t.cost _) he hq hq' _ fit hb

omit [Fintype C] [DecidableEq C] in
theorem hit {x : AskA (Fin r) C Y Z} {y : AskB (Fin r) C Y} {a : ReplyA (Fin r) Y}
    (hc : a.1 = y.1) (hy : a.2 = y.2 (x a.1).1)
    (i j : Fin r × C) (A : Mat H) (B : Mat K)
    (ha : t.aliceOK x a i A) (hb : t.bobOK y ((x a.1).1,(x a.1).2 a.2) j B) :
    i = j ∧ value T A B = 0 := by
  refine ⟨ha.1.trans ((congrArg (fun r => (r,(x a.1).1)) hc).trans hb.1.symm),?_⟩
  apply t.excludes _ _ _ _ ha.2
  have eq := hb.2
  change (t.bob (y.2 (x a.1).1)).part ((x a.1).2 a.2) B at eq
  rwa [← hy] at eq

theorem violates [Nonempty Y] [Nonempty Z] (ht : T.PosSemidef) (h1 : T.trace = 1)
    (hr : 0 < r) (hb : 0 < b) (he : 0 ≤ e) (hsmall : Fintype.card Y * e < 1)
    (t : Test T Y Z r b e) :
    ∃ n : ℕ, 0 < n ∧ ¬ Tables (copies (Fin r × Fin n) T) := by
  classical
  let _ : NeZero r := ⟨hr.ne'⟩
  obtain ⟨q,hq,hq',n,hn,small⟩ := enough_columns r b (Fintype.card Y) he hsmall
  let _ : NeZero n := ⟨hn.ne'⟩
  let X := AskA (Fin r) (Fin n) Y Z
  let J := AskB (Fin r) (Fin n) Y
  let I := Fin r × Fin n
  choose M hM full using (fun x : X => t.alice_play hr x)
  choose D hD norm good bound using (fun y : J => t.bob_play ht h1 hb he hq hq' y)
  refine ⟨n,hn,?_⟩
  intro loc
  have law := loc M D (fun x a => (hM x a).psd) full hD norm
  let x₀ : X := Classical.arbitrary _
  have none : ∀ x y a u, collision x y a u →
      (value (copies I T) (M x a) (D y u)).re = 0 := by
    rintro x y a u ⟨h1,h2,rfl⟩
    rw [vanishes (hM x a) (good y _) (t.hit h1 h2),Complex.zero_re]
  have no := one_failure _ law none x₀
  have cost (y : J) : (∑ a, (value (copies I T) (M x₀ a) (D y Option.none)).re) ≤
      (q^b)⁻¹ * (q+e)^n := by
    change (∑ a, (bilinear (copies I T) (M x₀ a) (D y Option.none)).re) ≤ _
    rw [← Complex.re_sum,← LinearMap.sum_apply,← map_sum,full]
    change marginal (copies (Fin r × Fin n) T) (D y Option.none) ≤ _
    simpa only [Fintype.card_fin] using bound y
  apply (not_lt_of_ge (no.trans (sum_le_sum (fun y _ => cost y))))
  rw [sum_const,card_univ,nsmul_eq_mul]
  simpa only [AskB,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow] using small

end Test
end Werner.Exclusion
