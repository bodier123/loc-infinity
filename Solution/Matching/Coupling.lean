module

public import Solution.Matching.Plant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two lists with arbitrarily coupled active inputs

The verifier can correlate the planted groups in the two laboratories
arbitrarily, provided the active inputs in each lab separately are iid.
The estimate is uniform over the verifier, the tables and the input alphabet.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

variable {Ω X Y I : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype I]

def Uniform (x : Ω → X) := ∀ f : X → ℝ, (𝔼 w, f (x w)) = 𝔼 a, f a

theorem Uniform.prod {D : Type} [Fintype D] [Nonempty D] (e : Ω ≃ X × D) :
    Uniform (fun w => (e w).1) := by
  intro f
  have h := Fintype.expect_equiv e (fun w => f (e w).1) (fun t => f t.1) (fun _ => rfl)
  simpa only [avg_pair,expect_const univ_nonempty] using h

open scoped Classical in
def fiber (x : Ω → X) (F : Ω → Y → ℝ) (a : X) (y : Y) :=
  (Fintype.card X : ℝ) * 𝔼 w, if x w = a then F w y else 0

omit [Fintype Y] in
theorem fiber_bound [Nonempty X] {x : Ω → X} (hx : Uniform x)
    {F : Ω → Y → ℝ} {C : ℝ} (hF : ∀ w y, |F w y| ≤ C) (a : X) (y : Y) :
    |fiber x F a y| ≤ C := by
  classical
  rw [fiber,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : (𝔼 w, |if x w = a then F w y else 0|) ≤ 𝔼 w, if x w = a then C else 0 := by
    refine expect_le_expect fun w _ => ?_
    split
    · exact hF _ _
    · simp
  refine (mul_le_mul_of_nonneg_left ((abs_expect_le _ _).trans h)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [hx (fun b => if b = a then C else 0),Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq']
  exact mul_div_cancel₀ _ (by positivity)

theorem fiber_eval [Nonempty X] (x : Ω → X) (F : Ω → Y → ℝ) (p : X → Y → ℝ) :
    (𝔼 a, ∑ y, p a y * fiber x F a y) = 𝔼 w, ∑ y, p (x w) y * F w y := by
  classical
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have el (a : X) (y : Y) :
      p a y * fiber x F a y = Fintype.card X * 𝔼 w, if x w = a then p a y * F w y else 0 := by
    rw [fiber,mul_left_comm, mul_expect]
    simp only [mul_ite,mul_zero]
  simp only [el,← mul_sum,← expect_sum_comm]
  rw [← mul_expect,expect_comm, mul_expect]
  refine expect_congr rfl fun w _ => ?_
  rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ h,sum_comm]
  exact sum_congr rfl fun y _ => Fintype.sum_ite_eq (x w) (fun a => p a y * F w y)

variable [DecidableEq I] [Nonempty I] [Nonempty X] {r : ℕ}

namespace Table

def active (T : (I → X) → I → Y) (x : Fin r → X) : (Fin r → Y) → ℝ :=
  freq (fun p : (Fin r → I) × (I → X) => answers T x p.1 p.2)

theorem active_prob (T : (I → X) → I → Y) (x : Fin r → X) :
    Prob (active T x) := freq_prob _

omit [Nonempty I] [Nonempty X] in
theorem active_test (T : (I → X) → I → Y) (x : Fin r → X) (f : (Fin r → Y) → ℝ) :
    ∑ y, active T x y * f y = 𝔼 s, 𝔼 u, f (answers T x s u) := by
  simpa only [avg_pair,active] using freq_test (fun p : (Fin r → I) × (I → X) =>
    answers T x p.1 p.2) f

/-- Compares the mean of the verifier's test against a full table with
its value against all one-group kernels. The other laboratory can already
be included in this test by averaging its answers given the active inputs. -/
def Replacement (Y : Type) [Fintype Y] (r m : ℕ) (C ε : ℝ) : Prop :=
  ∀ (I X Ω : Type) [Fintype I] [Fintype X] [Fintype Ω] [DecidableEq I]
    [Nonempty I] [Nonempty X], m ≤ Fintype.card I →
    ∀ (T : (I → X) → I → Y) (x : Ω → Fin r → X) (F : Ω → (Fin r → Y) → ℝ) (B : ℝ),
    Uniform x → (∀ w y, |F w y| ≤ C) →
    (∀ p : X → Y → ℝ, (∀ a, Prob (p a)) →
      (𝔼 w, ∑ y, responses p (x w) y * F w y) ≤ B) →
    (𝔼 w, ∑ y, active T (x w) y * F w y) ≤ B + ε

theorem replacement (Y : Type) [Fintype Y] [Nonempty Y] (r : ℕ)
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) : ∃ m, Replacement Y r m C ε := by
  obtain ⟨m,hm⟩ := planted Y r hc he
  refine ⟨m,fun I X Ω _ _ _ _ _ _ hi T x F B hx hF hB => ?_⟩
  rw [← fiber_eval x F (active T)]
  simp only [active_test]
  exact hm I X hi T _ B (fiber_bound hx hF) (fun p hp => (fiber_eval x F
    (responses p)).le.trans (hB _ hp))

end Table

theorem Prob.sum_bound {p : Y → ℝ} (h : Prob p) {f : Y → ℝ}
    {C : ℝ} (hf : ∀ y, |f y| ≤ C) : |∑ y, p y * f y| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, p y * C := sum_le_sum fun y _ => by
      rw [abs_mul,abs_of_nonneg (h.1 y)]
      exact mul_le_mul_of_nonneg_left (hf y) (h.1 y)
    _ = C := by rw [← sum_mul,h.2,one_mul]

def pay {Ω Y : Type} [Fintype Ω] [Fintype Y] (p q : Ω → Y → ℝ) (G : Ω → Y → Y → ℝ) :=
  𝔼 w, ∑ a, p w a * ∑ b, q w b * G w a b

theorem pay_swap (p q : Ω → Y → ℝ) (G : Ω → Y → Y → ℝ) :
    pay p q G = pay q p (fun w b a => G w a b) := by
  simp only [pay,mul_sum]
  refine expect_congr rfl fun w _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace Table

/-- No bound on the size of either input alphabet or the probability
of the matching is needed. Each table is told its whole list of inputs. -/
theorem both {m : ℕ} {C ε : ℝ} (hs : Replacement Y r m C ε)
    (hi : m ≤ Fintype.card I) (x z : Ω → Fin r → X) (hx : Uniform x) (hz : Uniform z)
    (G : Ω → (Fin r → Y) → (Fin r → Y) → ℝ) (hG : ∀ w a b, |G w a b| ≤ C)
    {B : ℝ} (hB : ∀ p q : X → Y → ℝ, (∀ i, Prob (p i)) → (∀ i, Prob (q i)) →
        pay (responses p ∘ x) (responses q ∘ z) G ≤ B)
    (S T : (I → X) → I → Y) :
    pay (active S ∘ x) (active T ∘ z) G ≤ B + 2*ε := by
  rw [show B + 2*ε = B + ε + ε by ring]
  refine hs I X Ω hi S x (fun w a => ∑ b, active T (z w) b * G w a b)
    _ hx (fun w a => (active_prob T _).sum_bound (hG w a)) ?_
  intro p hp
  change pay (responses p ∘ x) (active T ∘ z) G ≤ B + ε
  rw [pay_swap]
  refine hs I X Ω hi T z (fun w b => ∑ a, responses p (x w) a * G w a b)
    B hz (fun w b => (responses_prob hp _).sum_bound (fun a => hG w a b)) ?_
  intro q hq
  exact (pay_swap (responses p ∘ x) (responses q ∘ z) G).ge.trans (hB p q hp hq)

end Table
end Werner.Matching
