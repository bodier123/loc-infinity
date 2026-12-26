module

public import Solution.Steering.Matrices
public import Solution.Matching.Plant

/-!
# Steering inequalities

The hidden lab can either use a single joint state or be restricted to
mixtures of products. In both cases the table on the other side can see
the entire measurement and depends on the chosen menu and power.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat copies value box box_psd)
open Probes (eval)
open Matching (Prob)

variable {I X A H K : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype A]
    [Fintype H] [Fintype K] [DecidableEq H]

structure Menu (M : X → A → Mat H) : Prop where
  pos : ∀ x a, (M x a).PosSemidef
  total : ∀ x, ∑ a, M x a = 1

def cost (T : Mat (H × K)) (M : X → A → Mat H) (G : X → A → Mat K) :=
  ∑ x, ∑ a, (value T (M x a) (G x a)).re

/-- Dual tests for a common ensemble of *joint* hidden states. -/
def Simple (T : Mat (H × K)) : Prop :=
  ∀ (n : ℕ) [NeZero n] {X A : Type} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    [DecidableEq A] (M : X → A → Mat (Fin n → H)) (G : X → A → Mat (Fin n → K)),
    Menu M → (∀ x a, (G x a).IsHermitian) → (∀ d : X → A, (∑ x, G x (d x)).PosSemidef) →
    0 ≤ cost (copies (Fin n) T) M G

/-- Nonnegativity on every deterministic choice paired with a product of
positive factors, including unnormalized factors. -/
def ProductTest (G : X → A → Mat (I → K)) : Prop :=
  ∀ (d : X → A) (P : I → Mat K), (∀ i, (P i).PosSemidef) →
    0 ≤ eval (box P) (∑ x, G x (d x))

def Pass (T : Mat (H × (I → K))) : Prop :=
  ∀ {X A : Type} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A] [DecidableEq A]
    (M : X → A → Mat H) (G : X → A → Mat (I → K)),
    Menu M → (∀ x a, (G x a).IsHermitian) → ProductTest G → 0 ≤ cost T M G

/-- Dual tests for a common ensemble of *product* hidden states. -/
def Stable (T : Mat (H × K)) : Prop :=
  ∀ (n : ℕ) [NeZero n], Pass (copies (Fin n) T)

theorem Stable.simple {T : Mat (H × K)} (h : Stable T) : Simple T := by
  intro n _ X A _ _ _ _ _ M G hm hg hv
  exact h n M G hm hg (fun d _ hp => eval_pos (box_psd hp) (hv d))

omit [Fintype K] in
theorem deterministic_mean [DecidableEq X] (G : X → A → Mat K) (p : X → A → ℝ)
    (hp : ∀ x, Prob (p x)) :
    (∑ x, ∑ a, p x a • G x a) = ∑ d : X → A, (∏ x, p x (d x)) • (∑ x, G x (d x)) := by
  classical
  simp only [Finset.smul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  ext u v : 1
  let f (y : X) (a : A) := if x = y then (p y a:ℂ) * G y a u v else (p y a:ℂ)
  have e (d : X → A) : ∏ y, f y (d y) = (↑(∏ y, p y (d y)):ℂ) * G x (d x) u v := by
    rw [Complex.ofReal_prod,← mul_prod_erase _ _ (mem_univ x),
      ← mul_prod_erase _ (fun y => (p y (d y):ℂ)) (mem_univ x)]
    rw [show f x (d x) = _ from if_pos rfl,mul_right_comm]
    congr 2
    exact prod_congr rfl fun y hy => if_neg (mem_erase.mp hy).1.symm
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,← e,← Fintype.prod_sum]
  rw [← mul_prod_erase _ (fun y => ∑ a, f y a) (mem_univ x)]
  have g (y) (hy : y ∈ univ.erase x) : ∑ a, f y a = 1 := by
    simp only [f,if_neg (mem_erase.mp hy).1.symm,← Complex.ofReal_sum,(hp _).2,Complex.ofReal_one]
  rw [prod_eq_one g,mul_one]
  simp [f]

omit [Fintype K] in
theorem stochastic_pos {G : X → A → Mat K}
    (h : ∀ d : X → A, (∑ x, G x (d x)).PosSemidef)
    {p : X → A → ℝ} (hp : ∀ x, Prob (p x)) :
    (∑ x, ∑ a, p x a • G x a).PosSemidef := by
  classical
  rw [deterministic_mean G p hp]
  exact posSemidef_sum _ fun d _ => (h d).smul (prod_nonneg fun x _ => (hp x).1 (d x))

end Werner.Steering
