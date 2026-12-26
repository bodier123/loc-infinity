module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Predicting a finite answer from a random prefix

The sample space is finite. A latent point gives a probability law on records
(input, answer). Conditioning on the prefix of iid draws from this law gives
unnormalized weights on the latent points. Improvement in squared prediction
error pays for the change in the answer kernel. No bound depends on the
cardinality of the input alphabet.
-/
@[expose] public noncomputable section

open Finset
open scoped BigOperators

namespace Werner.Matching

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

def Prob {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def flat (S : Type) [Fintype S] (_ : S) : ℝ := (Fintype.card S : ℝ)⁻¹

theorem prob_flat (S : Type) [Fintype S] [Nonempty S] : Prob (flat S) := by
  have hc : (Fintype.card S : ℝ) ≠ 0 := by positivity
  exact ⟨fun _ => by unfold flat; positivity, by simp [flat,hc]⟩

theorem Prob.le_one {p : X → ℝ} (h : Prob p) (i : X) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2

def mass (w : Ω → ℝ) := 𝔼 u, w u

structure Source (Ω X Y : Type) [Fintype X] [Fintype Y] where
  law : Ω → X × Y → ℝ
  prob : ∀ u, Prob (law u)

namespace Source
variable (D : Source Ω X Y) {w : Ω → ℝ}

def update (z : X × Y) (w : Ω → ℝ) (u : Ω) := w u * D.law u z

def next (f : (Ω → ℝ) → ℝ) (w : Ω → ℝ) := ∑ z, f (D.update z w)

def walk : ℕ → ((Ω → ℝ) → ℝ) → (Ω → ℝ) → ℝ
  | 0, f => f
  | n+1, f => D.next (walk n f)

def joint (w : Ω → ℝ) (z : X × Y) := mass (D.update z w)

def input (w : Ω → ℝ) (x : X) := ∑ y, D.joint w (x,y)

def predict (w : Ω → ℝ) (x : X) (y : Y) :=
  if D.input w x = 0 then flat Y y else D.joint w (x,y) / D.input w x

def energy (w : Ω → ℝ) := ∑ x, ∑ y, D.input w x * D.predict w x y ^ 2

def drift (w v : Ω → ℝ) :=
  ∑ x, ∑ y, D.input v x * (D.predict v x y - D.predict w x y)^2

def leak (w : Ω → ℝ) := ∑ x, |D.input w x - mass w * flat X x|

def stepError (w v : Ω → ℝ) :=
  ∑ z, |D.joint v z - mass v * (flat X z.1 * D.predict w z.1 z.2)|

omit [Fintype Ω] in
theorem update_nonneg (hw : ∀ u, 0 ≤ w u) (z : X × Y) (u : Ω) :
    0 ≤ D.update z w u :=
  mul_nonneg (hw u) ((D.prob u).1 z)

theorem joint_nonneg (hw : ∀ u, 0 ≤ w u) (z : X × Y) :
    0 ≤ D.joint w z :=
  expect_nonneg fun u _ => D.update_nonneg hw z u

theorem input_nonneg (hw : ∀ u, 0 ≤ w u) (x : X) :
    0 ≤ D.input w x :=
  sum_nonneg fun _ _ => D.joint_nonneg hw _

theorem predict_prob [Nonempty Y] (hw : ∀ u, 0 ≤ w u) (x : X) :
    Prob (D.predict w x) := by
  by_cases h : D.input w x = 0
  · rw [show D.predict w x = flat Y from funext fun _ => if_pos h]
    exact prob_flat Y
  · refine ⟨fun y => ?_, ?_⟩
    · rw [predict, if_neg h]
      exact div_nonneg (D.joint_nonneg hw _) (D.input_nonneg hw x)
    · simp only [predict,if_neg h,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h

theorem weighted (hw : ∀ u, 0 ≤ w u) (x : X) (y : Y) :
    D.input w x * D.predict w x y = D.joint w (x,y) := by
  by_cases h : D.input w x = 0
  · have e : D.joint w (x,y) ≤ D.input w x :=
      single_le_sum (f:=fun y => D.joint w (x,y)) (fun _ _ => D.joint_nonneg hw _) (mem_univ y)
    rw [h,zero_mul]
    exact le_antisymm (D.joint_nonneg hw _) (e.trans_eq h)
  · rw [predict,if_neg h,mul_div_cancel₀ _ h]

theorem next_mass (w : Ω → ℝ) : D.next mass w = mass w := by
  simp only [next,mass,update,← expect_sum_comm,← mul_sum,(D.prob _).2,mul_one]

theorem input_total (w : Ω → ℝ) : ∑ x, D.input w x = mass w := by
  simp only [input,joint,← Fintype.sum_prod_type']
  exact D.next_mass w

theorem next_joint (z : X × Y) (w : Ω → ℝ) :
    D.next (fun v => D.joint v z) w = D.joint w z := by
  simp only [next,joint,mass,update,← expect_sum_comm,← sum_mul,← mul_sum,(D.prob _).2,mul_one]

theorem next_input (x : X) (w : Ω → ℝ) :
    D.next (fun v => D.input v x) w = D.input w x := by
  simp only [next,input]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => D.next_joint (x,y) w

omit [Fintype Ω] in
theorem walk_mono {f g : (Ω → ℝ) → ℝ}
    (h : ∀ v, (∀ u, 0 ≤ v u) → f v ≤ g v) (n : ℕ) (hw : ∀ u, 0 ≤ w u) :
    D.walk n f w ≤ D.walk n g w := by
  induction n generalizing w with
  | zero => exact h w hw
  | succ n ih =>
    exact sum_le_sum fun z _ => ih (D.update_nonneg hw z)

omit [Fintype Ω] in
theorem walk_add (f g : (Ω → ℝ) → ℝ) (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => f v + g v) w = D.walk n f w + D.walk n g w := by
  induction n generalizing w <;> simp_all only [walk,next,sum_add_distrib]

omit [Fintype Ω] in
theorem walk_sub (f g : (Ω → ℝ) → ℝ) (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => f v - g v) w = D.walk n f w - D.walk n g w := by
  induction n generalizing w <;> simp_all only [walk,next,sum_sub_distrib]

omit [Fintype Ω] in
theorem walk_mul (a : ℝ) (f : (Ω → ℝ) → ℝ) (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => f v * a) w = D.walk n f w * a := by
  induction n generalizing w <;> simp_all only [walk,next,sum_mul]

omit [Fintype Ω] in
theorem walk_sum {S : Type} [Fintype S] (f : (Ω → ℝ) → S → ℝ)
    (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => ∑ i, f v i) w = ∑ i, D.walk n (fun v => f v i) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [walk,next,ih]
    rw [sum_comm]

omit [Fintype Ω] in
theorem walk_plus (r s : ℕ) (f : (Ω → ℝ) → ℝ) (w : Ω → ℝ) :
    D.walk (r+s) f w = D.walk r (D.walk s f) w := by
  induction r generalizing w with
  | zero => simp [walk]
  | succ r ih => simp only [Nat.succ_add,walk,next,ih]

omit [Fintype Ω] in
theorem walk_fixed (f : (Ω → ℝ) → ℝ) (hf : ∀ v, D.next f v = f v)
    (n : ℕ) (w : Ω → ℝ) : D.walk n f w = f w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [walk,next,ih]
    exact hf w

theorem walk_mass (n : ℕ) (w : Ω → ℝ) : D.walk n mass w = mass w :=
  D.walk_fixed _ D.next_mass n w

theorem walk_input (x : X) (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => D.input v x) w = D.input w x :=
  D.walk_fixed _ (D.next_input x) n w

theorem walk_joint (z : X × Y) (n : ℕ) (w : Ω → ℝ) :
    D.walk n (fun v => D.joint v z) w = D.joint w z :=
  D.walk_fixed _ (D.next_joint z) n w


omit [Fintype Ω] in
theorem walk_congr {f g : (Ω → ℝ) → ℝ}
    (h : ∀ v, (∀ u, 0 ≤ v u) → f v = g v) (n : ℕ) (hw : ∀ u, 0 ≤ w u) :
    D.walk n f w = D.walk n g w :=
  le_antisymm (D.walk_mono (fun v hv => (h v hv).le) n hw)
    (D.walk_mono (fun v hv => (h v hv).ge) n hw)

theorem energy_nonneg (hw : ∀ u, 0 ≤ w u) : 0 ≤ D.energy w :=
  sum_nonneg fun x _ => sum_nonneg fun _ _ =>
    mul_nonneg (D.input_nonneg hw x) (sq_nonneg _)

theorem energy_le [Nonempty Y] (hw : ∀ u, 0 ≤ w u) : D.energy w ≤ mass w := by
  apply le_trans _ (D.input_total w).le
  refine sum_le_sum fun x _ => ?_
  have h := D.predict_prob hw x
  calc
    _ ≤ ∑ y, D.input w x * D.predict w x y := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (D.input_nonneg hw x)
      rw [sq]
      exact mul_le_of_le_one_right (h.1 y) (h.le_one y)
    _ = _ := by rw [← mul_sum,h.2,mul_one]

private theorem drift_formula (w : Ω → ℝ) {v : Ω → ℝ} (hv : ∀ u, 0 ≤ v u) :
    D.drift w v = D.energy v -
        (∑ x, ∑ y, D.joint v (x,y) * (2 * D.predict w x y)) +
        (∑ x, ∑ y, D.input v x * D.predict w x y ^ 2) := by
  simp only [energy,drift,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← D.weighted hv]
  ring

/-- The total squared drift is exactly the gain in prediction energy. -/
theorem walk_drift (hw : ∀ u, 0 ≤ w u) (n : ℕ) :
    D.walk n (D.drift w) w = D.walk n D.energy w - D.energy w := by
  rw [D.walk_congr (fun v hv => D.drift_formula w (v:=v) hv) n hw]
  simp only [walk_add,walk_sub,walk_sum,walk_mul,walk_input,walk_joint]
  have e := D.drift_formula w hw
  have z : D.drift w w = 0 := by simp [drift]
  linarith

theorem energy_mono (hw : ∀ u, 0 ≤ w u) (r s : ℕ) :
    D.walk r D.energy w ≤ D.walk (r+s) D.energy w := by
  rw [walk_plus]
  refine D.walk_mono (fun v hv => ?_) r hw
  apply sub_nonneg.mp
  rw [← D.walk_drift hv]
  have zero : D.walk s (fun _ => 0) v = 0 := D.walk_fixed _ (by simp [next]) s v
  rw [← zero]
  exact D.walk_mono (fun u hu => sum_nonneg fun x _ => sum_nonneg fun _ _ =>
    mul_nonneg (D.input_nonneg hu x) (sq_nonneg _)) s hv

private theorem small_abs {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    |r| ≤ δ + r^2 * δ⁻¹ := by
  apply le_of_mul_le_mul_right _ hδ
  field_simp
  nlinarith [sq_nonneg (δ - |r|),sq_abs r]

theorem stepError_le [Nonempty Y] (hw : ∀ u, 0 ≤ w u) {v : Ω → ℝ} (hv : ∀ u, 0 ≤ v u)
    {δ : ℝ} (hδ : 0 < δ) :
    D.stepError w v ≤ D.leak v + mass v * (Fintype.card Y * δ) + D.drift w v * δ⁻¹ := by
  rw [stepError,Fintype.sum_prod_type,← D.input_total v,leak,drift]
  -- Only the explicit cost term uses the sum of input masses.
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := D.predict_prob hw x
  have hi := D.input_nonneg hv x
  calc
    _ ≤ ∑ y, (|D.input v x - (∑ a, D.input v a) * flat X x| * D.predict w x y +
        D.input v x * δ +
        D.input v x * (D.predict v x y - D.predict w x y)^2 * δ⁻¹) := by
      refine sum_le_sum fun y _ => ?_
      rw [← D.weighted hv]
      refine (abs_sub_le _ (D.input v x * D.predict w x y) _).trans ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg hi,← sum_mul,← mul_assoc _ (flat X x),
        ← sub_mul,abs_mul,abs_of_nonneg (h.1 y)]
      linarith only [mul_le_mul_of_nonneg_left
        (small_abs hδ (D.predict v x y - D.predict w x y)) hi]
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,h.2,sum_const,card_univ,nsmul_eq_mul,
        D.input_total v]
      ring

end Source
end Werner.Matching
