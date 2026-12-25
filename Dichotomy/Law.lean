module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section
/-! Finite centered laws, independent sums, and an exchange identity. -/
noncomputable section
open Finset Filter Topology
namespace Dichotomy

structure Law where
  ι : Type
  fin : Fintype ι
  p : ι → ℝ
  y : ι → ℝ
  K : ℝ
  v : ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  bounded : ∀ i, |y i| ≤ K
  hK : 0 < K
  center : ∑ i, p i * y i = 0
  moment : ∑ i, p i * y i ^ 2 = v
  hv : 0 < v

attribute [instance] Law.fin
namespace Law
variable (L : Law)

def E (f : ℝ → ℝ) : ℝ := ∑ i, L.p i * f (L.y i)

def W : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => L.E fun y => W n fun x => f (x+y)

def cut (t x : ℝ) : ℝ := if x ≤ t then 1 else 0
def F (n : ℕ) (t : ℝ) := L.W n (cut t)

theorem Emo {f g : ℝ → ℝ} (h : ∀ y, |y| ≤ L.K → f y ≤ g y) : L.E f ≤ L.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (L.bounded i)) (L.nn i)
theorem Wmo (n : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : L.W n f ≤ L.W n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => exact L.Emo fun _ _ => ih fun _ => h _
theorem Fmo (n : ℕ) : Monotone (L.F n) := by
  intro a b h
  apply L.Wmo
  intro x
  simp only [cut]
  split <;> split <;> try norm_num
  all_goals linarith

@[simp] theorem Ec (c : ℝ) : L.E (fun _ => c) = c := by simp [E, ← sum_mul,L.total]
@[simp] theorem Ey : L.E (fun y => y) = 0 := L.center
@[simp] theorem Ey2 : L.E (fun y => y^2) = L.v := L.moment
@[simp] theorem Eadd (f g : ℝ → ℝ) : L.E (fun x => f x + g x) = L.E f + L.E g := by
  simp [E, mul_add, sum_add_distrib]
@[simp] theorem Esub (f g : ℝ → ℝ) : L.E (fun x => f x - g x) = L.E f - L.E g := by
  simp [E, mul_sub, sum_sub_distrib]
@[simp] theorem Emul (a : ℝ) (f : ℝ → ℝ) : L.E (fun x => a * f x) = a * L.E f := by
  simp only [E,mul_sum]; exact sum_congr rfl fun i _ => by ring
@[simp] theorem Wc (n : ℕ) (c : ℝ) : L.W n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [W,ih]
@[simp] theorem Wadd (n : ℕ) (f g : ℝ → ℝ) :
    L.W n (fun x => f x + g x) = L.W n f + L.W n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [W,ih,Eadd]
@[simp] theorem Wsub (n : ℕ) (f g : ℝ → ℝ) :
    L.W n (fun x => f x - g x) = L.W n f - L.W n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [W,ih,Esub]
@[simp] theorem Wmul (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    L.W n (fun x => a * f x) = a * L.W n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [W,ih,Emul]

theorem Wsum (n : ℕ) {I : Type} (s : Finset I) (f : I → ℝ → ℝ) :
    L.W n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L.W n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert ha,ih]
theorem swap (n : ℕ) (f : ℝ → ℝ → ℝ) :
    L.E (fun y => L.W n (fun x => f x y)) = L.W n (fun x => L.E (f x)) := by
  unfold E
  rw [Wsum]
  simp only [Wmul]

theorem Wnext (n : ℕ) (f : ℝ → ℝ) :
    L.W (n+1) f = L.W n (fun x => L.E (fun y => f (x+y))) := by
  exact L.swap n (fun x y => f (x+y))

theorem momentW (n : ℕ) : L.W n (fun x => x^2) = n*L.v := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have h (x : ℝ) : L.E (fun y => (x+y)^2) = x^2+L.v := by
      simp only [add_sq, Eadd,Ec,Ey2, L.Emul (2*x) (fun y => y),Ey,mul_zero,add_zero]
    rw [Wnext]
    simp only [h,Wadd,Wc,ih,Nat.cast_succ]
    ring

/-- An exact discrete integration by parts, valid even for discontinuous f. -/
theorem exchange (n : ℕ) (f : ℝ → ℝ) :
    L.W (n+1) (fun x => x*f x) =
      ((n:ℝ)+1)*L.W n (fun x => L.E (fun y => y*(f (x+y)-f x))) := by
  have center (f : ℝ → ℝ) (x : ℝ) :
      L.E (fun y => y*(f (x+y)-f x)) = L.E (fun y => y*f (x+y)) := by
    simp only [mul_sub,Esub]
    simp only [mul_comm _ (f x),L.Emul (f x) (fun y => y),Ey,mul_zero,sub_zero]
  simp only [center]
  induction n generalizing f with
  | zero => simp [W]
  | succ n ih =>
    have aux (y : ℝ) : L.W (n+1) (fun x => x * f (x+y)) =
        ((n:ℝ)+1)*L.W n (fun x => L.E (fun z => z*f ((x+y)+z))) := by
      convert ih (fun a => f (a+y)) using 4
      congr 1
      funext z
      rw [add_right_comm]
    rw [W]
    simp only [add_mul, Wadd, Eadd,aux,Emul]
    have term : L.E (fun y => L.W (n+1) (fun x => y*f (x+y))) =
        L.W (n+1) (fun x => L.E (fun y => y*f (x+y))) :=
      L.swap _ (fun x y => y*f (x+y))
    rw [term, W, Nat.cast_succ]
    ring

theorem cdf_step (n m : ℕ) (t : ℝ) :
    L.F n t ≤ L.F (n+m) (t + m * L.K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply ih.trans
    rw [← L.Ec (L.F (n+m) _)]
    rw [Nat.add_succ]
    unfold F
    rw [W]
    apply L.Emo
    intro y hy
    apply L.Wmo
    intro x
    simp only [cut,Nat.cast_succ]
    split <;> split <;> try norm_num
    all_goals linarith [(abs_le.mp hy).2]
end Law
end Dichotomy
