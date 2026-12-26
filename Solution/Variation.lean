module

public import Solution.Relations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential variation of signed linear models

At each recursion the absolute masses of the first-letter slices decide
the replacement score. On fixing the tails the replacement is exact.
On fixing the heads the induction hypothesis controls the tails.
-/
@[expose] public noncomputable section
open Finset Function
namespace Werner.Relations
abbrev Seq (X : Type) (n : ℕ) := Fin n → X

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def Satisfies (E : Set (X → ℝ)) (p : Seq X n → ℝ) : Prop :=
  ∀ (i : Fin n) (w : Seq X n), Honors E (fun x => p (update w i x))

def tv (p : X → ℝ) := ∑ x, |p x|

def repeatScore (n : ℕ) (g : X → Y → ℝ) (a : Seq X n) (b : Seq Y n) :=
  ∏ i, g (a i) (b i)

private def cons (x : X) (u : Seq X n) : Seq X (n+1) := Fin.cons x u

private def tailAt (p : Seq X (n+1) → ℝ) (x : X) (u : Seq X n) := p (cons x u)

private theorem sum_cons (p : Seq X (n+1) → ℝ) :
    ∑ a, p a = ∑ x, ∑ u, p (cons x u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => X)) p,Fintype.sum_prod_type]
  rfl

private theorem sum_tv (p : Seq X (n+1) → ℝ) :
    ∑ x, tv (tailAt p x) = tv p := (sum_cons (fun a => |p a|)).symm

private theorem split_score (g : X → Y → ℝ)
    (p : Seq X (n+1) → ℝ) (q : Seq Y (n+1) → ℝ) :
    pay (repeatScore (n+1) g) p q =
      ∑ x, ∑ y, g x y * pay (repeatScore n g) (tailAt p x) (tailAt q y) := by
  unfold pay
  rw [sum_cons]
  apply sum_congr rfl
  intro x _
  simp_rw [sum_cons (X:=Y) (n:=n)]
  rw [sum_comm]
  simp only [repeatScore,Fin.prod_univ_succ,cons,Fin.cons_zero,Fin.cons_succ,tailAt,mul_sum,
    mul_assoc]

private theorem flip_order (g k : X → Y → ℝ)
    (p : Seq X (n+1) → ℝ) (q : Seq Y (n+1) → ℝ) :
    (∑ x, ∑ y, k x y * pay (repeatScore n g) (tailAt p x) (tailAt q y)) =
      ∑ u : Seq X n, ∑ v : Seq Y n, repeatScore n g u v *
        pay k (fun x => p (cons x u)) (fun y => q (cons y v)) := by
  let H (a : X × Y) (b : Seq X n × Seq Y n) := k a.1 a.2 *
    (repeatScore n g b.1 b.2 * (p (cons a.1 b.1) * q (cons a.2 b.2)))
  have he := sum_comm (s:=univ) (t:=univ) (f:=H)
  simp only [Fintype.sum_prod_type,H] at he
  simp only [pay,tailAt,mul_sum]
  rw [he]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

variable {E : Set (X → ℝ)} {F : Set (Y → ℝ)}
  {p : Seq X (n+1) → ℝ} {q : Seq Y (n+1) → ℝ}

private theorem head_honors [Nonempty X] (hp : Satisfies E p) (u : Seq X n) :
    Honors E (fun x => p (cons x u)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa only [cons,Fin.update_cons_zero] using hp 0 (cons x u)

private theorem tail_satisfies (hp : Satisfies E p) (x : X) :
    Satisfies E (tailAt p x) := by
  intro i u
  simpa only [tailAt,cons,Fin.cons_update] using hp i.succ (cons x u)

theorem bound [Nonempty X] [Nonempty Y] {g : X → Y → ℝ} (h : Usable E F g)
    {p : Seq X n → ℝ} {q : Seq Y n → ℝ} (hp : Satisfies E p) (hq : Satisfies F q) :
    |pay (repeatScore n g) p q| ≤ tv p * tv q := by
  induction n with
  | zero =>
    simp [tv,pay,repeatScore,abs_mul,Seq]
  | succ n ih =>
    obtain ⟨k,he,hn,hm⟩ := h (fun x => tv (tailAt p x)) (fun y => tv (tailAt q y))
      (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    have e : pay (repeatScore (n+1) g) p q =
        ∑ x, ∑ y, k x y * pay (repeatScore n g) (tailAt p x) (tailAt q y) := by
      rw [split_score,flip_order,flip_order g k]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
        rw [he _ _ (head_honors hp u) (head_honors hq v)]
    rw [e]
    rw [sum_tv,sum_tv] at hm
    refine le_trans ?_ hm
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul,abs_of_nonneg (hn x y)]
    exact mul_le_mul_of_nonneg_left (ih (tail_satisfies hp x) (tail_satisfies hq y)) (hn x y)

def score (g P : X → Y → ℝ) := ∑ x, ∑ y, g x y * P x y

theorem score_pow (n : ℕ) (g P : X → Y → ℝ) :
    score (repeatScore n g) (repeatScore n P) = (score g P)^n := by
  rw [show (score g P)^n = ∏ _i : Fin n, score g P by simp]
  unfold score repeatScore
  rw [Fintype.prod_sum (fun (_ : Fin n) (x : X) => ∑ y, g x y * P x y)]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (fun (i : Fin n) (y : Y) => g (x i) y * P (x i) y)]
  exact sum_congr rfl fun y _ => (prod_mul_distrib.symm)

/-- Arbitrary finite signed decompositions. The coefficients and the
two answer arrays are free to depend on the length. -/
theorem explosion [Nonempty X] [Nonempty Y] {P h : X → Y → ℝ}
    (hs : Separates E F h) (hg : 0 < score h P) (ht : ∑ x, ∑ y, P x y = 1) :
    ∃ r : ℝ, 1 < r ∧ ∀ (n : ℕ) {Z : Type} [Fintype Z] (w : Z → ℝ)
      (p : Z → Seq X n → ℝ) (q : Z → Seq Y n → ℝ),
      (∀ z, Satisfies E (p z)) → (∀ z, Satisfies F (q z)) →
      (∀ x y, (∑ z, w z * (p z x * q z y)) = repeatScore n P x y) →
      r^n ≤ ∑ z, |w z| * (tv (p z) * tv (q z)) := by
  obtain ⟨a,ha,hu⟩ := usable hs
  let g := raised a h
  have hr : score g P = 1 + a * score h P := by
    simp only [g,score,raised,add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,ht]
  refine ⟨score g P,by rw [hr]; exact lt_add_of_pos_right _ (mul_pos ha hg),?_⟩
  intro n Z _ w p q hp hq he
  have e : score (repeatScore n g) (repeatScore n P) =
      ∑ z, w z * pay (repeatScore n g) (p z) (q z) := by
    unfold score pay
    simp_rw [← he,mul_sum]
    rw [sum_comm (f:=fun z x => ∑ y, w z * (repeatScore n g x y * (p z x * q z y)))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [← score_pow,e]
  apply sum_le_sum
  intro z _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound hu (hp z) (hq z)) (abs_nonneg _)

end Werner.Relations
