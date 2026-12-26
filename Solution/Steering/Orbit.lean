module

public import Solution.Steering.Tests

/-!
# Common isometries with a shared classical choice

Each register can be embedded differently. A convex combination of such
one-register transformations preserves the all-powers product tests.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_one value)
open Probes (eval eval_def)

variable {I D H L X : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype H] [Fintype L]
  [Fintype X]

def arrows {I D H : Type} [Fintype I] (U : I → Matrix D H ℂ) :
    Matrix (I → D) (I → H) ℂ := fun i j => ∏ s, U s (i s) (j s)

omit [Fintype D] [Fintype L] in
theorem arrows_mul (U : I → Matrix D H ℂ) (V : I → Matrix H L ℂ) :
    arrows U * arrows V = arrows (fun s => U s * V s) := by
  ext i j : 1
  simp only [arrows,Matrix.mul_apply,← prod_mul_distrib,Fintype.prod_sum]

omit [Fintype D] [Fintype H] [DecidableEq I] in
theorem arrows_adj (U : I → Matrix D H ℂ) :
    (arrows U)ᴴ = arrows (fun s => (U s)ᴴ) := by
  ext i j : 1
  simp only [arrows,conjTranspose_apply,star_prod]

omit [Fintype H] in
theorem arrows_iso [DecidableEq H] {U : I → Matrix D H ℂ} (hu : ∀ i, (U i)ᴴ * U i = 1) :
    (arrows U)ᴴ * arrows U = 1 := by
  rw [arrows_adj,arrows_mul]
  simp only [hu]
  exact box_one

omit [Fintype D] in
theorem arrows_box (U : I → Matrix D H ℂ) (P : I → Mat H) :
    arrows U * box P * (arrows U)ᴴ = box (fun i => U i * P i * (U i)ᴴ) := by
  change arrows U * arrows P * (arrows U)ᴴ = _
  rw [arrows_adj,arrows_mul,arrows_mul]
  rfl

def move (U : Matrix D H ℂ) (T : Mat (H × H)) : Mat (D × D) :=
  (U ⊗ₖ U) * T * (U ⊗ₖ U)ᴴ

def pull (U : Matrix D H ℂ) (M : Mat D) : Mat H := Uᴴ * M * U

theorem value_move (U : Matrix D H ℂ) (T : Mat (H × H)) (M N : Mat D) :
    value (move U T) M N = value T (pull U M) (pull U N) := by
  simp only [value,move,pull,mul_kronecker_mul,conjTranspose_kronecker,← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc]

theorem eval_pull (U : Matrix D H ℂ) (P : Mat H) (G : Mat D) :
    eval P (pull U G) = eval (U * P * Uᴴ) G := by
  simp only [eval_def,pull,← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]

omit [Fintype H] in
theorem pull_sum (U : Matrix D H ℂ) (M : X → Mat D) :
    (∑ x, pull U (M x)) = pull U (∑ x, M x) := by
  simp only [pull,Matrix.mul_sum,Matrix.sum_mul]

theorem Pass.move_list [DecidableEq H] [DecidableEq D]
    {T : Mat ((I → H) × (I → H))} (h : Pass T)
    {U : I → Matrix D H ℂ} (hu : ∀ i, (U i)ᴴ * U i = 1) :
    Pass (move (arrows U) T) := by
  intro X A _ _ _ _ _ M G hm hg hv
  let W := arrows U
  let B x a := pull W (M x a)
  let F x a := pull W (G x a)
  have hb : Menu B := by
    refine ⟨fun x a => (hm.pos _ _).conjTranspose_mul_mul_same _,fun x => ?_⟩
    unfold B
    rw [pull_sum,hm.total,pull,Matrix.mul_one]
    exact arrows_iso hu
  have hf (x a) : (F x a).IsHermitian := by
    unfold F
    rw [pull,IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,(hg x a).eq,← Matrix.mul_assoc]
  have hp : ProductTest F := by
    intro d P hP
    unfold F
    rw [pull_sum,eval_pull]
    unfold W
    rw [arrows_box]
    exact hv d _ (fun i => (hP i).mul_mul_conjTranspose_same _)
  simp only [cost,value_move]
  exact h B F hb hf hp

omit [Fintype D] in
theorem move_power (T : Mat (H × H)) (w : X → ℝ) (U : X → Matrix D H ℂ) :
    Exclusion.copies I (∑ x, w x • move (U x) T) =
      ∑ p : I → X, (∏ i, w (p i)) •
        move (arrows (U ∘ p)) (Exclusion.copies I T) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Exclusion.copies,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]
  refine sum_congr rfl fun p _ => congrArg (_ * ·) ?_
  simp only [move,Matrix.mul_apply,conjTranspose_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Exclusion.copies,arrows,Function.comp_apply,
    Fintype.prod_sum,prod_mul_distrib,star_prod,star_mul']

theorem Pass.combine [DecidableEq H] {T : X → Mat (H × (I → D))}
    (h : ∀ x, Pass (T x)) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    Pass (∑ x, w x • T x) := by
  intro Y B _ _ _ _ _ M G hm hg hv
  simp only [cost,value,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul]
  conv_rhs =>
    enter [2,y]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun x _ => ?_
  simp only [← Finset.mul_sum]
  exact mul_nonneg (hw _) (h x M G hm hg hv)

theorem Stable.orbit [DecidableEq H] [DecidableEq D]
    {T : Mat (H × H)} (h : Stable T) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {U : X → Matrix D H ℂ} (hu : ∀ x, (U x)ᴴ * U x = 1) :
    Stable (∑ x, w x • move (U x) T) := by
  intro n _
  rw [move_power]
  refine Pass.combine (fun p => ?_) (fun _ => prod_nonneg fun _ _ => hw _)
  exact Pass.move_list (h n) (U:=U ∘ p) (fun _ => hu _)

theorem Stable.scale [DecidableEq H] {T : Mat (H × H)} (h : Stable T) {c : ℝ} (hc : 0 ≤ c) :
    Stable (c • T) := by
  have b := Stable.orbit h (w:=fun _ : Unit => c) (fun _ => hc)
    (U:=fun _ => (1 : Mat H)) (fun _ => by simp)
  simpa [move,one_kronecker_one] using b

end Werner.Steering
