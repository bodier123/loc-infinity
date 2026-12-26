module

public import Solution.Steering.Orbit
public import Solution.Steering.Switch
public import Merge.Endpoint
import Mathlib.Tactic.Linarith

/-!
# Swap and the diagonal entries of a hidden operator

Product positivity alone already forces a negative-swap Werner operator
to be physical. No addition of separable noise is needed.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd box_one box_value value)
open Werner.Alignment (exchange)
open Probes (eval eval_def)

variable {H D X : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D] [Fintype X]

theorem swap_eval (T : Mat (H × H)) : swapValue T = eval (exchange H) T := by
  simp [swapValue,eval_def,Matrix.trace,Matrix.mul_apply,exchange,mul_ite,Fintype.sum_prod_type]

theorem swap_smul (T : Mat (H × H)) (c : ℝ) : swapValue (c • T) = c * swapValue T := by
  rw [swap_eval,swap_eval,map_smul,smul_eq_mul]

omit [Fintype H] in
theorem exchange_adj : (exchange H).IsHermitian := by
  ext i j : 1
  have e : j = i.swap ↔ i = j.swap := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp [exchange,e]

theorem exchange_move (U : Matrix D H ℂ) :
    exchange D * (U ⊗ₖ U) = (U ⊗ₖ U) * exchange H := by
  ext i j : 1
  have e (k : D × D) : i = k.swap ↔ i.swap = k := by
    constructor <;> intro h
    · rw [h,Prod.swap_swap]
    · rw [← h,Prod.swap_swap]
  simp [Matrix.mul_apply,exchange,mul_ite,e,mul_comm]

omit [Fintype D] [DecidableEq D] [DecidableEq H] in
theorem move_herm (U : Matrix D H ℂ) {T : Mat (H × H)} (ht : T.IsHermitian) :
    (move U T).IsHermitian := by
  rw [move,IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ht.eq,← Matrix.mul_assoc]

omit [DecidableEq D] in
theorem move_trace {U : Matrix D H ℂ} (hu : Uᴴ * U = 1) (T : Mat (H × H)) :
    (move U T).trace = T.trace := by
  rw [move,Matrix.trace_mul_cycle,conjTranspose_kronecker,← mul_kronecker_mul,
    hu,one_kronecker_one,Matrix.one_mul]

theorem move_swap {U : Matrix D H ℂ} (hu : Uᴴ * U = 1) (T : Mat (H × H)) :
    swapValue (move U T) = swapValue T := by
  rw [swap_eval,swap_eval,eval_def,eval_def,Matrix.trace_mul_comm,move,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,exchange_move,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc (U ⊗ₖ U)ᴴ,conjTranspose_kronecker,← mul_kronecker_mul,hu,one_kronecker_one,
    Matrix.one_mul,Matrix.trace_mul_comm]

theorem Negative.orbit {T : Mat (H × H)} (h : Negative T) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    {U : X → Matrix D H ℂ} (hu : ∀ x, (U x)ᴴ * U x = 1) :
    Negative (∑ x, w x • move (U x) T) ∧
      (∑ x, w x • move (U x) T).trace = T.trace ∧
      swapValue (∑ x, w x • move (U x) T) = swapValue T := by
  have e : swapValue (∑ x, w x • move (U x) T) = swapValue T := by
    simp only [swapValue_sum,swap_smul,move_swap (hu _),← Finset.sum_mul,ht,one_mul]
  refine ⟨⟨sum_herm fun x _ => (move_herm _ h.1).smul (by simp [IsSelfAdjoint]),
    h.2.1.orbit hw hu,e.trans_lt h.2.2⟩,?_,e⟩
  simp only [trace_sum,trace_smul,move_trace (hu _),← Finset.sum_smul,ht,one_smul]

private theorem point_pos (i : H) : (Matrix.single i i (1:ℂ)).PosSemidef := by
  simpa [Matrix.single_mul_single_same] using
    posSemidef_conjTranspose_mul_self (Matrix.single i i (1:ℂ))

private theorem rest_pos (i : H) : ((1:Mat H) - Matrix.single i i 1).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self ((1:Mat H) - Matrix.single i i 1)
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub _ _ (Matrix.single i i 1)] at h
  simpa [Matrix.mul_sub,Matrix.single_mul_single_same] using h

theorem Stable.diagonal {T : Mat (H × H)} (h : Stable T) (i j : H) :
    0 ≤ (T (i,j) (i,j)).re := by
  let A : Mat H := Matrix.single i i 1
  let B : Mat H := Matrix.single j j 1
  let N (b : Bool) := if b then A else 1 - A
  let M (_ : Unit) (b : Bool) := box (fun _ : Fin 1 => N b)
  let G (_ : Unit) (b : Bool) := if b then box (fun _ : Fin 1 => B) else 0
  have hm : Menu M := by
    refine ⟨fun _ b => box_psd fun _ => ?_,fun x => ?_⟩
    · cases b
      · exact rest_pos i
      · exact point_pos i
    ext u v : 1
    simp [M,N,Exclusion.box,Matrix.one_apply,funext_iff]
  have hg (_ : Unit) (b : Bool) : (G () b).PosSemidef := by
    cases b
    · exact PosSemidef.zero
    · exact box_psd fun _ => point_pos _
  have e := h.simple 1 M G hm (fun _ b => (hg () b).isHermitian)
    (fun d => posSemidef_sum _ (fun _ _ => hg () _))
  simp only [cost,Fintype.sum_unique,Fintype.sum_bool,G,if_true,Bool.false_eq_true,if_false,
    M,box_value,Fin.prod_univ_one,N] at e
  simpa [value,A,B,Matrix.single_kronecker_single,Matrix.trace_single_mul] using e

theorem Negative.nontrivial {T : Mat (H × H)} (h : Negative T) : Nontrivial H := by
  by_contra! hs
  apply h.2.2.not_ge
  rw [swapValue,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [Complex.re_sum]
  exact sum_nonneg fun j _ => by rw [Subsingleton.elim j i]; exact h.2.1.diagonal _ _

/-- The real two-parameter span of identity and swap. -/
def SymmetricForm (T : Mat (H × H)) : Prop :=
  ∃ a b : ℝ, T = a • (1 : Mat (H × H)) + b • exchange H

theorem Negative.physical {T : Mat (H × H)} (h : Negative T)
    (hf : SymmetricForm T) : T.PosSemidef := by
  let _ := h.nontrivial
  obtain ⟨i,j,hij⟩ := exists_pair_ne H
  obtain ⟨a,b,rfl⟩ := hf
  have ha : 0 ≤ a := by
    simpa [Matrix.one_apply,exchange,hij,Complex.real_smul] using h.2.1.diagonal i j
  have hab : 0 ≤ a+b := by
    simpa [Matrix.one_apply,exchange,Complex.real_smul] using h.2.1.diagonal i i
  have hb : b ≤ 0 := by
    by_contra! hb
    apply h.2.2.not_ge
    rw [swapValue,Complex.re_sum]
    refine sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_nonneg fun j _ => ?_
    simp [exchange,Matrix.one_apply,Complex.real_smul]
    split <;> simp <;> linarith
  have p := (Matrix.PosSemidef.one (n:=H × H) (R:=ℂ)).smul hab
  have q := (Alignment.exchange_pos (ι:=H)).smul (neg_nonneg.mpr hb)
  convert p.add q using 1
  rw [smul_sub,add_smul,neg_smul,neg_smul]
  abel

end Werner.Steering
