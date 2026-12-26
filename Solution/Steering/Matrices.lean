module

public import Solution.Probabilities
public import Solution.Products
public import Solution.Cones
import Mathlib.Tactic.Ring

/-!
# Conditional matrices on arbitrary finite registers

Operators and tests need not have unit trace. Products always refer to
different registers in a *single* lab. The input measurement may be joint.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat copies value box box_psd box_mul)
open Probes (eval eval_def real_trace)

variable {I J H K X : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype K] [Fintype X]

omit [Fintype H] [Fintype I] in
theorem sum_herm {S : Finset I} {f : I → Mat H} (h : ∀ i ∈ S, (f i).IsHermitian) :
    (∑ i ∈ S, f i).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i hi => (h i hi).eq

omit [Fintype H] in
theorem box_herm {M : I → Mat H} (h : ∀ i, (M i).IsHermitian) :
    (box M).IsHermitian := by
  ext u v : 1
  simp only [conjTranspose_apply,box,star_prod]
  exact prod_congr rfl fun i _ => (h i).apply _ _

omit [Fintype H] [Fintype K] in
theorem copies_herm {T : Mat (H × K)} (h : T.IsHermitian) :
    (copies I T).IsHermitian := by
  ext u v : 1
  simp only [conjTranspose_apply,copies,star_prod]
  exact prod_congr rfl fun _ _ => h.apply _ _

omit [Fintype H] in
theorem box_sum [DecidableEq I] (M : I → X → Mat H) :
    box (fun i => ∑ x, M i x) = ∑ x : I → X, box (fun i => M i (x i)) := by
  ext u v : 1
  simp only [Matrix.sum_apply,box,Fintype.prod_sum]

omit [Fintype H] in
theorem box_smul (M : I → Mat H) (r : I → ℝ) :
    box (fun i => r i • M i) = (∏ i, r i) • box M := by
  ext u v : 1
  simp only [box,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_prod,prod_mul_distrib]

theorem box_trace [DecidableEq I] (M : I → Mat H) :
    (box M).trace = ∏ i, (M i).trace := by
  simp only [trace,Matrix.diag_apply,box,Fintype.prod_sum]

theorem box_pair [DecidableEq I] (M N : I → Mat H) :
    (box M * box N).trace = ∏ i, (M i * N i).trace := by
  rw [box_mul,box_trace]

theorem real_pair {M N : Mat H} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (M * N).trace = ↑(eval N M) :=
  Complex.ext rfl (real_trace hM hN)

theorem eval_comm (M N : Mat H) : eval M N = eval N M := by
  rw [eval_def,eval_def,Matrix.trace_mul_comm]

open scoped MatrixOrder in
theorem eval_pos {M N : Mat H} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ eval M N := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hp := hN.mul_mul_conjTranspose_same R
  rw [eval_def,Matrix.trace_mul_comm,hR,Matrix.star_eq_conjTranspose,← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp hp.trace_nonneg).1

theorem psd_iff_eval {M : Mat H} (hm : M.IsHermitian) :
    M.PosSemidef ↔ ∀ R : Mat H, R.PosSemidef → 0 ≤ eval R M :=
  ⟨fun h _ hr => eval_pos hr h,
   fun h => Probes.psd_of_tests hm (fun v => h _ (Probes.proj_psd v))⟩

/-- Partial trace on the input lab after inserting the effect. -/
def induced (T : Mat (H × K)) (M : Mat H) : Mat K :=
  fun a b => ∑ i, ∑ j, M i j * T (j,a) (i,b)

theorem value_induced (T : Mat (H × K)) (M : Mat H) (N : Mat K) :
    value T M N = (N * induced T M).trace := by
  simp only [value,trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,induced,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

theorem value_eval (T : Mat (H × K)) (M : Mat H) (N : Mat K) :
    (value T M N).re = eval (induced T M) N := by rw [value_induced]; rfl

omit [Fintype K] in
theorem induced_herm {T : Mat (H × K)} {M : Mat H} (ht : T.IsHermitian) (hm : M.IsHermitian) :
    (induced T M).IsHermitian := by
  ext a b : 1
  simp only [conjTranspose_apply,induced,star_sum,star_mul',hm.apply,ht.apply]
  rw [sum_comm]

theorem induced_pos {T : Mat (H × K)} {M : Mat H} (ht : T.PosSemidef) (hm : M.PosSemidef) :
    (induced T M).PosSemidef := by
  refine (psd_iff_eval (induced_herm ht.isHermitian hm.isHermitian)).mpr fun N hn => ?_
  rw [eval_comm,← value_eval]
  exact (Complex.nonneg_iff.mp (Exclusion.value_pos ht hm hn)).1

omit [Fintype K] in
theorem induced_box [DecidableEq I] (T : Mat (H × K)) (M : I → Mat H) :
    induced (copies I T) (box M) = box (fun i => induced T (M i)) := by
  ext u v : 1
  simp only [induced,box,copies,← prod_mul_distrib,Fintype.prod_sum]

omit [Fintype K] in
theorem induced_sum (T : Mat (H × K)) (M : X → Mat H) :
    induced T (∑ x, M x) = ∑ x, induced T (M x) := by
  ext u v : 1
  simp only [induced,Matrix.sum_apply,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem induced_one_trace [DecidableEq H] (T : Mat (H × K)) :
    (induced T 1).trace = T.trace := by
  classical
  rw [← Matrix.one_mul (induced T 1),← value_induced,value,one_kronecker_one,Matrix.one_mul]

/-- The real trace against swap. -/
def swapValue (T : Mat (K × K)) := (∑ i, ∑ j, T (i,j) (j,i)).re

theorem swapValue_prod (U V : Mat K) : swapValue (U ⊗ₖ V) = eval V U := by
  simp only [swapValue,Matrix.kronecker_apply,eval_def,trace,Matrix.diag_apply,Matrix.mul_apply]

theorem swapValue_sum (T : X → Mat (K × K)) : swapValue (∑ x, T x) = ∑ x, swapValue (T x) := by
  rw [swapValue]
  simp only [Matrix.sum_apply,← Complex.re_sum,swapValue]
  rw [sum_comm (s:=(univ : Finset X))]
  exact congrArg Complex.re (sum_congr rfl fun _ _ => sum_comm)

end Werner.Steering
