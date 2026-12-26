module

public import Solution.Steering.Local

/-!
# Products of positive matrices on the individual output registers

The weights are nonnegative and do not have to sum to one. Both the input
and output may be unnormalized. The input may be entangled across all sites.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators Kronecker
namespace Werner.Marginals
open Exclusion (Mat box box_psd)
open Steering

variable {I H K D : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

def Fully (X : Mat (I → K)) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (R : Ω → I → Mat K),
    (∀ j, 0 ≤ w j) ∧ (∀ j i, (R j i).PosSemidef) ∧ X = ∑ j, w j • box (R j)

def Splits (T : Mat (H × K)) : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : Mat (Fin n → H)), X.PosSemidef →
    Fully (induced (Exclusion.copies (Fin n) T) X)

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem fully_zero : Fully (0 : Mat (I → K)) :=
  ⟨Unit,inferInstance,fun _ => 0,fun _ _ => 0,by simp,fun _ _ => PosSemidef.zero,by simp⟩

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem Fully.scale {X : Mat (I → K)} (h : Fully X) {c : ℝ} (hc : 0 ≤ c) :
    Fully (c • X) := by
  obtain ⟨Ω,_,w,R,hw,hr,rfl⟩ := h
  exact ⟨Ω,inferInstance,fun j => c*w j,R,fun j => mul_nonneg hc (hw j),hr,by
    simp [Finset.smul_sum,smul_smul]⟩

omit [DecidableEq K] in
theorem Fully.test {X : Mat (I → K)} (h : Fully X) {G : Mat (I → K)}
    (hg : BlockPositive G) : 0 ≤ Probes.eval G X := by
  obtain ⟨Ω,_,w,R,hw,hr,rfl⟩ := h
  rw [map_sum]
  refine sum_nonneg fun j _ => ?_
  rw [map_smul,smul_eq_mul,eval_comm]
  exact mul_nonneg (hw j) (hg _ (hr j))

omit [DecidableEq K] [DecidableEq D] in
theorem Fully.filter {X : Mat (I → K)} (h : Fully X) (U : I → Matrix D K ℂ) :
    Fully (arrows U * X * (arrows U)ᴴ) := by
  obtain ⟨Ω,_,w,R,hw,hr,rfl⟩ := h
  refine ⟨Ω,inferInstance,w,fun j i => U i * R j i * (U i)ᴴ,hw,
    fun j i => (hr j i).mul_mul_conjTranspose_same _,?_⟩
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,arrows_box]

omit [Fintype K] [DecidableEq K] [DecidableEq H] in
theorem induced_smul (T : Mat (H × K)) (c : ℝ) (X : Mat H) :
    induced T (c • X) = c • induced T X := by
  ext a b : 1
  simp only [induced,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]

theorem splits_of_stable {ρ : MState (H × K)} (h : Stable ρ.m) : Splits ρ.m := by
  intro n _ X hx
  have hk : Nonempty K := (inhabited_of_state ρ).map Prod.snd
  by_cases h0 : X = 0
  · rw [h0,show induced (Exclusion.copies (Fin n) ρ.m) 0 = 0 by
      ext i j : 1; simp [induced]]
    exact fully_zero
  have ht := Probes.trace_pos hx h0
  let σ := MState.normalizePSD X hx ht.ne'
  let M (_ : Unit) (b : Bool) := if b then σ.m else 1 - σ.m
  have hm : Menu M := by
    refine ⟨fun x b => ?_,fun _ => by simp [M]⟩
    cases b
    · exact Matrix.le_iff.mp (MState.matrix_le_one σ)
    · exact σ.psd
  have e : Exclusion.copies (Fin n) ρ.m = (onWords ρ n).m := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    exact (onWords_apply ρ n i k j l).symm
  have hp : Pass (Exclusion.copies (Fin n) ρ.m) := h n
  have a := hp.assemble (by rw [e]; exact (onWords ρ n).psd.isHermitian)
    (by rw [e]; exact (onWords ρ n).tr') hm
  obtain ⟨Ω,_,w,z,hw,_,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp a
  choose f hf using hz
  have res : Fully (induced (Exclusion.copies (Fin n) ρ.m) σ.m) := by
    refine ⟨Ω,inferInstance,fun j => if true = (f j).1 () then w j else 0,
      fun j i => ((f j).2 i).val,
      fun j => ite_nonneg (hw j) le_rfl,
      fun j i => ((f j).2 i).property.1,?_⟩
    have eq := congrFun (congrFun he.symm ()) true
    simpa only [Finset.sum_apply,Pi.smul_apply,← hf,atom,M,if_true,ite_smul,smul_ite,
      zero_smul,smul_zero] using eq
  have b := res.scale ht.le
  rw [show σ.m = X.trace.re⁻¹ • X from MState.normalizePSD_matrix _ _ _,induced_smul,
    smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at b
  exact b

end Werner.Marginals
