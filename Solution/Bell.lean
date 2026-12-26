module

public import Solution.Tests
public import Solution.Schedule
public import Merge.AllN.Dilution

/-!
# Locality on intervals with arbitrarily large total parameter

Every Alice setting is completed using the same prior, while Bob has an
ordinary quantum response on the hidden rays. No factorization of the
POVM effects over sites is assumed.
-/
@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate Kronecker ComplexOrder
namespace Werner.Triad
open Werner.Merge Werner.Alignment

variable {n m : ℕ} {t : ℝ}

section
variable {Ω : Type} [Fintype Ω] [TopologicalSpace Ω] [DiscreteTopology Ω]
  {d : Draw Ω Single IsRay}

theorem exact_readout (h : Actual d t) (M D : Op n) (hm : M.IsHermitian) :
    (((M ⊗ₖ D) * patch univ (family t) (family 0)).trace).re =
      (lawMean d n).E (response (site n d.K) M * response (site n d.Q) D) := by
  let L := site n d.K
  let R := site n d.Q
  have starL : ∀ s i k z, conj (L s i k z) = L s k i z := fun _ _ _ _ => h.herm _ _ _
  have hh : (lawMean d n).complex (evalC L M * evalC R D) =
      ∑ i, ∑ k, ∑ j, ∑ l, M i k * D j l *
        ∏ s, family t (k s,l s) (i s,j s) := by
    simp only [evalC,sum_mul]
    simp only [mul_sum,map_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,moments d h,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  have e : reC (evalC L M * evalC R D) = response L M * response R D := by
    ext z
    simp only [response,reC_eval,ContinuousMap.mul_apply,Complex.mul_re,
      eval_real L M hm starL,zero_mul,sub_zero]
  have identity : ((M ⊗ₖ D) * patch univ (family t) (family 0)).trace =
      (lawMean d n).complex (evalC L M * evalC R D) := by
    rw [hh]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kronecker_apply, patch,mem_univ,if_true]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [identity,← e]
  rfl

end

theorem local_law {Ω : Type} [Fintype Ω] {d : Draw Ω Single IsRay} (h : Actual d t)
    (e : ℕ → ℝ) (he : 0 ≤ e 0) (last : e n ≤ 1)
    {c : ℝ} (cmp : ∀ k < n, d.Compare (e k) (e (k+1)) c) (hc : 0 ≤ c) :
    AllN.LocalAt n t := by
  let _ : TopologicalSpace Ω := ⊥
  let _ : DiscreteTopology Ω := ⟨rfl⟩
  intro X Y A B _ _ _ _ _ _ M D
  let p (x : X) (a : A) := response (site n d.K) ((M x).effects a)
  let r : Bob (Sample Ω n) Y B := {
    p := fun y b => response (site n d.Q) ((D y).effects b)
    nonneg := by
      intro y b z
      rw [response_eq]
      exact positive ((D y).pos b) _ (fun i => d.pure (z i))
    norm := fun y => response_sum (site n d.Q) (D y) (fun s z => h.rightTrace (z s)) }
  refine local_of_matrix_rows _ (lawMean d n) r p (responseMap (site n d.Q))
    (fun x a y b => exact_readout h ((M x).effects a) ((D y).effects b) ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b,rfl⟩) ?_
  intro x
  exact row_of_pairs (lawMean d n) (p x)
    (response_sum (site n d.K) (M x) (fun s z => h.leftTrace (z s))) (responseMap (site n d.Q))
    (fun i j H => mult_test d H ((M x).pos i) ((M x).pos j) e he last cmp hc)

theorem local_of_schedule (hm : 0 < m) (s : Schedule m n t) : AllN.LocalAt n t := by
  obtain ⟨J,_,⟨D⟩⟩ := design
  exact local_law (D.actual t hm) s.e s.start s.finish
    (fun k hk => D.compare hm (s.steps k hk)) (sq_nonneg _)

theorem eventually_local (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ C / n ≤ 1 ∧ AllN.LocalAt n (C/n) := by
  obtain ⟨m,N,hm,h⟩ := eventually_schedule C hC
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨pos,cap,⟨s⟩⟩ := h n hn
  exact ⟨pos,cap,local_of_schedule hm s⟩

end Werner.Triad
