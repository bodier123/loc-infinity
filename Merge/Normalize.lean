module

public import Merge.Rows
public import Dichotomy.Matrix

@[expose] public section
/-! The support test in Rows can be reduced to genuine effects with an
interior binary gap. The normalizing constant is chosen after fixing the
one-block list and before choosing the number of repetitions. -/
noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder Matrix
namespace Werner.Merge
variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A] {n : ℕ}
  (F : Frame Ω n)

theorem one_obs : observable F 1 = 1 := by
  let D : WordPOVM n Unit := POVM.ofMatrices (fun _ => 1) (fun _ => .one) (by simp)
  ext z
  have e := response_sum _ D F.unit z
  change response (projector F.v) 1 z = 1
  simpa only [Fintype.sum_unique,D,POVM.effects_ofMatrices] using e

theorem adj_response (v : Rays Ω n) (D : Op n) : responseMap (projector v) Dᴴ = responseMap (projector v) D := by
  ext z
  have e : evalC (projector v) Dᴴ z = conj (evalC (projector v) D z) := by
    simp only [evalC, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      tensor, ContinuousMap.prod_apply, map_sum, map_mul, map_prod, project_herm,
      Matrix.conjTranspose_apply, Complex.star_def]
    rw [sum_comm]
  exact (congrArg Complex.re e).trans (Complex.conj_re _)

omit [Fintype A] [Nonempty A] in
theorem ray_hermitian_list (v : Rays Ω n) {h : ListFn Ω A}
    (hh : ∀ i, h i ∈ LinearMap.range (responseMap (projector v))) :
    ∃ H : A → Op n, (∀ i, (H i).IsHermitian) ∧ (∀ i, responseMap (projector v) (H i) = h i) := by
  have rep : ∀ i, ∃ D, responseMap (projector v) D = h i := fun i => hh i
  choose D hD using rep
  refine ⟨fun i => (1/2:ℝ) • (D i + (D i)ᴴ),?_,?_⟩
  · intro i
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  intro i
  rw [map_smul,map_add,adj_response,hD]
  ext z
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  ring

omit [Fintype A] [Nonempty A] in
theorem hermitian_list {h : ListFn Ω A} (hh : h ∈ tests F A) :
    ∃ H : A → Op n, (∀ i, (H i).IsHermitian) ∧ (∀ i, observable F (H i) = h i) :=
  ray_hermitian_list F.v (fun i => hh i (Set.mem_univ _))

theorem shifted_positive {H : Op n} (hh : H.IsHermitian) (c : ℝ)
    (bound : ∀ i, 0 ≤ 1/2 + c * hh.eigenvalues i) :
    ((1/2:ℝ) • (1 : Op n) + c • H).PosSemidef := by
  let U : Op n := hh.eigenvectorUnitary
  let l : Word n → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  have unit : U * star U = 1 := mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.property
  have e : H = U * diagonal l * star U := hh.spectral_theorem
  have d : ((1/2:ℝ) • (1 : Op n) + c • diagonal l).PosSemidef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,← Matrix.diagonal_smul,
      Matrix.diagonal_add,posSemidef_diagonal_iff]
    intro i
    change (0:ℂ) ≤ (1/2:ℝ) • (1:ℂ) + c • (hh.eigenvalues i : ℂ)
    rw [Complex.real_smul,Complex.real_smul,mul_one,← Complex.ofReal_mul,← Complex.ofReal_add]
    exact Complex.nonneg_iff.mpr ⟨bound _,rfl⟩
  have q := d.mul_mul_conjTranspose_same U
  rw [← Matrix.star_eq_conjTranspose,Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_one,unit,← e] at q
  exact q

def IsEffectList (h : ListFn Ω A) : Prop :=
  ∃ E : A → Op n, (∀ i, Dichotomy.Mat.eff (E i)) ∧ ∀ i, observable F (E i) = h i

omit [Fintype A] [Nonempty A] in
theorem effect_range {h : ListFn Ω A} (hE : IsEffectList F h) (i : A) (z : Ω) :
    h i z ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨E,pos,he⟩ := hE
  have u : 0 ≤ observable F (1-E i) z := bob_nonnegative _ _ (pos i).2 _
  rw [map_sub,one_obs,ContinuousMap.sub_apply,ContinuousMap.one_apply,he] at u
  exact ⟨by rw [← he]; exact bob_nonnegative _ _ (pos i).1 _,sub_nonneg.mp u⟩

theorem ceiling_affine (μ : Mean Ω) (h : ListFn Ω A) {c : ℝ} (hc : 0 < c) :
    ceiling μ ((1/2:ℝ) • (1 : ListFn Ω A) + c • h) = 1/2 + c * ceiling μ h := by
  have he : Swap.top ((1/2:ℝ) • (1 : ListFn Ω A) + c • h) =
      (1/2:ℝ) • (1 : C(Ω,ℝ)) + Swap.top (c • h) := by
    ext z
    obtain ⟨i,hi⟩ := max_here ((1/2:ℝ) • (1 : ListFn Ω A) + c • h) z
    obtain ⟨j,hj⟩ := max_here (c • h) z
    apply le_antisymm
    · rw [hi]
      exact add_le_add (le_refl ((1/2:ℝ)*1)) (le_top (c • h) i z)
    · rw [ContinuousMap.add_apply,hj]
      exact le_top ((1/2:ℝ) • (1 : ListFn Ω A) + c • h) j z
  unfold ceiling
  rw [he,map_add,map_smul,μ.norm,smul_eq_mul,mul_one]
  exact congrArg (fun x => 1/2+x) (ceiling_smul μ c hc h)

omit [Nonempty A] in
theorem signed_unit (M : WordPOVM n A) : value F.μ (signed F M) 1 = 1 := by
  have e : (∑ i, signed F M i * (1 : ListFn Ω A) i) = 1 := by
    ext z
    simp only [ContinuousMap.sum_apply,Pi.one_apply,mul_one]
    exact response_sum _ M F.trace_kernel z
  change F.μ.E _ = 1
  rw [e,F.μ.norm]

/-- No spectral law, matrix dictionary or positive-variance assumption. -/
theorem interior_separator (M : WordPOVM n A) (bad : ¬ Exact F M) :
    ∃ h : ListFn Ω A, IsEffectList F h ∧ 0 < ceiling F.μ h ∧
      value F.μ (signed F M) h < 1 ∧ ceiling F.μ h < value F.μ (signed F M) h := by
  rw [exact_iff] at bad
  push Not at bad
  obtain ⟨f,hf,gap⟩ := bad
  obtain ⟨H,herm,rep⟩ := hermitian_list F hf
  let p := value F.μ (signed F M) f
  let q := ceiling F.μ f
  let R := ∑ i, ∑ j, |(herm i).eigenvalues j|
  let K := 1 + |p| + |q| + R
  have nr : 0 ≤ R := by unfold R; positivity
  have hk : 0 < K := by unfold K; positivity
  have ll (i : A) (j : Word n) : |(herm i).eigenvalues j| ≤ K := by
    have t : |(herm i).eigenvalues j| ≤ R :=
      (single_le_sum (f:=fun k => |(herm i).eigenvalues k|) (fun _ _ => abs_nonneg _)
        (mem_univ j)).trans (single_le_sum (f:=fun a => ∑ k, |(herm a).eigenvalues k|)
          (fun _ _ => by positivity) (mem_univ i))
    unfold K
    linarith [abs_nonneg p, abs_nonneg q]
  let c := 1/(2*K)
  have hc : 0 < c := by unfold c; positivity
  have cK : c*K = 1/2 := by unfold c; field_simp
  clear_value c
  refine ⟨(1/2:ℝ) • (1 : ListFn Ω A) + c • f, ?_, ?_⟩
  · refine ⟨fun i => (1/2:ℝ) • (1 : Op n) + c • H i, ?_, ?_⟩
    · intro i
      constructor
      · apply shifted_positive (herm i)
        intro j
        have t := mul_le_mul_of_nonneg_left (abs_le.mp (ll i j)).1 hc.le
        rw [mul_neg,cK] at t
        linarith only [t]
      · have e : (1 : Op n) - ((1/2:ℝ) • (1 : Op n) + c • H i) =
            (1/2:ℝ) • (1 : Op n) + (-c) • H i := by
          rw [neg_smul,← sub_eq_add_neg, sub_add_eq_sub_sub]
          have a : (1 : Op n) - (1/2:ℝ) • (1 : Op n) = (1/2:ℝ) • (1 : Op n) := by
            conv_lhs => lhs; rw [← one_smul ℝ (1 : Op n)]
            rw [← sub_smul,show (1:ℝ)-1/2=1/2 by norm_num]
          rw [a]
        rw [e]
        apply shifted_positive (herm i)
        intro j
        have t := mul_le_mul_of_nonneg_left (abs_le.mp (ll i j)).2 hc.le
        rw [cK] at t
        linarith only [t]
    intro i
    rw [map_add,map_smul,map_smul,rep,one_obs]
    rfl
  rw [ceiling_affine _ _ hc,map_add,map_smul,map_smul,signed_unit,smul_eq_mul,smul_eq_mul]
  have hp : p < K := by unfold K; linarith [le_abs_self p,abs_nonneg q]
  have hq : -K < q := by unfold K; linarith [neg_le_abs q,abs_nonneg p]
  change 0 < 1/2+c*q ∧ 1/2*1+c*p < 1 ∧ 1/2+c*q < 1/2*1+c*p
  have t := mul_lt_mul_of_pos_left hq hc
  have u := mul_lt_mul_of_pos_left hp hc
  rw [mul_neg,cK] at t
  rw [cK] at u
  exact ⟨by linarith only [t],
    by linarith only [u],
    by linarith only [mul_lt_mul_of_pos_left (show q < p from gap) hc]⟩

end Werner.Merge
