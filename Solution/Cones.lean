module

public import Solution.Tomography
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Positivity

/-!
# Uniform separation using only finitely many local tests

First separate a matrix from products of density matrices. By homogeneity
this gives a strict gap on the compact product of the positive parts of
the two Hermitian unit spheres. A finite list of rank-one tests then
suffices to keep the desired sign.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder Kronecker Matrix
namespace Werner.Probes

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def density (ι : Type) [Fintype ι] := {T : Mat ι | T.PosSemidef ∧ T.trace = 1}

def sphere (ι : Type) [Fintype ι] := {T : Mat ι | T.IsHermitian ∧ ‖T‖ = 1}

theorem sphere_compact (ι : Type) [Fintype ι] : IsCompact (sphere ι) := by
  have h := (isCompact_sphere (0 : Mat ι) 1).inter_left (herm ι).closed_of_finiteDimensional
  simp only [Metric.sphere,dist_zero_right,Set.inter_def] at h
  exact h

theorem sphere_ne {T : Mat ι} (ht : T ∈ sphere ι) : T ≠ 0 :=
  norm_ne_zero_iff.mp (ht.2.trans_ne one_ne_zero)

theorem on_sphere {T : Mat ι} (ht : T.IsHermitian) (hn : T ≠ 0) :
    ‖T‖⁻¹ • T ∈ sphere ι := by
  refine ⟨ht.smul (by simp [IsSelfAdjoint]),?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hn)]

theorem trace_pos {T : Mat ι} (ht : T.PosSemidef) (hn : T ≠ 0) :
    0 < T.trace.re := by
  obtain ⟨ha,hb⟩ := Complex.nonneg_iff.mp ht.trace_nonneg
  exact lt_of_le_of_ne ha (fun e =>
    hn (ht.trace_eq_zero_iff.mp (Complex.ext e.symm hb.symm)))

theorem scale_density {T : Mat ι} (ht : T.PosSemidef) (hn : T ≠ 0) :
    T.trace.re⁻¹ • T ∈ density ι := by
  have hp := trace_pos ht hn
  refine ⟨ht.smul (inv_nonneg.mpr hp.le),?_⟩
  have eq : (T.trace.re:ℂ) = T.trace := Complex.ext rfl (Complex.nonneg_iff.mp ht.trace_nonneg).2
  rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,eq,inv_mul_cancel₀]
  exact mt ht.trace_eq_zero_iff.mp hn

theorem density_compact (ι : Type) [Fintype ι] : IsCompact (density ι) := by
  let K := sphere ι ∩ {T : Mat ι | T.PosSemidef}
  have hK : IsCompact K := by
    have e : K = sphere ι ∩ ⋂ v : Vec ι, {T | 0 ≤ eval (proj v) T} := by
      ext T
      simp only [K,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred]
      exact ⟨fun h => ⟨h.1,fun v => by
        rw [eval_proj]
        exact (Complex.nonneg_iff.mp (h.2.dotProduct_mulVec_nonneg v)).1⟩,
        fun h => ⟨h.1,psd_of_tests h.1.1 h.2⟩⟩
    rw [e]
    exact (sphere_compact ι).inter_right (isClosed_iInter fun v =>
      isClosed_le continuous_const (eval (proj v)).continuous_of_finiteDimensional)
  let f := fun T : Mat ι => T.trace.re⁻¹ • T
  have h : ContinuousOn f K := by
    have tr : Continuous (fun T : Mat ι => T.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact (tr.continuousOn.inv₀ (fun T ht =>
      (trace_pos ht.2 (sphere_ne ht.1)).ne')).smul continuousOn_id
  have e : density ι = f '' K := by
    ext T
    constructor
    · intro ht
      have ht' : T ≠ 0 := by
        intro he
        have h1 := ht.2
        rw [he,trace_zero] at h1
        exact zero_ne_one h1
      refine ⟨‖T‖⁻¹ • T,⟨on_sphere ht.1.isHermitian ht',ht.1.smul (by positivity)⟩,?_⟩
      have hp : 0 < ‖T‖ := norm_pos_iff.mpr ht'
      simp [f,trace_smul,ht.2,Complex.real_smul,smul_smul,hp.ne']
    · rintro ⟨A,hA,rfl⟩
      exact scale_density hA.2 (sphere_ne hA.1)
  rw [e]
  exact hK.image_of_continuousOn h

omit [Fintype ι] [Fintype κ] in
theorem continuous_kron : Continuous (fun p : Mat ι × Mat κ => p.1 ⊗ₖ p.2) :=
  continuous_matrix fun i j =>
    (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)

def productSet (ι κ : Type) [Fintype ι] [Fintype κ] :=
  {T : Mat (ι × κ) | ∃ A : Mat ι, ∃ B : Mat κ, A ∈ density ι ∧ B ∈ density κ ∧ T = A ⊗ₖ B}

theorem product_closed (ι κ : Type) [Fintype ι] [Fintype κ] :
    IsClosed (convexHull ℝ (productSet ι κ)) := by
  let _ : CompactSpace (density ι) := isCompact_iff_compactSpace.mp (density_compact ι)
  let _ : CompactSpace (density κ) := isCompact_iff_compactSpace.mp (density_compact κ)
  let g (p : density ι × density κ) := p.1.val ⊗ₖ p.2.val
  have e : productSet ι κ = Set.range g := by
    ext T
    constructor
    · rintro ⟨A,B,hA,hB,rfl⟩
      exact ⟨(⟨A,hA⟩,⟨B,hB⟩),rfl⟩
    · rintro ⟨⟨A,B⟩,rfl⟩
      exact ⟨_,_,A.property,B.property,rfl⟩
  rw [e]
  exact Triad.closed_hull (f:=g) (continuous_kron.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

def signOnProducts (H : Mat (ι × κ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ A : Mat ι, A.PosSemidef → A ≠ 0 → ∀ B : Mat κ, B.PosSemidef → B ≠ 0 → H (A ⊗ₖ B) < 0

theorem witness {T : Mat (ι × κ)} (ht : T.trace = 1)
    (he : T ∉ convexHull ℝ (productSet ι κ)) :
    ∃ H : Mat (ι × κ) →ₗ[ℝ] ℝ, 0 < H T ∧ signOnProducts H := by
  classical
  let _ : LocallyConvexSpace ℝ (Mat (ι × κ)) := NormedSpace.toLocallyConvexSpace
  obtain ⟨L,u,hl,hg⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (product_closed ι κ) he
  let H := L.toLinearMap - u • eval 1
  have e (A : Mat (ι × κ)) (ha : A.trace = 1) : H A = L A - u := by
    simp [H,eval_def,ha]
  refine ⟨H,by rw [e T ht]; exact sub_pos.mpr hg,?_⟩
  intro A ha hna B hb hnb
  have hA := scale_density ha hna
  have hB := scale_density hb hnb
  have h : H ((A.trace.re⁻¹ • A) ⊗ₖ (B.trace.re⁻¹ • B)) < 0 := by
    rw [e _ (by rw [trace_kronecker,hA.2,hB.2,one_mul])]
    exact sub_neg.mpr (hl _ (subset_convexHull ℝ _ ⟨_,_,hA,hB,rfl⟩))
  rw [smul_kronecker,kronecker_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  by_contra! hbad
  exact h.not_ge (mul_nonneg (inv_nonneg.mpr (trace_pos ha hna).le)
    (mul_nonneg (inv_nonneg.mpr (trace_pos hb hnb).le) hbad))

end Werner.Probes
