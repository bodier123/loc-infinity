module

public import Solution.Weights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite product measurement reads out a separating functional
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate Matrix Kronecker
namespace Werner.Probes
open Werner.Relations

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def basis (i : ι) : Vec ι := Pi.single i 1

structure Complete (V : Finset (Vec ι)) : Prop where
  first : ∀ i, basis i ∈ V
  second : ∀ i j, basis i + basis j ∈ V
  third : ∀ i j, basis i + Complex.I • basis j ∈ V

omit [Fintype ι] in
theorem Complete.nonempty [Nonempty ι] {V : Finset (Vec ι)} (h : Complete V) :
    V.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_,h.first i⟩

theorem enlarge (V : Finset (Vec ι)) : ∃ W, V ⊆ W ∧ Complete W := by
  classical
  let W₁ := univ.image (basis (ι:=ι))
  let W₂ := univ.image (fun p : ι × ι => basis p.1 + basis p.2)
  let W₃ := univ.image (fun p : ι × ι => basis p.1 + Complex.I • basis p.2)
  refine ⟨V ∪ W₁ ∪ W₂ ∪ W₃,fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ h)),
    ?_,?_,?_⟩
  · exact fun i => mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
  · exact fun i j => mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  · exact fun i j => mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem polar (u v : Vec ι) :
    (2:ℂ) • vecMulVec u (star v) = proj (u+v) - proj u - proj v +
      Complex.I • (proj (u + Complex.I • v) - proj u - proj v) := by
  ext i j : 1
  simp only [proj,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Pi.star_apply,Pi.add_apply,Pi.smul_apply,Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

omit [Fintype ι] in
private theorem complete_eval {V : Finset (Vec ι)} (hv : Complete V)
    (L : Mat ι →ₗ[ℂ] ℂ) (h : ∀ v ∈ V, L (proj v) = 0) (i j : ι) :
    L (Matrix.single i j 1) = 0 := by
  have e := congrArg L (polar (basis i) (basis j))
  have b : vecMulVec (basis i) (star (basis j)) = Matrix.single i j 1 := by
    ext x y : 1
    simp [Matrix.single_apply,basis,vecMulVec,Pi.single_apply,ite_and]
    split_ifs <;> first | rfl | solve | exfalso; grind
  rw [b,map_smul,map_add,map_smul,map_sub,map_sub,map_sub,map_sub,h _ (hv.second _ _),
    h _ (hv.third _ _),h _ (hv.first i),h _ (hv.first j)] at e
  simpa using e

private def pairLeft (T : Mat (ι × κ)) (B : Mat κ) : Mat ι →ₗ[ℂ] ℂ where
  toFun A := (T * (A ⊗ₖ B)).trace
  map_add' _ _ := by rw [add_kronecker,Matrix.mul_add,trace_add]
  map_smul' _ _ := by rw [smul_kronecker,Matrix.mul_smul,trace_smul]; rfl

private def pairRight (T : Mat (ι × κ)) (A : Mat ι) : Mat κ →ₗ[ℂ] ℂ where
  toFun B := (T * (A ⊗ₖ B)).trace
  map_add' _ _ := by rw [kronecker_add,Matrix.mul_add,trace_add]
  map_smul' _ _ := by rw [kronecker_smul,Matrix.mul_smul,trace_smul]; rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem kron_herm {A : Mat ι} {B : Mat κ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian,conjTranspose_kronecker,ha.eq,hb.eq]

variable {V : Finset (Vec ι)} {W : Finset (Vec κ)}

theorem tomography (hv : Complete V) (hw : Complete W)
    {T : Mat (ι × κ)} (ht : T.IsHermitian)
    (he : ∀ x y, eval (probe V x ⊗ₖ probe W y) T = 0) : T = 0 := by
  have h (v : Vec ι) (u : v ∈ V) (w : Vec κ) (r : w ∈ W) :
      (T * (proj v ⊗ₖ proj w)).trace = 0 := by
    let i : Out V := (⟨v,u⟩,true)
    let j : Out W := (⟨w,r⟩,true)
    have e : (T * (probe V i ⊗ₖ probe W j)).trace = 0 :=
      Complex.ext (he i j)
        (real_trace ht (kron_herm (probe_psd V i).isHermitian (probe_psd W j).isHermitian))
    have v0 := card_pos.mpr (show V.Nonempty from ⟨v,u⟩)
    have w0 := card_pos.mpr (show W.Nonempty from ⟨w,r⟩)
    simp only [probe,i,j,if_true,smul_kronecker,kronecker_smul,Matrix.mul_smul,
      trace_smul,Complex.real_smul] at e
    simpa [mul_eq_zero,v0.ne',w0.ne',(damping_pos v).ne',(damping_pos w).ne'] using e
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  have e := complete_eval hv (pairLeft T (Matrix.single l j 1))
    (fun v u => complete_eval hw (pairRight T (proj v)) (h v u) l j) k i
  change (T * (Matrix.single k i 1 ⊗ₖ Matrix.single l j 1)).trace = 0 at e
  simpa [single_kronecker_single,Matrix.trace_mul_single] using e

variable {X Y : Type} [Fintype X] [Fintype Y]

def joint (M : X → Mat ι) (D : Y → Mat κ) (T : Mat (ι × κ)) :=
  fun x y => eval (M x ⊗ₖ D y) T

omit [DecidableEq ι] [DecidableEq κ] [Fintype X] [Fintype Y] in
theorem joint_product (M : X → Mat ι) (D : Y → Mat κ) (hM : ∀ x, (M x).IsHermitian)
    (A : Mat ι) (B : Mat κ) (ha : A.IsHermitian) (x : X) (y : Y) :
    joint M D (A ⊗ₖ B) x y = eval (M x) A * eval (D y) B := by
  rw [joint,eval_def,← mul_kronecker_mul,trace_kronecker,Complex.mul_re,
    real_trace ha (hM x),zero_mul,sub_zero]
  rfl

theorem joint_total (M : X → Mat ι) (D : Y → Mat κ)
    (hm : ∑ x, M x = 1) (hd : ∑ y, D y = 1) (T : Mat (ι × κ)) :
    (∑ x, ∑ y, joint M D T x y) = T.trace.re := by
  have he : (∑ x, ∑ y, M x ⊗ₖ D y) = 1 := by
    calc
      _ = (∑ x, M x) ⊗ₖ (∑ y, D y) := by
        ext ⟨i,j⟩ ⟨k,l⟩ : 1
        simp only [Matrix.sum_apply,kronecker_apply,sum_mul_sum]
      _ = 1 := by rw [hm,hd,one_kronecker_one]
  simp only [joint,eval_def,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,he,Matrix.mul_one]

def herm (ι : Type) : Submodule ℝ (Mat ι) where
  carrier := {T | T.IsHermitian}
  zero_mem' := isHermitian_zero
  add_mem' h g := IsHermitian.add h g
  smul_mem' _ _ h := IsHermitian.smul h (by simp [IsSelfAdjoint])

theorem score_representation (hv : Complete V) (hw : Complete W)
    (H : Mat (ι × κ) →ₗ[ℝ] ℝ) :
    ∃ h, ∀ T : Mat (ι × κ), T.IsHermitian → score h (joint (probe V) (probe W) T) = H T := by
  let P := herm (ι × κ)
  let L (z : Out V × Out W) := (eval (probe V z.1 ⊗ₖ probe W z.2)).comp P.subtype
  have h : ⨅ z, LinearMap.ker (L z) ≤ LinearMap.ker (H.comp P.subtype) := by
    intro T hT
    have he : T.val = 0 := tomography hv hw T.property (fun x y =>
      ((Submodule.mem_iInf _).mp hT (x,y) : L (x,y) T = 0))
    change H T.val = 0
    rw [he,map_zero]
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_span_of_iInf_ker_le_ker h)
  refine ⟨fun x y => a (x,y),fun T hT => ?_⟩
  have e := LinearMap.congr_fun ha (⟨T,hT⟩ : P)
  simpa only [Fintype.sum_prod_type,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    L,LinearMap.comp_apply,Submodule.subtype_apply,score,joint] using e

end Werner.Probes
