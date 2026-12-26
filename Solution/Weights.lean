module

public import Solution.Probes

/-!
# Signed responses to a redundant measurement

A real vector of weights satisfies the linear relations among the
effects exactly when a Hermitian matrix gives these weights by trace
pairing. In particular, normalization alone does not enforce the relations.
-/
@[expose] public noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix
namespace Werner.Probes
open Werner.Relations
variable {ι X : Type} [Fintype ι] [Fintype X]

def equations (M : X → Mat ι) : Set (X → ℝ) := {r | ∑ x, r x • M x = 0}

def reads (M : X → Mat ι) : Submodule ℝ (X → ℝ) where
  carrier := {p | ∃ A : Mat ι, A.IsHermitian ∧ ∀ x, eval (M x) A = p x}
  zero_mem' := ⟨0,isHermitian_zero,fun x => map_zero _⟩
  add_mem' := by
    rintro p q ⟨A,hA,eA⟩ ⟨B,hB,eB⟩
    exact ⟨A+B,hA.add hB,fun x => by rw [map_add,eA,eB]; rfl⟩
  smul_mem' := by
    rintro c p ⟨A,hA,eA⟩
    exact ⟨c • A,hA.smul (by simp [IsSelfAdjoint]),fun x => by rw [map_smul,eA]; rfl⟩

omit [Fintype ι] in
theorem honors_linear (M : X → Mat ι) (L : Mat ι →ₗ[ℝ] ℝ) :
    Honors (equations M) (fun x => L (M x)) := by
  intro r hr
  change ∑ x, r x • M x = 0 at hr
  have e := congrArg L hr
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
  simpa only [mul_comm] using e

theorem honors_iff (M : X → Mat ι) (hM : ∀ x, (M x).IsHermitian) (p : X → ℝ) :
    Honors (equations M) p ↔ p ∈ reads M := by
  classical
  constructor
  · intro hp
    by_contra hn
    obtain ⟨L,hL,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let r (x : X) := L (Pi.single x 1)
    have e (u : X → ℝ) : L u = ∑ x, u x * r x := by
      have hu : (∑ x, u x • (Pi.single x 1 : X → ℝ)) = u := by
        ext x
        simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs => rw [← hu]
      simp only [map_sum,map_smul,smul_eq_mul,r]
    let A := ∑ x, r x • M x
    have hA : A.IsHermitian := by
      unfold Matrix.IsHermitian A
      rw [conjTranspose_sum]
      exact sum_congr rfl fun x _ => ((hM x).smul (by simp [IsSelfAdjoint])).eq
    have he : L (fun x => eval (M x) A) = 0 := by
      apply (Submodule.mem_bot ℝ).mp
      rw [← hzero]
      exact ⟨_,show (fun x => eval (M x) A) ∈ reads M from ⟨A,hA,fun x => rfl⟩,rfl⟩
    rw [e] at he
    have ez : (A * A).trace.re = 0 := by
      change (A * ∑ x, r x • M x).trace.re = 0
      rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
      simp only [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      simpa only [eval_def,mul_comm] using he
    have eq : A = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
      rw [hA.eq]
      exact Complex.ext ez (real_trace hA hA))
    exact hL ((e p).trans (hp r eq))
  · rintro ⟨A,_,e⟩
    have h : p = fun x => eval A (M x) := by
      funext x
      rw [← e,eval_def,eval_def,Matrix.trace_mul_comm]
    rw [h]
    exact honors_linear M (eval A)

def LinearSlices (M : X → Mat ι) {n : ℕ} (p : Seq X n → ℝ) : Prop :=
  ∀ (i : Fin n) (w : Seq X n), ∃ L : Mat ι →ₗ[ℝ] ℝ,
    ∀ x, p (Function.update w i x) = L (M x)

omit [Fintype ι] in
theorem satisfies_linear {M : X → Mat ι} {n : ℕ} {p : Seq X n → ℝ} (h : LinearSlices M p) :
    Satisfies (equations M) p := by
  intro i w
  obtain ⟨L,hL⟩ := h i w
  exact (show (fun x => p (Function.update w i x)) = (fun x => L (M x)) from
    funext hL).symm ▸ honors_linear M L

end Werner.Probes
