import Merge.ReplayAudit
import Merge.NineBases
import Merge.OneCopy

/-!
A necessary support size for the two older estimates. At one copy test
a frame ray against itself. Its own signed answer is −1/181, but the
observable is 1. The physical mean of their product is 20/1448. A single
atom of mass at least one in five billion costs more than either schedule
allows at its first step. This leaves other frames and other methods open.
-/

noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.HeavyAtom

variable {Ω : Type} [TopologicalSpace Ω]

def Heavy (μ : Mean Ω) (z : Ω) :=
  ∀ f : C(Ω,ℝ), (∀ x, 0 ≤ f x) → f z / 5000000000 ≤ μ.E f

theorem exists_heavy [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω] (μ : Mean Ω)
    (h : Fintype.card Ω ≤ 5000000000) : ∃ z, Heavy μ z := by
  classical
  let d (z : Ω) : C(Ω,ℝ) := ⟨fun x => if x = z then 1 else 0, continuous_of_discreteTopology⟩
  have one : ∑ z, d z = 1 := by
    ext x
    simp [ContinuousMap.sum_apply,d]
  have big : ∃ z, (1:ℝ)/5000000000 ≤ μ.E (d z) := by
    by_contra! e
    have c := sum_lt_sum_of_nonempty univ_nonempty fun z _ => e z
    rw [← map_sum, one, μ.norm, sum_const, card_univ, nsmul_eq_mul] at c
    have s : (Fintype.card Ω : ℝ) ≤ 5000000000 := by exact_mod_cast h
    linarith
  obtain ⟨z,hz⟩ := big
  refine ⟨z,fun f hf => ?_⟩
  have bound : f z • d z ≤ f := by
    apply ContinuousMap.le_def.mpr
    intro x
    by_cases e : x=z
    · simp [d,e]
    · simpa [d,e] using hf x
  have u := μ.mono bound
  rw [map_smul,smul_eq_mul] at u
  linarith only [u,mul_le_mul_of_nonneg_left hz (hf z)]

variable (F : Frame Ω 1) (z : Ω)

def P : Op 1 := fun i j => projector F.v 0 (i 0) (j 0) z

theorem tr : (P F z).trace = 1 := by
  rw [Matrix.trace,← F.unit 0 z]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter) _ _ fun _ => rfl

theorem adjoint : (P F z)ᴴ = P F z := by
  ext i j : 1
  exact project_herm F.v _ _ _ _

theorem idem : P F z * P F z = P F z := by
  ext i j : 1
  rw [Matrix.mul_apply]
  suffices h : (∑ k, P F z i k * P F z k j) =
      P F z i j * (∑ a, projector F.v 0 a a z) by rw [h,F.unit,mul_one]
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter)
  intro k
  change (F.v 0 (i 0) z * conj (F.v 0 (k 0) z)) *
    (F.v 0 (k 0) z * conj (F.v 0 (j 0) z)) =
    (F.v 0 (i 0) z * conj (F.v 0 (j 0) z)) * (F.v 0 (k 0) z * conj (F.v 0 (k 0) z))
  ring

def binary : POVM 1 Bool where
  op b := if b then P F z else 1-P F z
  positive := by
    intro b
    cases b
    · have e := posSemidef_self_mul_conjTranspose (1-P F z)
      rw [conjTranspose_sub,conjTranspose_one,adjoint,Matrix.sub_mul,Matrix.one_mul,
        Matrix.mul_sub,Matrix.mul_one,idem,sub_self,sub_zero] at e
      exact e
    · have e := posSemidef_self_mul_conjTranspose (P F z)
      rw [adjoint,idem] at e
      exact e
  total := by simp [Fintype.sum_bool]

def a := signed F (binary F z) true
def y := observable F (P F z)

theorem ynn (x : Ω) : 0 ≤ y F z x :=
  bob_nonnegative F.v _ ((binary F z).positive true) x

theorem y_eq (w : Ω) : y F z w = (P F z * P F w).trace.re := by
  change (evalC (projector F.v) (P F z) w).re = _
  simp only [evalC,tensor,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    Fintype.prod_unique,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rfl

theorem same_y : y F z z = 1 := by rw [y_eq,idem,tr,Complex.one_re]

theorem at_one (M : Op 1) :
    response (kernel F.v) M z = (26*M.trace.re-27*(M*P F z).trace.re)/181 := by
  have key (i j : Word 1) : kernel F.v default (i default) (j default) z =
      (26:ℂ)/181 * (1 : Op 1) i j - (27:ℂ)/181 * P F z i j := by
    have ee : i 0 = j 0 ↔ i = j := by
      constructor
      · intro h; funext s; rwa [Subsingleton.elim s (0:Fin 1)]
      · exact fun e => congrFun e _
    change (26:ℂ)/181 * unitEntry (i 0) (j 0) * 1 - (27:ℂ)/181 * P F z i j = _
    simp only [mul_one,unitEntry,ee,Matrix.one_apply,P]
  have e : evalC (kernel F.v) M z =
      (26:ℂ)/181 * (M * 1).trace - (27:ℂ)/181 * (M * P F z).trace := by
    simp only [evalC,tensor,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      Fintype.prod_unique,smul_eq_mul,key,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [response,reC_eval,e,Matrix.mul_one]
  norm_num [Complex.mul_re]
  ring

theorem same_a : a F z z = -1/181 := by
  change response (kernel F.v) (P F z) z = _
  rw [at_one,idem,tr]
  norm_num

theorem mean : F.μ.E (a F z * y F z) = 20/1448 := by
  change F.μ.E (response (kernel F.v) (P F z) * response (projector F.v) (P F z)) = _
  have hP : (P F z).PosSemidef := (binary F z).positive true
  rw [← signed_identity F _ _ hP.isHermitian,one_born,idem,tr]
  norm_num

private theorem rate_one : rate 1 < 79/1000000000000 := by
  norm_num [rate,ratio,step,Werner.row,firstPhase,start,Fr.val]

/-- The 231 route cannot use this one-copy frame. -/
theorem not_weighted (hz : Heavy F.μ z) : ¬ WeightedPairs F := by
  intro w
  let trivial : POVM 1 Unit :=
    { op := fun _ => 1, positive := fun _ => Matrix.PosSemidef.one, total := by simp }
  have s : response (kernel F.v) 1 = 1 := by
    ext x
    simpa [trivial] using response_sum _ trivial F.trace_kernel x
  have h := w (fun _ : Unit => binary F z) (P F z) 1 ((binary F z).positive true)
    Matrix.PosSemidef.one (fun _ b => if b then 1 else 0)
  have eq : |response (kernel F.v) 1 *
      (∑ j : Unit, ∑ b, (if b then (1:ℝ) else 0) •
        (bobResponse F (fun _ => binary F z)).p j b)| = y F z := by
    rw [s,one_mul]
    ext x
    simp only [Fintype.sum_unique,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,
      one_smul,zero_smul,add_zero,ContinuousMap.abs_apply]
    exact abs_of_nonneg (ynn F z x)
  rw [eq] at h
  have bound : F.μ.E (neg (a F z) * y F z) ≤ rate 1 * F.μ.E (pos (a F z) * y F z) :=
    h.bound (by decide)
  have diff : pos (a F z)*y F z - neg (a F z)*y F z = a F z*y F z := by
    rw [← sub_mul]
    congr 1
    ext x
    change max (a F z x) 0 - max (-(a F z x)) 0 = _
    rcases le_total (a F z x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have d := mean F z
  rw [← diff,map_sub] at d
  have b := hz (neg (a F z)*y F z) fun x => mul_nonneg (le_max_right _ _) (ynn F z x)
  change max (-(a F z z)) 0 * y F z z / 5000000000 ≤ _ at b
  rw [same_a,same_y] at b
  norm_num at b
  have pos_mean := F.μ.nonneg (pos (a F z)*y F z)
    fun x => mul_nonneg (le_max_right _ _) (ynn F z x)
  linarith only [d,b,bound,mul_le_mul_of_nonneg_right rate_one.le pos_mean]

/-- The 725 route fails on a concrete binary projective measurement.
Only the ordered pair (true,false) and the score matrix P are needed. -/
theorem not_replay (hz : Heavy F.μ z) : ¬ RayProof F (binary F z) := by
  intro h
  have test := (ray_proof_iff (by decide) (by decide) F (binary F z)).mp h true false (P F z)
  have comp : signed F (binary F z) false = 1 - a F z := by
    ext x
    have e := response_sum _ (binary F z) F.trace_kernel x
    rw [Fintype.sum_bool] at e
    exact eq_sub_of_add_eq' e
  have hy : |y F z| = y F z := by
    ext x
    exact abs_of_nonneg (ynn F z x)
  let p := a F z * (1 - a F z)
  change (1-2*WernerAudit725.error 1)*F.μ.E
      (|a F z * signed F (binary F z) false| * |y F z|) ≤
    F.μ.E (a F z * signed F (binary F z) false * |y F z|) at test
  rw [comp,hy] at test
  have fee : WernerAudit725.error 1 = 465/10000000000000 := by
    norm_num [WernerAudit725.error,WernerAudit725.update,WernerAudit725.row]
  rw [fee] at test
  have up : F.μ.E (p*y F z) ≤ 20/1448 := by
    rw [← mean F z]
    apply F.μ.mono
    apply ContinuousMap.le_def.mpr
    intro x
    exact mul_le_mul_of_nonneg_right
      (show a F z x * (1 - a F z x) ≤ a F z x by nlinarith [sq_nonneg (a F z x)]) (ynn F z x)
  have b := hz (|p| *y F z - p*y F z) fun x =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_abs_self (p x)) (ynn F z x))
  rw [map_sub] at b
  change (|a F z z*(1-a F z z)| *y F z z - a F z z*(1-a F z z)*y F z z)/5000000000 ≤ _ at b
  rw [same_a,same_y] at b
  norm_num at b
  rw [abs_of_pos (by norm_num : (0:ℝ) < 182 / 32761)] at b
  unfold p at b up
  linarith only [b,up,test]

/-- An obstruction on every sufficiently small discrete prior, independent
of the choice of design and the multiplicities of its rays. -/
theorem small_support [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (size : Fintype.card Ω ≤ 5000000000) :
    ¬ WeightedPairs F ∧ ∃ M : POVM 1 Bool, ¬ RayProof F M := by
  obtain ⟨z,hz⟩ := exists_heavy F.μ size
  exact ⟨not_weighted F z hz,binary F z,not_replay F z hz⟩

theorem six_heavy (z : Six.Seed) : Heavy Six.frame.μ z := by
  intro f hf
  rw [Six.frame_eval]
  have h : (1:ℝ)/5000000000 ≤ Six.atom z := by
    unfold Six.atom Six.scale Six.weight
    split <;> norm_num [Six.Noise, Letter, Fintype.card_fun]
  calc
    _ = 1/5000000000 * f z := by ring
    _ ≤ Six.atom z * f z := mul_le_mul_of_nonneg_right h (hf z)
    _ ≤ _ := single_le_sum (f:=fun i => Six.atom i*f i)
      (fun i _ => mul_nonneg (Six.scale_nn _) (hf i)) (mem_univ z)

/-- Explicit separation on the shipped frame. The positive row exists
even though both scheduled pair premises fail there at length one. -/
theorem six_failure (s : Six.Seed) :
    ¬ WeightedPairs Six.frame ∧ ¬ RayProof Six.frame (binary Six.frame s) ∧
    Exact Six.frame (binary Six.frame s) :=
  ⟨not_weighted _ _ (six_heavy s),not_replay _ _ (six_heavy s),Six.one_exact _⟩

end Werner.Merge.HeavyAtom
