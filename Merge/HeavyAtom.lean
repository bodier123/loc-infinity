module

public import Merge.HaarSchedule
public import Werner.Combine
public import Merge.ReplayAudit
public import Merge.NineBases
public import Merge.OneCopy

@[expose] public section
/-! Support restrictions for three one-copy estimates. The same binary
test handles all three. Using the complementary outcome and the tangent
to a(1-a) improves the cost of the original atom test. -/

noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.HeavyAtom

variable {Ω : Type} [TopologicalSpace Ω]

def Heavy (μ : Mean Ω) (z : Ω) (b : ℝ) :=
  ∀ f : C(Ω,ℝ), (∀ x, 0 ≤ f x) → b*f z ≤ μ.E f

theorem Heavy.weaken {μ : Mean Ω} {z : Ω} {a b : ℝ} (h : Heavy μ z b) (e : a ≤ b) :
    Heavy μ z a := fun f u => (mul_le_mul_of_nonneg_right e (u z)).trans (h f u)

theorem exists_heavy [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω] (μ : Mean Ω)
    {N : ℕ} (h : Fintype.card Ω ≤ N) : ∃ z, Heavy μ z (1/N) := by
  classical
  let d (z : Ω) : C(Ω,ℝ) := ⟨fun x => if x = z then 1 else 0, continuous_of_discreteTopology⟩
  have one : ∑ z, d z = 1 := by
    ext x
    simp [ContinuousMap.sum_apply,d]
  have big : ∃ z, (1:ℝ)/N ≤ μ.E (d z) := by
    by_contra! e
    have c := sum_lt_sum_of_nonempty univ_nonempty fun z _ => e z
    rw [← map_sum, one, μ.norm, sum_const, card_univ, nsmul_eq_mul] at c
    have p : 0 < (N:ℝ) := by exact_mod_cast (Fintype.card_pos.trans_le h)
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ p,one_mul] at c
    exact (not_lt.mpr h) (by exact_mod_cast c)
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
  exact (mul_le_mul_of_nonneg_right hz (hf z)).trans (by rw [mul_comm]; exact u)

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

def binary : WordPOVM 1 Bool :=
  POVM.ofMatrices (fun b => if b then P F z else 1-P F z)
    (by
      intro b
      cases b
      · have e := posSemidef_self_mul_conjTranspose (1-P F z)
        rw [conjTranspose_sub,conjTranspose_one,adjoint,Matrix.sub_mul,Matrix.one_mul,
          Matrix.mul_sub,Matrix.mul_one,idem,sub_self,sub_zero] at e
        exact e
      · have e := posSemidef_self_mul_conjTranspose (P F z)
        rw [adjoint,idem] at e
        exact e)
    (by simp [Fintype.sum_bool])

def a := signed F (binary F z) true
def y := observable F (P F z)

theorem ynn (x : Ω) : 0 ≤ y F z x :=
  bob_nonnegative F.v _ ((binary F z).pos true) x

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
  have hP : (P F z).PosSemidef := (binary F z).pos true
  rw [← signed_identity F _ _ hP.isHermitian,one_born,idem,tr]
  norm_num

theorem mean_y : F.μ.E (y F z) = 1/8 := by
  let trivial : WordPOVM 1 Unit :=
    { op := fun _ => 1, positive := fun _ => Matrix.PosSemidef.one, total := by simp }
  have s : response (kernel F.v) 1 = 1 := by
    ext x
    simpa [trivial] using response_sum _ trivial F.trace_kernel x
  have r := signed_identity F 1 (P F z) Matrix.isHermitian_one
  rw [s,one_mul,one_born,Matrix.one_mul,tr,Matrix.trace_one] at r
  norm_num [Word,Letter,Fintype.card_fun] at r
  exact r.symm

theorem complement : signed F (binary F z) false = 1 - a F z := by
  ext x
  have e := response_sum _ (binary F z) F.trace_kernel x
  rw [Fintype.sum_bool] at e
  exact eq_sub_of_add_eq' e

theorem complement_nn (x : Ω) : 0 ≤ (1 - a F z) x := by
  change 0 ≤ 1 - response (kernel F.v) (P F z) x
  rw [at_one,tr,Complex.one_re,← y_eq]
  linarith only [ynn F z x]

/-- The tangent to a(1-a) at its mean for the y-weighted law.
Only the first two design moments are used. -/
theorem pair_upper :
    F.μ.E (a F z * ((1-a F z)*y F z)) ≤ (20/1448)*(1-8*(20/1448)) := by
  let m : ℝ := 8*(20/1448)
  have h := F.μ.mono (show a F z * ((1-a F z)*y F z) ≤
      (1-2*m) • (a F z*y F z) + m^2 • y F z from by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul]
    linarith only [mul_nonneg (sq_nonneg (a F z x-m)) (ynn F z x)])
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mean,mean_y] at h
  exact h.trans_eq (by unfold m; ring)

private theorem obstruction {b e : ℝ} (hz : Heavy F.μ z b) (he : 0 ≤ e) (he' : e < 1/2)
    (fee : 2*e*((20/1448)*(1-8*(20/1448))) < (1-2*e)*(b*(364/32761))) :
    ¬ (1-2*e)*F.μ.E (|a F z| *((1-a F z)*y F z)) ≤
        F.μ.E (a F z*((1-a F z)*y F z)) := by
  intro test
  let w := (1-a F z)*y F z
  have delta := hz (|a F z| *w - a F z*w) fun x => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self (a F z x))
      (mul_nonneg (complement_nn F z x) (ynn F z x)))
  rw [map_sub] at delta
  have val : (|a F z| *w-a F z*w) z = 364/32761 := by
    simp only [w,ContinuousMap.sub_apply,ContinuousMap.abs_apply,ContinuousMap.mul_apply,
      ContinuousMap.one_apply,same_a,same_y]
    norm_num [abs_div]
  rw [val] at delta
  unfold w at delta
  have p := mul_le_mul_of_nonneg_left delta (by linarith : 0 ≤ 1-2*e)
  have q := mul_le_mul_of_nonneg_left (pair_upper F z) (by linarith : 0 ≤ 2*e)
  linarith only [p,q,fee,test]

private theorem no_pair {b e : ℝ} (hz : Heavy F.μ z b) (he : 0 ≤ e) (he' : e < 1/2)
    (fee : 2*e*((20/1448)*(1-8*(20/1448))) < (1-2*e)*(b*(364/32761))) :
    ¬ PairEstimate F (binary F z) e := by
  intro h
  have test := h true false (P F z)
  have hy : |y F z| = y F z := by
    ext x
    exact abs_of_nonneg (ynn F z x)
  have hc : |1-a F z| = 1-a F z := by
    ext x
    exact abs_of_nonneg (complement_nn F z x)
  change (1-2*e)*F.μ.E (|a F z * signed F (binary F z) false| * |y F z|) ≤
    F.μ.E (a F z * signed F (binary F z) false * |y F z|) at test
  have mul : |a F z * (1-a F z)| = |a F z| * |1-a F z| := by
    ext x
    exact abs_mul _ _
  rw [complement,hy,mul,hc,mul_assoc (|a F z|),mul_assoc (a F z)] at test
  exact obstruction F z hz he he' fee test

/-- For the reserve test take N = I-P. Its signed response is nonnegative. -/
theorem not_weighted (hz : Heavy F.μ z (1/5950000000)) : ¬ WeightedPairs F := by
  intro w
  have h := w (fun _ : Unit => binary F z) (P F z) ((binary F z).effects false)
    ((binary F z).pos true) ((binary F z).pos false) (fun _ b => if b then 1 else 0)
  have eq : |response (kernel F.v) ((binary F z).effects false) *
      (∑ j : Unit, ∑ b, (if b then (1:ℝ) else 0) •
        (bobResponse F (fun _ => binary F z)).p j b)| = (1-a F z)*y F z := by
    simp only [Fintype.sum_unique,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,
      one_smul,zero_smul,add_zero]
    change |signed F (binary F z) false * y F z| = _
    rw [complement]
    ext x
    exact abs_of_nonneg (mul_nonneg (complement_nn F z x) (ynn F z x))
  rw [eq] at h
  let e : ℝ := 7598/10^14
  have bnd : rate 1 ≤ e/(1-e) := by
    norm_num [e,rate,ratio,step,Werner.row,firstPhase,start,Fr.val]
  apply obstruction F z hz (e:=e) (by norm_num [e]) (by norm_num [e]) (by norm_num [e])
  apply (opposite_iff _ _ _ (by norm_num [e])).mpr
  exact (h.bound (by decide)).trans (mul_le_mul_of_nonneg_right bnd
    (F.μ.nonneg _ fun x => mul_nonneg (le_max_right _ _)
      (mul_nonneg (complement_nn F z x) (ynn F z x))))

theorem not_replay (hz : Heavy F.μ z (1/9720000000)) : ¬ RayProof F (binary F z) := by
  rw [ray_proof_iff (by decide) (by decide)]
  have fee : WernerAudit725.error 1 = 465/10000000000000 := by
    norm_num [WernerAudit725.error,WernerAudit725.update,WernerAudit725.row]
  rw [fee]
  exact no_pair F z hz (by norm_num) (by norm_num) (by norm_num)

/-- The new schedule is more demanding at length one. -/
theorem not_haar (hz : Heavy F.μ z (1/22380000000)) :
    ¬ PairEstimate F (binary F z) (Haar.error 1) := by
  have fee : Haar.error 1 = 202/10000000000000 := by
    norm_num [Haar.error,ErrorSchedule.error,ErrorSchedule.update,Haar.rows]
  rw [fee]
  exact no_pair F z hz (by norm_num) (by norm_num) (by norm_num)

theorem small_support [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (size : Fintype.card Ω ≤ 5950000000) :
    ¬ WeightedPairs F ∧ ∃ M : WordPOVM 1 Bool, ¬ RayProof F M := by
  obtain ⟨z,hz⟩ := exists_heavy F.μ size
  norm_num at hz
  exact ⟨not_weighted F z hz,binary F z,not_replay F z (hz.weaken (by norm_num))⟩

theorem small_725 [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (size : Fintype.card Ω ≤ 9720000000) :
    ∃ M : WordPOVM 1 Bool, ¬ RayProof F M := by
  obtain ⟨z,hz⟩ := exists_heavy F.μ size
  norm_num at hz
  exact ⟨_,not_replay F z hz⟩

theorem small_haar [Fintype Ω] [Nonempty Ω] [DiscreteTopology Ω]
    (size : Fintype.card Ω ≤ 22380000000) :
    ∃ M : WordPOVM 1 Bool, ¬ PairEstimate F M (Haar.error 1) := by
  obtain ⟨z,hz⟩ := exists_heavy F.μ size
  norm_num at hz
  exact ⟨_,not_haar F z hz⟩

theorem six_heavy (z : Six.Seed) : Heavy Six.frame.μ z (1/5950000000) := by
  intro f hf
  rw [Six.frame_eval]
  have h : (1:ℝ)/5950000000 ≤ Six.atom z := by
    unfold Six.atom Six.scale Six.weight
    split <;> norm_num [Six.Noise, Letter, Fintype.card_fun]
  calc
    _ = 1/5950000000 * f z := by ring
    _ ≤ Six.atom z * f z := mul_le_mul_of_nonneg_right h (hf z)
    _ ≤ _ := single_le_sum (f:=fun i => Six.atom i*f i)
      (fun i _ => mul_nonneg (Six.scale_nn _) (hf i)) (mem_univ z)

/-- Explicit separation on the shipped frame. The positive row exists
even though both scheduled pair premises fail there at length one. -/
theorem six_failure (s : Six.Seed) :
    ¬ WeightedPairs Six.frame ∧ ¬ RayProof Six.frame (binary Six.frame s) ∧
    Exact Six.frame (binary Six.frame s) :=
  ⟨not_weighted _ _ (six_heavy s),not_replay _ _ ((six_heavy s).weaken (by norm_num)),Six.one_exact _⟩

end Werner.Merge.HeavyAtom
