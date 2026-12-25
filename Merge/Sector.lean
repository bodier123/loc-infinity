module

public import Merge.Ancilla

@[expose] public section
/-! A fixed decomposition of Alice's eight letters into sectors of size
at most six. The code can be reused in different sectors. -/
noncomputable section
open Finset QIT
open scoped Kronecker Matrix
namespace Werner.Alignment
open Werner.Merge

/-- Six is the ratio of the two coefficients at t = 2/47. -/
theorem six_ray (L : PairOp (Fin 6) →ₗ[ℝ] ℝ)
    (pos : ∀ u v, 0 ≤ L (ray u ⊗ₖ ray v)) :
    0 ≤ L ((6:ℝ) • 1 - exchange (Fin 6)) := by
  have h := twirl_nonneg L pos 0 1
  have e : pairCoordinates (Fin 6) (unitaryTwirl 2 (pairRay 0 1)) =
      (1/210:ℝ) • ((6:ℝ) • 1 - exchange (Fin 6)) := by
    rw [orthogonal_rays (by decide : (0:Fin 6) ≠ 1),
      symmetricProjectionMatrix_two_eq_half_one_add_swap,
      antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    rw [pairCoordinates_apply]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      flip_entry,twoCopyTensorWord_eq_iff,smul_eq_mul,Complex.real_smul,Fintype.card_fin,
      exchange,Matrix.of_apply,Prod.swap_prod_mk,Prod.mk.injEq,and_comm (a:=b=c) (b:=a=d)]
    push_cast
    split_ifs <;> norm_num
  rw [e,map_smul,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

variable {C : Type} [DecidableEq C] (c : Letter → C) (r : Letter → Fin 6)

/-- Pull the six-dimensional twirl back to one coordinate sector. -/
def sectorPull (w : C) : PairOp (Fin 6) →ₗ[ℝ] PairMatrix where
  toFun R := Matrix.of fun i j =>
    if c i.1 = w then
      if c i.2 = w ∧ c j.1 = w ∧ c j.2 = w then
        R (r i.1,r i.2) (r j.1,r j.2)
      else 0
    else 0
  map_add' := by intros; ext i j : 1; simp; split_ifs <;> simp
  map_smul' := by intros; ext i j : 1; simp

theorem sectorPull_ray (w : C) (x y : Fin 6 → ℂ) :
    sectorPull c r w (ray x ⊗ₖ ray y) =
      ray (fun i => if c i = w then x (r i) else 0) ⊗ₖ
      ray (fun i => if c i = w then y (r i) else 0) := by
  ext ⟨a,b⟩ ⟨d,e⟩ : 1
  simp [sectorPull,ray,Matrix.vecMulVec]
  by_cases ha : c a = w <;> by_cases hb : c b = w <;>
    by_cases hd : c d = w <;> by_cases he : c e = w <;> simp [ha,hb,hd,he]

variable [Fintype C]

def pinched : PairMatrix :=
  (1/376:ℝ) • ((∑ w, sectorPull c r w ((6:ℝ) • 1 - exchange (Fin 6))) +
    (6:ℝ) • ∑ p : Pair, Matrix.single p p (if c p.1 = c p.2 then 0 else 1))

theorem pinched_nonneg (L : PairMatrix →ₗ[ℝ] ℝ)
    (pos : ∀ u v, 0 ≤ L (ray u ⊗ₖ ray v)) : 0 ≤ L (pinched c r) := by
  simp only [pinched,map_smul,map_add,map_sum,smul_eq_mul]
  apply mul_nonneg (by norm_num)
  apply add_nonneg
  · refine sum_nonneg fun w _ => six_ray (L.comp (sectorPull c r w)) ?_
    intro x y
    rw [LinearMap.comp_apply,sectorPull_ray]
    exact pos _ _
  · apply mul_nonneg (by norm_num)
    refine sum_nonneg fun ⟨i,j⟩ _ => ?_
    have e (k : Letter) : ray (Pi.single k 1) = Matrix.single k k 1 := by
      ext a b : 1
      simp [ray, Matrix.vecMulVec,Pi.single_apply,Matrix.single_apply,ite_and]
      split_ifs <;> grind
    split
    · simp
    · have h := pos (Pi.single i 1) (Pi.single j 1)
      rw [e,e,Matrix.single_kronecker_single,one_mul] at h
      exact h

omit [Fintype C] in
theorem unmatched (i j : Pair) :
    (∑ p : Pair, Matrix.single p p (if c p.1 = c p.2 then (0 : ℂ) else 1)) i j =
    if i = j then (if c i.1 = c i.2 then 0 else 1) else 0 := by
  simp [Matrix.sum_apply, Matrix.single_apply,ite_and]

theorem pinched_entry (inj : Function.Injective (fun i => (c i,r i)))
    (a b d e : Letter) (h : c a = c d) :
    pinched c r (a,b) (d,e) = family (2/47) (a,b) (d,e) := by
  have eq {i j} (u : c i = c j) : r i = r j ↔ i = j :=
    ⟨fun v => inj (Prod.ext u v),by rintro rfl; rfl⟩
  simp only [pinched,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,unmatched]
  simp only [
    Matrix.sum_apply,sectorPull,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    sum_ite_eq,mem_univ,if_true]
  simp only [family,flipOp,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
    Matrix.one_apply,exchange, Matrix.of_apply,Prod.swap_prod_mk,Prod.mk.injEq]
  by_cases hb : c b = c a
  · by_cases he : c e = c a
    · simp [hb,he,h,eq h,eq (hb.trans he.symm),eq he.symm,eq (hb.trans h)]
      split_ifs <;> norm_num
    · have hbe : b ≠ e := fun v => he (v ▸ hb)
      have hae : a ≠ e := fun v => he (by rw [v])
      simp [hb,he,h.symm, hbe,hae]
  · have hbd : b ≠ d := fun v => hb ((congrArg c v).trans h.symm)
    simp [hb,Ne.symm hb,hbd]
    split_ifs <;> norm_num

end Werner.Alignment
