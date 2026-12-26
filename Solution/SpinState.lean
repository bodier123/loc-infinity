module

public import Solution.Spin
public import Dichotomy.Matrix
import Mathlib.Tactic.Abel

/-!
# The ququart spin state and its entanglement witness

Four commuting involutions with product equal to the fifth make the
positivity check a sum of three products of positive matrices.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder Kronecker Matrix MatrixOrder
namespace Werner.Spin

def pair (i : Axis) : Mat Joint := G i ⊗ₖ G i
def score : Mat Joint := ∑ i, pair i
def state (t : ℝ) : Mat Joint := (1/16:ℝ) • (1 + t • score)

theorem pair_herm (i : Axis) : (pair i)ᴴ = pair i := by
  simp only [pair,conjTranspose_kronecker,herm]

theorem pair_sq (i : Axis) : pair i * pair i = 1 := by
  simp [pair,← mul_kronecker_mul,invol]

theorem pair_comm (i j : Axis) : Commute (pair i) (pair j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  change pair i * pair j = pair j * pair i
  simp only [pair,← mul_kronecker_mul]
  rw [anticomm h,neg_left,neg_right,neg_neg]

theorem pair_prod : pair 0 * pair 1 * (pair 2 * pair 3) = pair 4 := by
  have h := congrArg (fun A : Mat Lab => A * G 4) volume
  simp only [Matrix.mul_assoc,invol,Matrix.mul_one,Matrix.one_mul] at h
  simp only [pair,← mul_kronecker_mul,Matrix.mul_assoc,h]

private theorem one_sub {A : Mat Joint} (h : Aᴴ = A) (q : A*A = 1) : 0 ≤ 1 - A := by
  have p := (posSemidef_conjTranspose_mul_self (1-A)).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [conjTranspose_sub,conjTranspose_one,h,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,q] at p
  have e : (1/2:ℝ) • (1-A-(A-1)) = 1-A := by
    ext i j : 1
    simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rwa [← e,Matrix.nonneg_iff_posSemidef]

private theorem plus (i : Axis) : 0 ≤ 1 + pair i := by
  rw [← sub_neg_eq_add]
  exact one_sub (by simp [pair_herm]) (by simp [pair_sq])

private theorem minus (i j : Axis) : 0 ≤ 1 - pair i * pair j := by
  apply one_sub
  · rw [conjTranspose_mul,pair_herm,pair_herm,(pair_comm j i).eq]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (pair i) (pair j) (pair i),
        (pair_comm j i).eq,← Matrix.mul_assoc,pair_sq,Matrix.one_mul,pair_sq]

private theorem both (i j : Axis) : 0 ≤ (1 + pair i) * (1 + pair j) := by
  apply Commute.mul_nonneg (plus i) (plus j)
  exact (Commute.one_left _).add_left ((Commute.one_right _).add_right (pair_comm i j))

theorem lower : (1 + 1 + 1 + score).PosSemidef := by
  have c : Commute (pair 0 * pair 1) (pair 2 * pair 3) :=
    ((pair_comm 0 2).mul_left (pair_comm 1 2)).mul_right
      ((pair_comm 0 3).mul_left (pair_comm 1 3))
  have h := add_nonneg (add_nonneg (both 0 1) (both 2 3))
    (Commute.mul_nonneg (minus 0 1) (minus 2 3)
      ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right c)))
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
    Matrix.mul_one,pair_prod] at h
  rw [score,Fin.sum_univ_five]
  apply Matrix.nonneg_iff_posSemidef.mp
  convert h using 1
  abel

theorem positive {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) : (state t).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 1/16)
  have e : (1:Mat Joint) + t • score =
      (1-3*t) • (1:Mat Joint) + t • (1 + 1 + 1 + score) := by
    ext i j : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [e]
  exact (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ 1-3*t)).add (lower.smul ht)

theorem score_trace : score.trace = 0 := by
  simp [score,pair,trace_sum,trace_kronecker,traceless]

theorem normalized (t : ℝ) : (state t).trace = 1 := by
  simp [state,trace_smul,trace_add,score_trace,trace_one,Complex.real_smul,Joint,Lab,Bit]

theorem square_trace : (score * score).trace = 80 := by
  have e (i j : Axis) : (pair i * pair j).trace = if i = j then (16:ℂ) else 0 := by
    simp only [pair,← mul_kronecker_mul,trace_kronecker,orthogonal]
    split <;> norm_num
  simp [score,Matrix.sum_mul,Matrix.mul_sum,trace_sum,e,Axis]
  norm_num

def witness : Mat Joint →ₗ[ℝ] ℝ where
  toFun D := (D * score).trace.re
  map_add' R S := by simp [Matrix.add_mul]
  map_smul' c D := by simp [Complex.real_smul]

theorem value (t : ℝ) : witness (state t) = 5*t := by
  change (state t * score).trace.re = _
  rw [state,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    trace_smul,trace_add,score_trace,trace_smul,square_trace]
  simp [Complex.real_smul]
  ring

def vec (R : Mat Lab) (i : Axis) := (R * G i).trace.re

theorem vec_bound {R : Mat Lab} (hp : R.PosSemidef) (ht : R.trace = 1) :
    (∑ i, vec R i ^ 2) ≤ 1 := by
  let v := vec R
  have e : (R * obs v).trace.re = ∑ i, v i ^ 2 := by
    simp only [obs,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.real_smul,
      Complex.re_sum,Complex.re_ofReal_mul]
    exact sum_congr rfl fun _ _ => (sq _).symm
  have p := posSemidef_conjTranspose_mul_self (1 - obs v)
  rw [conjTranspose_sub,conjTranspose_one,obs_herm,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,obs_sq] at p
  have q := Dichotomy.Mat.pay_pos hp p
  simp only [Dichotomy.Mat.pay,Dichotomy.Mat.tr,Matrix.mul_sub,Matrix.mul_smul,
    trace_sub,trace_smul,ht,Complex.sub_re,Complex.one_re,e,Complex.real_smul,mul_one,
    Complex.ofReal_re] at q
  change (∑ i, v i^2) ≤ 1
  linarith

theorem vec_real {R : Mat Lab} (h : R.PosSemidef) (i : Axis) :
    (R * G i).trace.im = 0 := by
  have e := trace_conjTranspose (R * G i)
  rw [conjTranspose_mul,herm,h.isHermitian.eq,trace_mul_comm] at e
  have v := congrArg Complex.im e
  simp only [Complex.star_def,Complex.conj_im] at v
  linarith

theorem product_le {R S : Mat Lab} (hp : R.PosSemidef) (ht : R.trace = 1)
    (hq : S.PosSemidef) (hu : S.trace = 1) : witness (R ⊗ₖ S) ≤ 1 := by
  have e : witness (R ⊗ₖ S) = ∑ i, vec R i * vec S i := by
    change ((R ⊗ₖ S) * score).trace.re = _
    simp only [score,pair,Matrix.mul_sum,← mul_kronecker_mul,trace_sum,trace_kronecker,
      Complex.re_sum,Complex.mul_re,vec_real hp,zero_mul,sub_zero,vec]
  have h : (∑ i, 2 * (vec R i * vec S i)) ≤ (∑ i, (vec R i ^ 2 + vec S i ^ 2)) := by
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (vec R i - vec S i)]
  rw [← Finset.mul_sum,sum_add_distrib] at h
  rw [e]
  linarith [vec_bound hp ht,vec_bound hq hu]

theorem entangled {t : ℝ} (h : 1/5 < t) :
    state t ∉ convexHull ℝ {T | ∃ R S : Mat Lab, (R.PosSemidef ∧ R.trace = 1) ∧
      (S.PosSemidef ∧ S.trace = 1) ∧ T = R ⊗ₖ S} := by
  intro he
  have c : Convex ℝ {D : Mat Joint | witness D ≤ 1} :=
    convex_halfSpace_le witness.isLinear 1
  have p : witness (state t) ≤ 1 := by
    refine convexHull_min ?_ c he
    rintro _ ⟨R,S,hR,hS,rfl⟩
    exact product_le hR.1 hR.2 hS.1 hS.2
  rw [value] at p
  linarith

def pt : Mat Joint →ₗ[ℝ] Mat Joint where
  toFun A i j := A (i.1,j.2) (j.1,i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pt_one : pt 1 = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  change (1:Mat Joint) (i,l) (k,j) = _
  simp [Matrix.one_apply,eq_comm (a:=l) (b:=j)]

theorem pt_pair (i : Axis) : pt (pair i) =
    ((1:Mat Lab) ⊗ₖ J)ᴴ * pair i * ((1:Mat Lab) ⊗ₖ J) := by
  simp only [pair,conjTranspose_kronecker,conjTranspose_one,J_herm,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,twist]
  rfl

theorem ppt {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) : (pt (state t)).PosSemidef := by
  let U := (1 : Mat Lab) ⊗ₖ J
  have q : Uᴴ * U = 1 := by simp [U,conjTranspose_kronecker,J_herm,← mul_kronecker_mul,J_sq]
  have p := (positive ht hu).conjTranspose_mul_mul_same U
  simp only [state,score,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,Matrix.mul_sum,Matrix.sum_mul,q] at p
  simp only [state,score,map_smul,map_add,pt_one,map_sum,pt_pair]
  exact p

end Werner.Spin
