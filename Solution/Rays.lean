module

public import Solution.Comparison
public import Merge.Design
public import Merge.RayAverage

/-!
# An orthonormal triple moving on a circle

The common unitary may move the three-dimensional subspace anywhere.
Its role in the moment identity is separate from the one-dimensional
interpolation argument.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate Matrix
namespace Werner.Triad
open Werner.Merge Werner.Alignment

abbrev Vec := Letter → ℂ
abbrev Frame := Matrix.unitaryGroup Letter ℂ

def amp (i : Letter) : ℂ := if i.val < 3 then ↑(Real.sqrt (1/3)) else 0
def freq (i : Letter) : ℕ := i.val % 3
def v (z : ℂ) : Vec := fun i => amp i * z ^ freq i
def vec (U : Frame) (z : ℂ) : Vec := U.val *ᵥ v z
def R (U : Frame) (z : ℂ) : Single := ray (vec U z)

theorem third_norm : UnitPhases Six.third := by
  intro j
  have h := Six.third_unit j
  rw [Complex.mul_conj'] at h
  have s : ‖Six.third j‖^2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (Six.third j)]

private theorem orth (i j : Fin 3) :
    1 + conj (Six.third i) * Six.third j + (conj (Six.third i) * Six.third j)^2 =
      (if i = j then 3 else 0) := by
  have eq : conj (Six.third i) * Six.third j = Six.third (j-i) := by
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp +decide [Six.third,Complex.mul_re,Complex.mul_im] <;> norm_num
    all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [eq]
  by_cases he : i = j
  · simp [he,Six.third]; norm_num
  rw [if_neg he]
  have hn : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  generalize j - i = k at hn ⊢
  fin_cases k <;> first | exact (hn rfl).elim | apply Complex.ext
  all_goals norm_num [Six.third,Six.Axis,sq,Complex.mul_re,Complex.mul_im]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem amp_sq (i : Letter) :
    conj (amp i) * amp i = if i.val < 3 then (1/3:ℂ) else 0 := by
  unfold amp
  split
  · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  · simp

private theorem v_inner (z w : ℂ) :
    star (v z) ⬝ᵥ v w = (1 + conj z * w + (conj z * w)^2)/3 := by
  have e (i : Letter) : star (v z) i * v w i =
      (if i.val < 3 then (1/3:ℂ) else 0) * (conj z * w)^freq i := by
    rw [← amp_sq, mul_pow]
    simp only [v,Pi.star_apply,Complex.star_def,map_mul,map_pow]
    ring
  rw [dotProduct]
  simp_rw [e]
  norm_num [Letter,freq,Fin.sum_univ_succ]
  ring

theorem vec_inner (U : Frame) {z : ℂ} (hz : ‖z‖ = 1) (i j : Fin 3) :
    star (vec U (z * Six.third i)) ⬝ᵥ vec U (z * Six.third j) =
      if i = j then 1 else 0 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [vec, vec,star_mulVec,dotProduct_mulVec,vecMul_vecMul,hu,vecMul_one,v_inner]
  have e : conj (z * Six.third i) * (z * Six.third j) =
      conj (Six.third i) * Six.third j := by
    rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_mul]
  rw [e,orth]
  split <;> norm_num

theorem vec_unit (U : Frame) {z : ℂ} (hz : ‖z‖ = 1) (i : Fin 3) :
    star (vec U (z * Six.third i)) ⬝ᵥ vec U (z * Six.third i) = 1 := by
  rw [vec_inner U hz,if_pos rfl]

private def Wave (x : ℂ → ℝ) : Prop :=
  ∃ a : Coeff, ∀ z : ℂ, ‖z‖ = 1 → poly a z = z^2 * (x z : ℂ)

private theorem Wave.line {x} (hx : Wave x) : Line x := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,fun z hz => ?_⟩
  rw [ha z hz,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]

private theorem wave_sum {ι : Type} [Fintype ι] (x : ι → ℂ → ℝ) (hx : ∀ i, Wave (x i)) :
    Wave (fun z => ∑ i, x i z) := by
  choose c hc using hx
  refine ⟨fun j => ∑ i, c i j,fun z hz => ?_⟩
  simp only [poly,mul_sum,Complex.ofReal_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hc i z hz

private theorem linear_complex (L : Single →ₗ[ℝ] ℝ) (M : Single) :
    ∃ c : ℂ, ∀ w : ℂ, (L (w • M) : ℂ) = c * w + conj c * conj w := by
  refine ⟨((L M:ℂ) - Complex.I * (L (Complex.I • M):ℂ))/2,?_⟩
  intro w
  have eq : w • M = w.re • M + w.im • (Complex.I • M) := by
    ext i j : 1
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
    rw [← mul_assoc, ← add_mul,Complex.re_add_im]
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,map_ofNat] <;> ring

private theorem shift {z : ℂ} (hz : ‖z‖ = 1) {p q : ℕ} (hq : q ≤ 2) :
    z^2 * (z^p * conj z^q) = z^(2+p-q) := by
  rw [← mul_assoc, ← pow_add]
  calc
    _ = z^(2+p-q+q) * conj z ^ q := by rw [Nat.sub_add_cancel (by omega)]
    _ = _ := by rw [pow_add,mul_assoc,← mul_pow,Complex.mul_conj',hz,Complex.ofReal_one,one_pow,one_pow,mul_one]

private theorem wave_entry (L : Single →ₗ[ℝ] ℝ) (M : Single) {p q : ℕ}
    (hp : p ≤ 2) (hq : q ≤ 2) :
    Wave (fun z => L ((z^p * conj z^q) • M)) := by
  obtain ⟨c,hc⟩ := linear_complex L M
  let i : Fin 5 := ⟨2+p-q,by omega⟩
  let j : Fin 5 := ⟨2+q-p,by omega⟩
  refine ⟨Pi.single i c + Pi.single j (conj c),fun z hz => ?_⟩
  rw [hc,map_mul,map_pow,map_pow,starRingEnd_self_apply]
  have ev (i : Fin 5) (a : ℂ) : poly (Pi.single i a) z = z^i.val * a := by
    simp [poly,Pi.single_apply]
  have add (a b : Coeff) : poly (a+b) z = poly a z + poly b z := by
    simp [poly,mul_add,sum_add_distrib]
  rw [add,ev,ev]
  change z^(2+p-q)*c + z^(2+q-p)*conj c = _
  rw [← shift (p:=p) hz hq,← shift (p:=q) hz hp]
  ring

private def atom (i j : Letter) : Single := Matrix.single i j (amp i * conj (amp j))

private theorem ray_expand (z : ℂ) :
    ray (v z) = ∑ i, ∑ j, (z^freq i * conj z^freq j) • atom i j := by
  ext k l : 1
  simp [Matrix.sum_apply, atom,Matrix.single_apply,ite_and,ray,
    Matrix.vecMulVec, v]
  ring

theorem ray_line (U : Frame) (L : Single →ₗ[ℝ] ℝ) : Line (fun z => L (R U z)) := by
  let A (i j : Letter) := U.val * atom i j * U.valᴴ
  have eq (z : ℂ) : L (R U z) =
      ∑ i, ∑ j, L ((z^freq i * conj z^freq j) • A i j) := by
    have e : R U z = U.val * ray (v z) * U.valᴴ := by
      rw [R,ray,vec,star_mulVec,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    rw [e,ray_expand]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,map_sum,A]
  simp_rw [eq]
  apply Wave.line
  refine wave_sum (fun i z => ∑ j, L ((z^freq i * conj z^freq j) • A i j)) (fun i => ?_)
  refine wave_sum (fun j z => L ((z^freq i * conj z^freq j) • A i j)) (fun j => ?_)
  exact wave_entry _ _ (by unfold freq; omega) (by unfold freq; omega)

end Werner.Triad
