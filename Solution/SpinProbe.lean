module

public import Solution.SpinSigns
public import Solution.Spin

/-!
# Four phases and a rank-one measurement

Two independent sign vectors give a bilinear score. The four relative
phases isolate the squared score, with no trace correction. A diagonal
sign mask will be used to normalize the measurement for each fixed seed.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate BigOperators Matrix
namespace Werner.Spin.Limit

abbrev Phase := Fin 4

def omegaC : Phase → ℂ := ![1,-1,Complex.I,-Complex.I]

theorem phase_sum (z : ℂ) : (∑ c, (omegaC c * z).re) = 0 := by
  simp [Phase,Fin.sum_univ_four,omegaC]

theorem phase_square (z : ℂ) :
    (∑ c, (omegaC c * z).re ^ 2) = 2 * Complex.normSq z := by
  simp [Phase,Fin.sum_univ_four,omegaC,Complex.normSq_apply]
  ring

theorem phase_bound (z : ℂ) (c : Phase) : (omegaC c * z).re ^ 2 ≤ Complex.normSq z := by
  fin_cases c <;> simp [omegaC,Complex.normSq_apply] <;> nlinarith

variable {H : Type} [Fintype H]

def coeff (m : Signs H) (c : Phase) (A : Mat H) (i j : H) :=
  eps (m i) * eps (m j) * (omegaC c * A i j).re

def probe (g h m : Signs H) (c : Phase) : Mat H →ₗ[ℝ] ℝ where
  toFun A := pair (coeff m c A) g h
  map_add' A B := by
    simp only [pair,series,coeff,Matrix.add_apply,mul_add,Complex.add_re,add_mul,sum_add_distrib]
  map_smul' r A := by
    simp only [RingHom.id_apply,smul_eq_mul,pair,series,coeff,Matrix.smul_apply,
      Complex.real_smul,mul_left_comm (omegaC c) (r:ℂ),Complex.re_ofReal_mul,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem probe_eq (g h m : Signs H) (c : Phase) (A : Mat H) :
    probe g h m c A = ∑ i, ∑ j, coeff m c A i j * eps (h j) * eps (g i) := by
  simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,pair,series,Finset.sum_mul]

theorem probe_sum (g h m : Signs H) (A : Mat H) : (∑ c, probe g h m c A) = 0 := by
  simp only [probe_eq]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  simp only [coeff,← Finset.sum_mul,← Finset.mul_sum,phase_sum,mul_zero,zero_mul,sum_const_zero]

theorem hs_eq {A : Mat H} (hA : Aᴴ = A) :
    (A*A).trace.re = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : conj (A i j) = A j i := IsHermitian.apply hA j i
  rw [← e,Complex.mul_conj,Complex.ofReal_re]

variable [DecidableEq H]

theorem probe_moment (m : Signs H) (c : Phase) {A : Mat H} (hA : Aᴴ = A) (r : ℕ) :
    (𝔼 g, 𝔼 h, (probe g h m c A)^(2*r)) ≤ moment r ^ 2 * (A*A).trace.re ^ r := by
  refine (pair_moment r (coeff m c A)).trans ?_
  rw [hs_eq hA]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [coeff,mul_pow,eps_sq,one_mul]
  exact phase_bound _ _

theorem probe_variance (m : Signs H) {A : Mat H} (hA : Aᴴ = A) :
    (𝔼 g, 𝔼 h, ∑ c, probe g h m c A ^ 2) = 2 * (A*A).trace.re := by
  simp only [expect_sum_comm,probe,LinearMap.coe_mk,AddHom.coe_mk,pair_sq,
    coeff,mul_pow,eps_sq,one_mul,hs_eq hA]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [phase_square,Finset.mul_sum]

def wave (g h m : Signs H) (c : Phase) (i : H) : ℂ :=
  eps (m i) * ((eps (g i) : ℂ) + omegaC c * eps (h i))

def ray (g h m : Signs H) (c : Phase) : Mat H :=
  vecMulVec (wave g h m c) (star (wave g h m c))

omit [DecidableEq H] in
theorem ray_pos (g h m : Signs H) (c : Phase) : (ray g h m c).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [Fintype H] [DecidableEq H] in
private theorem wave_entry (g h m : Signs H) (c : Phase) {A : Mat H}
    (hA : Aᴴ = A) (i j : H) :
    (A i j * ray g h m c j i).re =
      coeff m 0 A i j * eps (g j) * eps (g i) +
      coeff m 0 A i j * eps (h j) * eps (h i) +
      coeff m c A i j * eps (h j) * eps (g i) +
      coeff m c A j i * eps (h i) * eps (g j) := by
  have e : conj (A i j) = A j i := IsHermitian.apply hA j i
  simp only [ray,wave,coeff,vecMulVec_apply,Pi.star_apply,Complex.star_def,← e]
  fin_cases c <;> simp [omegaC,Complex.mul_re,Complex.mul_im] <;> ring

omit [DecidableEq H] in
theorem ray_trace (g h m : Signs H) (c : Phase) {A : Mat H} (hA : Aᴴ = A) :
    (ray g h m c * A).trace.re = probe g g m 0 A + probe h h m 0 A +
      probe g h m c A + probe g h m c A := by
  rw [trace_mul_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum,wave_entry g h m c hA,
    sum_add_distrib,probe_eq]
  congr 1
  exact sum_comm

theorem probe_ray (m : Signs H) {A : Mat H} (hA : Aᴴ = A) :
    (𝔼 g, 𝔼 h, ∑ c, probe g h m c A * (ray g h m c * A).trace.re) = 4 * (A*A).trace.re := by
  have e (g h : Signs H) :
      (∑ c, probe g h m c A * (ray g h m c * A).trace.re) =
      2 * ∑ c, probe g h m c A ^ 2 := by
    simp only [ray_trace g h m _ hA,mul_add,sum_add_distrib,← Finset.sum_mul,probe_sum,
      zero_mul,zero_add,← sq]
    ring
  simp only [e,← mul_expect,probe_variance m hA]
  ring


variable {U : Type} [Fintype U]

def Balanced (M : U → Signs H) : Prop :=
  ∀ i j, (∑ u, eps (M u i) * eps (M u j)) = if i = j then (Fintype.card U : ℝ) else 0

private theorem diagonal_sum (a b : Bool) :
    (∑ c, ((eps a : ℂ) + omegaC c * eps b) * conj ((eps a : ℂ) + omegaC c * eps b)) = 8 := by
  cases a <;> cases b <;> simp [Fin.sum_univ_four,Phase,omegaC,eps] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]

omit [Fintype H] in
theorem ray_total {M : U → Signs H} (hM : Balanced M) (g h : Signs H) :
    (∑ u, ∑ c, ray g h (M u) c) = (8*(Fintype.card U):ℝ) • (1:Mat H) := by
  ext i j : 1
  let v (c : Phase) (i : H) := ((eps (g i) : ℂ) + omegaC c * eps (h i))
  have entry (u : U) (c : Phase) : ray g h (M u) c i j =
      ((eps (M u i) * eps (M u j) : ℝ) : ℂ) * (v c i * conj (v c j)) := by
    simp only [ray,vecMulVec_apply,Pi.star_apply,Complex.star_def,wave,v,map_mul,
      Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp only [Matrix.sum_apply,entry,← Finset.mul_sum,← Finset.sum_mul,← Complex.ofReal_sum,
    hM i j,Matrix.smul_apply,one_apply,Complex.real_smul]
  by_cases hij : i = j
  · subst j
    simp only [if_true,v,diagonal_sum,Complex.ofReal_mul]
    norm_num
    ring
  · simp [hij]

end Werner.Spin.Limit
