module

public import Merge.Lending

@[expose] public section
/-! A genuine three-outcome measurement for testing the cost of
conditioning on a single cut and fixed coordinate phases. -/
noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def lo (n : ℕ) : Word n := fun _ => 0
def hi (n : ℕ) : Word n := fun _ => 1
def dyad (i j : Word n) : Op n :=
  fun x y => if x=i then (if y=j then 1 else 0) else 0
def effect (n : ℕ) (b : ℝ) : Op n :=
  (1/2:ℝ) • (dyad (lo n) (lo n) + dyad (hi n) (hi n) +
    ((b:ℂ)*Complex.I) • (dyad (hi n) (lo n) - dyad (lo n) (hi n)))

theorem distinct (hn : 0 < n) : lo n ≠ hi n := by
  intro eq
  have e : (0:Letter) = 1 := congrFun eq ⟨0,hn⟩
  exact zero_ne_one e

theorem positive (hn : 0 < n) (b : ℝ) (hb : b^2 = 1) : (effect n b).PosSemidef := by
  let v : Matrix (Word n) Unit ℂ := Matrix.of fun x _ =>
    if x=lo n then 1 else if x=hi n then b*Complex.I else 0
  have bn : (b:ℂ)^2 = 1 := by exact_mod_cast hb
  have mul : (b:ℂ)*Complex.I*conj ((b:ℂ)*Complex.I) = 1 := by
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← sq,bn,Complex.conj_I,
      mul_neg,Complex.I_mul_I]; norm_num
  have e : effect n b = (1/2:ℝ) • (v * vᴴ) := by
    unfold effect
    congr 1
    ext x y
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,Fintype.sum_unique,smul_eq_mul,v,Matrix.of_apply,dyad]
    split_ifs <;> simp only [mul,map_one,map_zero,zero_mul,mul_zero,mul_one,one_mul,
      sub_zero,add_zero,zero_add] <;>
      first | rfl | (exfalso; have := distinct hn; subst_vars; simp_all; done) |
        (rw [map_mul,Complex.conj_ofReal,Complex.conj_I]; ring)
  rw [e]
  exact Matrix.PosSemidef.smul (posSemidef_self_mul_conjTranspose _) (by norm_num)

theorem residual (hn : 0 < n) :
    ((1:Op n) - effect n 1 - effect n (-1)).PosSemidef := by
  let d (x : Word n) : ℂ := if x=lo n ∨ x=hi n then 0 else 1
  have h : (1:Op n) - effect n 1 - effect n (-1) = diagonal d := by
    ext x y
    simp only [effect,Matrix.sub_apply,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,
      Complex.real_smul,smul_eq_mul,diagonal_apply,d,dyad]
    push_cast
    split_ifs <;> first | ring1 | (exfalso; have := distinct hn; subst_vars; simp_all)
  rw [h,posSemidef_diagonal_iff]
  intro x; unfold d; split <;> norm_num

def measurement (hn : 0 < n) : WordPOVM n (Fin 3) :=
  POVM.ofMatrices (![effect n 1,effect n (-1),1-effect n 1-effect n (-1)])
    (by
      intro i
      fin_cases i
      · exact positive hn 1 (by norm_num)
      · exact positive hn (-1) (by norm_num)
      · exact residual hn)
    (by rw [Fin.sum_univ_three]; simp)

theorem dyad_eval {Ω : Type} [TopologicalSpace Ω] (R : Site Ω n)
    (i j : Word n) (z : Ω) : evalC R (dyad i j) z = tensor R j i z := by
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,dyad,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]
  simp

theorem effect_eval {Ω : Type} [TopologicalSpace Ω] (R : Site Ω n) (z : Ω)
    (t : ℝ) (c : ℂ)
    (a : tensor R (lo n) (lo n) z = t)
    (b : tensor R (hi n) (hi n) z = t)
    (x : tensor R (hi n) (lo n) z = c)
    (y : tensor R (lo n) (hi n) z = conj c)
    (k : ℝ) : response R (effect n k) z = t + k*c.im := by
  have e : evalC R (effect n k) =
      ((1/2:ℝ):ℂ) • (evalC R (dyad (lo n) (lo n)) + evalC R (dyad (hi n) (hi n)) +
        ((k:ℂ)*Complex.I) • (evalC R (dyad (hi n) (lo n)) - evalC R (dyad (lo n) (hi n)))) := by
    ext q
    simp only [effect,evalC,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.sub_apply,Complex.real_smul,smul_eq_mul,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [response,reC_eval,e]
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    dyad_eval,a,b,x,y,smul_eq_mul]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

end Werner.Merge.Lending.Probe
