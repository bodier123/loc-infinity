module

public import Merge.Sphere.Moments

/-! Uniform independent sampling of a layout and a Bloch index exactly
reproduces a single copy of the target matrix. -/

@[expose] public noncomputable section
open Finset
namespace Werner.Merge.Sphere

set_option maxHeartbeats 800000 in
private theorem second : ∑ i, ((direction i).z:ℂ)^2 = 16 := by
  have e : ∑ i : Index, ((point i).z)^2 = (524176:ℤ) := by
    decide +kernel
  have u : ∑ i : Index, ((point i).z:ℂ)^2 = 524176 := by exact_mod_cast e
  simp only [direction,node,V.scale,V.real,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_intCast,mul_pow,← mul_sum,u]
  norm_num

private theorem total_same : ∑ i, same (direction i) = 48 * (20/181) := by
  simp only [same,← sum_div,sum_sub_distrib, ← mul_sum,second,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Index]

theorem profile_total (i k j l : Letter) :
    ∑ t, profile (direction t) i k j l = 48 * W i j k l := by
  by_cases e : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := e
    by_cases a : i=j
    · subst j
      simp only [profile, W,unitEntry,and_self,ite_true,← sum_div,total_same]
      norm_num
    simp only [profile,W,unitEntry,and_self,ite_true,ite_eq_right a,ite_eq_right (Ne.symm a),← sum_div,
      sum_sub_distrib, total_same,sum_const,card_univ,nsmul_eq_mul]
    norm_num [Index]
  by_cases u : i=l ∧ j=k
  · obtain ⟨rfl,rfl⟩ := u
    have a : i ≠ j := fun t => e ⟨t,t.symm⟩
    simp only [profile, ite_eq_right e, W,unitEntry,and_self,ite_true,ite_eq_right a,ite_eq_right (Ne.symm a),
      ← sum_div,sum_sub_distrib,total_same,sum_const,card_univ,nsmul_eq_mul]
    norm_num [Index]
  simp only [profile,ite_eq_right e,ite_eq_right u,sum_const_zero,W,unitEntry]
  split_ifs <;> first | ring1 | tauto

def weight : ℝ := 1 / Fintype.card Seed

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem weight_sum : ∑ _ : Seed, weight = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul,weight,mul_one_div_cancel (by positivity)]

theorem moment (i k j l : Letter) :
    ∑ s : Seed, (weight:ℂ)*(K s i k * Q s j l) = W i j k l := by
  have card : (Fintype.card Seed:ℂ) = (Fintype.card Layout:ℂ) * 48 := by
    rw [show Fintype.card Seed = Fintype.card Layout * Fintype.card Index from Fintype.card_prod _ _]
    rw [Nat.cast_mul,show (Fintype.card Index:ℂ) = 48 by norm_num [Index]]
  rw [← mul_sum,Fintype.sum_prod_type,sum_comm]
  simp only [layout_sum, ← mul_sum, profile_total,weight, Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_one,card]
  have hp : (Fintype.card Layout:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc (Fintype.card Layout:ℂ),← mul_assoc,one_div,inv_mul_cancel₀ (mul_ne_zero hp (by norm_num)),one_mul]

end Werner.Merge.Sphere
