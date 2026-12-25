module

public import Merge.Sphere.Permutations

/-! Before permutation, the two traces are one and the mixed trace
is −1/181. The same-coordinate contribution depends only on z². -/

@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Sphere
open Lending

private theorem reverse_mix {v : V ℝ} (h : UnitV v) :
    north v * conj (south v) = conj (crossTerm v) := by
  rw [← mixed h,map_mul,starRingEnd_self_apply,mul_comm]

private theorem orth {v : V ℝ} (h : UnitV v) :
    ∑ i, ∑ j, Q₀ (opp v) i j * Q₀ v j i = 0 := by
  have e : (1:ℂ) = (v.x : ℂ)*v.x + (v.y:ℂ)*v.y + (v.z:ℂ)*v.z := by
    simp only [UnitV,V.dot] at h
    exact_mod_cast h.symm
  have u : crossTerm (opp v) = -crossTerm v := by simp [crossTerm,opp]; ring
  have c : crossTerm v * conj (crossTerm v) = (1-(v.z : ℂ)^2)/36 := by
    simp only [crossTerm,map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
    linear_combination -e/36 - (v.y:ℂ)^2/36 * Complex.I_sq
  simp +decide only [Q₀,pr,block,Letter,Fin.sum_univ_succ,Fin.sum_univ_zero,ite_true,ite_false,
    north_sq h,south_sq h,north_sq (unit_opp h),south_sq (unit_opp h),
    mixed h,mixed (unit_opp h),reverse_mix h,reverse_mix (unit_opp h),
    map_zero,mul_zero,zero_mul,add_zero,u,map_neg]
  simp only [opp,Complex.ofReal_neg]
  linear_combination -18*c

def same (v : V ℝ) : ℂ := (181 - 183*(v.z : ℂ)^2)/1086

theorem diagonal_sum {v : V ℝ} (h : UnitV v) :
    ∑ i, K₀ v i i * Q₀ v i i = same v := by
  simp +decide [K₀,Q₀,pr,block,Letter,Fin.sum_univ_succ,
    north_sq h,south_sq h,north_sq (unit_opp h),south_sq (unit_opp h)]
  simp only [opp,Complex.ofReal_neg,same]; ring

theorem trace_sum {v : V ℝ} (h : UnitV v) :
    ∑ i, ∑ j, K₀ v i i * Q₀ v j j = 1 := by
  simp only [← mul_sum,block_unit h,mul_one,block_kernel_unit h]

theorem exchange_sum {v : V ℝ} (h : UnitV v) :
    ∑ i, ∑ j, K₀ v i j * Q₀ v j i = -1/181 := by
  have q (i j) : Q₀ v i j * Q₀ v j i = Q₀ v i i * Q₀ v j j := by
    unfold Q₀ pr; ring
  have u : ∑ i, ∑ j, Q₀ v i j * Q₀ v j i = 1 := by
    conv_lhs =>
      arg 2
      ext i
      arg 2
      ext j
      rw [q i j]
    simp only [← mul_sum,block_unit h,mul_one]
  simp only [K₀,div_mul_eq_mul_div,sub_mul,mul_assoc,← sum_div,sum_sub_distrib,← mul_sum,orth h,u]
  norm_num

private theorem factor (p : Perm) (v : V ℝ) (r : Six.Noise) (i j : Letter) :
    pr (ray (p,r) v) i j =
      8 * pr (flat 0 r 1) i j * Q₀ v (p i) (p j) := by
  have a : (1+Complex.I)/4 * conj ((1+Complex.I)/4) = 1/8 := by
    rw [map_div₀,map_ofNat,map_add,map_one,Complex.conj_I]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  simp only [pr,ray,Q₀,flat,ite_self,mul_one,map_mul]
  linear_combination -8 * Six.ph (r i) * conj (Six.ph (r j)) * block v (p i) *
    conj (block v (p j)) * a

theorem noise (p : Perm) (t : Index) (i k j l : Letter) :
    (∑ r, K ((p,r),t) i k * Q ((p,r),t) j l) =
      if (i=k ∧ j=l) ∨ (i=l ∧ j=k) then
        Fintype.card Six.Noise * (K₀ (direction t) (p i) (p k) * Q₀ (direction t) (p j) (p l))
        else 0 := by
  let d := K₀ (direction t) (p i) (p k) * Q₀ (direction t) (p j) (p l)
  have row (r) : K ((p,r),t) i k * Q ((p,r),t) j l =
      64 * (pr (flat 0 r 1) i k * pr (flat 0 r 1) j l) * d := by
    simp only [K,Q,factor,d,K₀]; ring
  simp only [row, ← sum_mul, ← mul_sum,noise_moment 0 1 norm_one]
  split <;> unfold d <;> ring

def profile (v : V ℝ) (i k j l : Letter) : ℂ :=
  if i=k ∧ j=l then
    if i=j then same v/8 else (1-same v)/56
  else if i=l ∧ j=k then (-1/181-same v)/56 else 0

theorem layout_sum (t : Index) (i k j l : Letter) :
    (∑ c : Layout, K (c,t) i k * Q (c,t) j l) =
    (Fintype.card Layout : ℂ)*profile (direction t) i k j l := by
  rw [Fintype.sum_prod_type]
  simp only [noise,Layout,Fintype.card_prod,Nat.cast_mul,profile]
  have h := direction_unit t
  by_cases e : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := e
    let f (a b) := K₀ (direction t) a a * Q₀ (direction t) b b
    simp only [and_self, true_or,ite_true, ← mul_sum]
    by_cases t' : i=j
    · subst j
      have u := shuffle_diag f i
      simp only [f,shuffle,diagonal_sum h] at u
      rw [u,ite_eq_left rfl]; ring
    have u := shuffle_off f t'
    simp only [f,shuffle,diagonal_sum h,trace_sum h] at u
    rw [u,ite_eq_right t']; ring
  by_cases a : i=l ∧ j=k
  · obtain ⟨rfl,rfl⟩ := a
    have u := shuffle_off (fun a b => K₀ (direction t) a b * Q₀ (direction t) b a)
      (show i ≠ j from fun ne => e ⟨ne,ne.symm⟩)
    simp only [shuffle,diagonal_sum h,exchange_sum h] at u
    simp only [ite_eq_right e,and_self,or_true,ite_true, ← mul_sum,u]
    ring
  simp [e,a]

end Werner.Merge.Sphere
