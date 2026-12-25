module

public import Merge.FixedCut

@[expose] public section
/-! With the cut and all coordinate phases fixed, this physical probe
has strictly negative phase sum from twelve copies on. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

theorem cube (k : Six.Axis) : Six.third k ^ 3 = 1 := by
  have a : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have b : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ,a]
  unfold Six.third
  split_ifs <;> apply Complex.ext <;>
    norm_num [pow_succ,Complex.mul_re,Complex.mul_im] <;> linarith

theorem point_cube (p : Hex) : conj (point p ^ 3) = point p ^ 3 := by
  unfold point Six.angle
  split <;> simp only [show ∀ z : ℂ, (-z)^3 = -(z^3) from fun z => by ring,cube,map_one,map_neg]

theorem joint_angle (p : Phases n) : (joint p).im = 0 ∨ (joint p).im^2 = 3/4 := by
  have norm : ‖joint p‖=1 := by simp [joint,norm_prod,point_unit]
  have t : conj (joint p ^ 3) = joint p ^ 3 := by
    simp only [joint,← Finset.prod_pow,map_prod,point_cube]
  have h := Complex.conj_eq_iff_im.mp t
  have q : (joint p).re ^ 2 + (joint p).im ^ 2 = 1 := by
    have t := Complex.sq_norm (joint p)
    rw [norm,Complex.normSq_apply] at t
    linarith
  by_cases e : (joint p).im = 0
  · exact .inl e
  have g : ((3*(joint p).re^2 - (joint p).im^2) * (joint p).im) = 0 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re] at h
    linarith
  right
  linarith [(mul_eq_zero.mp g).resolve_right e]

theorem witness_phase (hn : 0 < n) : ∃ p : Phases n, (joint p).im ≠ 0 := by
  let s : Fin n := ⟨0,hn⟩
  let p : Phases n := fun i => if i=s then (1,true) else (0,true)
  have e (i) : point (p i) = if i=s then Six.third 1 else 1 := by
    unfold p; split
    · rfl
    · rfl
  refine ⟨p,?_⟩
  rw [joint]
  simp only [e,prod_ite_eq',mem_univ,ite_true]
  change Real.sqrt 3 / 2 ≠ 0
  positivity

theorem amp_sq (n : ℕ) : amplification n ^ 2 = ((81/80:ℝ)^n)^2 := by
  rw [amplification,← pow_mul,← pow_mul,mul_comm n, pow_mul,pow_mul]
  norm_num

theorem phase_cutoff (n : ℕ) :
    amplification n ^ 2 * (3/4) > 1 ↔ 12 ≤ n := by
  rw [amp_sq]
  have a : (1:ℝ) ≤ 81/80 := by norm_num
  constructor
  · intro h
    by_contra! e
    have u := pow_le_pow_right₀ a (show n ≤ 11 by omega)
    linarith [pow_le_pow_left₀ (by positivity) u 2]
  · intro h
    have u := pow_le_pow_right₀ a h
    linarith [pow_le_pow_left₀ (by positivity) u 2]

theorem fixed_iff (hn : 0 < n) :
    (∑ p : Phases n, score p) < 0 ↔ 12 ≤ n := by
  have t : 0 < scale n := by unfold scale; positivity
  rw [← phase_cutoff]
  constructor
  · intro h
    by_contra! b
    apply (not_lt.mpr _ h)
    apply sum_nonneg
    intro p _
    rw [formula]
    rcases joint_angle p with e|e
    · simp [e]
    · rw [e]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr b)) (abs_nonneg _)
  · intro b
    have neg (p : Phases n) (e : (joint p).im ≠ 0) : score p < 0 := by
      rw [formula,(joint_angle p).resolve_left e]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr b))
        (abs_pos.mpr (mul_ne_zero (by positivity) e))
    apply sum_neg'
    · intro p _
      by_cases h : (joint p).im = 0
      · simp [formula,h]
      · exact (neg p h).le
    · obtain ⟨p,hp⟩ := witness_phase hn
      exact ⟨p,mem_univ _,neg p hp⟩

end Werner.Merge.Lending.Probe
