import Merge.Angular.Operators

/-! The counterexample measurement itself admits a positive row on the same
prior for all matrix tests. On flat sites replace the multiplier of the
single coherence by its cut average. This preserves the moments by the
quarter-phase average, and positivity holds on the two used coordinates. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

def adjusted (s : SiteSeed) : ℝ := match s.1 with
  | .inl _ => (1 - 3/20 * cosine s)/8
  | .inr _ => q s

theorem adjusted_range (s : SiteSeed) : 0 ≤ adjusted s ∧ adjusted s ≤ 1 := by
  rcases s with ⟨⟨a,r⟩|⟨i,j⟩,p⟩
  · have norm : ‖conj α * Probe.phase (.inl (a,r),p)‖ = 1 := by
      have u := Probe.phase_root (.inl (a,r),p) (by simp [Probe.active])
      have e : (conj α * Probe.phase (.inl (a,r),p))^12 = 1 := by
        rw [mul_pow, u, mul_one, ← map_pow, show 12=3*4 by rfl, pow_mul, α,
          Probe.cube, one_pow, map_one]
      have h := congrArg norm e
      rw [norm_pow, norm_one] at h
      exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        (by decide : (12:ℕ) ≠ 0)).mp (by rw [h, one_pow])
    have b := Complex.abs_re_le_norm (conj α * Probe.phase (.inl (a,r),p))
    rw [norm, abs_le] at b
    simp only [adjusted, cosine]
    constructor <;> linarith
  · simp only [adjusted, q]; split <;> norm_num

private theorem vanish (i k j l : Letter) (p : Hex) :
    (∑ a : Cut, ∑ r : Six.Noise, (weight (.inl (a,r),p):ℂ) *
      (multiplier a 1 0 + 3/20) *
      (Q (.inl (a,r),p) i k * Q (.inl (a,r),p) j l)) = 0 := by
  simp only [weight, sceneWeight, Q, bobAt, w, ← mul_sum,
    noise_moment _ _ (point_unit _), ← sum_mul, sum_add_distrib, mult_sum,
    sum_const, card_univ, nsmul_eq_mul]
  norm_num [Cut]

theorem adjusted_moment (j l : Letter) :
    (∑ s, (weight s:ℂ) * ((adjusted s:ℂ) * Q s j l)) =
    ∑ s, (weight s:ℂ) * ((q s:ℂ) * Q s j l) := by
  have d (a : Cut) (r : Six.Noise) (p : Hex) :
      let s : SiteSeed := (.inl (a,r),p)
      (adjusted s:ℂ) - (q s:ℂ) =
      -(multiplier a 1 0 + 3/20) * (conj α * Q s 1 0 + α * Q s 0 1)/2 := by
    let s : SiteSeed := (.inl (a,r),p)
    have u : conj (Q s 1 0) = Q s 0 1 := by simp [Q, pr, mul_comm]
    have v := Complex.add_conj (conj α * Probe.phase s)
    simp only [Probe.phase, map_mul, starRingEnd_self_apply, map_ofNat, u,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at v
    have g : (Probe.gain s:ℂ) = multiplier a 1 0 := by
      simp only [s, Probe.gain, multiplier]; split <;> push_cast <;> ring
    change (((1 - 3/20 * cosine s)/8:ℝ):ℂ) - (((1 + Probe.gain s * cosine s)/8:ℝ):ℂ) = _
    push_cast
    rw [g]
    simp only [cosine, Probe.phase]
    linear_combination (multiplier a 1 0 + 3/20)/16 * v
  rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro p _
  simp only [← mul_sub, ← sub_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have eq (a r) :
      let s : SiteSeed := (.inl (a,r),p)
      (weight s:ℂ) * (((adjusted s:ℂ) - (q s:ℂ)) * Q s j l) =
      (-conj α/2)*((weight s:ℂ)*(multiplier a 1 0+3/20)*(Q s 1 0 * Q s j l)) +
      (-α/2)*((weight s:ℂ)*(multiplier a 1 0+3/20)*(Q s 0 1 * Q s j l)) := by
    dsimp only
    rw [d]; ring
  have diag (t : Letter × Letter) : adjusted (.inr t,p) = q (.inr t,p) := rfl
  simp only [eq, sum_add_distrib, ← mul_sum, vanish 1 0 j l,
    vanish 0 1 j l, diag, sub_self, zero_mul, mul_zero, sum_const_zero, add_zero]

def prob (z : Seeds n) := ∏ i, adjusted (z i)
def row (n : ℕ) : ListFn (Seeds n) Bool :=
  fun b => ⟨fun z => if b then prob z else 1 - prob z, continuous_of_discreteTopology⟩

theorem row_pos (b : Bool) (z : Seeds n) : 0 ≤ row n b z := by
  cases b
  · exact sub_nonneg.mpr (prod_le_one (fun i _ => (adjusted_range (z i)).1)
      (fun i _ => (adjusted_range (z i)).2))
  · change 0 ≤ ∏ i, adjusted (z i)
    exact prod_nonneg fun i _ => (adjusted_range (z i)).1

theorem row_sum (z : Seeds n) : ∑ b, row n b z = 1 := by simp [Fintype.sum_bool,row]

private theorem product_moment (j l : Word n) (f : SiteSeed → ℝ) :
    (∑ z : Seeds n, ((mass z * ∏ i, f (z i) : ℝ):ℂ) * tensor (bob n) j l z) =
      ∏ i, ∑ s, (weight s:ℂ) * ((f s:ℂ) * Q s (j i) (l i)) := by
  rw [Fintype.prod_sum (fun i s => (weight s:ℂ) * ((f s:ℂ) * Q s (j i) (l i)))]
  simp only [prod_mul_distrib, mass, Complex.ofReal_mul, Complex.ofReal_prod, tensor,
    ContinuousMap.prod_apply, mul_assoc]
  rfl

theorem preserve_yes (D : Op n) :
    (law n).E (row n true * testMap n D) =
      (law n).E (signedRow (binary n) true * testMap n D) := by
  let E (f : SiteSeed → ℝ) :=
    ∑ z : Seeds n, ((mass z * ∏ i, f (z i) : ℝ):ℂ) * evalC (bob n) D z
  have e : E adjusted = E q := by
    have split (f : SiteSeed → ℝ) :
        E f = ∑ j, ∑ l, D j l * ∏ i, ∑ s,
          (weight s:ℂ) * ((f s:ℂ) * Q s (l i) (j i)) := by
      simp only [E, evalC, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [← product_moment l j f, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [split, split]
    simp_rw [adjusted_moment]
  have h := congrArg Complex.re e
  simp only [E, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_assoc] at h
  simp only [law, Six.discrete_apply, ContinuousMap.mul_apply, alice_yes]
  exact h

theorem preserve (r : ListFn (Seeds n) Bool) (hr : r ∈ testSpace n Bool) :
    value (law n) (row n) r = value (law n) (signedRow (binary n)) r := by
  have pos (b) : (law n).E (row n true * r b) =
      (law n).E (signedRow (binary n) true * r b) := by
    obtain ⟨D,h⟩ := hr b (Set.mem_univ _)
    rw [← h]; exact preserve_yes D
  have false_row (p : ListFn (Seeds n) Bool) (h : ∀ z, ∑ b, p b z = 1) :
      p false = 1 - p true := by
    ext z
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    have t := h z
    rw [Fintype.sum_bool] at t; linarith
  have total : ∀ z, ∑ b, signedRow (binary n) b z = 1 :=
    response_sum (alice n) (binary n) (fun _ _ => K_unit _)
  rw [Six.value_eval, Six.value_eval, Fintype.sum_bool, Fintype.sum_bool,
    false_row _ row_sum, false_row _ total, sub_mul, sub_mul, map_add, map_add, map_sub, map_sub,
    pos, pos]

/-- The same binary POVM has a joint positive law for *every* matrix list
on this prior. Negativity of the pooled sum is compatible with exact simulation. -/
theorem simulated (n : ℕ) :
    ∃ J : Joint (law n) Bool, ∀ r ∈ testSpace n Bool,
      J.law r = value (law n) (signedRow (binary n)) r :=
  ⟨Joint.of_le _ (value (law n) (row n)) (prob_le row_pos row_sum), preserve⟩

end Werner.Merge.Lending.Angular
