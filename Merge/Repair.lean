module

public import Merge.Rows

/-! The whole-row inequality of Correcting Werner probabilities, pp. 2–3.
The absolute comparison is required only AFTER summing ordered pairs.
Clipping and its error are handled pointwise with signed entries and ties. -/
@[expose] public noncomputable section
open Finset
namespace Werner.Merge
variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]

def flux (x y : ℝ) := x*max y 0 - max x 0*y

theorem flux_cost (x y h k : ℝ) :
    2 * (flux x y * (h-k)) ≤ |x*y| * |h-k| - x*y*|h-k| := by
  have e : 2*|flux x y| = |x*y| - x*y := by
    rw [abs_mul]
    unfold flux
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · rw [max_eq_left hx,max_eq_left hy,sub_self,abs_zero,abs_of_nonneg hx,abs_of_nonneg hy]
      ring
    · rw [max_eq_left hx,max_eq_right hy,mul_zero,zero_sub,abs_neg,abs_mul,
        abs_of_nonneg hx,abs_of_nonpos hy]
      ring
    · rw [max_eq_right hx,max_eq_left hy,zero_mul,sub_zero,abs_mul,abs_of_nonpos hx,
        abs_of_nonneg hy]
      ring
    · rw [max_eq_right hx,max_eq_right hy,zero_mul,mul_zero,sub_zero,abs_zero,
        abs_of_nonpos hx,abs_of_nonpos hy]
      ring
  rw [← sub_mul,← e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (by norm_num)

omit [Nonempty A] in
theorem clip_loss (p h : A → ℝ) (hp : ∑ i, p i = 1) :
    4*((∑ i, p i*h i) - ∑ i, max (p i) 0/(∑ j, max (p j) 0)*h i) ≤
    (∑ i, ∑ j, |p i*p j| * |h i-h j|) - ∑ i, ∑ j, p i*p j*|h i-h j| := by
  let z := ∑ j, max (p j) 0
  have hz : 1 ≤ z := hp ▸ (show ∑ i, p i ≤ z from sum_le_sum fun _ _ => le_max_left _ _)
  have hz' : 0 < z := by linarith
  let d := (∑ i, p i*h i) - ∑ i, max (p i) 0/z*h i
  have f : (∑ i, ∑ j, flux (p i) (p j)*h i) = z*d := by
    have c : z * (∑ i, max (p i) 0/z*h i) = ∑ i, max (p i) 0*h i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp
    unfold d
    rw [mul_sub,c,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
    simp only [flux,sum_sub_distrib,← mul_sum,hp]
    unfold z
    ring
  have g : (∑ i, ∑ j, flux (p i) (p j)*h j) = -(z*d) := by
    rw [sum_comm,← f,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold flux
    ring
  have u := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    flux_cost (p i) (p j) (h i) (h j)
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, f, g] at u
  by_cases hd : 0 ≤ d
  · change 4*d ≤ _
    linarith only [u, mul_le_mul_of_nonneg_right hz hd]
  apply le_trans (b:=(0:ℝ))
  · change 4*d ≤ 0
    linarith
  rw [sub_nonneg]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

omit [Nonempty A] in
theorem mass_ge {p : ListFn Ω A} (hp : ∀ z, ∑ i, p i z = 1) (z : Ω) :
    1 ≤ positiveMass p z := by
  rw [← hp z,positiveMass,ContinuousMap.sum_apply]
  exact sum_le_sum fun i _ => le_max_left (p i z) 0

def clip (p : ListFn Ω A) (hp : ∀ z, ∑ i, p i z = 1) : ListFn Ω A :=
  fun i => ⟨fun z => pos (p i) z / positiveMass p z,
    (pos (p i)).continuous.div (positiveMass p).continuous
      (fun z => (zero_lt_one.trans_le (mass_ge hp z)).ne')⟩

omit [Nonempty A] in
theorem clip_probability (p : ListFn Ω A) (hp : ∀ z, ∑ i, p i z = 1) :
    (∀ i z, 0 ≤ clip p hp i z) ∧ ∀ z, ∑ i, clip p hp i z = 1 := by
  constructor
  · intro i z
    exact div_nonneg (le_max_right (p i z) 0) (zero_le_one.trans (mass_ge hp z))
  intro z
  change ∑ i, pos (p i) z / positiveMass p z = 1
  rw [← sum_div,← ContinuousMap.sum_apply]
  exact div_self (zero_lt_one.trans_le (mass_ge hp z)).ne'

def unsignedTotal (p h : ListFn Ω A) := ∑ i, ∑ j, |p i*p j| * |h i-h j|
def signedTotal (p h : ListFn Ω A) := ∑ i, ∑ j, p i*p j*|h i-h j|
def retained (e : ℝ) := (1-2*e)/(1-e)

/-- Aggregate errors are enough. Individual pairs may have a negative score. -/
theorem repair (μ : Mean Ω) (p h : ListFn Ω A) (hp : ∀ z, ∑ i, p i z = 1)
    {e : ℝ} (he : 0 ≤ e) (he' : e < 1/2)
    (pair : (1-2*e)*μ.E (unsignedTotal p h) ≤ μ.E (signedTotal p h)) :
    value μ p h ≤ (1-retained e)*ceiling μ h + retained e*value μ (clip p hp) h := by
  have a : μ.E (signedTotal p h) ≤ 2*(ceiling μ h - value μ p h) := by
    have t := μ.mono (show signedTotal p h ≤ (2:ℝ) • (Swap.top h - ∑ i, p i*h i) from by
      apply ContinuousMap.le_def.mpr
      intro z
      simpa only [signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
        ContinuousMap.abs_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
        using threshold (fun i => p i z) (fun i => h i z) (Swap.top h z)
          (hp z) (fun i => le_top h i z))
    rw [map_smul, smul_eq_mul,map_sub] at t
    exact t
  have b : 4*(value μ p h - value μ (clip p hp) h) ≤
      μ.E (unsignedTotal p h) - μ.E (signedTotal p h) := by
    have t := μ.mono (show (4:ℝ) • ((∑ i, p i*h i) - ∑ i, clip p hp i*h i) ≤
        unsignedTotal p h - signedTotal p h from by
      apply ContinuousMap.le_def.mpr
      intro z
      simp only [unsignedTotal,signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
        ContinuousMap.abs_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
      have ec (i : A) : clip p hp i z = max (p i z) 0/(∑ j, max (p j z) 0) := by
        change pos (p i) z / positiveMass p z = _
        rw [positiveMass,ContinuousMap.sum_apply]
        rfl
      simp only [ec]
      exact clip_loss (fun i => p i z) (fun i => h i z) (hp z))
    rw [map_smul,smul_eq_mul,map_sub,map_sub] at t
    exact t
  have c : 2*(value μ p h - value μ (clip p hp) h) ≤ e*μ.E (unsignedTotal p h) := by
    linarith only [b,pair]
  have d := mul_le_mul_of_nonneg_left (pair.trans a) he
  have f := mul_le_mul_of_nonneg_left c (show 0 ≤ 1-2*e by linarith)
  unfold retained
  have hd : 0 < 1-e := by linarith
  field_simp
  rw [le_div_iff₀ hd]
  linarith only [d,f]

theorem repair_joint (μ : Mean Ω) (S : Submodule ℝ (ListFn Ω A)) (p : ListFn Ω A)
    (hp : ∀ z, ∑ i, p i z = 1) {e : ℝ} (he : 0 ≤ e) (he' : e < 1/2)
    (pair : ∀ h ∈ S, (1-2*e)*μ.E (unsignedTotal p h) ≤ μ.E (signedTotal p h)) :
    ∃ J : Joint μ A, (∀ h ∈ S, J.law h = value μ p h) ∧
      ∀ h, (∀ i z, 0 ≤ h i z) → retained e * value μ (clip p hp) h ≤ J.law h := by
  obtain ⟨nn,hs⟩ := clip_probability p hp
  have hd : 0 < 1-e := by linarith
  apply extend_retained μ S _ _ (prob_le nn hs)
  · exact div_nonneg (by linarith) hd.le
  · exact (div_le_iff₀ hd).mpr (by linarith)
  · exact fun h hh => repair μ p h hp he he' (pair h hh)

/-- The estimate for an arbitrary score difference suffices for the
full repair theorem on any of the matrix priors. -/
theorem matrix_repair {n : ℕ} (μ : Mean Ω) (L : Op n →ₗ[ℝ] C(Ω,ℝ))
    (p : ListFn Ω A) (hp : ∀ z, ∑ i, p i z = 1)
    {e : ℝ} (he : 0 ≤ e) (he' : e < 1/2)
    (pair : ∀ i j D, (1-2*e)*μ.E (|p i * p j| * |L D|) ≤ μ.E (p i * p j * |L D|)) :
    ∃ J : Joint μ A, (∀ h ∈ matrixTests L A, J.law h = value μ p h) ∧
      ∀ h, (∀ i z, 0 ≤ h i z) → retained e*value μ (clip p hp) h ≤ J.law h := by
  apply repair_joint _ _ _ _ he he'
  intro h hh
  simp only [unsignedTotal,signedTotal,map_sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  obtain ⟨D,hd⟩ := (LinearMap.range L).sub_mem
    (hh i (Set.mem_univ i)) (hh j (Set.mem_univ j))
  rw [← hd]
  exact pair i j D

end Werner.Merge
