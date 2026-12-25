module

public import Dichotomy.Reflection

/-! At the mean, the CDF of any bounded, nonconstant finite iid sum tends to 1/2.
This proof handles atoms and uses no distributional convergence assumptions. -/
@[expose] public noncomputable section
open Filter Topology Real
namespace Dichotomy.Law
variable (L : Law)

def spline (r x : ℝ) := cube (2*r+x) - 2*cube (r+x) + 2*cube (-r+x) - cube (-2*r+x)

theorem spline_err (n : ℕ) (r : ℝ) :
    |L.W n (fun x => spline r x) - L.W n (fun x => spline r (-x))| ≤ 12*n*L.K^3 := by
  have a := abs_le.mp (L.reflection n (2*r))
  have b := abs_le.mp (L.reflection n r)
  have c := abs_le.mp (L.reflection n (-r))
  have d := abs_le.mp (L.reflection n (-2*r))
  simp only [spline,← sub_eq_add_neg,Wadd,Wsub,Wmul]
  rw [abs_le]
  constructor <;> linarith

private theorem spline_tail {r x : ℝ} (hr : 0 < r) (hx : 2*r ≤ x) :
    spline r x = 12*r^3 ∧ spline r (-x) = 0 := by
  unfold spline cube
  constructor
  · repeat rw [max_eq_left (by linarith)]
    ring
  · repeat rw [max_eq_right (by linarith)]
    ring

private theorem spline_bound {r x : ℝ} (hr : 0 < r) (hx : x ≤ 2*r) :
    |spline r x| ≤ 384*r^3 := by
  have b (a : ℝ) (ha : a ≤ 2*r) : 0 ≤ cube (a+x) ∧ cube (a+x) ≤ (4*r)^3 := by
    unfold cube
    constructor
    · exact pow_nonneg (le_max_right _ _) _
    · apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le (by linarith) (by linarith)
  unfold spline
  rw [abs_le]
  constructor <;> linarith [b (2*r) le_rfl,b r (by linarith),b (-r) (by linarith),b (-2*r) (by linarith)]

private theorem spline_diff (x : ℝ) {r : ℝ} (hr : 0 < r) :
    |12*r^3*(1-2*cut 0 x) - (spline r x - spline r (-x))| ≤
      (780*r^3)*window (-2*r) (2*r) x := by
  rcases lt_or_ge x (-2*r) with h|h
  · obtain ⟨a,b⟩ := spline_tail hr (show 2*r ≤ -x by linarith)
    rw [neg_neg] at b
    simp only [window,cut,ite_eq_right (show ¬( -2*r ≤ x ∧ x ≤ 2*r) by intro t; linarith [t.1]),
      ite_eq_left (show x ≤ 0 by linarith),a,b]
    ring_nf
    simp
  rcases le_or_gt x (2*r) with h'|h'
  · have a := abs_le.mp (spline_bound hr h')
    have b := abs_le.mp (spline_bound hr (show -x ≤ 2*r by linarith))
    simp only [window, ite_eq_left (And.intro h h'),cut,abs_le]
    split <;> constructor <;> linarith
  · obtain ⟨a,b⟩ := spline_tail hr h'.le
    simp only [window,cut,ite_eq_right (show ¬( -2*r ≤ x ∧ x ≤ 2*r) by intro t; linarith [t.2]),
      ite_eq_right (show ¬x ≤ 0 by linarith),a,b]
    ring_nf
    simp

theorem center_error (n : ℕ) {r : ℝ} (hr : 0 < r) :
    |L.F n 0 - 1/2| ≤ n*L.K^3/r^3 + 65*((4*r+2*L.K)/L.scale n) := by
  have hn : 0 ≤ (n:ℝ)*L.K^3 := by have := L.hK; positivity
  have iw := L.small_ball n (-2*r) (2*r) (by linarith)
  have b := L.Wmo n (fun x => (abs_le.mp (spline_diff x hr)).2)
  have c := L.Wmo n (fun x => (abs_le.mp (spline_diff x hr)).1)
  have negW (f : ℝ → ℝ) : L.W n (fun x => -(f x)) = -L.W n f := by
    simpa only [neg_one_mul] using L.Wmul n (-1) f
  simp only [Wsub,Wmul,Wc,negW] at b c
  have w : 0 ≤ L.W n (window (-2*r) (2*r)) := by
    rw [← L.Wc n 0]; apply L.Wmo; intro x; unfold window; split <;> norm_num
  rw [show 2*r - -2*r = 4*r by ring] at iw
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left iw (by norm_num : (0:ℝ) ≤ 65)) _)
  have hw := mul_nonneg (pow_nonneg hr.le 3) w
  have aa : |L.W n (spline r) - L.W n (fun x => spline r (-x))| ≤ 12*n*L.K^3 := L.spline_err n r
  rw [abs_le] at aa
  simp only [neg_mul] at b c hw
  unfold F
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos hr 3)
    field_simp
    rw [mul_comm r 2]
    linarith
  · apply le_of_mul_le_mul_left _ (pow_pos hr 3)
    field_simp
    rw [mul_comm r 2]
    linarith


theorem half : Tendsto (fun n => L.F n 0) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/1040
  have hd : 0 < δ := by unfold δ; positivity
  have hv := L.hv
  have hk := L.hK
  have t := L.scale_top.const_div_atTop (L.K^3/(δ^3 * L.v) + 130*L.K)
  filter_upwards [t.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/2))] with n hn
  have hs := L.scale_pos n
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (L.center_error n (mul_pos hd hs))
  have aux : n*L.K^3 / (δ * L.scale n)^3 ≤
      (L.K^3 / (δ^3 * L.v)) / L.scale n := by
    apply (div_le_iff₀ (by positivity : 0 < (δ*L.scale n)^3)).mpr
    have eq : (L.K^3 / (δ^3 * L.v)) / L.scale n * (δ * L.scale n)^3 =
        (L.K^3 / L.v) * L.scale n^2 := by field_simp
    rw [eq,scale_sq]
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hv.ne']
    nlinarith [pow_pos hk 3]
  have eq : (L.K^3 / (δ^3 * L.v)) / L.scale n +
      65*((4*(δ*L.scale n)+2*L.K)/L.scale n) =
      (L.K^3/(δ^3 * L.v) + 130*L.K)/L.scale n + 260*δ := by
    field_simp; ring
  apply lt_of_le_of_lt (add_le_add_left aux _)
  rw [eq]
  change (L.K^3/(δ^3 * L.v) + 130*L.K)/L.scale n < ε/2 at hn
  unfold δ at *
  linarith

end Dichotomy.Law
