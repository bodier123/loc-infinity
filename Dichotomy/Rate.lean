module

public import Dichotomy.Amplify

@[expose] public section
/-! Finite bound uniform over centered thresholds, with a logarithmic prefix. -/
noncomputable section
open Real Filter Topology
namespace Dichotomy.Game
variable {L : Law} (G : Game L)

theorem finite (e : G.T 1) (he : G.H e < G.P e) (n m : ℕ) (hm : m ≤ n)
    (t d : ℝ) (hd : 0 ≤ d) :
    G.U n t - L.F n t ≤
      (m*(G.χ+L.K)+d+2*L.K)/L.scale n + 2 * rate (G.P e) (G.H e)^m + exp (-d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := G.split_bound e he k m t d
  have p := L.cdf_step k m (t + m*G.χ + d)
  have hc := G.χnn
  have hk := L.hK
  have q := L.interval (k+m)
    (show t ≤ t+m*G.χ+d+m*L.K by
      linarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hc,
        mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hk.le])
  rw [show t + m*G.χ + d + m*L.K - t = m*(G.χ+L.K)+d by ring] at q
  linarith

private theorem schedule {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧
      ∃ m : ℕ, m ≤ n ∧ (m:ℝ) ≤ c * log n + 1 ∧ r^m ≤ 1/(n:ℝ) := by
  let c := 1 / (-log r)
  have hneg := log_neg hr hr'
  have hc : 0 < c := by exact one_div_pos.mpr (neg_pos.mpr hneg)
  refine ⟨c,hc,?_⟩
  have hlog : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := hlog.const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 2)] with n h1 h2
  change 2 ≤ (n:ℝ) at h2
  have hn : 0 < (n:ℝ) := by linarith
  have hnn : 1 ≤ (n:ℝ) := by linarith
  let m := ⌈c * log n⌉₊
  have hu : (m:ℝ) ≤ c * log n + 1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le (log_nonneg hnn))).le
  have hl : c * log n ≤ (m:ℝ) := Nat.le_ceil _
  refine ⟨hnn,m,?_,hu,?_⟩
  · change c*(log n / (n:ℝ)) < 1/2 at h1
    rw [← mul_div_assoc, div_lt_iff₀ hn] at h1
    exact Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  · have hi := mul_le_mul_of_nonpos_right hl hneg.le
    have ee : c * log n * log r = -log n := by
      unfold c
      field_simp [hneg.ne]
    rw [ee] at hi
    calc
      _ = exp (m*log r) := by rw [exp_nat_mul,exp_log hr]
      _ ≤ exp (-log n) := exp_le_exp.mpr hi
      _ = _ := by rw [exp_neg,exp_log hn,one_div]

theorem quantitative (bad : ¬G.Exact) :
    ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      G.U n t - L.F n t ≤ (A * log n + B) / (n:ℝ)^((1:ℝ)/2) + 3/(n:ℝ) := by
  obtain ⟨e,he⟩ := G.gap bad
  obtain ⟨hp,hl⟩ := rate_good (G.Hunit e).1 (G.Punit e).2 he
  obtain ⟨c,hc,hs⟩ := schedule hp hl
  let a := c * (G.χ + L.K) + 1
  let b := G.χ + L.K + 2*L.K
  refine ⟨a/√L.v,b/√L.v,?_⟩
  filter_upwards [hs] with n h
  obtain ⟨hn,m,hm,hc',hr⟩ := h
  intro t
  have hpos : 0 < (n:ℝ) := by linarith
  have hc0 := G.χnn
  have hk := L.hK
  have hv := L.hv
  have lg := log_nonneg hn
  have hs' : √L.v * (n:ℝ)^((1:ℝ)/2) ≤ L.scale n := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul hv.le,Law.scale]
    exact sqrt_le_sqrt (by nlinarith)
  have hx : (m*(G.χ+L.K)+log n+2*L.K)/L.scale n ≤
      (a / √L.v * log n + b / √L.v) / (n:ℝ)^((1:ℝ)/2) := by
    rw [div_mul_eq_mul_div,← add_div,div_div]
    apply div_le_div₀ _ _ (by positivity) hs'
    · unfold a b; positivity
    · unfold a b; linarith [mul_le_mul_of_nonneg_right hc' (add_nonneg hc0 hk.le)]
  have hd : exp (-log n) = 1/(n:ℝ) := by rw [exp_neg,exp_log hpos,one_div]
  have hy := G.finite e he n m hm t (log n) lg
  rw [hd] at hy
  rw [show 3/(n:ℝ) = 3*(1/(n:ℝ)) by ring]
  linarith only [hy,hx,hr]

end Dichotomy.Game
