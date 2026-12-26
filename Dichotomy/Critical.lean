module

public import Dichotomy.Flat

@[expose] public section
/-! Equivalence at the one fixed critical budget. -/
noncomputable section
open Filter Topology Real
namespace Dichotomy.Game
variable {L : Law} (G : Game L)

theorem soft_bound (n : ℕ) (t z : ℝ) :
    soft (L:=L) n t ≤ L.F n (t+z) + exp (-z) := by
  unfold soft Law.F
  rw [← L.Wc n (exp (-z)), ← Law.Wadd]
  apply L.Wmo
  intro x
  unfold Law.cut
  split
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [zero_add]
    exact (min_le_right _ _).trans (exp_le_exp.mpr (by linarith))

theorem soft_half (L : Law) :
    Tendsto (fun n => soft (L:=L) n 0) atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (L.half.eventually (lt_mem_nhds ha)).mono fun n hn =>
      lt_of_lt_of_le hn (base_le_soft n 0)
  intro a ha
  obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < (a-1/2)/3 by linarith)))).exists
  have h := L.scale_top.const_div_atTop (z+2*L.K)
  filter_upwards [L.half.eventually (gt_mem_nhds (show (1:ℝ)/2 < 1/2+(a-1/2)/3 by linarith)),
    h.eventually (gt_mem_nhds (show (0:ℝ)<(a-1/2)/3 by linarith))] with n hn hn'
  have b := soft_bound (L:=L) n 0 z
  rw [zero_add] at b
  have c := L.interval n hz
  rw [sub_zero] at c
  change exp (-z) < (a-1/2)/3 at hz'
  change L.F n 0 < 1/2+(a-1/2)/3 at hn
  change (z+2*L.K) / L.scale n < (a-1/2)/3 at hn'
  linarith

theorem fixed_half (bad : ¬ G.Exact) :
    Tendsto (fun n => G.fixed n 0) atTop (𝓝 (1/2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (soft_half L) (G.half bad)
    (Eventually.of_forall fun n => G.soft_le n 0)
    (Eventually.of_forall fun n => G.fixed_le n 0)

/-- The advantage is measured above the exact soft baseline, not the CDF. -/
theorem critical_iff (Mtx : ∀ n, G.Matrices n) :
    G.Exact ↔ ∀ r : ℝ, 0 < r → r < 1 →
      ∃ᶠ n : ℕ in atTop, soft (L:=L) n 0 + r^n ≤ G.fixed n 0 := by
  constructor
  · intro he r hr hr'
    have h := (soft_half L).add (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')
    have j := h.eventually (gt_mem_nhds (show (1:ℝ)/2+0 < 1 by norm_num))
    apply Eventually.frequently
    filter_upwards [j] with n hn
    rw [G.exact_fixed he]
    exact le_of_lt hn
  · intro h
    exact G.tiny_gain Mtx (fun r hr hr' => (h r hr hr').mono fun n hn => ⟨0,hn⟩)

end Dichotomy.Game
