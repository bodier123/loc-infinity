module

public import Dichotomy.Rate

@[expose] public section
/-! The dichotomy at zero, and the uniform rate below exponent 1/2. -/
noncomputable section
open Real Filter Topology
namespace Dichotomy.Game
variable {L : Law} (G : Game L)

private theorem bound_to_zero (A B α : ℝ) (ha : α < 1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^α * ((A*log n+B)/(n:ℝ)^((1:ℝ)/2) + 3/(n:ℝ)))
      atTop (𝓝 0) := by
  have h0 : 0 < 1/2-α := by linarith
  have h1 : 0 < 1-α := by linarith
  have a := (isLittleO_log_rpow_atTop h0).tendsto_div_nhds_zero.const_mul A
  have b := (tendsto_rpow_atTop h0).const_div_atTop B
  have c := (tendsto_rpow_atTop h1).const_div_atTop 3
  have hh := ((a.add b).add c).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp only [mul_zero,add_zero, Function.comp_def] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rpow_sub hp, rpow_sub hp, rpow_one]
  simp only [div_div_eq_mul_div]
  ring

theorem scaled (bad : ¬G.Exact) (t : ℕ → ℝ) {α : ℝ} (ha : α < 1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^α * (G.U n (t n) - L.F n (t n))) atTop (𝓝 0) := by
  obtain ⟨A,B,h⟩ := G.quantitative bad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (bound_to_zero A B α ha) ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (sub_nonneg.mpr (G.base_le _ _))
  · filter_upwards [h] with n hn
    exact mul_le_mul_of_nonneg_left (hn _) (by positivity)

theorem half (bad : ¬G.Exact) : Tendsto (fun n => G.U n 0) atTop (𝓝 (1/2)) := by
  have h := (G.scaled bad (fun _ => 0) (by norm_num : (0:ℝ) < 1/2)).add L.half
  simpa only [rpow_zero,one_mul,sub_add_cancel,zero_add] using h

theorem dichotomy :
    (G.Exact ∧ ∀ n t, G.U n t = 1) ∨
    (¬G.Exact ∧ Tendsto (fun n => G.U n 0) atTop (𝓝 (1/2))) := by
  by_cases h : G.Exact
  · exact .inl ⟨h,G.exact_one h⟩
  · exact .inr ⟨h,G.half h⟩

theorem one_iff :
    Tendsto (fun n => G.U n 0) atTop (𝓝 1) ↔ G.Exact := by
  constructor
  · intro h
    by_contra bad
    have := tendsto_nhds_unique h (G.half bad)
    norm_num at this
  · intro h
    simp only [G.exact_one h]
    exact tendsto_const_nhds

/-- Thresholds may be chosen separately at every length. -/
theorem gain {α : ℝ} (ha : α < 1/2) (c : ℝ) (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, ∃ t : ℝ, L.F n t + c/(n:ℝ)^α ≤ G.U n t) :
    G.Exact := by
  by_contra bad
  obtain ⟨A,B,hb⟩ := G.quantitative bad
  have ev := (bound_to_zero A B α ha).eventually (gt_mem_nhds hc)
  obtain ⟨n,⟨t,ht⟩,hQ,hw,hn⟩ := (h.and_eventually (hb.and (ev.and (eventually_gt_atTop 0)))).exists
  have hp : 0 < (n:ℝ)^α := by positivity
  have low := (div_le_iff₀ hp).mp (show c/(n:ℝ)^α ≤ G.U n t - L.F n t by linarith)
  have hi := mul_le_mul_of_nonneg_left (hQ t) hp.le
  change (n:ℝ)^α * ((A*log n+B)/(n:ℝ)^((1:ℝ)/2) + 3/(n:ℝ)) < c at hw
  linarith only [hi,low,hw]

theorem third (h : ∃ᶠ n : ℕ in atTop, L.F n 0 + 1/(n:ℝ)^((1:ℝ)/3) ≤ G.U n 0) :
    G.Exact :=
  G.gain (α:=1/3) (by norm_num) 1 one_pos (h.mono fun _ hn => ⟨0,hn⟩)

end Dichotomy.Game
