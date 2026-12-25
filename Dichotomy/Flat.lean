module

public import Dichotomy.Conclusion
public import Dichotomy.Matrix

@[expose] public section
/-!
Freezing the shared matrix to the scalar bank detects exactly the same
failure with an exponential bound, relative to the SOFT spectral baseline.
-/
noncomputable section
open Filter Topology Finset Real
open scoped ComplexOrder
namespace Dichotomy.Game
open Mat
variable {L : Law} (G : Game L)

/-- Dictionary for the concrete effect lists at one repetition count.
The cut is the spectral projector of A_i above exp(n χ + t) * c_i.
Only the value of this single test on known matrices is an input.
Neither its performance on simulated rows nor any gain bound is assumed. -/
structure Matrices (n : ℕ) where
  labels : ℕ
  dim : ℕ
  A : Fin labels → M (Fin dim)
  τ : G.Row n → Fin labels → M (Fin dim)
  c : Fin labels → ℝ
  Apos : ∀ i, (A i).PosSemidef
  τpos : ∀ r i, (τ r i).PosSemidef
  cpos : ∀ i, 0 ≤ c i
  norm : ∑ i, tr (A i) = 1
  E : G.T n → Fin labels → M (Fin dim)
  effect : ∀ e i, eff (E e i)
  all_effects : ∀ F : Fin labels → M (Fin dim), (∀ i, eff (F i)) → ∃ e, E e = F
  actual : ∀ e, G.P e = ∑ i, pay (A i) (E e i)
  simulated : ∀ r e, G.R r e = ∑ i, pay (τ r i) (E e i)
  scalar : ∀ e, G.Z (G.flat n) e = ∑ i, c i * tr (E e i)
  cut : ∀ t : ℝ, ∃ H : Fin labels → M (Fin dim),
    (∀ i, eff (H i)) ∧ (∀ i, H i * H i = H i) ∧ (∀ i, H i * A i = A i * H i) ∧
    (∑ i, (pay (A i) (H i) - (exp (n*G.χ+t)*c i) * tr (H i))) =
        1 - soft (L:=L) n t

/-- One-sided stability. Works even for a noncommuting response. -/
theorem fixed_sandwich {n : ℕ} (Mtx : G.Matrices n) (e : G.T n) (t : ℝ) :
    G.fixed n t - soft (L:=L) n t ≤ 2*(1-G.P e) + G.H e := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨_,G.soft_mem n t (fun z => z = G.flat n) rfl⟩
  rintro s ⟨r,z,hz,score⟩
  subst z
  obtain ⟨H,he,hp,hc,hval⟩ := Mtx.cut t
  let F := fun i => Mtx.E e i * H i * Mtx.E e i
  obtain ⟨w,hw⟩ := Mtx.all_effects F (fun i => sandwich_eff (Mtx.effect e i) (he i))
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sandwich (Mtx.Apos i) (Mtx.τpos r i) (Mtx.effect e i) (he i) (hp i) (hc i)
      (exp (n*G.χ+t)*Mtx.c i) (mul_nonneg (exp_pos _).le (Mtx.cpos i)))
  have t' := score w
  rw [Mtx.actual,Mtx.simulated,Mtx.scalar,hw] at t'
  have b := (G.row_le r e).2
  rw [Mtx.simulated] at b
  rw [Mtx.actual]
  rw [sum_sub_distrib,hval] at h
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,Mtx.norm,mul_assoc] at h
  simp only [F, mul_assoc] at t'
  linarith only [t',h,b]

private theorem all_pass : ∃ u : G.T 0, G.P u = 1 := by
  obtain ⟨u,h,_⟩ := G.spectral 0 (-1)
  exact ⟨u,by norm_num [Law.F,Law.W,Law.cut] at h; exact h⟩

theorem fixed_exp (Mtx : ∀ n, G.Matrices n) (e : G.T 1) (he : G.H e < G.P e)
    (n : ℕ) (t : ℝ) :
    G.fixed n t - soft (L:=L) n t ≤ 3 * rate (G.P e) (G.H e)^n := by
  obtain ⟨u,hu⟩ := G.all_pass
  have h := G.amplify e he u n
  rw [zero_add] at h
  obtain ⟨w,wp,wh,_⟩ := h
  exact (G.fixed_sandwich (Mtx n) w t).trans (by linarith)

theorem tiny_gain (Mtx : ∀ n, G.Matrices n)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ᶠ n : ℕ in atTop,
      ∃ t : ℝ, soft (L:=L) n t + r^n ≤ G.fixed n t) :
    G.Exact := by
  by_contra bad
  obtain ⟨e,he⟩ := G.gap bad
  let a := rate (G.P e) (G.H e)
  obtain ⟨ha,hb⟩ := rate_good (G.Hunit e).1 (G.Punit e).2 he
  let r := (1+a)/2
  have hr : 0 < r := by unfold r a; linarith
  have h1 : r < 1 := by unfold r a; linarith
  have hh : a/r < 1 := (div_lt_iff₀ hr).mpr (by unfold r a; linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hr.le) hh
  obtain ⟨n,⟨t,hg⟩,hn⟩ := ((h r hr h1).and_eventually
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))).exists
  change (a/r)^n < 1/3 at hn
  rw [div_pow,div_lt_iff₀ (pow_pos hr n)] at hn
  unfold a at hn
  linarith only [G.fixed_exp Mtx e he n t, hg, hn]

end Dichotomy.Game
