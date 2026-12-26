module

public import Dichotomy.Critical

@[expose] public section
/-! Turn a finite lower certificate for the frozen score into a bound on
every normalized one-block separator. -/
noncomputable section
open Filter Topology Real
namespace Dichotomy.Game
variable {L : Law} (G : Game L)

theorem fixed_exponential (Mtx : ∀ n, G.Matrices n) (e : G.T 1) (he : G.H e < G.P e)
    (n : ℕ) (t : ℝ) :
    G.fixed n t - soft (L:=L) n t ≤
      exp (log 3 - n * ((G.P e - G.H e)^2/16)) := by
  apply (G.fixed_exp Mtx e he n t).trans
  rw [sub_eq_add_neg, exp_add, exp_log (by norm_num : (0:ℝ)<3),← mul_neg,exp_nat_mul]
  have hr := (rate_good (G.Hunit e).1 (G.Punit e).2 he).1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ hr.le
  unfold rate
  linarith only [Real.add_one_le_exp (-((G.P e - G.H e)^2/16))]

theorem diagnostic (Mtx : ∀ n, G.Matrices n) {n : ℕ} {t ℓ : ℝ}
    (cert : soft (L:=L) n t + exp (-ℓ) ≤ G.fixed n t)
    (e : G.T 1) (he : G.H e < G.P e) :
    n * (G.P e - G.H e)^2 ≤ 16 * (ℓ + log 3) := by
  have h := (show exp (-ℓ) ≤ G.fixed n t - soft (L:=L) n t by linarith).trans
    (G.fixed_exponential Mtx e he n t)
  rw [exp_le_exp] at h
  linarith

/-- The explicit exp(-sqrt N) target. No uniformity in the chosen basis.
Even the budget offset may be chosen separately at each repetition count. -/
theorem sqrt_gain (Mtx : ∀ n, G.Matrices n)
    (cert : ∃ᶠ n : ℕ in atTop, ∃ t : ℝ, soft (L:=L) n t + exp (-√(n:ℝ)) ≤ G.fixed n t) :
    G.Exact := by
  by_contra bad
  obtain ⟨e,he⟩ := G.gap bad
  let d := (G.P e - G.H e)^2
  have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr he)
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨t,hn⟩,h1,h2⟩ := (cert.and_eventually
    ((ht.eventually (eventually_gt_atTop 2)).and (ht.eventually (eventually_gt_atTop (32/d))))).exists
  have h := G.diagnostic Mtx hn e he
  change (n:ℝ)*d ≤ 16*(√(n:ℝ) + log 3) at h
  change 2 < √(n:ℝ) at h1
  change 32/d < √(n:ℝ) at h2
  rw [div_lt_iff₀ hd] at h2
  have j := mul_lt_mul_of_pos_left h2 (by linarith : 0 < √(n:ℝ))
  rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)] at j
  linarith only [h,j,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
end Dichotomy.Game
