module

public import Dichotomy.Diagnostic

@[expose] public section
/-! Hellinger affinity for a binary separator. The same odds will be used
for actual repeated binary tests and for the fixed-matrix score. -/
noncomputable section
open Real
namespace Werner.Merge

def affinity (p q : ℝ) := √(1-p)*√(1-q) + √p*√q

structure Odds (p q : ℝ) where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  ordered : a ≤ b
  hidden : (1-q)*a + q*b ≤ affinity p q
  truth : (1-p)/a + p/b ≤ affinity p q

variable {p q : ℝ}

/-- A strict interior gap suffices. No division by zero at a pure endpoint. -/
theorem optimal_odds (hq : 0 < q) (hp : p < 1) (gap : q < p) :
    Nonempty (Odds p q) := by
  have p0 := hq.trans gap
  have q1 := gap.trans hp
  have a1 := sqrt_pos.2 (sub_pos.mpr hp)
  have a2 := sqrt_pos.2 (sub_pos.mpr q1)
  have b1 := sqrt_pos.2 p0
  have b2 := sqrt_pos.2 hq
  refine ⟨⟨√(1-p)/√(1-q), √p/√q, div_pos a1 a2, ?_, ?_, ?_⟩⟩
  · apply le_trans (b:=(1:ℝ))
    · exact (div_le_one a2).mpr (sqrt_le_sqrt (by linarith))
    · exact (one_le_div b2).mpr (sqrt_le_sqrt gap.le)
  · have id (x y : ℝ) (hy : 0 < y) : y*(√x/√y) = √x*√y := by
      rw [← mul_div_assoc,div_eq_iff (sqrt_pos.2 hy).ne',mul_assoc,← sq,
        Real.sq_sqrt hy.le,mul_comm]
    rw [id _ _ (sub_pos.mpr q1),id _ _ hq]
    exact le_rfl
  · have id (x y : ℝ) (hx : 0 < x) : x/(√x/√y) = √x*√y := by
      rw [div_div_eq_mul_div, div_eq_iff (sqrt_pos.2 hx).ne',
        mul_right_comm (√x),← sq,Real.sq_sqrt hx.le]
    rw [id _ _ (sub_pos.mpr hp),id _ _ p0]
    exact le_rfl

theorem affinity_sq (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    affinity p q ^ 2 + (p-q)^2 + (√p*√(1-p)-√q*√(1-q))^2 = 1 := by
  unfold affinity
  rw [add_sq,sub_sq (√p*√(1-p))]
  simp only [mul_pow,Real.sq_sqrt hp.1,Real.sq_sqrt hq.1,Real.sq_sqrt (sub_nonneg.mpr hp.2),
    Real.sq_sqrt (sub_nonneg.mpr hq.2)]
  ring

theorem affinity_nonneg (p q : ℝ) : 0 ≤ affinity p q := by
  unfold affinity
  positivity

theorem affinity_le (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    affinity p q ≤ 1 - (p-q)^2/2 := by
  linarith only [affinity_sq hp hq, sq_nonneg (1-affinity p q),
    sq_nonneg (√p*√(1-p)-√q*√(1-q))]

theorem affinity_range (hq : 0 < q) (hp : p < 1) (gap : q < p) :
    0 < affinity p q ∧ affinity p q < 1 := by
  have p0 := hq.trans gap
  have q1 := gap.trans hp
  constructor
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (sqrt_pos.2 p0) (sqrt_pos.2 hq))
  · linarith only [affinity_le ⟨p0.le,hp.le⟩ ⟨hq.le,q1.le⟩,sq_pos_of_pos (sub_pos.mpr gap)]

/-- Strengthens the old fixed-score bound at interior tests. Only the
matrix dictionary at the requested repetition count is used. -/
theorem frozen_bound {L : Dichotomy.Law} (G : Dichotomy.Game L) (e : G.T 1)
    (hq : 0 < G.H e) (hp : G.P e < 1) (gap : G.H e < G.P e)
    {n : ℕ} (M : G.Matrices n) (t : ℝ) :
    G.fixed n t - Dichotomy.Game.soft (L:=L) n t ≤ 3 * affinity (G.P e) (G.H e)^n := by
  obtain ⟨o⟩ := optimal_odds hq hp gap
  obtain ⟨u,hu,_⟩ := G.spectral 0 (-1)
  have base : G.P u = 1 := by
    norm_num [Dichotomy.Law.F,Dichotomy.Law.W,Dichotomy.Law.cut] at hu
    exact hu
  have h := G.amplifyOdds e o.a_pos o.ordered (affinity_range hq hp gap).1 o.hidden o.truth u n
  rw [zero_add] at h
  obtain ⟨v,x,y,_⟩ := h
  exact (G.fixed_sandwich M v t).trans (by linarith only [base,x,y])

theorem exp_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    3*affinity p q ^ n ≤ exp (log 3 - n*((p-q)^2/2)) := by
  rw [sub_eq_add_neg, exp_add, exp_log (by norm_num : (0:ℝ)<3),← mul_neg,exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (affinity_nonneg _ _) _ n
  linarith only [affinity_le hp hq,Real.add_one_le_exp (-((p-q)^2/2))]

end Werner.Merge
