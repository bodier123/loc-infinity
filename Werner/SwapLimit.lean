module

public import Werner.SwapUniform

@[expose] public section
/-!
A quantitative route from approximate rows at arbitrarily late sizes to a
fixed positive state parameter. The reduction identifying the game limit
and the near-minimizer approximation remain explicit assumptions.
-/
noncomputable section
open Finset
namespace Werner.Swap

/-- A single game at adjusted cost at most z, with approximate rows.
Question probabilities are included in g and in the row data. Allow
every alphabet, length and hidden space to vary with the game. -/
def ApproxGame (d budget fee z : ℝ) : Prop :=
  ∃ (Ω X Y A B : Type) (_ : TopologicalSpace Ω) (_ : Fintype X)
    (_ : Fintype Y) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A)
    (_ : Nonempty B) (P g : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (ε c : ℝ) (Q L E : X → ℝ) (n : X → ℕ) (w : X → ℕ → ℝ),
    (∀ x i, 0 ≤ w x i) ∧
    (∀ x i, w x (i+1) ≤ w x i) ∧
    (∑ x, ∑ i ∈ range (n x), w x i ≤ budget) ∧
    (∀ x, Trials (w x) (n x) (Q x) (L x)
      (1030*(1/d)^4) (1440*(1/d)^4) (rate (1/d)) 1) ∧
    (∀ x, (rowScore P g x - Q x) + (L x - μ.E (best R g x)) ≤ E x) ∧
    (∑ x, E x ≤ fee) ∧ (8+1/d)/9 ≤ score P g + ε ∧
    ClassicalBound g c ∧ c + ε ≤ z

theorem ApproxGame.lower {d budget fee z : ℝ} (hd : 0 < d)
    (cert : ApproxGame d budget fee z) :
    (8+1/d)/9 - 2470*(1/d)^4*budget - fee ≤ z := by
  obtain ⟨Ω,X,Y,A,B,topo,fx,fy,fa,fb,na,nb,P,g,μ,R,ε,c,Q,L,E,n,w,
    hw,desc,osc,rows,err,pay,target,classical,cost⟩ := cert
  have hrow (x : X) := change_menu
    (price (rows x) (overlap_rates (one_div_pos.mpr hd)) (hw x) (desc x)) (err x)
  have h := game_bound P g μ R _ target hrow classical
  rw [sum_add_distrib,← mul_sum] at h
  have ho := mul_le_mul_of_nonneg_left osc (by positivity : 0 ≤ 2470*(1/d)^4)
  linarith only [h,ho,pay,cost]

/-- One successful sequence suffices. Neither monotonicity of w nor
any structural condition on every near-minimizer is required. -/
def ApproxSequence (w : ℕ → ℝ) (d budget fee : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n ≥ N, ApproxGame d budget fee (w n + η)

/-- The first hypothesis is the direction of the swap-game limit supplied
by covering and amplifying all the states above s. The last hypothesis
is the missing uniform approximation statement. -/
theorem parameter_lower {s d budget fee : ℝ} {w : ℕ → ℝ}
    (upper : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+s)/9 + η)
    (hd : 0 < d) (near : ApproxSequence w d budget fee) :
    1/d - 9*(2470*(1/d)^4*budget + fee) ≤ s := by
  by_contra! h
  let η := (1/d - 9*(2470*(1/d)^4*budget + fee) - s)/36
  have hη : 0 < η := by unfold η; linarith only [h]
  obtain ⟨N,hN⟩ := upper η hη
  obtain ⟨n,hn,cert⟩ := near η hη N
  have low := cert.lower hd
  have high := hN n hn
  unfold η at low high
  linarith only [h,low,high]

theorem parameter_from_approximation {s d : ℝ} {w : ℕ → ℝ}
    (upper : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+s)/9 + η)
    (hd : 1000000 ≤ d)
    (near : ApproxSequence w d (2000000*d) (1/(20*d))) :
    0 < 9/(20*d) ∧ 9/(20*d) < s := by
  have hd' : 0 < d := by linarith
  have h := parameter_lower upper hd' near
  have half : 1/(10*d) = 2*(1/(20*d)) := by field_simp; ring
  have nine : 9/(20*d) = 9*(1/(20*d)) := by ring
  exact ⟨by positivity,by linarith only [h,scale_margin hd,half,nine]⟩

end Werner.Swap
