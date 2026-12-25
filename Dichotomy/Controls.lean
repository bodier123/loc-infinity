module

public import Dichotomy.Critical

@[expose] public section
/-! Haar averaging witnesses. The two Haar moment estimates appear as
explicit inputs, so no integration theorem is hidden in the axiom report. -/
noncomputable section
open Filter Topology Real Finset

namespace Dichotomy.Controls

def Q (d r : ℝ) (m : ℕ) := d^m / (d^m + 1) * (1+r^m)
def ceiling (d : ℝ) (m : ℕ) := 1 + m * log d

/-- The type β may be restricted to the conull set of bases with
nondegenerate spectral law. c allows a common normalization of the scores. -/
structure Average (d r : ℝ) (m : ℕ) where
  β : Type
  law : β → Law
  game : ∀ b, Game (law b)
  test : ∀ b, (game b).T 1
  mean : (β → ℝ) → ℝ
  mono : Monotone mean
  c : ℝ
  pos : 0 < c
  quantum : mean (fun b => (game b).P (test b)) = c * Q d r m
  hidden : mean (fun b => (game b).H (test b)) ≤ c * ceiling d m

theorem witness {d r : ℝ} {m : ℕ} (A : Average d r m) (h : ceiling d m < Q d r m) :
    ∃ b, ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) := by
  have ex : ∃ b, (A.game b).H (A.test b) < (A.game b).P (A.test b) := by
    by_contra! h'
    have j := A.mono (show (fun b => (A.game b).P (A.test b)) ≤
      (fun b => (A.game b).H (A.test b)) from h')
    rw [A.quantum] at j
    exact (not_le.mpr (mul_lt_mul_of_pos_left h A.pos)) (j.trans A.hidden)
  obtain ⟨b,hb⟩ := ex
  have hn := (A.game b).fail hb
  exact ⟨b,hn,(A.game b).half hn⟩

theorem log2 : log 2 < 7/10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤7/10) 4)
  norm_num [sum_range_succ, Nat.factorial]

theorem twin_parameter : (1+63*(21/181:ℝ))/8 = 188/181 := by norm_num

set_option maxRecDepth 4096 in
theorem twin_gap : ceiling 8 152 < Q 8 (188/181) 152 := by
  have h : log 8 < 21/10 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
    linarith [log2]
  have j : (3202:ℝ)/10 < Q 8 (188/181) 152 := by
    unfold Q
    norm_num
  apply lt_trans _ j
  unfold ceiling
  norm_num
  linarith

theorem twin (A : Average 8 (188/181) 152) :
    ∃ b, ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) :=
  witness A twin_gap

/-- A positive violation of the reduction criterion eventually beats
the best hidden-word prediction on Haar-averaged bases. -/
theorem eventual_gap {d r : ℝ} (hd : 1 ≤ d) (hr : 1 < r) :
    ∀ᶠ m : ℕ in atTop, ceiling d m < Q d r m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 0 hr).add
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul (log d))
  simp only [pow_zero,pow_one,mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with m hm
  change 1/r^m + log d * (m/r^m) < 1/2 at hm
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (pow_pos (by linarith : 0 < r) m)] at hm
  have h1 := one_le_pow₀ hd (n:=m)
  have h2 : 1/2 ≤ d^m/(d^m+1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 : 0 < r := by linarith
  unfold ceiling Q
  exact lt_of_lt_of_le (show 1+m*log d < 1/2*(1+r^m) by linarith)
    (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem qubit {r : ℝ} (hr : 1 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Average 2 r m, ∃ b,
      ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) := by
  filter_upwards [eventual_gap (by norm_num : (1:ℝ) ≤ 2) hr] with m hm
  exact fun A => witness A hm

theorem werner_qubit {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Average 2 (1+t) m, ∃ b,
      ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) :=
  qubit (by linarith)

theorem werner_eigenvalues :
    (23-3:ℝ)/1448 < 1/8 ∧ (23+3:ℝ)/1448 < 1/8 ∧ 8*((23+3:ℝ)/1448) = 26/181 := by
  norm_num
end Dichotomy.Controls
