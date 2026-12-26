module

public import Dichotomy.Law

@[expose] public section
/-! Anti-concentration by a clipped ramp. No CLT or regularity of the support needed. -/
noncomputable section
open Finset Filter Topology Real
namespace Dichotomy.Law
variable (L : Law)

def scale (n : ℕ) := √(((n : ℝ)+1)*L.v)

theorem scale_pos (n : ℕ) : 0 < L.scale n := by
  have := L.hv
  unfold scale
  positivity
theorem scale_sq (n : ℕ) : L.scale n ^ 2 = ((n : ℝ)+1)*L.v := by
  have := L.hv
  exact Real.sq_sqrt (by positivity)
theorem scale_top : Tendsto L.scale atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*L.v) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const L.hv
  change Tendsto (fun n : ℕ => √(((n:ℝ)+1)*L.v)) atTop atTop
  simp only [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp h

theorem weighted_abs (n : ℕ) : L.W (n+1) (fun x => |x|) ≤ L.scale n := by
  have h := L.Wmo (n+1) (f := fun x => (2*L.scale n)*|x|)
      (g := fun x => x^2 + L.scale n^2) (fun x => by linarith only [sq_nonneg (|x|-L.scale n),sq_abs x])
  rw [Wmul, Wadd, Wc, momentW, Nat.cast_succ, ← scale_sq] at h
  exact le_of_mul_le_mul_left (show 2*L.scale n*L.W (n+1) (fun x => |x|) ≤ 2*L.scale n*L.scale n by
    linarith) (by have := L.scale_pos n; positivity)

def window (a b x : ℝ) : ℝ := if a ≤ x ∧ x ≤ b then 1 else 0

theorem small_ball (n : ℕ) (a b : ℝ) (hab : a ≤ b) :
    L.W n (window a b) ≤ (b-a+2*L.K)/L.scale n := by
  let B := b-a+2*L.K
  have hk := L.hK
  have hB : 0 ≤ B := by dsimp [B]; linarith
  let f := fun x => min B (max 0 (x-a+L.K))
  have flat (x : ℝ) (h : a-L.K ≤ x) (h' : x ≤ b+L.K) : f x = x-a+L.K := by
    simp only [f, max_eq_right (show 0 ≤ x-a+L.K by linarith),
      min_eq_right (show x-a+L.K ≤ B by dsimp [B]; linarith)]
  have mono : Monotone f := by
    intro x y h
    dsimp [f]
    gcongr
  have lo (x : ℝ) : L.v * window a b x ≤ L.E (fun y => y*(f (x+y)-f x)) := by
    by_cases h : a ≤ x ∧ x ≤ b
    · simp only [window, if_pos h, mul_one, ← L.Ey2]
      apply L.Emo
      intro y hy
      obtain ⟨ha,hb⟩ := h
      obtain ⟨hy1,hy2⟩ := abs_le.mp hy
      rw [flat (x+y) (by linarith) (by linarith), flat x (by linarith) (by linarith)]
      exact le_of_eq (by ring)
    · simp only [window, if_neg h, mul_zero]
      rw [← L.Ec 0]
      apply L.Emo
      intro y _
      rcases le_total 0 y with hp|hn
      · exact mul_nonneg hp (sub_nonneg.mpr (mono (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (mono (by linarith)))
  have hi (x : ℝ) : x*f x ≤ B*|x| := by
    have hfx : 0 ≤ f x := le_min hB (le_max_left _ _)
    calc
      _ ≤ |x| * f x := mul_le_mul_of_nonneg_right (le_abs_self _) hfx
      _ ≤ |x| * B := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h := L.Wmo n lo
  rw [Wmul] at h
  have j := L.Wmo (n+1) hi
  rw [exchange, Wmul] at j
  have bound : L.scale n ^ 2 * L.W n (window a b) ≤ B * L.scale n := by
    rw [scale_sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n+1)).trans
      (j.trans (mul_le_mul_of_nonneg_left (L.weighted_abs n) hB))
  apply (le_div_iff₀ (L.scale_pos n)).mpr
  apply le_of_mul_le_mul_right _ (L.scale_pos n)
  simpa only [B, sq, mul_assoc, mul_left_comm, mul_comm] using bound

theorem interval (n : ℕ) {a b : ℝ} (h : a ≤ b) :
    L.F n b - L.F n a ≤ (b-a+2*L.K)/L.scale n := by
  unfold F
  rw [← Wsub]
  refine le_trans (L.Wmo n ?_) (L.small_ball n a b h)
  intro x
  simp only [window,cut]
  split_ifs with h1 h2 h3 <;> try norm_num
  rename_i hnot
  exact (hnot ⟨by linarith,h1⟩).elim
end Dichotomy.Law
