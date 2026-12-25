import Merge.ThirdScores

/-! Sharp pointwise interval for the convex third score. The two extrema
are attained by quarter turns of the constant seed from FixedCut. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def peak (n : ℕ) : ℝ := (81/80:ℝ)^n
def inRange (n : ℕ) (t : ℝ) : Prop :=
  |1-2*t| * (1-2*scale n) * peak n ≤ 1-scale n - scale n * peak n ^ 2

theorem tilt_bound (z : Seeds n) : |tilt z| ≤ peak n := by
  have e (s : SiteSeed) : |gain s| ≤ 81/80 := by
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
    · simp only [gain]; split <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<81/80)]
    · norm_num [gain]
  have g : |G z| ≤ peak n := by
    rw [G,Finset.abs_prod]
    simpa only [peak,prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=univ) (fun i _ => abs_nonneg (gain (z i)))
      (fun i _ => e (z i))
  have h : |(Z z).im| ≤ 1 := by
    by_cases b : ∀ i, active (z i) ≠ 0
    · exact (Complex.abs_im_le_norm _).trans_eq (live z b).2.1
    · simp [(dead z b).2.2]
  rw [tilt,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans g

private theorem extremes (hn : 0 < n) :
    ∃ z w : Seeds n, |tilt z| = peak n ∧ tilt w = -tilt z ∧
      |(Z z).im| = 1 ∧ |(Z w).im| = 1 := by
  let i : Fin n := ⟨0,hn⟩
  let v : Seeds n := input (fun _ => (0,true))
  have h : G v = (-81/80:ℝ)^n := by
    simp only [G,v,input,fixed,gain,if_neg (by decide : cut 0 1 ≠ cut 0 0),
      prod_const,card_univ,Fintype.card_fin]
  have u : Z v = 1 := by
    simp [Z,v,input,phase,q_cross,point,Six.angle,Six.third]
  let z := rotate i v
  obtain ⟨_,g,p⟩ := rotate_formula i v
  have t : |(Z z).im| = 1 := by simp [z,p,u]
  obtain ⟨_,w,e⟩ := half_turn i z
  refine ⟨z,rotate i (rotate i z),?_,w,t,e.trans t⟩
  rw [tilt,abs_mul,t,mul_one,show G z = _ from g,h,abs_pow]
  norm_num [peak,abs_of_pos (by norm_num : (0:ℝ)<81/80)]

theorem pointwise_iff (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ z : Seeds n, 0 ≤ mix hn t z) ↔ inRange n t := by
  have d : 0 < scale n := by unfold scale; positivity
  have c : 0 ≤ 1-2*scale n := by linarith [scale_le hn]
  have k : 0 ≤ peak n := by unfold peak; positivity
  constructor
  · intro h
    obtain ⟨z,w,u,v,a,b⟩ := extremes hn
    have y := h z
    have x := h w
    rw [convex_formula hn ht ht',a,mul_one] at y
    rw [convex_formula hn ht ht',b,mul_one,v,neg_sq,mul_neg] at x
    have ed : 0 < 4*scale n^2 := by positivity
    replace x := nonneg_of_mul_nonneg_right x ed
    replace y := nonneg_of_mul_nonneg_right y ed
    unfold inRange
    rw [← u,sq_abs,← abs_of_nonneg c,← abs_mul,← abs_mul]
    exact abs_le.mpr ⟨by linarith only [y], by linarith only [x]⟩
  · intro h z
    rw [convex_formula hn ht ht']
    apply mul_nonneg (by positivity)
    have u := tilt_bound z
    have v : tilt z ^ 2 ≤ peak n ^ 2 := by
      rw [← sq_abs (tilt z)]
      exact pow_le_pow_left₀ (abs_nonneg _) u _
    have a : |(1-2*t)*(1-2*scale n)*tilt z| ≤ 1-scale n - scale n*peak n^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg c]
      exact (mul_le_mul_of_nonneg_left u (mul_nonneg (abs_nonneg _) c)).trans h
    linarith only [mul_le_mul_of_nonneg_left v d.le,(abs_le.mp a).1]

theorem endpoint_fails (hn : 0 < n) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ z : Seeds n, mix hn t z < 0 := by
  have k : 1 < peak n := one_lt_pow₀ (by norm_num : (1:ℝ)<81/80) hn.ne'
  have d : 0 < scale n := by unfold scale; positivity
  have h : ¬ inRange n t := by
    unfold inRange
    rw [show |1-2*t| = 1 by rcases ht with rfl|rfl <;> norm_num]
    linarith only [k,mul_nonneg d.le (sq_nonneg (peak n-1))]
  have l := mt (pointwise_iff hn (t:=t) (by rcases ht with rfl|rfl <;> norm_num)
    (by rcases ht with rfl|rfl <;> norm_num)).mp h
  push_neg at l
  exact l

theorem uniform_iff {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ n (hn : 0 < n) (z : Seeds n), 0 ≤ mix hn t z) ↔ t = 1/2 := by
  constructor
  · intro h
    by_contra ne
    have d : 0 < |1-2*t| * (3/4:ℝ) :=
      mul_pos (abs_pos.mpr (by intro e; apply ne; linarith)) (by norm_num)
    obtain ⟨m,b⟩ := pow_unbounded_of_one_lt (1 / (|1-2*t| * (3/4:ℝ)))
      (by norm_num : (1:ℝ) < 81/80)
    let n := m+1
    have hn : 0 < n := Nat.succ_pos _
    have a : 1 < (|1-2*t| *(3/4))*peak n := by
      rw [mul_comm]
      apply (div_lt_iff₀ d).mp
      exact b.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 81/80) (Nat.le_succ m))
    have g := (pointwise_iff hn ht ht').mp (h n hn)
    have f := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (3/4:ℝ) ≤ 1-2*scale n by linarith [scale_le hn])
      (abs_nonneg (1-2*t))) (show 0 ≤ peak n by unfold peak; positivity)
    have r : 0 ≤ scale n := by unfold scale; positivity
    unfold inRange at g
    linarith only [a,g,f,r,mul_nonneg r (sq_nonneg (peak n))]
  · rintro rfl n hn z
    have e : mixScores hn (1/2) z = scores hn z := by
      let a := response (bob n) (effect n 1) z
      let b := response (bob n) (effect n (-1)) z
      change ![a,b,1/2*a+(1-1/2)*b] = (![a,b,(a+b)/2] : Fin 3 → ℝ)
      rw [show 1/2*a+(1-1/2)*b = (a+b)/2 by ring]
    rw [mix,e]
    exact pooled hn z

end Werner.Merge.Lending.Probe
