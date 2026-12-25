module

public import Dichotomy.Game

@[expose] public section
/-! Explicit two-outcome amplification with no threshold theorem as input. -/
noncomputable section
open Real Filter Topology
namespace Dichotomy.Game
variable {L : Law} (G : Game L)

def rate (p q : ℝ) : ℝ := 1 - (p-q)^2/16

private theorem odds {p q : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1) (h : q < p) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (1-q)*a + q*b ≤ rate p q ∧ (1-p)/a + p/b ≤ rate p q := by
  let c := (p+q)/2
  let d := (p-q)/2
  have hc : 0 ≤ c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  have hd : 0 < d := by unfold d; linarith
  have hd' : d ≤ 1/2 := by unfold d; linarith
  let a := 1-d*c
  let b := 1+d*(1-c)
  have ha : 0 < a := by unfold a; nlinarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb := ha.trans_le hab
  have hr : rate p q = 1-d^2/4 := by unfold rate d; ring
  refine ⟨a,b,ha,hab,?_,?_⟩
  · rw [hr,show q = c-d by unfold c d;ring]
    unfold a b
    nlinarith [sq_nonneg d]
  · have ab : a*b ≤ 2 := by
      have ja : a ≤ 1 := by unfold a; nlinarith
      have jb : b ≤ 2 := by unfold b; nlinarith
      nlinarith
    have rem : (1-p)*b + p*a = a*b - d^2*(1 - c*(1-c)) := by
      rw [show p = c+d by unfold c d;ring]
      unfold a b
      ring
    have goal : (1-p)*b + p*a ≤ rate p q * (a*b) := by
      rw [rem, hr]
      have aux : a*b/4 ≤ 1 - c*(1-c) := by
        have u : c*(1-c) ≤ 1/4 := by
          rw [show c*(1-c) = 1/4-(c-(1:ℝ)/2)^2 by ring]
          exact sub_le_self _ (sq_nonneg _)
        exact (div_le_div_of_nonneg_right ab (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith only [u])
      linarith [mul_le_mul_of_nonneg_left aux (sq_nonneg d)]
    rw [div_add_div _ _ ha.ne' hb.ne']
    exact (div_le_iff₀ (mul_pos ha hb)).mpr (by linarith)

theorem rate_good {p q : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1) (h : q < p) :
    0 < rate p q ∧ rate p q < 1 := by
  unfold rate
  constructor <;> nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

/-- Generalized in the merge. Both error estimates work with any common
rate and any positive ordered pair satisfying the two one-step bounds. -/
theorem amplifyOdds (e : G.T 1) {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r)
    (av : (1-G.H e)*a + G.H e*b ≤ r)
    (iv : (1-G.P e)/a + G.P e/b ≤ r)
    {k : ℕ} (u : G.T k) (m : ℕ) :
    ∃ w : G.T (k+m), G.P u - G.P w ≤ r^m ∧ G.H w ≤ r^m ∧ G.B w ≤ G.B u := by
  let p := G.P e
  let q := G.H e
  have hp : p ≤ 1 := (G.Punit e).2
  have hp' : 0 ≤ p := (G.Punit e).1
  have hb := ha.trans_le hab
  suffices ∀ s : ℝ, 0 < s → ∃ w : G.T (k+m),
      G.P u - G.P w ≤ r^m / s ∧ G.H w ≤ s*r^m ∧ G.B w ≤ G.B u by
    simpa only [div_one,one_mul] using this 1 one_pos
  induction m with
  | zero =>
    intro s hs
    rw [pow_zero,mul_one]
    rcases le_total 1 s with h|h
    · exact ⟨u, by linarith [one_div_pos.mpr hs],(G.Hunit u).2.trans h, le_rfl⟩
    obtain ⟨z,hp0,hh0,hb0⟩ := G.zero k
    have bu := (G.bank_le (G.flat k) u)
    exact ⟨z,by rw [hp0,sub_zero]; exact (G.Punit u).2.trans ((le_div_iff₀ hs).mpr (by linarith)),
      hh0.le.trans hs.le, hb0.le.trans (bu.1.trans bu.2)⟩
  | succ m ih =>
    intro s hs
    obtain ⟨x,xp,xh,xb⟩ := ih (s*a) (mul_pos hs ha)
    obtain ⟨y,yp,yh,yb⟩ := ih (s*b) (mul_pos hs hb)
    obtain ⟨w,wp,wb,wh⟩ := G.branch e x y
    have rm := (pow_pos hr m).le
    refine ⟨w,?_,?_,wb.trans (max_le xb yb)⟩
    · have d1 := mul_le_mul_of_nonneg_left xp (sub_nonneg.mpr hp)
      have d2 := mul_le_mul_of_nonneg_left yp hp'
      rw [wp,pow_succ]
      change G.P u - ((1-p)*G.P x + p*G.P y) ≤ r^m*r/s
      calc
        _ ≤ (1-p)*(r^m/(s*a)) + p*(r^m/(s*b)) := by linarith
        _ = r^m/s*((1-p)/a+p/b) := by field_simp; ring
        _ ≤ r^m/s*r := mul_le_mul_of_nonneg_left iv (div_nonneg rm hs.le)
        _ = _ := by ring
    · apply (wh _ _ xh yh (by gcongr)).trans
      change (1-q)*(s*a*r^m) + q*(s*b*r^m) ≤ s*r^(m+1)
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left av (mul_nonneg hs.le rm)]

/-- Keep the suffix test if the product of the odds exceeds one. The
envelope estimate is for an arbitrary joint response using the full word. -/
theorem amplify (e : G.T 1) (he : G.H e < G.P e)
    {k : ℕ} (u : G.T k) (m : ℕ) :
    ∃ w : G.T (k+m), G.P u - G.P w ≤ rate (G.P e) (G.H e) ^ m ∧
      G.H w ≤ rate (G.P e) (G.H e) ^ m ∧ G.B w ≤ G.B u := by
  obtain ⟨a,b,ha,hab,av,iv⟩ := odds (G.Hunit e).1 (G.Punit e).2 he
  exact G.amplifyOdds e ha hab (rate_good (G.Hunit e).1 (G.Punit e).2 he).1 av iv u m

/-- A finite inequality at any centered spectral threshold t and any split. -/
theorem split_bound (e : G.T 1) (he : G.H e < G.P e) (k m : ℕ) (t d : ℝ) :
    G.U (k+m) t ≤ L.F k (t+m*G.χ+d) + 2 * rate (G.P e) (G.H e)^m + exp (-d) := by
  obtain ⟨u,hp,hb⟩ := G.spectral k (t+m*G.χ+d)
  obtain ⟨w,wp,wh,wb⟩ := G.amplify e he u m
  have bank := mul_le_mul_of_nonneg_left (wb.trans hb) (exp_pos (((k+m:ℕ):ℝ)*G.χ+t)).le
  rw [← exp_add, Nat.cast_add,show ((k:ℝ)+m)*G.χ+t + -(k*G.χ+(t+m*G.χ+d)) = -d by ring] at bank
  apply (G.upper t w).trans
  rw [Nat.cast_add]
  linarith

end Dichotomy.Game
