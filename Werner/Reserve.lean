module

public import Werner.Transfer
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
/-!
Deterministic scalar estimates on pp. 15-16. Inputs are real numbers.
The geometric input (4) from integration over the orthogonal sphere is
explicit here. The bounds below are pointwise, before averaging over z.
-/
noncomputable section
namespace Werner.Orthogonal

def d : ℝ := 8/189
def cut : ℝ := 208/27
def sigma (l : ℝ) : ℝ := (1 - 1/(7*(l+1)))^6

def capLower (P S β : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    (1-θ)^6 * (θ*β+(1-θ)*S/7) ≤ P

theorem sigma_range {l : ℝ} (hl : 22 ≤ l) : 0 ≤ sigma l ∧ sigma l ≤ 1 := by
  have h : 0 < 7*(l+1) := by linarith
  have h1 : 1/(7*(l+1)) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  exact ⟨by unfold sigma; positivity,
    pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ (by positivity))⟩

/-- Positive conditional mass plus l copies of the negative mass. -/
theorem regular {l x S β P N : ℝ} (hl : 22 ≤ l) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (s0 : 0 ≤ S) (n0 : 0 ≤ N) (id : P-N = S/7) (geom : capLower P S β) :
    sigma l * ((1-x)*β + x*S)/7 ≤ P+l*N := by
  have ⟨spos,sle⟩ := sigma_range hl
  have hl0 : 0 ≤ l := by linarith
  by_cases hb : β ≤ 0
  · have hA : (1-x)*β+x*S ≤ S := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr x1) hb]
    have h' := mul_le_mul_of_nonneg_left hA spos
    nlinarith [mul_nonneg hl0 n0]
  have bpos := le_of_not_ge hb
  let θ := (1-x)/(7*(l+1))
  have dl : 0 < 7*(l+1) := by linarith
  have t0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr x1) dl.le
  have t1 : θ ≤ 1 := (div_le_iff₀ dl).mpr (by linarith)
  have t2 : 1-1/(7*(l+1)) ≤ 1-θ :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) dl.le) _
  have t3 : 0 ≤ 1-1/(7*(l+1)) :=
    sub_nonneg.mpr ((div_le_iff₀ dl).mpr (by linarith))
  have pow6 : sigma l ≤ (1-θ)^6 := pow_le_pow_left₀ t3 t2 6
  have pow7 : 1-7*θ ≤ (1-θ)^7 := by
    have h := one_add_mul_le_pow (a := -θ) (by linarith) 7
    norm_num [sub_eq_add_neg] at h ⊢
    linarith
  have he : 7*(l+1)*θ = 1-x := mul_div_cancel₀ _ dl.ne'
  have hp : 0 ≤ l+1 := by linarith
  have hβ : sigma l*((1-x)*β)/7 ≤ (l+1)*θ*(1-θ)^6*β := by
    rw [← he]
    have h := mul_le_mul_of_nonneg_left pow6
      (mul_nonneg (mul_nonneg hp t0) bpos)
    linarith
  have hS : sigma l*(x*S)/7 ≤ ((l+1)*(1-θ)^7-l)*S/7 := by
    have h1 : x ≤ (l+1)*(1-θ)^7-l := by
      linarith [mul_le_mul_of_nonneg_left pow7 hp]
    have h2 : sigma l*x ≤ x := by nlinarith
    linarith [mul_le_mul_of_nonneg_right (h2.trans h1) s0]
  have hi := mul_le_mul_of_nonneg_left (geom θ t0 t1) hp
  linarith only [hβ,hS,hi,congrArg (fun y => l*y) id]

/-- The rare high-score side has an extra reserve except when the cap
overlap exceeds one half and the affine lower bound is already small. -/
theorem exceptional {l x S β P : ℝ} (hl : 22 ≤ l) (x0 : 0 ≤ x) (x1 : x < 1)
    (s : S < 8-cut) (hp : 0 ≤ P) (geom : capLower P S β)
    (hb : x ≤ 1/2 → 8-S ≤ β) :
    sigma l * ((1-x)*β+x*S - (if 1/2 < x then 1 else 0))/7 ≤
      P+l*max (P-d) 0 := by
  let A := (1-x)*β+x*S
  have hR := le_max_left (P-d) 0
  have hR0 := le_max_right (P-d) 0
  have h23 : 23*P-22*d ≤ P+l*max (P-d) 0 := by nlinarith
  have hp' : 0 ≤ P+l*max (P-d) 0 := by nlinarith
  have ⟨spos,sle⟩ := sigma_range hl
  have weaken (y : ℝ) (h : y/7 ≤ P+l*max (P-d) 0) :
      sigma l*y/7 ≤ P+l*max (P-d) 0 := by
    rcases le_total 0 y with hy | hy
    · nlinarith
    · nlinarith
  have s3 : S < 3/10 := by unfold cut at s; linarith
  split
  next h =>
    by_cases hA : A ≤ 1
    · apply weaken; dsimp [A] at hA; linarith
    have hpos : 0 < 1-x := by linarith
    have hβ : 14/10*A ≤ β+S := by
      have hmul := mul_le_mul_of_nonpos_left s3.le
        (show 1-2*x ≤ 0 by linarith)
      apply le_of_mul_le_mul_left _ hpos
      have ht : 7/10*A ≤ (1-x)*(β+S) := by
        dsimp [A] at hA ⊢
        linarith
      linarith only [ht, mul_nonneg (show 0 ≤ x-1/2 by linarith) (show 0 ≤ A by linarith)]
    have hq := geom (1/8) (by norm_num) (by norm_num)
    apply weaken
    apply le_trans _ h23
    unfold d
    dsimp [A] at hA hβ
    linarith only [hq,hA,hβ]
  next h =>
    have hβ := hb (le_of_not_gt h)
    have hq := geom (1/4) (by norm_num) (by norm_num)
    have hA : (1-x)*β+x*S ≤ β := by nlinarith
    apply weaken
    apply le_trans _ h23
    unfold d
    linarith only [hA,hβ,hq,s3]

/-- The top-eigenvector test localizes the deficit for the cap estimate. -/
theorem cap_location {x c β L P : ℝ} (hc : cut < c) (hL : c ≤ L)
    (hx : x < 1) (ray : (1-x)*β = L*(1-2*x)+x*c)
    (geom : capLower P (8-c) β) (loss : P < d) :
    (L-4/5)/(2*L-4/5-cut) < x := by
  have hp := geom (1/8) (by norm_num) (by norm_num)
  have h1 : 0 < 1-x := by linarith
  have hh : 1/2 < x := by
    by_contra! hn
    have hβ : c ≤ β := by
      apply le_of_mul_le_mul_left _ h1
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ 1-2*x by linarith)]
    unfold d at loss
    linarith
  have ha : 0 < 2*L-4/5-cut := by unfold cut at *; linarith
  rw [div_lt_iff₀ ha]
  by_contra! hn
  have hβ : 4/5-cut ≤ β-c := by
    apply le_of_mul_le_mul_left _ h1
    linarith [mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_nonneg.mpr hc.le)]
  unfold d at loss
  unfold cut at hβ
  linarith

end Werner.Orthogonal
