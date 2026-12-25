module

public import Werner.Bell
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
/-!
A single score and a single pair of menus. This file checks the downstream
implications in Alignment.tex. The operator constructions, amplification,
and the realization of the polynomials by POVMs are mathematical proofs
in the note. The Gaussian endpoint is derived from finite-step gap inequalities.
-/
noncomputable section
open Finset
namespace Werner.Alignment

/-- The terms of a score above its reference value. -/
def gain (orders : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ orders, a j * x^j

theorem gain_one (orders : Finset ℕ) (a : ℕ → ℝ) :
    gain orders a 1 = ∑ j ∈ orders, a j := by simp [gain]

/-- If a stronger point answers the same questions, a constructive
polynomial of order at least m can use only a fraction of its gap. -/
theorem aligned_bound {m : ℕ} {a : ℕ → ℝ} {orders : Finset ℕ}
    {R G C : ℝ} (hR : 1 ≤ R)
    (low : ∀ j ∈ orders, m ≤ j) (pos : ∀ j ∈ orders, 0 ≤ a j)
    (safe : G + gain orders a R ≤ C) :
    R^m * gain orders a 1 ≤ C-G := by
  rw [gain_one, mul_sum]
  apply le_trans _ (by linarith only [safe] : gain orders a R ≤ C-G)
  apply sum_le_sum
  intro j hj
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (low j hj)) (pos j hj)

/-- Negative orders must compensate for the excess at the stronger point.
Here positive and negative are separately nonnegative magnitudes. -/
theorem cancellation {m : ℕ} {p q : ℕ → ℝ} {orders : Finset ℕ}
    {R G C : ℝ} (hR : 1 ≤ R) (low : ∀ j ∈ orders, m ≤ j)
    (pos : ∀ j ∈ orders, 0 ≤ p j)
    (safe : G + gain orders p R - gain orders q R ≤ C) :
    R^m * (gain orders p 1 - gain orders q 1) - (C-G) ≤
      gain orders q R - R^m * gain orders q 1 := by
  have h := aligned_bound hR low pos
    (show G + gain orders p R ≤ C + gain orders q R by linarith)
  linarith only [h]

/-- In dimension eight the active endpoint for a rank-six block is 2/47. -/
theorem six_bound {m : ℕ} {a : ℕ → ℝ} {orders : Finset ℕ}
    {G C : ℝ} (low : ∀ j ∈ orders, m ≤ j) (pos : ∀ j ∈ orders, 0 ≤ a j)
    (safe : G + gain orders a (362/47) ≤ C) :
    gain orders a 1 ≤ (47/362)^m * (C-G) := by
  have h := aligned_bound (by norm_num) low pos safe
  have i := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (47/362)^m by positivity)
  rwa [← mul_assoc,← mul_pow,show (47:ℝ)/362 * (362/47) = 1 by norm_num,
    one_pow,one_mul] at i

/-- A correction statistic on arbitrary words stays nonnegative when
sampling without replacement changes its empirical mean by at most e. -/
theorem correction {word empirical e δ : ℝ} (h : δ ≤ empirical)
    (herr : |word-empirical| ≤ e) (he : e ≤ δ) : 0 ≤ word := by
  have := (abs_le.mp herr).1
  linarith

theorem matched_sector (r t : ℝ) (hr : 2 ≤ r) (hm : r ≤ 6)
    (ht : 0 ≤ t) (hu : t ≤ 2/47) :
    0 ≤ (8+t)-r*(1+8*t) ∧ 0 ≤ r*(1+t)-(1+8*t) := by
  constructor
  · nlinarith only [hu, mul_le_mul_of_nonneg_right hm (show 0 ≤ 1+8*t by linarith)]
  · nlinarith only [hu, mul_le_mul_of_nonneg_right hr (show 0 ≤ 1+t by linarith)]

theorem normalization (r t : ℝ) (hr : 2 ≤ r) (hm : r ≤ 6)
    (ht : 0 ≤ t) (hu : t ≤ 2/47) :
    let num := 9*(1+t)-(r+1)*(1+8*t)
    let den := 9*r*(1+t)-(r+1)*(1+8*t)
    0 ≤ num/den ∧ num/den ≤ 1 := by
  dsimp only
  have p := (matched_sector r t hr hm ht hu).1
  have h : 0 ≤ 9*(1+t)-(r+1)*(1+8*t) := by linarith
  have hh : 9*(1+t)-(r+1)*(1+8*t) < 9*r*(1+t)-(r+1)*(1+8*t) := by
    nlinarith only [hr,ht,mul_le_mul_of_nonneg_right hr ht]
  have d := h.trans_lt hh
  exact ⟨div_nonneg h d.le,(div_le_one d).mpr hh.le⟩

/-- The conditional mean of the coefficient in the distinguished
direction, with w = squared length in the chosen r-plane. -/
theorem compression_moment {r t : ℝ}
    (hd : 9*r*(1+t)-(r+1)*(1+8*t) ≠ 0) :
    ((9*(1+t)-(r+1)*(1+8*t))/(9*r*(1+t)-(r+1)*(1+8*t))) *
     (r*(1+t)*(r/8) - (1+8*t)*(r*(r+1)/72)) =
     (1+t)*(r/8) - (1+8*t)*(r*(r+1)/72) := by
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  ring

section Unrestricted
variable {ι : Type} [DecidableEq ι]

/-- The weight in the expansion of the maximally mixed reference, after
scaling swap expectations by 9 to the power of the number of sites. -/
def weight (S T : Finset ι) : ℝ :=
  (1/8:ℝ)^T.card * (7/8:ℝ)^(S.card-T.card)

def mix (b : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, weight S T * b T

omit [DecidableEq ι] in
theorem weights (S : Finset ι) : ∑ T ∈ S.powerset, weight S T = 1 := by
  unfold weight
  rw [sum_pow_mul_eq_add_pow]
  norm_num

/-- The lower and upper estimates come respectively from the symmetric
separable state and the single D-dimensional Werner model, D = 8^|S|. -/
structure Tests (b : Finset ι → ℝ) : Prop where
  ref_nonneg : 0 ≤ b ∅
  lower : ∀ S : Finset ι, S.Nonempty → -(mix b S) ≤ b S
  upper : ∀ S : Finset ι, S.Nonempty → b S ≤ (1+(1/8:ℝ)^S.card) * mix b S

theorem scalar_step {r x A : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (ha : 0 ≤ A)
    (h : x ≤ (1+r)*((1-r)*(6*A/(5+8*r)) + r*x)) :
    x ≤ 6*A/(5+r) := by
  have h1 : 0 < 1-r-r^2 := by nlinarith
  have h2 : 0 ≤ 2-8*r-7*r^2 := by nlinarith
  have h3 : (1-r-r^2)*x ≤ (1-r^2)*(6*A/(5+8*r)) := by linarith only [h]
  have h4 : (1-r-r^2)*(5+8*r)*x ≤ (1-r^2)*6*A := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h3
    linarith only [h3]
  apply le_of_mul_le_mul_left _ (show 0 < (1-r-r^2)*(5+8*r) from
    mul_pos h1 (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 5+r by positivity),
    mul_nonneg (mul_nonneg hr ha) h2]

theorem subset_bound {b : Finset ι → ℝ} (h : Tests b) (S : Finset ι) :
    |b S| ≤ 6*b ∅ / (5 + (1/8:ℝ)^S.card) := by
  have ha := h.ref_nonneg
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hs
    · subst S
      rw [abs_of_nonneg ha]
      simp only [card_empty, pow_zero]
      linarith
    let r : ℝ := (1/8:ℝ)^S.card
    have pr : 0 ≤ r := by unfold r; positivity
    have ur : r ≤ 1/8 := by
      simpa [r] using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/8 by norm_num)
        (by norm_num) (show 1 ≤ S.card from card_pos.mpr hs)
    have he : S ∈ S.powerset := mem_powerset.mpr (Subset.refl S)
    have ew : weight S S = r := by simp [weight,r]
    have sw : (∑ T ∈ S.powerset.erase S, weight S T) = 1-r := by
      have e := sum_erase_add S.powerset (weight S) he
      rw [ew,weights] at e
      linarith
    have sub (T) (ht : T ∈ S.powerset.erase S) :
        b T ≤ 6*b ∅/(5+8*r) := by
      obtain ⟨ne,mem⟩ := mem_erase.mp ht
      have st := mem_powerset.mp mem
      have lt : T ⊂ S := ⟨st,fun k => ne (Subset.antisymm st k)⟩
      have ep : 8*r ≤ (1/8:ℝ)^T.card := by
        have e := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)
          (show T.card+1 ≤ S.card from card_lt_card lt)
        rw [pow_succ] at e
        unfold r
        linarith
      exact le_trans (le_abs_self _) ((ih T lt).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
    have up : mix b S ≤ (1-r)*(6*b ∅/(5+8*r)) + r*|b S| := by
      unfold mix
      rw [← sum_erase_add _ _ he,ew,← sw,sum_mul]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_abs_self _) pr)
      exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (sub t ht)
        (by unfold weight; positivity)
    have lower := h.lower S hs
    have upper : b S ≤ (1+r)*mix b S := h.upper S hs
    have pm : 0 ≤ mix b S := by
      by_contra! neg
      have hneg := mul_neg_of_pos_of_neg (show 0 < 1+r by positivity) neg
      linarith only [upper, lower, hneg,neg]
    apply scalar_step pr ur ha
    apply le_trans _ (mul_le_mul_of_nonneg_left up (by positivity))
    rw [abs_le]
    exact ⟨by linarith [mul_nonneg pr pm],upper⟩

/-- The score change on one named subset, including its factor 181^-j. -/
def term (b : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, (-9/1448:ℝ)^T.card * (1/1448:ℝ)^(S.card-T.card) * b T

theorem term_bound {b : Finset ι → ℝ} (h : Tests b) (S : Finset ι) :
    |term b S| ≤ (5/724:ℝ)^S.card * (6/5*b ∅) := by
  have ha := h.ref_nonneg
  unfold term
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show (5/724:ℝ) = 9/1448 + 1/1448 by norm_num,
    ← sum_pow_mul_eq_add_pow, sum_mul]
  apply sum_le_sum
  intro T _
  rw [abs_mul, abs_mul, abs_pow, abs_pow,
    show |(-9/1448:ℝ)| = 9/1448 by norm_num,
    abs_of_pos (show (0:ℝ) < 1/1448 by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (subset_bound h T).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg ha (show 0 ≤ (1/8:ℝ)^T.card by positivity)]

theorem band {b : Finset ι → ℝ} (h : Tests b) (s : Finset ι) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) :
    r^m * (∑ S ∈ s.powerset with m ≤ S.card, |term b S|) ≤
      (1+r*(5/724:ℝ))^s.card * (6/5*b ∅) := by
  have pr : 0 ≤ r := by linarith
  have ha := h.ref_nonneg
  rw [mul_sum,add_comm (1:ℝ),← sum_pow_mul_eq_add_pow _ _ s,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S : Finset ι => m ≤ S.card) s.powerset)
    (fun i _ _ => by positivity))
  apply sum_le_sum
  intro T ht
  rw [one_pow, mul_one, mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ hr (mem_filter.mp ht).2)
    (term_bound h T) (abs_nonneg _) (by positivity)

private theorem growth (m : ℕ) (hm : 2 ≤ m) :
    (1 + 1/(m:ℝ))^m ≤ (20/7:ℝ) := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have q := (abs_le.mp (Real.exp_bound (x:=1) (by norm_num) (n:=4) (by decide))).2
  norm_num [sum_range_succ, Nat.factorial] at q
  have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(m:ℝ))) m
  rw [← Real.exp_nat_mul, mul_one_div, div_self pm.ne', add_comm] at h
  linarith

private theorem leading (m : ℕ) (hm : 2 ≤ m) :
    ((m:ℝ)*(7/20))^m ≤ (m.factorial:ℝ)/4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have id : ((m:ℝ)+1)*(7/20) = (m*(7/20:ℝ))*(1+1/m) := by
      field_simp
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ, id, mul_pow, ← id]
    have a := mul_le_mul ih (growth m hm) (by positivity) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right a (by positivity))
    exact le_of_eq (by ring)

private def coeff (n j : ℕ) := (n.choose j : ℝ) * (5/724:ℝ)^j

private theorem ratio (n m j : ℕ) (hn : n ≤ 50*m) (hj : m ≤ j) :
    coeff n (j+1) ≤ 7/20 * coeff n j := by
  have A : (↑(n.choose (j+1)):ℝ) * (j+1:ℝ) = (↑(n.choose j):ℝ) * ↑(n-j) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have B : ((n-j:ℕ):ℝ) ≤ 50 * (j+1:ℝ) := by
    exact_mod_cast (show n-j ≤ 50*(j+1) by omega)
  have D : ((n-j:ℕ):ℝ) * (5/724) ≤ (7/20) * (j+1:ℝ) := by
    linarith [show (0:ℝ) ≤ j by positivity]
  unfold coeff
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [pow_succ]
  linarith only [congrArg (fun z : ℝ => z * (5/724:ℝ)^j * (5/724)) A,
    mul_le_mul_of_nonneg_left D (show 0 ≤ (n.choose j:ℝ) * (5/724:ℝ)^j by positivity)]

private theorem series (n m l : ℕ) (hn : n ≤ 50*m) :
    (∑ i ∈ range l, coeff n (m+i)) + 20/13 * coeff n (m+l) ≤
      20/13 * coeff n m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith only [ih,ratio n m (m+l) hn (by omega)]

omit [DecidableEq ι] in
theorem tail_weight (s : Finset ι) (m : ℕ) (hm : 1 ≤ m) (hn : s.card ≤ 50*m) :
    (∑ S ∈ s.powerset with m ≤ S.card, (5/724:ℝ)^S.card) < 5/12 := by
  classical
  rcases eq_or_lt_of_le hm with rfl|hm
  · have a := sum_pow_mul_eq_add_pow (5/724:ℝ) 1 s
    simp only [one_pow,mul_one] at a
    have b : (s.powerset.filter fun S => 1 ≤ S.card) = s.powerset.erase ∅ := by
      ext t
      simp [Nat.one_le_iff_ne_zero, and_comm]
    rw [b]
    have h := sum_erase_add s.powerset (fun t => (5/724:ℝ)^t.card)
      (show ∅ ∈ s.powerset by simp)
    simp only [a,card_empty,pow_zero] at h
    have u := pow_le_pow_right₀ (show (1:ℝ) ≤ (5/724)+1 by norm_num)
      (show s.card ≤ 50 by omega)
    have z : ((5/724:ℝ)+1)^50 < 17/12 := by norm_num
    linarith
  · by_cases hsm : s.card < m
    · have e : (s.powerset.filter fun t => m ≤ t.card) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨k,l⟩ := mem_filter.mp ht
        exact (not_le.mpr hsm) (l.trans (card_le_card (mem_powerset.mp k)))
      rw [e,sum_empty]
      norm_num
    let n := s.card
    have h : coeff n m ≤ 1/4 := by
      have nn : (n:ℝ) ≤ 50 * (m:ℝ) := by exact_mod_cast hn
      have r : (n:ℝ)*(5/724) ≤ m*(7/20:ℝ) := by linarith [show (0:ℝ) ≤ m by positivity]
      have fp : 0 < (m.factorial:ℝ) := by positivity
      unfold coeff
      apply (mul_le_mul_of_nonneg_right
        (Nat.choose_le_pow_div (α:=ℝ) m n) (show (0:ℝ) ≤ (5/724)^m by positivity)).trans
      rw [div_mul_eq_mul_div, ← mul_pow,div_le_iff₀ fp]
      linarith only [pow_le_pow_left₀ (by positivity) r m,leading m hm]
    rw [sum_filter, sum_powerset_apply_card (fun j => if m ≤ j then (5/724:ℝ)^j else 0)]
    simp only [nsmul_eq_mul,mul_ite,mul_zero]
    let l := n+1-m
    change (∑ j ∈ range (n+1), if m ≤ j then coeff n j else 0) < _
    have hlen : n+1 = m+l := by unfold l n; omega
    rw [hlen,sum_range_add]
    have e : (∑ j ∈ range m, if m ≤ j then coeff n j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [if_neg (not_le.mpr (mem_range.mp hj))]
    simp only [e,zero_add,Nat.le_add_right,if_true]
    have pos : 0 ≤ coeff n (m+l) := by unfold coeff; positivity
    linarith only [h,series n m l hn,pos]

/-- For ceil(|s|/50) and every larger cutoff, the total absolute change is
at most half the reference gap. No division by the gap is involved. -/
theorem half_gap {b : Finset ι → ℝ} (hb : Tests b) (s : Finset ι) (m : ℕ)
    (hm : 1 ≤ m) (hn : s.card ≤ 50*m) :
    (∑ S ∈ s.powerset with m ≤ S.card, |term b S|) ≤ b ∅/2 := by
  have u := hb.ref_nonneg
  have t := mul_le_mul_of_nonneg_right (tail_weight s m hm hn).le
    (show 0 ≤ 6/5*b ∅ by positivity)
  rw [sum_mul] at t
  exact le_trans (sum_le_sum (fun S _ => term_bound hb S)) (t.trans (by linarith))
end Unrestricted

/-- Any direction whose score is bounded relative to the slack in both
signs has two endpoints that admit laws on full deterministic tables. -/
theorem segment {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (P D : Behavior X Y A B) {k : ℝ} (hk : 0 < k)
    (h : ∀ (g : Behavior X Y A B) (u : ℝ),
      (∀ f : Table X Y A B, score (deterministic f) g ≤ u) →
      |score D g| ≤ k*(u-score P g)) (w : ℝ) (hw : |w| ≤ 1) :
    InLocalHull (P + (w/k) • D) := by
  apply local_of_tests
  intro g u hu
  have a : score (P + (w/k) • D) g = score P g + (w/k)*score D g := by
    simp only [score,rowScore,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      mul_assoc,sum_add_distrib,mul_sum]
  rw [a,div_mul_eq_mul_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ hk,mul_comm _ k]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) (h g u hu)

/-- The same centre law works pointwise for every simultaneous mask. -/
theorem reweight {α : Type} (s : Finset α) (k a b w : α → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hk : ∀ i ∈ s, 0 ≤ k i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hw : ∀ i ∈ s, |w i| ≤ 1) :
    let center := p + ∑ i ∈ s, k i * (a i+b i)
    let shifted := center + (∑ i ∈ s, k i * w i * (a i-b i))/2
    center/2 ≤ shifted ∧ shifted ≤ 3*center/2 := by
  dsimp only
  have h : |∑ i ∈ s, k i * w i * (a i-b i)| ≤ ∑ i ∈ s, k i * (a i+b i) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_mul,abs_of_nonneg (hk i hi),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hk i hi)
    apply (mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans
    rw [abs_le]
    constructor <;> linarith [ha i hi,hb i hi]
  obtain ⟨l,u⟩ := abs_le.mp h
  constructor <;> linarith

/-- Deleting one active position reweights an order j by k-j, so the
decrease of the mean is the variance divided by k minus the mean.
u is the unnormalized remaining mean numerator. -/
theorem deletion {k mean second u : ℝ} (h : mean < k)
    (hu : u = k*mean - second) :
    mean - u/(k-mean) = (second-mean^2)/(k-mean) := by
  have hk := sub_pos.mpr h
  rw [hu]
  field_simp
  ring


private theorem fraction_pow (y : ℝ) (h : 1 < y) :
    (6/5*(y-1))^15 < y^16 := by
  have hy : 0 < y := by linarith
  have hy' : 0 < y^15 := by positivity
  have h1 : 0 ≤ 6/5*(y-1) := by linarith
  rw [pow_succ y 15]
  rcases le_or_gt y 6 with a|a
  · exact (pow_le_pow_left₀ h1 (show 6/5*(y-1) ≤ y by linarith) 15).trans_lt
      (by linarith [mul_lt_mul_of_pos_left h hy'])
  rcases le_or_gt y 16 with b|b
  · have i := pow_le_pow_left₀ h1 (show 6/5*(y-1) ≤ y*(9/8) by linarith) 15
    rw [mul_pow y] at i
    exact i.trans_lt (mul_lt_mul_of_pos_left (by linarith : (9/8:ℝ)^15 < y) hy')
  have i := pow_le_pow_left₀ h1 (show 6/5*(y-1) ≤ y*(6/5) by linarith) 15
  rw [mul_pow y] at i
  exact i.trans_lt (mul_lt_mul_of_pos_left (by linarith : (6/5:ℝ)^15 < y) hy')

private theorem tilt (n : ℕ) (hn : 0 < n) :
    6/5*((1+3*(5/724:ℝ))^n - 1) < Real.exp ((n:ℝ)/50 * Real.log 3) := by
  let a : ℝ := 1+3*(5/724)
  have pa : 1 < a := by unfold a; norm_num
  have pq := fraction_pow (a^n) (one_lt_pow₀ pa hn.ne')
  have r : a^800 < (3:ℝ)^15 := by
    have s : a^50 ≤ 279/100 := by unfold a; norm_num
    rw [show 800 = 50 * 16 from rfl, pow_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by have := zero_lt_one.trans pa; positivity) s 16)
      (by norm_num)
  have v := pow_le_pow_left₀ (pow_nonneg (show 0 ≤ a by linarith) 800) r.le n
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 800 n, Nat.mul_comm 15 n] at v
  have goal : (a^n)^16 ≤ Real.exp ((n:ℝ)/50 * Real.log 3)^15 := by
    apply le_of_not_gt
    intro bad
    have e := pow_lt_pow_left₀ bad (by positivity) (by decide : 50 ≠ 0)
    rw [← pow_mul _ 15, ← pow_mul _ 16, ← pow_mul a, ← Real.exp_nat_mul] at e
    have id : (↑(15*50:ℕ):ℝ) * (n/50 * Real.log 3) = (↑(n*15:ℕ):ℝ) * Real.log 3 := by
      push_cast
      ring
    rw [id, Real.exp_nat_mul,Real.exp_log (by norm_num)] at e
    exact (not_lt.mpr v) e
  apply lt_of_not_ge
  intro b
  exact (not_le.mpr (pq.trans_le goal)) (pow_le_pow_left₀ (by positivity) b 15)

theorem mean_speed {α : Type} (s : Finset α) (u : α → ℝ) (j : α → ℕ)
    (n : ℕ) (hn : 0 < n) (h : ∀ i ∈ s, 0 ≤ u i)
    {g : ℝ} (hg : 0 < g) (mass : g ≤ ∑ i ∈ s, u i)
    (moment : ∑ i ∈ s, (3:ℝ)^(j i) * u i ≤ 6/5*((1+3*(5/724:ℝ))^n-1)*g) :
    (∑ i ∈ s, (j i:ℝ) * u i) < (n:ℝ)/50 * ∑ i ∈ s, u i := by
  let L := Real.log 3
  have pl : 0 < L := Real.log_pos (by norm_num)
  let b := (n:ℝ)/50
  let q := Real.exp (b*L)
  have pq : 0 < q := Real.exp_pos _
  have sharp : (∑ i ∈ s, (3:ℝ)^(j i) * u i) < q * ∑ i ∈ s, u i :=
    moment.trans_lt ((mul_lt_mul_of_pos_right (tilt n hn) hg).trans_le
      (mul_le_mul_of_nonneg_left mass pq.le))
  have a : ∀ i ∈ s, q*(1 + ((j i:ℝ)-b)*L)*u i ≤ (3:ℝ)^(j i)*u i := by
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (h i hi)
    rw [add_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) pq.le)
    unfold q
    rw [← Real.exp_add,show b*L+((j i:ℝ)-b)*L=(j i:ℝ)*L by ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3)]
  have v := (sum_le_sum a).trans_lt sharp
  have k : ∀ i, q*(1+((j i:ℝ)-b)*L)*u i =
      q*u i + q*L*((j i:ℝ)*u i) - q*L*b*u i := by intro i; ring
  simp only [k,sum_sub_distrib,sum_add_distrib,←mul_sum] at v
  change (∑ i ∈ s, (j i:ℝ)*u i) < b * ∑ i ∈ s, u i
  apply lt_of_mul_lt_mul_left _ (mul_pos pq pl).le
  linarith only [v]

theorem crossing {A prev g : ℝ} (safe : prev ≤ g) (step : A-prev < A/50) :
    A < 50/49*g := by linarith

/-- Named terms may be replaced by the average per order when just the
aggregated coefficients are nonnegative. -/
theorem two_percent {ι : Type} [DecidableEq ι] (s : Finset ι) (u : Finset ι → ℝ)
    (hs : s.Nonempty) (hu : ∀ t ∈ s.powerset.erase ∅, 0 ≤ u t)
    {g : ℝ} (hg : 0 < g) (mass : g ≤ ∑ t ∈ s.powerset.erase ∅, u t)
    (cap : ∀ t ∈ s.powerset.erase ∅, u t ≤ (5/724:ℝ)^t.card * (6/5*g)) :
    (∑ t ∈ s.powerset.erase ∅, (t.card:ℝ) * u t) <
      (s.card:ℝ)/50 * ∑ t ∈ s.powerset.erase ∅, u t := by
  apply mean_speed _ u Finset.card s.card (card_pos.mpr hs) hu hg mass
  have a := sum_pow_mul_eq_add_pow (3*(5/724):ℝ) 1 s
  simp only [one_pow,mul_one] at a
  have h := sum_erase_add s.powerset (fun t => (3*(5/724):ℝ)^t.card)
      (show ∅ ∈ s.powerset by simp)
  simp only [a,card_empty,pow_zero] at h
  have eq : 6/5*((1+3*(5/724:ℝ))^s.card-1)*g =
      (∑ t ∈ s.powerset.erase ∅, (3*(5/724):ℝ)^t.card) * (6/5*g) := by
    rw [add_comm 1,← h]
    ring
  rw [eq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap i hi) (by positivity)

theorem twin_minimum {y : ℝ} (h : 1 < y) :
    (1:ℝ)/50 < 7/188 ∧ 7/188 < (7/188) * y / (y-1) := by
  constructor
  · norm_num
  · rw [lt_div_iff₀ (by linarith)]
    linarith

/-- A simultaneous double-sized signed perturbation stays local for the
entire pair of menus. The only physical inputs are the two comparison
inequalities 'Tests' for each score and the signed expansion identity.
Here D t is the behavior on the named subset t and u can be any valid
classical upper bound, including a non-optimal one. -/
theorem masked_local {X Y A B ι : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq ι] (P : Behavior X Y A B) (D : Finset ι → Behavior X Y A B)
    (s : Finset ι) (m : ℕ) (hm : 1 ≤ m) (hn : s.card ≤ 50*m)
    (phys : ∀ (f : Behavior X Y A B) (u : ℝ),
      (∀ t : Table X Y A B, score (deterministic t) f ≤ u) →
      ∃ b : Finset ι → ℝ, Tests b ∧ b ∅ = u-score P f ∧
        ∀ t ∈ s.powerset, m ≤ t.card → score (D t) f = -term b t)
    (ξ : Finset ι → ℝ) (hξ : ∀ t, |ξ t| ≤ 2) :
    InLocalHull (P + ∑ t ∈ s.powerset with m ≤ t.card, ξ t • D t) := by
  apply local_of_tests
  intro f u hu
  obtain ⟨b,hb,h0,hw⟩ := phys f u hu
  let H := s.powerset.filter fun t => m ≤ t.card
  have add (p q : Behavior X Y A B) : score (p+q) f = score p f + score q f := by
    simp only [score,rowScore,Pi.add_apply,add_mul,sum_add_distrib]
  have eq (l : Finset (Finset ι)) :
      score (∑ t ∈ l, ξ t • D t) f = ∑ t ∈ l, ξ t * score (D t) f := by
    induction l using Finset.induction_on with
    | empty => simp [score,rowScore]
    | @insert t l ht ih =>
      rw [sum_insert ht, sum_insert ht,add,ih]
      simp only [score,rowScore,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  rw [add,eq,add_comm,← le_sub_iff_add_le,← h0]
  have e : (∑ t ∈ H, ξ t * score (D t) f) ≤ ∑ t ∈ H, 2 * |term b t| := by
    apply sum_le_sum
    intro t ht
    obtain ⟨hh,hm'⟩ := mem_filter.mp ht
    apply (le_abs_self _).trans
    rw [abs_mul,hw t hh hm',abs_neg]
    exact mul_le_mul_of_nonneg_right (hξ t) (abs_nonneg _)
  rw [← mul_sum] at e
  exact e.trans (by
    have h : (∑ t ∈ H, |term b t|) ≤ b ∅/2 := half_gap hb s m hm hn
    linarith only [h])



/-- At finite step h the conditional covariance has coefficient h/(exp h - 1).
No limit of conditional probability kernels is needed. -/
def coeffZC (h : ℝ) := h / (Real.exp h - 1)

theorem bracketZC {h : ℝ} (hp : 0 < h) (hu : h < 1) :
    1-h ≤ coeffZC h ∧ coeffZC h ≤ 1 := by
  have l := Real.add_one_le_exp h
  have den : 0 < Real.exp h - 1 := by linarith
  have up := (le_div_iff₀ (sub_pos.mpr hu)).mp
    (Real.exp_bound_div_one_sub_of_interval hp.le hu)
  unfold coeffZC
  rw [le_div_iff₀ den, div_le_iff₀ den]
  constructor <;> linarith

/-- A test with baseline gap M passes all positive sufficiently small
Gaussian steps. Its gap at the critical endpoint is nonnegative. -/
theorem endpointZC {M G : ℝ}
    (step : ∀ h : ℝ, 0 < h → h < 1 →
      0 ≤ (1-coeffZC h)*M + coeffZC h*G) : 0 ≤ G := by
  by_contra! neg
  let d := |M| - G + 1
  have pd : 0 < d := by unfold d; linarith [abs_nonneg M]
  let h := -G/d
  have hp : 0 < h := div_pos (by linarith) pd
  have hu : h < 1 := by
    rw [show h = -G/d from rfl, div_lt_iff₀ pd]
    unfold d
    linarith [abs_nonneg M]
  obtain ⟨hl,hr⟩ := bracketZC hp hu
  have he : h*d = -G := div_mul_cancel₀ _ pd.ne'
  unfold d at he
  have w := mul_le_mul_of_nonneg_left (le_abs_self M) (sub_nonneg.mpr hr)
  have est := mul_le_mul_of_nonneg_right (show 1-coeffZC h ≤ h by linarith)
    (show 0 ≤ |M|-G by linarith [abs_nonneg M])
  linarith only [step h hp hu, he, hp, w, est]

/-- The two local comparisons suffice already before the Gaussian limit. -/
theorem of_steps {ι : Type} {b : Finset ι → ℝ}
    (base : 0 ≤ b ∅) (lo : ∀ S : Finset ι, S.Nonempty → -mix b S ≤ b S)
    (finite : ∀ S : Finset ι, S.Nonempty → ∀ h : ℝ, 0 < h → h < 1 →
      0 ≤ (1 + coeffZC h*(1/8:ℝ)^S.card)*mix b S - coeffZC h*b S) :
    Tests b := by
  refine ⟨base,lo,?_⟩
  intro S hs
  apply sub_nonneg.mp
  apply endpointZC (M := mix b S)
  intro h hp hu
  linarith only [finite S hs h hp hu]

/-- The classical margin survives adding any bounded correction on a
finite word alphabet, without changing its size or the question labels. -/
theorem perturb_words {α : Type} [Fintype α] (p t : α → ℝ)
    (hp : ∀ x, 0 < p x) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ e, |e| ≤ eps → ∀ x, 0 < p x - e*t x := by
  classical
  rcases isEmpty_or_nonempty α with h|h
  · exact ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
  let ratio (x : α) := p x/(|t x|+1)
  obtain ⟨z,_,hz⟩ := exists_min_image univ ratio univ_nonempty
  have pos : 0 < ratio z := div_pos (hp z) (by positivity)
  refine ⟨ratio z,pos,?_⟩
  intro e he x
  have a := (le_div_iff₀ (show 0 < |t x|+1 by positivity)).mp (hz x (mem_univ x))
  have b := mul_le_mul_of_nonneg_right he (abs_nonneg (t x))
  have c := le_abs_self (e*t x)
  rw [abs_mul] at c
  linarith

end Werner.Alignment
