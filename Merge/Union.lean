module

public import Merge.Survival
public import Merge.Normalize
public import Werner.SwapLimit
public import Werner.SwapCutoff

@[expose] public section
/-! All three routes refer to the very same one-block scores p and q.
The prefix bound is used on a repeated verifier at the candidate value
1/181. No limit of swap games is required on this route. -/
noncomputable section
open MeasureTheory Finset Filter Real Topology
namespace Werner.Merge
open Binary

variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
variable {μ : Mean Ω} {n : ℕ} {p : ℝ} {h : ListFn Ω A} {credit : ℝ}

/-- A trial certificate for the actual repeated binary decision.
Trials uses a separate repetition number R internally. The signed fee
allows a different approximating row at each n. -/
structure Prefix (μ : Mean Ω) (p : ℝ) (h : ListFn Ω A)
    (a b : ℝ) (n : ℕ) (credit : ℝ) where
  s : Sample μ n
  hi : Integrable (fun z => peak h a b (s.word z)) s.ν
  k : ℕ
  w : ℕ → ℝ
  nonnegative : ∀ i, 0 ≤ w i
  decreasing : ∀ i, w (i+1) ≤ w i
  Q : ℝ
  L : ℝ
  fee : ℝ
  trials : Swap.Trials w k Q L (1030*(1/181)^4) (1440*(1/181)^4) (Swap.rate (1/181)) 1
  approx : (target p a b n - Q) + (L - ∫ z, peak h a b (s.word z) ∂s.ν) ≤ fee
  lower : credit ≤ 1 - (2470*(1/181)^4*(∑ i ∈ range k, w i) + fee)

theorem Prefix.bound {o : Odds p (ceiling μ h)}
    (data : Prefix μ p h o.a o.b n credit)
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : ceiling μ h ∈ Set.Icc (0:ℝ) 1) :
    credit ≤ 2 * affinity p (ceiling μ h)^n := by
  have d := Swap.overlap_bound (by norm_num : 0 < (1:ℝ)/181)
    data.nonnegative data.decreasing le_rfl data.trials
  have g := Swap.change_menu d data.approx
  linarith only [data.lower,g,data.s.peak_le o he hq data.hi,fail_le o hp n]

/-- Fixed scalar bank, with the soft baseline subtracted. Matching only
the two numbers of the one-block test is sufficient for this bound. -/
def Frozen (p q : ℝ) (n : ℕ) (credit : ℝ) : Prop :=
  ∃ (L : Dichotomy.Law) (G : Dichotomy.Game L) (e : G.T 1) (_ : G.Matrices n) (t : ℝ),
    G.P e = p ∧ G.H e = q ∧
    credit ≤ G.fixed n t - Dichotomy.Game.soft (L:=L) n t

theorem Frozen.bound {q : ℝ} (data : Frozen p q n credit)
    (hq : 0 < q) (hp : p < 1) (gap : q < p) :
    credit ≤ 3 * affinity p q^n := by
  obtain ⟨L,G,e,M,t,rfl,rfl,low⟩ := data
  exact low.trans (frozen_bound G e hq hp gap M t)

/-- Pick the proof method anew at each repetition count. -/
def Evidence (μ : Mean Ω) (p : ℝ) (h : ListFn Ω A) (a b : ℝ) (n : ℕ) (credit : ℝ) : Prop :=
  Nonempty (Survival μ p h a b n credit) ∨
  Nonempty (Prefix μ p h a b n credit) ∨ Frozen p (ceiling μ h) n credit

theorem common_bound (o : Odds p (ceiling μ h))
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < ceiling μ h) (hp : p < 1) (gap : ceiling μ h < p)
    (data : Evidence μ p h o.a o.b n credit) :
    credit ≤ 3 * affinity p (ceiling μ h)^n := by
  have pq : p ∈ Set.Icc (0:ℝ) 1 := ⟨(hq.trans gap).le,hp.le⟩
  have qq : ceiling μ h ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,(gap.trans hp).le⟩
  rcases data with ⟨⟨s⟩⟩|⟨⟨s⟩⟩|s
  · exact s.bound (o:=o) he pq qq
  · exact (s.bound (o:=o) he pq qq).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (affinity_nonneg _ _) _))
  · exact s.bound hq hp gap

/-- Quantitative exclusion even at a single repetition number. -/
theorem diagnostic (o : Odds p (ceiling μ h))
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < ceiling μ h) (hp : p < 1) (gap : ceiling μ h < p)
    {cost : ℝ} (data : Evidence μ p h o.a o.b n (exp (-cost))) :
    (n:ℝ)*(p-ceiling μ h)^2 ≤ 2*(cost+log 3) := by
  have x := (common_bound o he hq hp gap data).trans
    (exp_bound ⟨(hq.trans gap).le,hp.le⟩ ⟨hq.le,(gap.trans hp).le⟩ n)
  rw [exp_le_exp] at x
  linarith only [x]

def Subexp (μ : Mean Ω) (p : ℝ) (h : ListFn Ω A) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Evidence μ p h a b n (exp (-(ε*n)))

theorem sqrt_suffices {a b : ℝ}
    (data : ∃ᶠ n : ℕ in atTop, Evidence μ p h a b n (exp (-√(n:ℝ)))) :
    Subexp μ p h a b := by
  have dec {N : ℕ} {u v : ℝ} (le : u ≤ v)
      (d : Evidence μ p h a b N v) : Evidence μ p h a b N u := by
    rcases d with ⟨⟨s⟩⟩|⟨⟨s⟩⟩|⟨L,G,e,M,t,x,y,z⟩
    · exact .inl ⟨{s with lower := le.trans s.lower}⟩
    · exact .inr (.inl ⟨{s with lower := le.trans s.lower}⟩)
    · exact .inr (.inr ⟨L,G,e,M,t,x,y,le.trans z⟩)
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε^2)
  apply (data.and_eventually (eventually_ge_atTop j)).mono
  rintro n ⟨d,hn⟩
  apply dec _ d
  rw [Real.exp_le_exp,neg_le_neg_iff,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have t := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hj.trans_le (Nat.cast_le.mpr hn))
  linarith only [mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem no_subexp (o : Odds p (ceiling μ h))
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < ceiling μ h) (hp : p < 1) (gap : ceiling μ h < p) :
    ¬ Subexp μ p h o.a o.b := by
  intro sub
  let d := (p-ceiling μ h)^2
  have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr gap)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*log 3 / d)
  obtain ⟨n,hn,data⟩ := frequently_atTop.mp (sub (d/4) (by positivity)) k
  have lo := (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr hn))
  have hi := diagnostic o he hq hp gap data
  change (n:ℝ)*d ≤ 2*(d/4*n+log 3) at hi
  linarith only [lo,hi]

variable {m : ℕ} (F : Frame Ω m)

/-- Research target for one measurement. h ranges over physical effect
lists. The threshold parameters and block are fixed before n grows. -/
def Repeated (M : WordPOVM m A) : Prop :=
  ∀ h : ListFn Ω A, IsEffectList F h →
    0 < ceiling F.μ h → value F.μ (signed F M) h < 1 →
    ∀ a b : ℝ, 0 < a → a ≤ b → Subexp F.μ (value F.μ (signed F M) h) h a b

theorem repeated_exact (M : WordPOVM m A) (test : Repeated F M) : Exact F M := by
  by_contra bad
  obtain ⟨h,hE,hq,hp,gap⟩ := interior_separator F M bad
  obtain ⟨o⟩ := optimal_odds hq hp gap
  exact no_subexp o (effect_range F hE) hq hp gap (test h hE hq hp _ _ o.a_pos o.ordered)

/-- Failure forces ONE effect list and ONE pair of odds for which no
switch among these certificates can avoid the same exponential decay. -/
theorem obstruction (M : WordPOVM m A) (bad : ¬ Exact F M) :
    ∃ (h : ListFn Ω A) (a b r : ℝ), IsEffectList F h ∧ 0 < a ∧ a ≤ b ∧
      0 < r ∧ r < 1 ∧ ∀ n credit,
        Evidence F.μ (value F.μ (signed F M) h) h a b n credit → credit ≤ 3*r^n := by
  obtain ⟨h,hE,hq,hp,gap⟩ := interior_separator F M bad
  obtain ⟨o⟩ := optimal_odds hq hp gap
  obtain ⟨lo,hi⟩ := affinity_range hq hp gap
  exact ⟨h,o.a,o.b,_,hE,o.a_pos,o.ordered,lo,hi,fun _ _ =>
    common_bound o (effect_range F hE) hq hp gap⟩

end Werner.Merge
