module

public import Werner.Threshold

/-! The sign induction separates the two analytic inequalities from every
subsequent algebraic and logical step. All numbers can be unnormalized.
The variables P,N are the positive and negative masses after replacing a
site. Kp,Kn are the original masses. -/
@[expose] public noncomputable section
open Finset
namespace Werner

/-- A witness for one integrated replacement, pp. 13–16.
t is the signed mean, u integrates its positive part. R is the unused reserve.
The cap and reserve conditions are the analytic inputs still required for Haar. -/
structure Comparison (l : ℕ) (P N Kp Kn : ℝ) where
  t : ℝ
  u : ℝ
  R : ℝ
  upper : t ≤ u
  u_nonneg : 0 ≤ u
  R_nonneg : 0 ≤ R
  identity : (Kp-Kn)/factor = P-N-delta*t
  cap : Kn/factor-N ≤ fee*u-R
  kept : reserve l*u ≤ P+(l:ℝ)*R

theorem move_comparison {a b P N Kp Kn : ℝ} {l : ℕ}
    (m : Move a b l) (c : Comparison l P N Kp Kn) :
    Kn - b*Kp ≤ factor*(N-a*P) := by
  have h0 := sub_nonneg.mpr m.inc.le
  have hb : 0 ≤ b := m.nonneg.trans m.inc.le
  have hb1 : 0 ≤ 1-b := by linarith [m.safe]
  have ht := mul_le_mul_of_nonneg_left c.upper (mul_nonneg hb delta_pos.le)
  have hR := mul_le_mul_of_nonneg_right m.room c.R_nonneg
  have h1 := mul_le_mul_of_nonneg_left c.cap hb1
  have h2 := mul_le_mul_of_nonneg_left c.kept h0
  have h3 := congrArg (fun h : ℝ => h*c.u) m.balance
  dsimp at h3
  have h4 : (1-b)*(Kn/factor-N)+b*delta*c.t ≤ (b-a)*P := by
    linarith only [ht,hR,h1,h2,h3]
  rw [mul_comm factor,← div_le_iff₀ factor_pos,sub_div,mul_div_assoc]
  have h5 := c.identity
  rw [sub_div] at h5
  linarith only [h4,congrArg (fun x => b*x) h5]

/-- Successive comparisons, after integrating all the passive variables.
The base case is an ordinary nonnegative scalar. -/
inductive Chain : ℕ → ℝ → ℝ → Prop
  | base (P : ℝ) (h : 0 ≤ P) : Chain 0 P 0
  | next {n : ℕ} {P N Kp Kn : ℝ} (before : Chain n P N)
      (witness : Comparison (row (n+1)).ell P N Kp Kn) : Chain (n+1) Kp Kn

theorem Chain.bound {n : ℕ} {P N : ℝ} (h : Chain n P N) (hn : n ≤ 231) :
    N ≤ rate n*P := by
  induction h with
  | base => simp
  | @next n P N Kp Kn h step ih =>
    have hm := move_comparison (transfer_at hn).1 step
    have hn' : N-rate n*P ≤ 0 := sub_nonpos.mpr (ih (by omega))
    exact sub_nonpos.mp (hm.trans (mul_nonpos_of_nonneg_of_nonpos factor_pos.le hn'))

variable {Ω : Type} [TopologicalSpace Ω]

def Certified (μ : Mean Ω) (n : ℕ) (p w : C(Ω,ℝ)) : Prop :=
  Chain n (μ.E (pos p*w)) (μ.E (neg p*w))

/-- The ordered pairs are required in both directions. -/
def PairData {A : Type} (μ : Mean Ω) (n : ℕ) (p r : A → C(Ω,ℝ)) : Prop :=
  ∀ i j, Certified μ n (p i) |p j*(r i-r j)|

theorem certified_support {A : Type} [Fintype A] {n : ℕ} (hn : n ≤ 231)
    (μ : Mean Ω) (p r : A → C(Ω,ℝ)) (g : C(Ω,ℝ)) (hp : ∀ z, ∑ i, p i z = 1)
    (hg : ∀ i z, r i z ≤ g z) (h : PairData μ n p r) :
    μ.E (∑ i, p i*r i) ≤ μ.E g := by
  apply support μ p r g hp hg
  intro i j
  apply pair_nonneg μ _ _ _ (rate_safe hn).le
  · exact (h i j).bound hn
  · have he : |p i*(r i-r j)| = |p i*(r j-r i)| := by
      ext z
      simp only [ContinuousMap.abs_apply,ContinuousMap.mul_apply,
        ContinuousMap.sub_apply,abs_mul,abs_sub_comm (r i z)]
    rw [he]
    exact (h j i).bound hn

/-- Linear growth of the per-site price, including at a change of schedule. -/
theorem rate_scaled {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 231) :
    (n:ℝ)*rate m ≤ (m:ℝ)*rate n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    by_cases hh : n = 0
    · subst n; have : m = 0 := by omega
      simp [this]
    have H := (transfer_at (i:=n) hn).2.1
    have hpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hh
    push_cast
    apply le_of_mul_le_mul_left _ hpos
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ (n:ℝ)+1)
    have h2 := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) m)
    linarith only [h1,h2]

/-- No hypothesis that different terms use the same partition. -/
theorem partition_budget {I : Type} [Fintype I] (sizes : I → ℕ) {b : ℕ}
    (hb : 0 < b) (hb' : b ≤ 231) (cap : ∀ i, sizes i ≤ b)
    (fit : ∑ i, sizes i ≤ copies b) : ∑ i, rate (sizes i) < 1/3 := by
  have hc : 3*(copies b:ℝ)*rate b < (b:ℝ) := by
    cases b with
    | zero => omega
    | succ n => simpa using (transfer_at (i:=n) hb').2.2
  have h1 : (b:ℝ)*(∑ i, rate (sizes i)) ≤ (∑ i, (sizes i:ℝ))*rate b := by
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun i _ => rate_scaled (cap i) hb'
  have h2 : ∑ i, (sizes i:ℝ) ≤ (copies b:ℝ) := by exact_mod_cast fit
  have h3 := mul_le_mul_of_nonneg_right h2 (rate_nonneg b)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) b)
  linarith

end Werner
