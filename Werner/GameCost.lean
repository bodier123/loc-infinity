module

public import Werner.Amplification

/-! A game-level route to the cost bound. A single scalar square gives
q² ≤ cK from a second moment K for every Alice row. This avoids dividing by
any simulated event probability and handles classical value zero. -/
@[expose] public noncomputable section
open Finset
namespace Werner

variable {Ω X Y A B : Type} [TopologicalSpace Ω] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- The score includes the input distribution. -/
structure Payoff (g : Behavior X Y A B) where
  weight : X → Y → ℝ
  mass : ∑ x, ∑ y, weight x y = 1
  lo : ∀ x a y b, 0 ≤ g (x,a,y,b)
  hi : ∀ x a y b, g (x,a,y,b) ≤ weight x y

def ClassicalBound (g : Behavior X Y A B) (c : ℝ) :=
  ∀ f : Table X Y A B, score (deterministic f) g ≤ c

def positiveMass {I : Type} [Fintype I] (p : I → C(Ω,ℝ)) := ∑ i, pos (p i)

omit [Fintype X] [Nonempty A] [Nonempty B] in
private theorem square_pointwise (p r : A → ℝ) {M w u : ℝ}
    (hr : ∀ a, 0 ≤ r a) (hm : ∀ a, r a ≤ M)
    (hM : 0 ≤ M) (hw : M ≤ w) (hu : 0 ≤ u) :
    2*u*(∑ a, p a * r a) ≤ u^2*M + w*(∑ a, max (p a) 0)^2 := by
  let T := ∑ a, max (p a) 0
  have h : ∑ a, p a * r a ≤ T*M := by
    dsimp [T]
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    exact mul_le_mul (le_max_left _ _) (hm _) (hr _) (le_max_right _ _)
  change _ ≤ u^2*M+w*T^2
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*u by positivity),
    mul_nonneg (sq_nonneg (u-T)) hM, mul_le_mul_of_nonneg_right hw (sq_nonneg T)]

theorem game_cost (P g : Behavior X Y A B) (pay : Payoff g) (μ : Mean Ω)
    (R : Bob Ω Y B) (p : X → A → C(Ω,ℝ))
    (repr : ∀ x a y b, P (x,a,y,b) = μ.E (p x a * R.p y b))
    {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) (hq : 0 ≤ score P g)
    (moment : ∀ x, μ.E ((positiveMass (p x))^2) ≤ K)
    (bound : ClassicalBound g c) : score P g ^ 2 ≤ c*K := by
  let w x := ∑ y, pay.weight x y
  have lo (x : X) (a : A) (z : Ω) : 0 ≤ answerScore R g x a z := by
    simp only [answerScore,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact sum_nonneg fun y _ => sum_nonneg fun b _ =>
      mul_nonneg (pay.lo _ _ _ _) (R.nonneg _ _ _)
  have hi (x : X) (a : A) (z : Ω) : answerScore R g x a z ≤ w x := by
    simp only [answerScore,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply sum_le_sum
    intro y _
    calc
      _ ≤ ∑ b, pay.weight x y * R.p y b z :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (pay.hi _ _ _ _) (R.nonneg _ _ _)
      _ = _ := by rw [← mul_sum,R.norm,mul_one]
  have nonneg (x : X) : 0 ≤ w x := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact sum_nonneg fun y _ => (pay.lo x a y b).trans (pay.hi _ _ _ _)
  have row (x : X) (u : ℝ) (hu : 0 ≤ u) :
      2*u*rowScore P g x ≤ u^2 * μ.E (best R g x) + w x * K := by
    have point : (2*u) • (∑ a, p x a*answerScore R g x a) ≤
        u^2 • best R g x + w x • ((positiveMass (p x))^2) := by
      apply ContinuousMap.le_def.mpr
      intro z
      have hhi : best R g x z ≤ w x := by
        rw [best,ContinuousMap.sup'_apply]
        exact sup'_le _ _ (fun a _ => hi x a z)
      obtain ⟨a⟩ := ‹Nonempty A›
      have hlo := (lo x a z).trans (answer_le_best R g x a z)
      simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
        ContinuousMap.add_apply,ContinuousMap.pow_apply,smul_eq_mul,positiveMass]
      exact square_pointwise (fun a => p x a z) (fun a => answerScore R g x a z)
        (fun a => lo x a z) (fun a => answer_le_best R g x a z) hlo hhi hu
    rw [score_identity P μ R p repr g x]
    have h := μ.mono point
    rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (moment x) (nonneg x)) _)
  have total (u : ℝ) (hu : 0 ≤ u) : 2*u*score P g ≤ u^2*c + K := by
    have he : ∑ x, μ.E (best R g x) ≤ c := by
      rw [← map_sum]
      apply le_trans _ (μ.const c).le
      apply μ.mono
      apply ContinuousMap.le_def.mpr
      intro z
      rw [ContinuousMap.sum_apply]
      exact best_le R g c bound z
    have h := sum_le_sum (s:=univ) (fun x _ => row x u hu)
    have hw : ∑ x, w x = 1 := pay.mass
    rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,hw,one_mul] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) _)
  rcases hq.eq_or_lt with h | h
  · rw [← h,zero_pow (by decide)]
    exact mul_nonneg hc hK.le
  have key := total (K / score P g) (by positivity)
  field_simp at key
  rw [le_div_iff₀ (by positivity : 0 < score P g ^ 2)] at key
  apply le_of_mul_le_mul_left _ hK
  linarith only [key]

/-- If an admissible proxy loses at most a factor 2^m in score and the
second moment obeys C^k, the total cost is bounded by 4^m C^k. -/
theorem memory_cost {q q' c : ℝ} {m k : ℕ} (hq : 0 ≤ q) (proxy : q ≤ (2:ℝ)^m*q')
    (base : q'^2 ≤ c*C^k) : q^2 ≤ c*Real.exp (logCost m k) := by
  rw [penalty_identity]
  have h := pow_le_pow_left₀ hq proxy 2
  rw [mul_pow,← pow_mul, Nat.mul_comm m, pow_mul,show (2:ℝ)^2=4 by norm_num] at h
  apply h.trans
  calc
    _ ≤ (4:ℝ)^m*(c*C^k) := mul_le_mul_of_nonneg_left base (by positivity)
    _ = _ := by ring

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem growth_via_proxy {games : Games} {cap m k : ℕ → ℕ} {b : ℕ}
    {P : Behavior X Y A B} (hb : 0 < b) (reach : Reaches cap)
    (small : Sublinear (fun n => (m n:ℝ)+k n))
    (proxies : ∀ n s q c, s ≤ cap n → games n s q c →
      0 ≤ q ∧ ∃ q', q ≤ (2:ℝ)^(m n)*q' ∧ q'^2 ≤ c*C^(k n))
    (amp : ¬ IsLocal P → Amplifies games b) : IsLocal P := by
  apply growing_cap hb reach (small_cost m k small) _ amp
  intro n s q c h g
  obtain ⟨hq,q',proxy,base⟩ := proxies n s q c h g
  exact memory_cost hq proxy base

end Werner
