module

public import Merge.ThirdOutcome
public import Merge.Completion

@[expose] public section
/-! All affine choices of the third score in the three-outcome probe.
The expectation is constant on the entire segment. Pointwise validity
is stricter, with a sharp criterion proved below. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def affineScores (n : ℕ) (t : ℝ) : ListFn (Seeds n) (Fin 3) :=
  let a := response (bob n) (effect n 1)
  let b := response (bob n) (effect n (-1))
  ![a, b, (1-t) • a + t • b]

theorem affine_tests (n : ℕ) (t : ℝ) : affineScores n t ∈ testSpace n (Fin 3) := by
  intro i _
  have a : response (bob n) (effect n 1) ∈ LinearMap.range (testMap n) := ⟨_,rfl⟩
  have b : response (bob n) (effect n (-1)) ∈ LinearMap.range (testMap n) := ⟨_,rfl⟩
  fin_cases i
  · exact a
  · exact b
  · exact Submodule.add_mem _ (Submodule.smul_mem _ (1-t) a) (Submodule.smul_mem _ t b)

def payout (hn : 0 < n) (t : ℝ) := signedTotal (signedRow (measurement hn)) (affineScores n t)

private theorem three (p : Fin 3 → ℝ) (a b t : ℝ) :
    let r : Fin 3 → ℝ := ![a,b,(1-t)*a+t*b]
    (∑ i, ∑ j, p i*p j*|r i-r j|) =
      2*|a-b| *(p 0*p 1 + p 2*(p 0*|t| + p 1*|1-t|)) := by
  dsimp
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_self, abs_zero, mul_zero, zero_add, add_zero]
  rw [show Matrix.vecHead (Matrix.vecTail ![b,(1-t)*a+t*b]) = (1-t)*a+t*b by rfl]
  rw [abs_sub_comm b a, abs_sub_comm ((1-t)*a+t*b) a, abs_sub_comm ((1-t)*a+t*b) b,
      show a-((1-t)*a+t*b) = t*(a-b) by ring,
      show b-((1-t)*a+t*b) = (1-t)*(b-a) by ring, abs_mul, abs_mul, abs_sub_comm b a]
  ring

def balance (d u t : ℝ) :=
  d*(1-u^2)+(1-2*d)*(|t|+|1-t|+(|t|-|1-t|)*u)

private theorem form (hn : 0 < n) (t : ℝ) (z : Seeds n) :
    payout hn t z =
      4*scale n^2*|(Z z).im| * balance (scale n) (G z*(Z z).im) t := by
  let a := response (bob n) (effect n 1) z
  let b := response (bob n) (effect n (-1)) z
  have d : a-b = 2*scale n*(Z z).im := bdiff z
  have e : payout hn t z =
      2*|a-b| *(row hn z 0*row hn z 1 +
        row hn z 2*(row hn z 0*|t|+row hn z 1*|1-t|)) := by
    simp only [payout, signedTotal, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.abs_apply, ContinuousMap.sub_apply, Fin.sum_univ_three]
    exact (by simpa only [Fin.sum_univ_three] using three (row hn z) a b t)
  rw [e, d]
  by_cases h : ∀ i, active (z i) ≠ 0
  · have diag (v : Word n) : tensor (alice n) v v z = (scale n:ℂ) := by
      rw [tensor, ContinuousMap.prod_apply]
      change (∏ i, K (z i) (v i) (v i)) = _
      simp only [diag_A _ (h _), prod_const, card_univ, Fintype.card_fin, scale]
      push_cast; rfl
    have y : tensor (alice n) (lo n) (hi n) z = conj ((scale n:ℂ)*((G z:ℂ)*Z z)) := by
      rw [← across_K, tensor, tensor, ContinuousMap.prod_apply, ContinuousMap.prod_apply, map_prod]
      exact prod_congr rfl fun i _ => (K_star _ _ _).symm
    have r := effect_eval (alice n) z _ _ (diag _) (diag _) (across_K z) y
    have s := row_sum hn z
    rw [Fin.sum_univ_three, row_active hn z h] at s
    rw [show row hn z 2 = 1-2*scale n by linarith, abs_mul,
      abs_of_pos (show 0 < 2*scale n by unfold scale; positivity)]
    change 2 * _ * (response (alice n) (effect n 1) z * response (alice n) (effect n (-1)) z +
      _ * (response (alice n) (effect n 1) z * _ + response (alice n) (effect n (-1)) z * _)) = _
    rw [r,r]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, balance]
    ring
  · simp [(dead z h).2.2]

private theorem centered_pay (hn : 0 < n) (t : ℝ) :
    (law n).E (payout hn t) = ∑ z : Seeds n, mass z * (4*scale n^2*|(Z z).im| *
      (scale n*(1-(G z*(Z z).im)^2)+(1-2*scale n)*(|t|+|1-t|))) := by
  let i : Fin n := ⟨0,hn⟩
  let f := (rotate i).trans (rotate i)
  have a : (law n).E (payout hn t) = ∑ z, mass z * payout hn t z := by
    rw [law, Six.discrete_apply]
  have b : (law n).E (payout hn t) = ∑ z, mass z * payout hn t (f z) := by
    rw [a, ← Equiv.sum_comp f (fun z => mass z * payout hn t z)]
    exact sum_congr rfl fun z _ => by
      simp only [f, Equiv.trans_apply, (rotate_formula i _).1]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [two_mul]
  have e := congrArg₂ (· + ·) a b
  dsimp only at e
  rw [← sum_add_distrib] at e
  rw [e, mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [form, f, Equiv.trans_apply, (rotate_formula i _).2.1,
    (rotate_formula i _).2.2, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul,
    Complex.neg_im, abs_neg, balance]
  ring

theorem affine_nonnegative (hn : 0 < n) (t : ℝ) :
    0 ≤ (law n).E (payout hn t) := by
  rw [centered_pay]
  apply sum_nonneg
  intro z _
  have s : scale n ≤ 1/8 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num) hn |>.trans_eq (pow_one _)
  apply mul_nonneg (mass_nn z)
  apply mul_nonneg (by positivity)
  by_cases h : ∀ i, active (z i) ≠ 0
  · have e : 1 ≤ |t| + |1-t| := by linarith [le_abs_self t, le_abs_self (1-t)]
    have r := room hn z h
    rw [sq_abs] at r
    linarith only [r, mul_le_mul_of_nonneg_left e (show 0 ≤ 1-2*scale n by linarith)]
  · have d : 0 ≤ scale n := by unfold scale; positivity
    rw [(dead z h).2.2]
    simp only [Complex.zero_im, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_one]
    exact add_nonneg d (mul_nonneg (by linarith) (by positivity))

/-- Includes both endpoints. -/
theorem convex_equal (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (law n).E (payout hn t) = (law n).E (payout hn (1/2)) := by
  rw [centered_pay, centered_pay, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu),
    show t + (1-t) = 1 by ring]
  norm_num [abs_div]

def radius (n : ℕ) := (81/80:ℝ)^n

/-- Exact minimum of the bracket on live words. -/
def worst (n : ℕ) (t : ℝ) :=
  scale n*(1-radius n^2) +
    (1-2*scale n)*(|t|+|1-t|-|(|t|-|1-t|)| *radius n)

private theorem small (hn : 0 < n) : 0 < 1-2*scale n := by
  have a := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hn
  rw [pow_one] at a
  unfold scale
  linarith

private theorem lower (hn : 0 < n) (z : Seeds n) (t : ℝ) :
    worst n t ≤ balance (scale n) (G z*(Z z).im) t := by
  have a (s : SiteSeed) : |gain s| ≤ 81/80 := by
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
    · simp only [gain]; split <;> norm_num [abs_div]
    · norm_num [gain]
  have b : |G z| ≤ radius n := by
    rw [G, abs_prod]
    have e := prod_le_prod (s := univ) (fun i _ => abs_nonneg (gain (z i))) (fun i _ => a (z i))
    simpa only [radius,prod_const,card_univ,Fintype.card_fin] using e
  have c : |(Z z).im| ≤ 1 := by
    by_cases h : ∀ i, active (z i) ≠ 0
    · exact (Complex.abs_im_le_norm _).trans_eq (live z h).2.1
    · simp [(dead z h).2.2]
  have d : |G z * (Z z).im| ≤ radius n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) c).trans b
  unfold worst balance
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
    apply sub_le_sub_left
    simpa using pow_le_pow_left₀ (abs_nonneg _) d 2
  · apply mul_le_mul_of_nonneg_left _ (small hn).le
    rw [sub_eq_add_neg]
    apply add_le_add le_rfl
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left d (abs_nonneg _))

private def axisSeed (k : Fin 4) : SiteSeed :=
  (.inl (0,fun i => if i = 1 then k else 0), (0,true))

private theorem axis_phase (k : Fin 4) : phase (axisSeed k) = Six.ph k := by
  unfold axisSeed
  rw [phase_flat]
  norm_num [point, Six.angle, Six.third, Six.ph, cut, Letter]

private theorem attain (hn : 0 < n) (t : ℝ) :
    ∃ z : Seeds n, 0 < mass z ∧ |(Z z).im| = 1 ∧
      balance (scale n) (G z*(Z z).im) t = worst n t := by
  let i : Fin n := ⟨0,hn⟩
  let z : Seeds n := fun j => axisSeed (if j = i then 1 else 0)
  have mz : 0 < mass z := by
    apply prod_pos
    intro j _
    simp only [z,axisSeed,weight,sceneWeight]
    positivity
  have e : Z z = Complex.I := by
    have q (j : Fin n) : phase (z j) = if j=i then Complex.I else 1 := by
      simp only [z, axis_phase]
      split <;> norm_num [Six.ph]
    simp [Z, q, prod_ite_eq']
  have g : |G z| = radius n := by
    have b (j : Fin n) : gain (z j) = -81/80 := by
      norm_num [z,axisSeed,gain,cut,Letter]
    simp only [G,b,prod_const,card_univ,Fintype.card_fin,abs_pow,radius]
    norm_num [abs_div]
  let a := |t|-|1-t|
  have u : |a * G z| = |a| * radius n := by rw [abs_mul,g]
  have v : (G z)^2 = radius n^2 := by rw [← g,sq_abs]
  rcases le_total (a*G z) 0 with h|h
  · rw [abs_of_nonpos h] at u
    refine ⟨z,mz,by simp [e],?_⟩
    simp only [balance,e,Complex.I_im,mul_one,v,worst]
    rw [show (|t|-|1-t|)*G z = -|a| *radius n by rw [neg_mul,← u,neg_neg]]
    unfold a
    ring
  · let f := (rotate i).trans (rotate i)
    have q : Z (f z) = -Complex.I := by
      simp only [f, Equiv.trans_apply,(rotate_formula i _).2.2, e,
        Complex.I_mul_I, mul_neg, mul_one]
    have b : G (f z) = G z := by
      simp only [f, Equiv.trans_apply,(rotate_formula i _).2.1]
    rw [abs_of_nonneg h] at u
    have mf : mass (f z) = mass z := by
      simp only [f, Equiv.trans_apply,(rotate_formula i _).1]
    refine ⟨f z, mf.symm ▸ mz, by simp [q], ?_⟩
    simp only [balance,b,q,Complex.neg_im,Complex.I_im,mul_neg,mul_one,neg_sq,v,worst]
    unfold a at u
    rw [u, sub_eq_add_neg (|t|+|1-t|)]

/-- The expectation is always nonnegative. This stronger *pointwise*
requirement has an exact, length-dependent boundary. -/
theorem pointwise_iff (hn : 0 < n) (t : ℝ) :
    (∀ z, 0 ≤ payout hn t z) ↔ 0 ≤ worst n t := by
  constructor
  · intro h
    obtain ⟨z,_,a,b⟩ := attain hn t
    have e := h z
    rw [form, a, b] at e
    exact nonneg_of_mul_nonneg_right e (by unfold scale; positivity)
  · intro h z
    rw [form]
    exact mul_nonneg (by positivity) (h.trans (lower hn z t))

theorem endpoint_loss (hn : 0 < n) {t : ℝ} (h : t = 0 ∨ t = 1) :
    ∃ z, payout hn t z < 0 := by
  have a : 1 < radius n := one_lt_pow₀ (by norm_num : (1:ℝ) < 81/80) hn.ne'
  have b : scale n*(1-radius n^2) + (1-2*scale n)*(1-radius n) < 0 :=
    add_neg (mul_neg_of_pos_of_neg (by unfold scale; positivity) (by nlinarith))
      (mul_neg_of_pos_of_neg (small hn) (by linarith))
  by_contra! e
  have c := (pointwise_iff hn t).mp e
  rcases h with rfl|rfl <;> norm_num [worst] at c <;> linarith

/-- Any other fixed affine combination eventually loses pointwise on
an atom of positive mass. Its expectation remains nonnegative. -/
theorem eventual_loss {t : ℝ} (ht : t ≠ 1/2) :
    ∃ N, ∀ n ≥ N, ∀ hn : 0 < n, ∃ z, 0 < mass z ∧ payout hn t z < 0 := by
  have a : 0 < |(|t|-|1-t|)| := by
    apply abs_pos.mpr
    intro e
    have u := congrArg (fun v : ℝ => v^2) (sub_eq_zero.mp e)
    simp only [sq_abs] at u
    exact ht (by linarith)
  obtain ⟨N,p⟩ := pow_unbounded_of_one_lt ((|t|+|1-t|)/|(|t|-|1-t|)|)
    (by norm_num : (1:ℝ) < 81/80)
  refine ⟨N,fun n hn h => ?_⟩
  have b := (div_lt_iff₀ a).mp (p.trans_le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 81/80) hn))
  have r : 1 < radius n := one_lt_pow₀ (by norm_num : (1:ℝ) < 81/80) h.ne'
  have s : worst n t < 0 := by
    unfold worst
    apply add_neg (mul_neg_of_pos_of_neg (by unfold scale; positivity) (by nlinarith))
    apply mul_neg_of_pos_of_neg (small h)
    unfold radius
    linarith only [b]
  obtain ⟨z,m,u,v⟩ := attain h t
  refine ⟨z,m,?_⟩
  rw [form,u,v]
  exact mul_neg_of_pos_of_neg (by unfold scale; positivity) s

theorem all_pointwise_iff (t : ℝ) :
    (∀ n, ∀ h : 0 < n, ∀ z, 0 < mass z → 0 ≤ payout h t z) ↔ t = 1/2 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨N,p⟩ := eventual_loss ne
    obtain ⟨z,m,u⟩ := p (N+1) (by omega) (by omega)
    exact (not_lt.mpr (h _ _ z m)) u
  rintro rfl n hn z _
  have e (i) : affineScores n (1/2) i z = scores hn z i := by
    fin_cases i <;> simp [affineScores,scores,measurement]
    ring
  simp only [payout,signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.abs_apply,ContinuousMap.sub_apply,e]
  exact pooled hn z


/-- This is the interval from the convex convention in the phase note.
Here t is the coefficient of the minus score. -/
def inRange (n : ℕ) (t : ℝ) : Prop :=
  |1-2*t| * (1-2*scale n) * radius n ≤ 1-scale n - scale n*radius n^2

theorem convex_pointwise_iff (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∀ z, 0 ≤ payout hn t z) ↔ inRange n t := by
  rw [pointwise_iff,worst,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu),
    show t-(1-t) = -(1-2*t) by ring,abs_neg]
  unfold inRange
  constructor <;> intro h <;> linarith only [h]

/-- Outside the segment there are two additional safe rays at each length. -/
theorem exterior_pointwise_iff (hn : 0 < n) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    (∀ z, 0 ≤ payout hn t z) ↔
      scale n * (radius n^2 - 1) ≤ (1-2*scale n) * (|1-2*t| - radius n) := by
  rw [pointwise_iff,worst]
  rcases ht with a|b
  · rw [abs_of_nonpos a,abs_of_nonneg (show 0 ≤ 1-t by linarith),
      show -t-(1-t) = -1 by ring,abs_neg,abs_one,abs_of_nonneg (show 0 ≤ 1-2*t by linarith)]
    constructor <;> intro h <;> linarith only [h]
  · rw [abs_of_nonneg (show 0 ≤ t by linarith),abs_of_nonpos (show 1-t ≤ 0 by linarith),
      show t- -(1-t) = 1 by ring,abs_one,abs_of_nonpos (show 1-2*t ≤ 0 by linarith)]
    constructor <;> intro h <;> linarith only [h]

private theorem strict_outside (hn : 0 < n) {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    (law n).E (payout hn (1/2)) < (law n).E (payout hn t) := by
  have hu : 1 < |t| + |1-t| := by
    rcases ht with a|b
    · linarith [le_abs_self (1-t),neg_le_abs t]
    · linarith [le_abs_self t,neg_le_abs (1-t)]
  have delta : |(1/2:ℝ)| + |1-1/2| < |t| + |1-t| := by
    rw [show |(1/2:ℝ)| + |1-1/2| = 1 by norm_num [abs_div]]
    exact hu
  rw [centered_pay,centered_pay]
  obtain ⟨z,m,u,_⟩ := attain hn t
  apply sum_lt_sum
  · intro s _
    apply mul_le_mul_of_nonneg_left _ (mass_nn s)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left delta.le (small hn).le)
  · refine ⟨z,mem_univ _,?_⟩
    rw [u]
    apply mul_lt_mul_of_pos_left _ m
    apply mul_lt_mul_of_pos_left _ (by unfold scale; positivity)
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left delta (small hn))

/-- The mean is minimized exactly on the closed segment. -/
theorem minimum_iff (hn : 0 < n) (t : ℝ) :
    (law n).E (payout hn t) ≤ (law n).E (payout hn (1/2)) ↔ 0 ≤ t ∧ t ≤ 1 := by
  constructor
  · intro h
    exact ⟨le_of_not_gt fun lt => not_lt.mpr h (strict_outside hn (Or.inl lt)),
      le_of_not_gt fun lt => not_lt.mpr h (strict_outside hn (Or.inr lt))⟩
  · exact fun h => (convex_equal hn h.1 h.2).le

/-- The positive response works simultaneously for all real matrix tests,
including scores outside the affine family. -/
theorem probe_admissible (hn : 0 < n) (a : Fin 3) :
    Damped.Admissible ((measurement hn).effects a) := by
  apply Damped.Admissible.piece _ (fun _ k => if k=0 then 0 else 1)
    ((measurement hn).pos a)
  intro i j h s
  by_cases e : i=j
  · exact Or.inl (by rw [e])
  have u : i=lo n ∨ i=hi n := by
    by_contra! bad
    apply h
    fin_cases a <;> simp [measurement,effect,dyad,bad.1,bad.2,Matrix.one_apply,e]
  have v : j=lo n ∨ j=hi n := by
    by_contra! bad
    apply h
    fin_cases a <;> simp [measurement,effect,dyad,bad.1,bad.2,Matrix.one_apply,e]
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp [lo,hi]

end Werner.Merge.Lending.Probe
