module

public import Solution.Matching.Predict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Replacing sampled records by independent answers

We only need the one-sided inequality for bounded tests. Averaging over a
prefix eventually gives a fixed stochastic kernel for the entire sample.
The prefix need not be produced by the Bell players.
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

variable {Ω X Y R : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype R]

def iid {n : ℕ} (p : R → ℝ) (z : Fin n → R) := ∏ i, p (z i)

theorem Prob.iidLaw {p : R → ℝ} (hp : Prob p) (n : ℕ) :
    Prob (iid (n:=n) p) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => hp.1 _,?_⟩
  simpa only [hp.2,prod_const_one,iid] using (Fintype.prod_sum (fun _ : Fin n => p)).symm

def recordLaw (p : X → Y → ℝ) (z : X × Y) := flat X z.1 * p z.1 z.2

theorem recordLaw_prob [Nonempty X] {p : X → Y → ℝ} (hp : ∀ x, Prob (p x)) :
    Prob (recordLaw p) := by
  refine ⟨fun z => mul_nonneg ((prob_flat X).1 _) ((hp _).1 _),?_⟩
  simp only [recordLaw,Fintype.sum_prod_type,← mul_sum,(hp _).2,mul_one]
  exact (prob_flat X).2

theorem cons_sum {n : ℕ} (f : (Fin (n+1) → R) → ℝ) :
    ∑ z, f z = ∑ z, ∑ v : Fin n → R, f (Fin.cons z v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun _ => rfl).symm

omit [Fintype R] in
theorem iid_cons {n : ℕ} (p : R → ℝ) (z : R) (v : Fin n → R) :
    iid (n:=n+1) p (Fin.cons z v) = p z * iid p v := by
  simp only [iid,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

namespace Source
variable (D : Source Ω X Y) {w : Ω → ℝ} {n : ℕ}

def word (w : Ω → ℝ) (z : Fin n → X × Y) := 𝔼 u, w u * iid (D.law u) z

def dist (w v : Ω → ℝ) (n : ℕ) :=
  ∑ z : Fin n → X × Y, |D.word v z - mass v * iid (recordLaw (D.predict w)) z|

theorem word_cons (w : Ω → ℝ) (z : X × Y) (v : Fin n → X × Y) :
    D.word (n:=n+1) w (Fin.cons z v) = D.word (D.update z w) v := by
  simp only [word,update,iid_cons,mul_assoc]

theorem next_word (z : Fin n → X × Y) (w : Ω → ℝ) :
    D.next (fun v => D.word v z) w = D.word w z := by
  simp only [next,word,update,← expect_sum_comm,← sum_mul,← mul_sum,(D.prob _).2,mul_one]

theorem walk_word (z : Fin n → X × Y) (r : ℕ) (w : Ω → ℝ) :
    D.walk r (fun v => D.word v z) w = D.word w z :=
  D.walk_fixed _ (D.next_word z) r w

variable [Nonempty X] [Nonempty Y]

theorem dist_succ (hw : ∀ u, 0 ≤ w u) (v : Ω → ℝ) (n : ℕ) :
    D.dist w v (n+1) ≤ D.next (fun u => D.dist w u n) v + D.stepError w v := by
  let p := recordLaw (D.predict w)
  have hp : Prob p := recordLaw_prob (D.predict_prob hw)
  rw [dist,cons_sum,next,stepError,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  calc
    _ ≤ ∑ a : Fin n → X × Y, (|D.word (D.update z v) a -
          mass (D.update z v) * iid p a| +
        |D.joint v z - mass v * p z| * iid p a) := by
      refine sum_le_sum fun a _ => ?_
      rw [word_cons,iid_cons,← mul_assoc]
      refine (abs_sub_le _ (D.joint v z * iid p a) _).trans_eq ?_
      change _ + |D.joint v z * iid p a - mass v * p z * iid p a| = _
      rw [← sub_mul,abs_mul,abs_of_nonneg ((hp.iidLaw n).1 a)]
      rfl
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,(hp.iidLaw n).2,mul_one]
      rfl

omit [Fintype Ω] [Nonempty X] [Nonempty Y] in
theorem walk_sum_range (f : ℕ → (Ω → ℝ) → ℝ) (r n : ℕ) (w : Ω → ℝ) :
    D.walk r (fun v => ∑ j ∈ range n, f j v) w =
      ∑ j ∈ range n, D.walk r (f j) w := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact D.walk_fixed _ (by simp [next]) r w
  | succ n ih => simp only [sum_range_succ,walk_add,ih]

theorem dist_walk (hw : ∀ u, 0 ≤ w u) (v : Ω → ℝ) (n : ℕ) :
    D.dist w v n ≤ ∑ j ∈ range n, D.walk j (D.stepError w) v := by
  induction n generalizing v with
  | zero => simp [dist,word,mass,iid]
  | succ n ih =>
    apply (D.dist_succ hw v n).trans
    rw [sum_range_succ']
    refine add_le_add_left ?_ _
    simp only [walk,next]
    refine (sum_le_sum (fun z _ => ih (D.update z v))).trans_eq ?_
    rw [sum_comm]

omit [Nonempty X] in
theorem step_walk (hw : ∀ u, 0 ≤ w u) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    D.walk j (D.stepError w) w ≤ D.walk j D.leak w + mass w * (Fintype.card Y * δ)
      + (D.walk j D.energy w - D.energy w) * δ⁻¹ := by
  refine (D.walk_mono (fun v hv => D.stepError_le hw hv hδ) j hw).trans_eq ?_
  rw [walk_add,walk_add,walk_mul,walk_mass,walk_mul,D.walk_drift hw]

omit [Nonempty X] in
private theorem one_increment (hw : ∀ u, 0 ≤ w u) {δ : ℝ} (hδ : 0 < δ)
    (s j : ℕ) :
    D.walk s (fun v => D.walk j (D.stepError v) v) w ≤ D.walk (s+j) D.leak w +
      mass w * (Fintype.card Y * δ) +
      (D.walk (s+j) D.energy w - D.walk s D.energy w) * δ⁻¹ := by
  refine (D.walk_mono (fun _ hv => D.step_walk hv hδ j) s hw).trans_eq ?_
  simp only [walk_add,walk_sub,walk_mul,walk_mass,walk_plus]

theorem dist_avg (hw : ∀ u, 0 ≤ w u) (hm : mass w = 1) {δ ε b : ℝ}
    (hδ : 0 < δ) {s n : ℕ} (he : ∀ i < s+n, D.walk i D.leak w ≤ ε)
    (hg : D.walk (s+n) D.energy w ≤ D.walk s D.energy w + b) :
    D.walk s (fun v => D.dist v v n) w ≤
      n * (ε + Fintype.card Y * δ + b * δ⁻¹) := by
  refine (D.walk_mono (fun v hv => D.dist_walk hv v n) s hw).trans ?_
  rw [D.walk_sum_range (fun j v => D.walk j (D.stepError v) v)]
  conv => rhs; rw [← nsmul_eq_mul,← card_range n,← sum_const]
  refine sum_le_sum fun j hj => (D.one_increment hw hδ s j).trans ?_
  rw [hm,one_mul]
  have hj' := mem_range.mp hj
  refine add_le_add (add_le_add_left (he _ (by omega)) _) (mul_le_mul_of_nonneg_right ?_
    (by positivity))
  have hg' := D.energy_mono hw (s+j) (n-j)
  rw [show s+j+(n-j) = s+n by omega] at hg'
  linarith

omit [Nonempty X] in
private theorem slow_block (hw : ∀ u, 0 ≤ w u) (hm : mass w = 1)
    {b : ℝ} {M : ℕ} (hb : 1 < M * b) (n : ℕ) :
    ∃ s : ℕ, s+n ≤ M*n ∧
      D.walk (s+n) D.energy w ≤ D.walk s D.energy w + b := by
  by_contra! hn
  have lower (r : ℕ) (hr : r ≤ M) :
      r * b ≤ D.walk (r*n) D.energy w := by
    induction r with
    | zero => simpa only [zero_mul,Nat.cast_zero,walk] using D.energy_nonneg hw
    | succ r ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      have h := hn (r*n) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
      exact (add_le_add_left (ih (by omega)) b).trans h.le
  exact hb.not_ge ((lower M le_rfl).trans ((D.walk_mono (fun _ hv => D.energy_le hv)
    _ hw).trans_eq ((D.walk_mass _ w).trans hm)))

omit [Nonempty X] [Nonempty Y] in
private theorem cost_le {F : (Fin n → X × Y) → ℝ} {C : ℝ}
    (hF : ∀ z, |F z| ≤ C) (v : Ω → ℝ) :
    (∑ z, D.word v z * F z) ≤ mass v *
      (∑ z, iid (recordLaw (D.predict v)) z * F z) + D.dist v v n * C := by
  rw [dist,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc,← sub_le_iff_le_add',← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hF z) (abs_nonneg _)

/-- Any upper price for all iid response rules remains an upper bound,
up to the stated cost, after sampling from a full answer list. -/
theorem cost_bound (hw : ∀ u, 0 ≤ w u) (hm : mass w = 1)
    {δ ε C B : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 < M * δ^2)
    (he : ∀ i < M*n, D.walk i D.leak w ≤ ε) (hc : 0 ≤ C)
    {F : (Fin n → X × Y) → ℝ} (hF : ∀ z, |F z| ≤ C)
    (hB : ∀ p : X → Y → ℝ, (∀ x, Prob (p x)) →
       ∑ z, iid (recordLaw p) z * F z ≤ B) :
    ∑ z, D.word w z * F z ≤ B + n * (ε + Fintype.card Y * δ + δ) * C := by
  obtain ⟨s,hs,hg⟩ := D.slow_block hw hm hM n
  have hd := D.dist_avg hw hm hδ (fun i hi => he i (lt_of_lt_of_le hi hs)) hg
  rw [sq,mul_inv_cancel_right₀ hδ.ne'] at hd
  have comparison (v : Ω → ℝ) (hv : ∀ u, 0 ≤ v u) :
      (∑ z, D.word v z * F z) ≤ mass v * B + D.dist v v n * C :=
    (D.cost_le hF v).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hB _ (D.predict_prob hv)) (expect_nonneg fun _ _ => hv _)) _)
  have bound := D.walk_mono comparison s hw
  simp only [walk_sum,walk_mul,walk_word,walk_add,walk_mass,hm,one_mul] at bound
  exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right hd hc) _)

end Source
end Werner.Matching
