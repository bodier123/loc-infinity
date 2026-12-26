module

public import Werner.Alignment
public import Mathlib.Data.Nat.Choose.Cast

/-!
One fixed combination of the subset scores suffices for the actual state.
We keep orders one to three together in the signed expansion and estimate
the remaining orders by absolute values. No independence of the scores
on subsets of the same size is assumed.
-/

@[expose] public noncomputable section

open Finset
namespace Werner.Alignment.Fixed

variable {ι : Type} [DecidableEq ι]

/-- Total over all named subsets of one size. -/
def layer (s : Finset ι) (b : Finset ι → ℝ) (j : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard j, b t

omit [DecidableEq ι] in
theorem zero_layer (s : Finset ι) (b : Finset ι → ℝ) : layer s b 0 = b ∅ := by
  simp [layer]

theorem count (s : Finset ι) (b : Finset ι → ℝ) {k j : ℕ} (hk : k ≤ j) :
    (∑ t ∈ s.powersetCard j, layer t b k) =
      ((s.card - k).choose (j - k) : ℝ) * layer s b k := by
  unfold layer
  have h (t) (ht : t ∈ s.powersetCard j) :
      t.powersetCard k = (s.powersetCard k).filter (· ⊆ t) := by
    ext u
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    exact ⟨fun ⟨a, c⟩ => ⟨⟨a.trans (mem_powersetCard.mp ht).1, c⟩, a⟩,
      fun ⟨⟨_, c⟩, a⟩ => ⟨a, c⟩⟩
  calc
    _ = ∑ t ∈ s.powersetCard j, ∑ u ∈ s.powersetCard k,
          if u ⊆ t then b u else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [h t ht, sum_filter]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨hus, hu⟩ := mem_powersetCard.mp hu
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset _ _ _ hus (hu.trans_le hk), hu]

/-- Summing the Bernoulli averages does not require symmetrizing the experiment. -/
theorem layer_mix (s : Finset ι) (b : Finset ι → ℝ) (j : ℕ) :
    layer s (mix b) j =
      ∑ k ∈ range (j + 1), (1/8:ℝ)^k * (7/8:ℝ)^(j-k) *
        (((s.card - k).choose (j-k) : ℝ) * layer s b k) := by
  calc
    _ = ∑ t ∈ s.powersetCard j, ∑ k ∈ range (j + 1),
        (1/8:ℝ)^k * (7/8:ℝ)^(j-k) * layer t b k := by
      refine sum_congr rfl fun t ht => ?_
      rw [mix, sum_powerset, (mem_powersetCard.mp ht).2]
      refine sum_congr rfl fun k _ => ?_
      rw [layer, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [weight, (mem_powersetCard.mp ht).2, (mem_powersetCard.mp hu).2]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum, count s b (Nat.le_of_lt_succ (mem_range.mp hk))]

variable {b : Finset ι → ℝ}

omit [DecidableEq ι] in
theorem above (s : Finset ι) (h : Tests b) {j : ℕ} (hj : 0 < j) :
    layer s b j ≤ (1 + (1/8:ℝ)^j) * layer s (mix b) j := by
  unfold layer
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have eq := (mem_powersetCard.mp ht).2
  simpa only [eq] using h.upper t (card_pos.mp (eq.symm ▸ hj : 0 < t.card))

omit [DecidableEq ι] in
theorem below (s : Finset ι) (h : Tests b) {j : ℕ} (hj : 0 < j) :
    -layer s (mix b) j ≤ layer s b j := by
  unfold layer
  rw [← sum_neg_distrib]
  refine sum_le_sum fun t ht => ?_
  exact h.lower t (card_pos.mp (by rwa [(mem_powersetCard.mp ht).2]))

/-- Add enough to every term to make the individual contributions nonnegative.
The total amount added can be evaluated by the binomial theorem. -/
def credit (b : Finset ι → ℝ) (t : Finset ι) :=
  (-1/161:ℝ)^t.card * b t + (1/161:ℝ)^t.card * (6/5*b ∅)

theorem credit_nonneg (h : Tests b) (t : Finset ι) : 0 ≤ credit b t := by
  rw [credit, ← neg_le_iff_add_nonneg']
  have e : |b t| ≤ 6/5*b ∅ := by
    apply (subset_bound h t).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg h.ref_nonneg (show 0 ≤ (1/8:ℝ)^t.card by positivity)]
  have est := neg_le_abs ((-1/161:ℝ)^t.card * b t)
  rw [abs_mul, abs_pow, show |(-1/161:ℝ)| = 1/161 by norm_num] at est
  exact est.trans (mul_le_mul_of_nonneg_left e (by positivity))

omit [DecidableEq ι] in
theorem layer_credit (s : Finset ι) (b : Finset ι → ℝ) (j : ℕ) :
    layer s (credit b) j =
      (-1/161:ℝ)^j * layer s b j + (s.card.choose j : ℝ) * ((1/161:ℝ)^j * (6/5*b ∅)) := by
  rw [layer, layer, mul_sum, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [credit, (mem_powersetCard.mp ht).2]


/-- Only three inequalities on the first three layers are needed.
The positive remainder is at least 1/500 of the reference gap in these units. -/
theorem first_layers (s : Finset ι) (hs : s.card = 104) (h : Tests b) :
    (190402/100000:ℝ) * (6/5*b ∅) + b ∅/500 ≤
      ∑ j ∈ range 4, layer s (credit b) j := by
  have h1 := above s h (show 0 < 1 by decide)
  have h2 := below s h (show 0 < 2 by decide)
  have h3 := above s h (show 0 < 3 by decide)
  have a : Nat.choose 104 2 = 5356 := by decide +kernel
  have b3 : Nat.choose 104 3 = 182104 := by decide +kernel
  have c : Nat.choose 103 2 = 5253 := by decide +kernel
  simp only [layer_mix, hs, sum_range_succ, range_zero, sum_empty, layer_credit, zero_layer]
    at h1 h2 h3 ⊢
  norm_num [a, b3, c, Nat.choose_one_right] at h1 h2 h3 ⊢
  linarith only [h.ref_nonneg, h1, h2, h3]

theorem fixed_gap (s : Finset ι) (hs : s.card = 104) (h : Tests b) :
    b ∅ / 500 ≤ ∑ t ∈ s.powerset, (-1/161:ℝ)^t.card * b t := by
  have lower : (190402/100000:ℝ) * (6/5*b ∅) + b ∅/500 ≤ ∑ t ∈ s.powerset, credit b t := by
    rw [sum_powerset]
    apply (first_layers s hs h).trans
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun _ _ _ => sum_nonneg fun t _ => credit_nonneg h t
  have binom := sum_pow_mul_eq_add_pow (1/161:ℝ) 1 s
  simp only [one_pow, mul_one, hs] at binom
  simp only [credit, sum_add_distrib, ← sum_mul, binom] at lower
  have p : (1/161 + 1:ℝ)^104 ≤ 190402/100000 := by norm_num
  linarith only [lower, mul_le_mul_of_nonneg_right p
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6/5) h.ref_nonneg)]

end Werner.Alignment.Fixed

/-!
Sharp obstruction to pushing the two block inequalities further by themselves.
No claim of physical realization is made for the array below.
-/
namespace Werner.Alignment.Obstruction

def value : ℕ → ℝ
  | 0 => 1
  | 1 => 229/200
  | 2 => -1
  | 3 => 24/25
  | _ => 0

variable {ι : Type}

def array (s : Finset ι) : ℝ := value s.card

theorem zero_tail {j : ℕ} (hj : 4 ≤ j) : value j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

theorem cubic (s : Finset ι) (x : ℝ) (hs : 3 ≤ s.card) :
    (∑ t ∈ s.powerset, x^t.card * array t) =
      1 + s.card * (x * (229/200)) - (s.card.choose 2 : ℝ) * x^2 +
        (s.card.choose 3 : ℝ) * (x^3 * (24/25)) := by
  rw [show (∑ t ∈ s.powerset, x^t.card * array t) =
      ∑ k ∈ range (s.card + 1), (s.card.choose k : ℝ) * (x^k * value k) by
        simpa only [array, nsmul_eq_mul] using
          (sum_powerset_apply_card (x := s) (fun k => x^k * value k))]
  rw [← sum_subset (s₁ := range 4) (range_mono (by omega))
    (fun j _ h => by rw [zero_tail (by simpa using h), mul_zero, mul_zero])]
  norm_num [sum_range_succ, value]
  ring

theorem mix_formula (s : Finset ι) : mix array s =
    (7/8:ℝ)^s.card * ∑ t ∈ s.powerset, (1/7:ℝ)^t.card * array t := by
  rw [mix, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h := card_le_card (mem_powerset.mp ht)
  rw [weight, show (1/8:ℝ) = 7/8 * (1/7) by norm_num, mul_pow, mul_right_comm
    ((7/8:ℝ)^t.card), ← pow_add, Nat.add_sub_of_le h, mul_assoc]

theorem positive (s : Finset ι) (hs : 3 ≤ s.card) : 0 ≤ mix array s := by
  rw [mix_formula, cubic s _ hs]
  apply mul_nonneg (by positivity)
  have h3 : (s.card.choose 3 : ℝ) * 3 = s.card.choose 2 * ((s.card:ℝ) - 2) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq s.card 2)
    simpa [Nat.cast_sub (show 2 ≤ s.card by omega)] using e
  rw [Nat.cast_choose_two ℝ] at h3 ⊢
  have p : 0 ≤ (s.card:ℝ) := by positivity
  linarith only [h3, p, sq_nonneg (s.card:ℝ), mul_nonneg p (sq_nonneg ((s.card:ℝ)-13))]


theorem passes : Tests (array (ι := ι)) := by
  have small (s : Finset ι) (hs : s.Nonempty) :
      -mix array s ≤ array s ∧ array s ≤ (1 + (1/8:ℝ)^s.card) * mix array s := by
    by_cases hj : 4 ≤ s.card
    · have h := positive s (by omega)
      rw [array, zero_tail hj]
      exact ⟨neg_nonpos.mpr h, mul_nonneg (by positivity) h⟩
    have hp := card_pos.mpr hs
    rw [mix_formula, show (∑ t ∈ s.powerset, (1/7:ℝ)^t.card * array t) =
      ∑ k ∈ range (s.card + 1), (s.card.choose k : ℝ) * ((1/7:ℝ)^k * value k) by
        simpa only [array, nsmul_eq_mul] using
          (sum_powerset_apply_card (x := s) (fun k => (1/7:ℝ)^k * value k))]
    unfold array
    interval_cases s.card <;> norm_num [sum_range_succ, value, Nat.choose]
  exact ⟨by norm_num [array, value], fun s hs => (small s hs).1, fun s hs => (small s hs).2⟩

theorem fails (s : Finset ι) (hs : s.card = 105) :
    (∑ t ∈ s.powerset, (-1/161:ℝ)^t.card * array t) = -11959/23847320 := by
  have a : Nat.choose 105 2 = 5460 := by decide +kernel
  have b : Nat.choose 105 3 = 187460 := by decide +kernel
  rw [cubic s _ (by omega), hs]
  norm_num [a, b]

/-- A counterexample to the scalar implication alone. It need not be the
gap of any physical Bell experiment. -/
theorem obstruction_105 :
    ∃ b : Finset (Fin 105) → ℝ, Tests b ∧ b ∅ = 1 ∧
      (∑ t ∈ (univ : Finset (Fin 105)).powerset, (-1/161:ℝ)^t.card * b t) < 0 := by
  refine ⟨array, passes, by simp [array, value], ?_⟩
  rw [fails _ (by simp)]
  norm_num

end Werner.Alignment.Obstruction
