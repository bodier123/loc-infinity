module

public import Werner.Alignment

@[expose] public section
/-! The actual finite difference of the order profile (2).
The signs are imposed only after summing each order. -/
noncomputable section
open Finset
namespace Werner.Alignment

/-- If a j is the average score of a named j-site change, this is A_k. -/
def accumulated (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (k.choose j : ℝ) * a j

theorem increment (a : ℕ → ℝ) (k : ℕ) :
    (k+1:ℝ) * (accumulated a (k+1) - accumulated a k) =
    accumulated (fun j => (j:ℝ)*a j) (k+1) := by
  have prev : accumulated a k = ∑ j ∈ range (k+1+1), (k.choose j : ℝ)*a j := by
    rw [sum_range_succ,Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero]; rfl
  rw [prev,accumulated,accumulated,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k+1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj'] at h
  push_cast at h
  linear_combination -(a j) * h

theorem by_card {d : ℕ} (a : ℕ → ℝ) (h : a 0 = 0) :
    (∑ T ∈ (univ : Finset (Fin d)).powerset.erase ∅, a T.card) = accumulated a d := by
  have p := sum_erase_add ((univ : Finset (Fin d)).powerset)
    (fun T => a T.card) (show ∅ ∈ (univ : Finset (Fin d)).powerset by simp)
  rw [sum_powerset_apply_card a] at p
  simpa [h,nsmul_eq_mul,accumulated] using p

theorem increment_bound (a : ℕ → ℝ) (k : ℕ) (h : a 0 = 0)
    {g : ℝ} (hg : 0 < g) (mass : g ≤ accumulated a (k+1))
    (caps : ∀ j, 1 ≤ j → j ≤ k+1 → 0 ≤ a j ∧ a j ≤ (5/724:ℝ)^j * (6/5*g)) :
    accumulated a (k+1) - accumulated a k < accumulated a (k+1)/50 := by
  let s := (univ : Finset (Fin (k+1)))
  have hs : s.card = k+1 := by simp [s]
  have bounds (T) (hT : T ∈ s.powerset.erase ∅) :
      0 ≤ a T.card ∧ a T.card ≤ (5/724:ℝ)^T.card * (6/5*g) := by
    exact caps T.card (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1))
      ((card_le_card (mem_powerset.mp (mem_erase.mp hT).2)).trans_eq hs)
  have e := two_percent s (fun T => a T.card) univ_nonempty
    (fun T hT => (bounds T hT).1) hg ((by_card a h).symm ▸ mass)
    (fun T hT => (bounds T hT).2)
  rw [hs, by_card a h, by_card (fun j => (j:ℝ)*a j) (by simp), ← increment] at e
  push_cast at e
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith only [e]

variable {n : ℕ}

/-- Uniformly activate k out of n positions. -/
def sampled (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  (∑ S ∈ powersetCard k univ, f S) / n.choose k

/-- Exact sampling ratio, including k = 0 and k = n. -/
theorem sample_expansion (f : Finset (Fin n) → ℝ) {k : ℕ} (hk : k ≤ n) :
    sampled (fun S => ∑ T ∈ S.powerset, f T) k = accumulated (sampled f) k := by
  have e (S : Finset (Fin n)) (hS : S ∈ powersetCard k univ) :
      (∑ T ∈ S.powerset, f T) = ∑ j ∈ range (k+1), ∑ T ∈ powersetCard j univ,
        if T ⊆ S then f T else 0 := by
    rw [sum_powerset, (mem_powersetCard.mp hS).2]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter]
    congr 1
    ext T
    simp [and_comm]
  unfold accumulated sampled
  rw [sum_congr rfl e, sum_comm, sum_div]
  apply sum_congr rfl
  intro j hj
  have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_comm,sum_div,sum_div,mul_sum]
  apply sum_congr rfl
  intro T hT
  obtain ⟨ht,card⟩ := mem_powersetCard.mp hT
  rw [← sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset T _ k ht
    (card.trans_le hjk),card,card_univ,Fintype.card_fin]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n:=n) hjk)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  have a : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
  have b : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (hjk.trans hk)
  field_simp
  linear_combination -(f T) * h

end Werner.Alignment
