module

public import Solution.Matching.Wick
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moments of a weighted sum of squared Gaussian coordinates

The moment bound uses only the largest weight and the sum of the weights.
Both bounds will be independent of the alphabet of hidden labels.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

def rising (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (d + m) * rising d m

theorem rising_pos {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 < rising d n := by
  induction n with
  | zero => simp [rising]
  | succ n ih => rw [rising]; positivity

namespace Quad

variable {G K J : Type} [Fintype G] [Fintype K] [Fintype J] [DecidableEq K]
  {r : ℕ} (Q : Quad r G)

def quad (c : K → ℝ) (u : K → G) :=
  ∑ i, c i * Complex.normSq (Q.draw u i)

private def monomial (c : K → ℝ) (a : J → K) (u : K → G) :=
  ∏ j, (c (a j) * Complex.normSq (Q.draw u (a j)))

private theorem prod_radial (f : K → ℕ) (hf : ∀ i, f i ≤ r) :
    (∑ u : K → G, Q.density u * ∏ i, Complex.normSq (Q.draw u i) ^ f i) =
      ∏ i, ((f i).factorial : ℝ) := by
  simp only [density,draw,← prod_mul_distrib,
    ← Fintype.prod_sum (fun i g => Q.p g * Complex.normSq (Q.z g) ^ f i)]
  exact prod_congr rfl fun i _ => Q.radial _ (hf i)

omit [DecidableEq K] in
theorem quad_nonneg {c : K → ℝ} (hc : ∀ i, 0 ≤ c i) (u : K → G) :
    0 ≤ Q.quad c u :=
  sum_nonneg fun i _ => mul_nonneg (hc i) (Complex.normSq_nonneg _)

private theorem grouped (c : K → ℝ) (a : J → K) (u : K → G) :
    Q.monomial c a u = (∏ j, c (a j)) *
      ∏ i, Complex.normSq (Q.draw u i) ^ Fintype.card {j // a j = i} := by
  rw [monomial,prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_fiberwise a (fun j => Complex.normSq (Q.draw u (a j)))]
  refine prod_congr rfl fun i _ => ?_
  have h (j : {j // a j = i}) : a j.val = i := j.property
  simp only [h,prod_const,card_univ]

private theorem radial_step (f : K → ℕ) (hf : ∀ i, f i < r) (i : K) :
    (∑ u : K → G, Q.density u * (Complex.normSq (Q.draw u i) *
      ∏ j, Complex.normSq (Q.draw u j)^f j)) =
      ((f i:ℝ)+1) * ∑ u : K → G, Q.density u *
        ∏ j, Complex.normSq (Q.draw u j)^f j := by
  let f' (j : K) := if i = j then f j + 1 else f j
  have h' (j) : f' j ≤ r := by
    unfold f'
    split
    · exact hf j
    · exact (hf j).le
  have e (u : K → G) : (∏ j, Complex.normSq (Q.draw u j) ^ f' j) =
        Complex.normSq (Q.draw u i) * ∏ j, Complex.normSq (Q.draw u j) ^ f j := by
    have term (j : K) : Complex.normSq (Q.draw u j) ^ f' j =
        (if i = j then Complex.normSq (Q.draw u j) else 1) *
          Complex.normSq (Q.draw u j) ^ f j := by
      unfold f'
      split <;> simp [pow_succ']
    simp only [term,prod_mul_distrib,Fintype.prod_ite_eq]
  simp only [← e,Q.prod_radial f' h',Q.prod_radial f (fun j => (hf j).le)]
  have term (j : K) : ((f' j).factorial:ℝ) =
      (if i = j then (f j:ℝ)+1 else 1) * (f j).factorial := by
    unfold f'
    split <;> simp [Nat.factorial_succ]
  simp only [term,prod_mul_distrib,Fintype.prod_ite_eq]

private theorem extra (c : K → ℝ) (a : J → K) (hj : Fintype.card J < r) (i : K) :
    (∑ u : K → G, Q.density u * ((c i * Complex.normSq (Q.draw u i)) *
        Q.monomial c a u)) =
      (c i * ((Fintype.card {j // a j = i}:ℝ)+1)) *
        ∑ u, Q.density u * Q.monomial c a u := by
  let f (j : K) := Fintype.card {l // a l = j}
  have hf (i) : f i < r := lt_of_le_of_lt (Fintype.card_subtype_le _) hj
  have eq := congrArg (fun z => (c i * ∏ j, c (a j)) * z) (Q.radial_step f hf i)
  refine Eq.trans ?_ (eq.trans ?_)
  · simp only [grouped,mul_sum,f]
    exact sum_congr rfl fun u _ => by ring
  · simp only [grouped,mul_sum,f]
    exact sum_congr rfl fun u _ => by ring

private theorem times_monomial (c : K → ℝ) (a : J → K) (hj : Fintype.card J < r) :
    (∑ u : K → G, Q.density u * (Q.quad c u * Q.monomial c a u)) =
      ((∑ i, c i) + ∑ j, c (a j)) * ∑ u, Q.density u * Q.monomial c a u := by
  conv_lhs => simp only [quad,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [Q.extra c a hj]
  have sums : (∑ i, c i * ((Fintype.card {j // a j = i}:ℝ)+1)) =
      (∑ i, c i) + ∑ j, c (a j) := by
    rw [← Fintype.sum_fiberwise a (fun j => c (a j))]
    simp only [mul_add,sum_add_distrib,mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have e (j : {j // a j = i}) : a j.val = i := j.property
    simp only [e,sum_const,nsmul_eq_mul,card_univ,mul_comm]
  rw [← sums,sum_mul]

private theorem moment_step {n : ℕ} (hn : n < r) {c : K → ℝ}
    (hc : ∀ i, 0 ≤ c i) {d M : ℝ} (hM : ∀ i, c i ≤ M) (hd : ∑ i, c i ≤ d * M) :
    (∑ u, Q.density u * (Q.quad c u)^(n+1)) ≤
      (d+n)*M * ∑ u, Q.density u * (Q.quad c u)^n := by
  have exp (u : K → G) : Q.quad c u ^ n = ∑ a : Fin n → K, Q.monomial c a u := by
    simpa only [prod_const,card_univ,Fintype.card_fin,quad,monomial] using
      Fintype.prod_sum (fun _ : Fin n => fun i => c i * Complex.normSq (Q.draw u i))
  simp only [pow_succ' _ n,exp,mul_sum]
  rw [sum_comm,sum_comm (f:=fun u a => (d+n)*M * (Q.density u * Q.monomial c a u))]
  refine sum_le_sum fun a _ => ?_
  rw [Q.times_monomial c a (by simpa using hn),← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun u _ =>
    mul_nonneg (Q.density_nonneg u) (prod_nonneg fun _ _ =>
      mul_nonneg (hc _) (Complex.normSq_nonneg _)))
  rw [add_mul]
  refine add_le_add hd ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun j => c (a j)) M (fun _ _ => hM _)

/-- Weighted square-moment estimate, independent of the number of terms. -/
theorem quad_moment {c : K → ℝ} (hc : ∀ i, 0 ≤ c i) {d M : ℝ} (hd : 0 < d)
    (hm : 0 ≤ M) (hM : ∀ i, c i ≤ M) (ht : ∑ i, c i ≤ d * M)
    (n : ℕ) (hn : n ≤ r) :
    (∑ u, Q.density u * (Q.quad c u)^n) ≤ rising d n * M ^ n := by
  induction n with
  | zero => simp [rising,Q.density_total]
  | succ n ih =>
    refine (Q.moment_step hn hc hM ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (by positivity)).trans_eq ?_
    rw [rising,pow_succ]
    ring

end Quad
end Werner.Matching
