module

public import Merge.Orbit

@[expose] public section
/-! A nonnegative response is obtained by changing only the three
pair midpoints for each outcome. The half-differences stay fixed. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Six

def center (M : Op 1) (c : Cell) : ℝ :=
  (26*M.trace.re - 27/2 * (scoreAt M (c,0,true)+scoreAt M (c,0,false)))/181

def dev (M : Op 1) (c : Cell) (k : Axis) : ℝ :=
  27/362 * (scoreAt M (c,k,false) - scoreAt M (c,k,true))

theorem response_center (M : Op 1) (c : Cell) (k : Axis) :
    response (kernel rays) M (c,k,true) = center M c + dev M c k ∧
    response (kernel rays) M (c,k,false) = center M c - dev M c k := by
  rw [signed_formula,signed_formula,center,dev,← pair_same M c k]
  constructor <;> ring

theorem norm_three (v : Axis → ℝ) (L : ℝ) (zero : ∑ k, v k = 0)
    (cap : ∀ k, |v k| ≤ L) : ∑ k, |v k| ≤ 2*L := by
  have a := abs_le.mp (cap 0)
  have b := abs_le.mp (cap 1)
  have c := abs_le.mp (cap 2)
  rw [Fin.sum_univ_three] at zero ⊢
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem row_room (M : Op 1) (hM : M.PosSemidef) (c : Cell) :
    (∑ k, |dev M c k|) ≤ 3 * center M c := by
  have zero : ∑ k, dev M c k = 0 := by
    simp only [dev,← mul_sum,sum_sub_distrib]
    have e := balanced M c
    rw [sum_sub_distrib,sub_eq_zero] at e
    rw [e,sub_self,mul_zero]
  have cap (k : Axis) : |dev M c k| ≤ 27/362*M.trace.re := by
    apply abs_le.mpr
    have hp := positive M hM (c,k,true)
    have hn := positive M hM (c,k,false)
    have sum := pair_le M hM c k
    unfold dev
    constructor <;> linarith
  apply (norm_three _ _ zero cap).trans
  unfold center
  linarith [pair_le M hM c 0,positive M hM (c,0,true),positive M hM (c,0,false)]

variable {A : Type} [Fintype A]
theorem column_room (M : WordPOVM 1 A) (c : Cell) (k : Axis) :
    ∑ i, |dev (M.effects i) c k| < 1 := by
  have total (t : Bool) : ∑ i, scoreAt (M.effects i) (c,k,t) = 1 := by
    simp only [scoreAt,← eval_proj]
    exact response_sum (projector rays) M frame.unit (c,k,t)
  have e (i : A) : |dev (M.effects i) c k| ≤
      27/362*(scoreAt (M.effects i) (c,k,true)+scoreAt (M.effects i) (c,k,false)) := by
    have hp := positive _ (M.pos i) (c,k,true)
    have hn := positive _ (M.pos i) (c,k,false)
    unfold dev
    apply abs_le.mpr
    constructor <;> linarith
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) fun i _ => e i)
  rw [← mul_sum,sum_add_distrib,total,total]
  norm_num

theorem center_sum (M : WordPOVM 1 A) (c : Cell) : ∑ i, center (M.effects i) c = 1 := by
  have p := response_sum (kernel rays) M frame.trace_kernel (c,0,true)
  have q := response_sum (kernel rays) M frame.trace_kernel (c,0,false)
  simp_rw [fun i => (response_center (M.effects i) c 0).1,sum_add_distrib] at p
  simp_rw [fun i => (response_center (M.effects i) c 0).2,sum_sub_distrib] at q
  linarith

theorem dev_sum (M : WordPOVM 1 A) (c : Cell) (k : Axis) : ∑ i, dev (M.effects i) c k = 0 := by
  have p := response_sum (kernel rays) M frame.trace_kernel (c,k,true)
  simp_rw [fun i => (response_center (M.effects i) c k).1,sum_add_distrib] at p
  linarith [center_sum M c]

/-- Fill a rectangular array with lower bounds, prescribed row sums,
and unit column sums. All column slack is strictly positive here. -/
theorem fill (m : A → ℝ) (v : A → Axis → ℝ)
    (hm : ∑ i, m i = 1)
    (row : ∀ i, ∑ k, |v i k| ≤ 3*m i)
    (col : ∀ k, ∑ i, |v i k| < 1) :
    ∃ b : A → Axis → ℝ, (∀ i k, |v i k| ≤ b i k) ∧
      (∀ i, ∑ k, b i k = 3*m i) ∧ (∀ k, ∑ i, b i k = 1) := by
  let r i := 3*m i - ∑ k, |v i k|
  let s k := 1 - ∑ i, |v i k|
  let T := ∑ k, s k
  have st (k : Axis) : 0 < s k := sub_pos.mpr (col k)
  have pos : 0 < T := sum_pos (fun k _ => st k) univ_nonempty
  have sums : ∑ i, r i = T := by
    simp only [r,T,s,sum_sub_distrib,← mul_sum,hm]
    rw [sum_comm]
    norm_num [Axis]
  refine ⟨fun i k => |v i k| + r i*s k/T,?_,?_,?_⟩
  · intro i k
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr (row i)) (st k).le) pos.le)
  · intro i
    rw [sum_add_distrib,← sum_div,← mul_sum,show (∑ k, s k) = T from rfl,
        mul_div_cancel_right₀ _ pos.ne']
    unfold r
    ring
  · intro k
    rw [sum_add_distrib,← sum_div,← sum_mul,sums,mul_comm T,mul_div_cancel_right₀ _ pos.ne']
    unfold s
    ring

theorem offsets (M : WordPOVM 1 A) (c : Cell) :
    ∃ b : A → Axis → ℝ, (∀ i k, |dev (M.effects i) c k| ≤ b i k) ∧
      (∀ i, ∑ k, b i k = 3*center (M.effects i) c) ∧ (∀ k, ∑ i, b i k = 1) :=
  fill _ _ (center_sum M c) (fun i => row_room _ (M.pos i) c) (column_room M c)

end Werner.Merge.Six
