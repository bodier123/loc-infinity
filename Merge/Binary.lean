module

public import Merge.Affinity
public import Merge.Rows

@[expose] public section
/-! A finite test on N binary results. Even if an answer is chosen after
seeing every hidden input, the majorant for acceptance is independent of
that answer. Only one one-block list is needed. -/
noncomputable section
open Finset
namespace Werner.Merge
namespace Binary

def coin (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x
def weight (a b : ℝ) (v : Bool) := if v then b else a

variable {n : ℕ} {p q : ℝ}

def mass (x : Fin n → ℝ) (v : Fin n → Bool) := ∏ i, coin (x i) (v i)
def bet (a b : ℝ) (v : Fin n → Bool) := ∏ i, weight a b (v i)
def accept (a b : ℝ) (x : Fin n → ℝ) :=
  ∑ v : Fin n → Bool, if 1 ≤ bet a b v then mass x v else 0
def target (p a b : ℝ) (n : ℕ) := accept a b (fun _ : Fin n => p)

theorem mass_pos {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (v : Fin n → Bool) : 0 ≤ mass x v := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hx i).1
  · exact sub_nonneg.mpr (hx i).2

theorem bet_pos (o : Odds p q) (v : Fin n → Bool) : 0 < bet o.a o.b v := by
  apply prod_pos
  intro i _
  unfold weight
  split
  · exact o.a_pos.trans_le o.ordered
  · exact o.a_pos

theorem mass_sum (x : Fin n → ℝ) : ∑ v, mass x v = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i b => coin (x i) b)]
  simp [coin, Fintype.sum_bool]

theorem fail_le (o : Odds p q) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    1 - target p o.a o.b n ≤ affinity p q ^ n := by
  let x := fun _ : Fin n => p
  have t : ∑ v, mass x v / bet o.a o.b v = ((1-p)/o.a+p/o.b)^n := by
    simp only [mass,bet,← prod_div_distrib]
    rw [← Fintype.prod_sum (fun i b => coin (x i) b / weight o.a o.b b)]
    simp [coin,weight,Fintype.sum_bool,x,add_comm]
  have h : 1 - target p o.a o.b n ≤ ∑ v, mass x v / bet o.a o.b v := by
    change 1 - accept o.a o.b x ≤ _
    unfold accept
    conv_lhs => lhs; rw [← mass_sum x]
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro v _
    have hv := mass_pos (x:=x) (fun _ => hp) v
    split
    · rw [sub_self]; exact div_nonneg hv (bet_pos o v).le
    next h =>
      rw [sub_zero,le_div_iff₀ (bet_pos o v)]
      exact mul_le_of_le_one_right hv (not_le.mp h).le
  rw [t] at h
  apply h.trans
  have nn : 0 ≤ (1-p)/o.a + p/o.b :=
    add_nonneg (div_nonneg (sub_nonneg.mpr hp.2) o.a_pos.le)
      (div_nonneg hp.1 (o.a_pos.trans_le o.ordered).le)
  exact pow_le_pow_left₀ nn o.truth n

theorem pass_bounds (o : Odds p q) {x m : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, x i ≤ m i) :
    0 ≤ accept o.a o.b x ∧
      accept o.a o.b x ≤ ∏ i, ((1-m i)*o.a+m i*o.b) := by
  have t : (∑ v, mass x v * bet o.a o.b v) = ∏ i, ((1-x i)*o.a+x i*o.b) := by
    simp only [mass,bet,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => coin (x i) b * weight o.a o.b b)]
    simp [coin,weight,Fintype.sum_bool,add_comm]
  constructor
  · apply sum_nonneg
    intro v _
    split
    · exact mass_pos hx v
    · exact le_rfl
  apply le_trans (b:=∑ v, mass x v * bet o.a o.b v)
  · apply sum_le_sum
    intro v _
    split
    next h => exact le_mul_of_one_le_right (mass_pos hx v) h
    next => exact mul_nonneg (mass_pos hx v) (bet_pos o v).le
  rw [t]
  apply prod_le_prod
  · intro i _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hx i).2) o.a_pos.le)
      (mul_nonneg (hx i).1 (o.a_pos.trans_le o.ordered).le)
  intro i _
  linarith only [mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr o.ordered)]

variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
def upper (h : ListFn Ω A) (a b : ℝ) : C(Ω,ℝ) :=
  a • (1 - Swap.top h) + b • Swap.top h

def responseN (h : ListFn Ω A) (a b : ℝ) (v : Fin n → A) (z : Fin n → Ω) :=
  accept a b (fun i => h (v i) (z i))

def majorant (h : ListFn Ω A) (a b : ℝ) (z : Fin n → Ω) :=
  ∏ i, upper h a b (z i)

theorem word_bounds (o : Odds p q) (h : ListFn Ω A)
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1) (v : Fin n → A) (z : Fin n → Ω) :
    0 ≤ responseN h o.a o.b v z ∧ responseN h o.a o.b v z ≤ majorant h o.a o.b z := by
  have t := pass_bounds o (x:=fun i => h (v i) (z i)) (m:=fun i => Swap.top h (z i))
    (fun i => he _ _) (fun i => le_top h _ _)
  simpa only [majorant,upper,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sub_apply,ContinuousMap.one_apply,mul_comm,responseN] using t

theorem upper_mean (μ : Mean Ω) (h : ListFn Ω A) (o : Odds p (ceiling μ h))
    (hq : ceiling μ h ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    μ.E (upper h o.a o.b) ^ n ≤ affinity p (ceiling μ h) ^ n := by
  have e : μ.E (upper h o.a o.b) = (1-ceiling μ h)*o.a + ceiling μ h*o.b := by
    simp only [upper,map_add,map_smul,map_sub,μ.norm,smul_eq_mul,ceiling]
    ring
  rw [e]
  apply pow_le_pow_left₀ _ o.hidden
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) o.a_pos.le)
    (mul_nonneg hq.1 (o.a_pos.trans_le o.ordered).le)

end Binary
end Werner.Merge
