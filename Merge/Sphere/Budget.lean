module

public import Merge.Charges
public import Mathlib.Tactic.FinCases

/-! The loss from one mismatch can also be charged to configurations
with two mismatches. There is enough slack to
retain a uniform part of the absolute mass through thirty copies.
All coefficients are shared except the first forward charge. -/

@[expose] public noncomputable section
open Finset
namespace Werner.Merge.Sphere
open Lending (Mask toggle at_toggle away_toggle)
variable {n : ℕ}

def coeff (b : Bool) : ℝ := if b then -1/181 else 182/181
def amp (f : Mask n) := ∏ i, coeff (f i)
def mismatch (f g : Mask n) := univ.filter fun i => f i ≠ g i
def radius (f g : Mask n) := (mismatch f g).card

private def first (n : ℕ) : ℝ := if n=30 then 122/125 else 1003/1000

private def eqPay (n k : ℕ) : ℝ :=
  if k % 2 = 0 then (if k=0 then first n else 67/200) * (31/910)
  else if k=1 then -67/(200*365) else 0

private def nePay (n k : ℕ) : ℝ :=
  if k % 2 = 0 then (if k=2 then 67/200 else 0)
  else if k=1 then -first n else -67/200

private theorem budget (k : ℕ) (hk : k ≤ n) (hn : n ≤ 30) :
    (n-k:ℝ)*eqPay n k + k*nePay n k ≤ (-1:ℝ)^k - 1/400 := by
  have a : (n:ℝ) ≤ 30 := by exact_mod_cast hn
  by_cases z : k = 0
  · subst k
    by_cases h : n=30
    · subst n; norm_num [eqPay,nePay,first]
    have b : (n:ℝ) ≤ 29 := by exact_mod_cast (show n ≤ 29 by omega)
    norm_num [eqPay,nePay,first,h]
    linarith only [b]
  by_cases o : k = 1
  · subst k
    by_cases h : n=30
    · subst n; norm_num [eqPay,nePay,first]
    have b : (1:ℝ) ≤ n := by exact_mod_cast hk
    norm_num [eqPay,nePay,first,h]
    linarith only [b]
  by_cases t : k = 2
  · subst k
    norm_num [eqPay,nePay]
    linarith only [a]
  have b : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  rcases Nat.even_or_odd k with e|e
  · rw [e.neg_one_pow]
    simp only [eqPay,nePay,Nat.even_iff.mp e,ite_true,ite_eq_right z,ite_eq_right t]
    linarith only [a,b]
  · rw [e.neg_one_pow]
    simp only [eqPay,nePay,ite_eq_right (show k % 2 ≠ 0 from by simp [Nat.odd_iff.mp e]),ite_eq_right o]
    linarith only [b]

private theorem pay (n : ℕ) {a b : ℝ} (up : 910*b ≤ 31*a) (down : a ≤ 365*b)
    (k : ℕ) : 0 ≤ eqPay n k * a + nePay n (k+1) * b := by
  by_cases z : k = 0
  · subst k
    by_cases h : n=30 <;> norm_num [eqPay,nePay,first,h] <;> linarith only [up]
  by_cases o : k = 1
  · subst k; norm_num [eqPay,nePay]; linarith only [down]
  by_cases e : k % 2 = 0
  · simp only [eqPay,nePay,e,ite_true,ite_eq_right z,ite_eq_right (show (k+1)%2 ≠ 0 by omega),
      ite_eq_right (show k+1 ≠ 1 by omega)]
    linarith only [up]
  · simp [eqPay,nePay,e,o,show (k+1)%2 = 0 by omega,show k+1 ≠ 2 by omega]

private theorem core (n : ℕ) (t : Bool) {a b c d : ℝ} (_pa : 0 ≤ a) (pd : 0 ≤ d)
    (fa : 5*(b+c) ≤ 31*a) (fd : 5*(b+c) ≤ 31*d)
    (ra : a ≤ 2*(b+c)) (rd : d ≤ 2*(b+c)) (k : ℕ) :
    0 ≤ eqPay n k * (|coeff t| * |coeff t| * a + |coeff (!t)| * |coeff (!t)| * d) +
      nePay n (k+1) * (|coeff (!t)| * |coeff t| * b + |coeff t| * |coeff (!t)| * c) := by
  apply pay n
  all_goals cases t <;> norm_num [coeff,abs_div] <;> linarith

theorem twice (i : Fin n) (f : Mask n) : toggle i (toggle i f) = f := by
  funext j
  by_cases h : j=i
  · subst j; rw [at_toggle,at_toggle,Bool.not_not]
  · rw [away_toggle h,away_toggle h]

private theorem diff_left (f g : Mask n) (i : Fin n) (h : f i = g i) :
    radius (toggle i f) g = radius f g + 1 := by
  have e : mismatch (toggle i f) g = insert i (mismatch f g) := by
    ext j
    by_cases p : j=i
    · subst j
      cases u : g i <;> simp [mismatch,at_toggle,h,u]
    · simp [mismatch,away_toggle p,p]
  rw [radius,e,card_insert_of_notMem (by simp [mismatch,h])]
  rfl

private theorem diff_swap (f g : Mask n) : radius f g = radius g f := by
  simp [radius,mismatch, ne_comm]

private theorem diff_both (f g : Mask n) (i : Fin n) :
    radius (toggle i f) (toggle i g) = radius f g := by
  unfold radius
  congr 1
  ext j
  by_cases e : j=i
  · subst j; simp [mismatch,at_toggle]
  · simp [mismatch,away_toggle e]

variable (T : Mask n → Mask n → ℝ)
private def size (f g : Mask n) := |amp f| * |amp g| * T f g
private def bill (i : Fin n) (f g : Mask n) :=
  (if f i = g i then eqPay n (radius f g) else nePay n (radius f g))*size T f g

def Loan : Prop := ∀ f g i,
  5 * (T (toggle i f) g + T f (toggle i g)) ≤ 31 * T f g ∧
  T f g ≤ 2 * (T (toggle i f) g + T f (toggle i g))

private theorem clear (pos : ∀ f g, 0 ≤ T f g) (L : Loan T) (i : Fin n) (f g : Mask n)
    (h : f i = g i) :
    0 ≤ bill T i f g + bill T i (toggle i f) g + bill T i f (toggle i g) +
      bill T i (toggle i f) (toggle i g) := by
  have fd := L (toggle i f) (toggle i g) i
  simp only [twice,add_comm (T f (toggle i g)) (T (toggle i f) g)] at fd
  let w (a : Mask n) := ∏ j ∈ univ.erase i, |coeff (a j)|
  have nn (a) : 0 ≤ w a := prod_nonneg fun _ _ => abs_nonneg _
  have e (a : Mask n) : |amp a| = |coeff (a i)| * w a := by
    rw [amp,abs_prod,← mul_prod_erase _ _ (mem_univ i)]
  have t (a : Mask n) : w (toggle i a) = w a :=
    prod_congr rfl fun j hj => by rw [away_toggle (mem_erase.mp hj).1]
  have b := core n (g i) (pos f g) (pos (toggle i f) (toggle i g))
    (L f g i).1 fd.1 (L f g i).2 fd.2 (radius f g)
  have ne : (!g i) ≠ g i := by cases g i <;> decide
  have u : radius f (toggle i g) = radius f g + 1 := by
    rw [diff_swap,diff_left g f i h.symm,diff_swap g f]
  simp only [bill, diff_left f g i h,u,diff_both,at_toggle,h,ite_true,
    ite_eq_right ne,ite_eq_right (Ne.symm ne),size,e,t]
  apply (mul_nonneg (mul_nonneg (nn f) (nn g)) b).trans_eq
  ring

private theorem four (pos : ∀ f g, 0 ≤ T f g) (L : Loan T) (i : Fin n) (f g : Mask n) :
    0 ≤ bill T i f g + bill T i (toggle i f) g + bill T i f (toggle i g) +
      bill T i (toggle i f) (toggle i g) := by
  by_cases h : f i = g i
  · exact clear T pos L i f g h
  have e : toggle i f i = g i := by
    rw [at_toggle]
    cases a : f i <;> cases b : g i <;> simp [a,b] at h ⊢
  have u := clear T pos L i (toggle i f) g e
  rw [twice] at u
  linarith only [u]

private theorem paid (pos : ∀ f g, 0 ≤ T f g) (L : Loan T) (i : Fin n) :
    0 ≤ ∑ f, ∑ g, bill T i f g := by
  have h := sum_nonneg (s:=univ) fun f _ => sum_nonneg (s:=univ) fun g _ => four T pos L i f g
  simp only [sum_add_distrib,Equiv.sum_comp (toggle i) (bill T i _)] at h
  rw [Equiv.sum_comp (toggle i) (fun f => ∑ g, bill T i f g)] at h
  linarith only [h]

private theorem signs (f g : Mask n) :
    amp f * amp g * T f g = (-1:ℝ)^radius f g * size T f g := by
  have e (i) : coeff (f i) * coeff (g i) =
      (if f i ≠ g i then -1 else 1) * (|coeff (f i)| * |coeff (g i)|) := by
    cases f i <;> cases g i <;> norm_num [coeff,abs_div]
  have v := prod_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,← prod_filter,
    prod_const,← abs_prod,← abs_prod] at v
  rw [size,← mul_assoc]
  exact congrArg (· * T f g) v

theorem margin (hn : n ≤ 30) (pos : ∀ f g, 0 ≤ T f g) (L : Loan T) :
    1/400 * (∑ f, ∑ g, |amp f| * |amp g| * T f g) ≤
      ∑ f, ∑ g, amp f * amp g * T f g := by
  apply sub_nonneg.mp
  simp only [mul_sum,← sum_sub_distrib]
  have h := sum_nonneg (s:=univ) fun i _ => paid T pos L i
  rw [sum_comm] at h
  apply h.trans
  apply sum_le_sum
  intro f _
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  have e (i) : bill T i f g = (eqPay n (radius f g) +
      if f i ≠ g i then nePay n (radius f g) - eqPay n (radius f g) else 0)*size T f g := by
    unfold bill; split_ifs <;> first | ring1 | contradiction
  have a : radius f g ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  simp only [e,← sum_mul,sum_add_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,signs]
  have p : 0 ≤ size T f g := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pos _ _)
  change ((n:ℝ)*eqPay n (radius f g) + (radius f g:ℝ) * _) * _ ≤
    (-1:ℝ)^radius f g * size T f g - 1/400 * size T f g
  rw [← sub_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (budget _ a hn) p)
  exact le_of_eq (by ring)

theorem parity (hn : n ≤ 30) (pos : ∀ f g, 0 ≤ T f g) (L : Loan T) :
    0 ≤ ∑ f, ∑ g, amp f * amp g * T f g :=
  (mul_nonneg (by norm_num) (sum_nonneg fun f _ => sum_nonneg fun g _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pos f g))).trans (margin T hn pos L)

end Werner.Merge.Sphere
