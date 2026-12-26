module

public import Mathlib.Tactic.LinearCombination
public import Werner.Arithmetic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! From integer certificates to the *real* coefficients of the one-site transfer. -/

noncomputable section
namespace Werner

def tau : ℝ := 3/625
def delta : ℝ := 1-(1-tau)*(181/189)
def fee : ℝ := 4 / 10^11
def factor : ℝ := (189/181)/(1-tau)
def reserve (l : ℕ) : ℝ :=
  tau+(1-tau)*(4/7)*(1-1/(7*((l:ℝ)+1)))^6
def Fr.val (x : Fr) : ℝ := (x.num : ℝ) / x.den
def rate (i : ℕ) : ℝ := (ratio i).val

theorem factor_pos : 0 < factor := by norm_num [factor,tau]
theorem delta_pos : 0 < delta := by norm_num [delta,tau]
theorem fee_pos : 0 < fee := by norm_num [fee]
@[simp] theorem rate_zero : rate 0 = 0 := by simp [rate,ratio,start,Fr.val]

structure Spec (r : Row) : Prop where
  large : 22 ≤ r.ell
  sc : (0 : ℝ) < r.scale
  first : (r.u : ℝ) = reserve r.ell * r.scale
  second : (r.v : ℝ) = fee * r.scale
  third : (r.c : ℝ) = (reserve r.ell - delta + fee) * r.scale

theorem row_spec (i : ℕ) : Spec (row i) := by
  unfold row
  split_ifs <;> constructor <;>
    norm_num [firstPhase, early, middle, penultimate, late, reserve, fee, delta, tau]

structure Move (a b : ℝ) (l : ℕ) : Prop where
  large : 22 ≤ l
  nonneg : 0 ≤ a
  inc : a < b
  safe : b < 1/3
  room : (l:ℝ)*(b-a) ≤ 1-b
  balance : (b-a)*reserve l = b*delta+(1-b)*fee

private theorem raw {i : ℕ} {r : Row} {x : Fr} (h : test i r x = true) :
    0 < r.c ∧ r.c*x.num < (step r x).num ∧
    3*(step r x).num < (step r x).den ∧
    (1+r.ell)*(step r x).num ≤ (step r x).den+r.ell*(r.c*x.num) ∧
    (i+1)*(r.c*x.num) ≤ i*(step r x).num ∧
    3*copies (i+1)*(step r x).num < (i+1)*(step r x).den := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem den_pos (n : ℕ) (hn : n ≤ 231) : 0 < (ratio n).den := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Nat.mul_pos (raw (checked (i:=n) hn)).1 (ih (by omega))

private theorem transfer {i : ℕ} {r : Row} {x : Fr} (sp : Spec r) (hx : 0 < x.den)
    (h : test i r x = true) :
    Move x.val (step r x).val r.ell ∧
    ((i:ℝ)+1)*x.val ≤ (i:ℝ)*(step r x).val ∧
    3*(copies (i+1):ℝ)*(step r x).val < (i:ℝ)+1 := by
  obtain ⟨hc,h1,h2,h3,h4,h5⟩ := raw h
  have hC : (0:ℝ) < r.c := by exact_mod_cast hc
  have hX : (0:ℝ) < x.den := by exact_mod_cast hx
  have hD : (0:ℝ) < (step r x).den := by
    change (0:ℝ) < (↑(r.c*x.den) : ℝ)
    exact_mod_cast Nat.mul_pos hc hx
  have ha : x.val * (step r x).den = (r.c:ℝ)*x.num := by
    simp only [Fr.val,step,Nat.cast_mul]
    field_simp
  have hb : (step r x).val * (step r x).den = ((step r x).num:ℝ) :=
    div_mul_cancel₀ _ hD.ne'
  refine ⟨⟨sp.large,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold Fr.val; positivity
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [ha,hb]; exact_mod_cast h1
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ)<3)]
    apply lt_of_mul_lt_mul_right _ hD.le
    rw [mul_comm _ (3:ℝ), mul_assoc, hb, one_mul]
    exact_mod_cast h2
  · apply le_of_mul_le_mul_right _ hD
    rw [mul_assoc,sub_mul,ha,hb,sub_mul,one_mul,hb]
    have h' : (1+(r.ell:ℝ))*(step r x).num ≤
        (step r x).den+(r.ell:ℝ)*(r.c*x.num) := by exact_mod_cast h3
    linarith
  · have balance : (step r x).val * (r.c:ℝ) = r.u * x.val + (r.v:ℝ) := by
      apply mul_right_cancel₀ hX.ne'
      rw [mul_assoc,← Nat.cast_mul]
      change (step r x).val * (step r x).den = _
      rw [hb]
      simp only [step,Nat.cast_add,Nat.cast_mul,Fr.val]
      field_simp
    rw [sp.first,sp.second,sp.third] at balance
    apply mul_right_cancel₀ sp.sc.ne'
    linear_combination balance
  · apply le_of_mul_le_mul_right _ hD
    rw [mul_assoc,mul_assoc (i:ℝ),ha,hb]
    exact_mod_cast h4
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [mul_assoc _ (step r x).val,hb]
    exact_mod_cast h5

theorem transfer_at {i : ℕ} (hi : i < 231) :
    Move (rate i) (rate (i+1)) (row (i+1)).ell ∧
    ((i:ℝ)+1)*rate i ≤ (i:ℝ)*rate (i+1) ∧
    3*(copies (i+1):ℝ)*rate (i+1) < (i:ℝ)+1 :=
  transfer (row_spec _) (den_pos i hi.le) (checked hi)

theorem rate_safe {n : ℕ} (hn : n ≤ 231) : rate n < 1/3 := by
  cases n with
  | zero => rw [rate_zero]; norm_num
  | succ n => exact (transfer_at hn).1.safe

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by unfold rate Fr.val; positivity

end Werner
