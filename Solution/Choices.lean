module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Bell test with rows and columns

Alice chooses a row and a question for Bob at the specified site in
that row. Her input determines a proposed answer to that question.
Bob can name a column and an answer, or report failure. A collision
requires the same site, question and answer. Failure is always recorded.

The two quantifier switches in `forced` are what allow even very
ill-conditioned local frames. Only Bob needs a small error probability.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Exclusion

abbrev AskA (R C Y Z : Type) := R → C × (Y → Z)
abbrev AskB (R C Y : Type) := R × (C → Y)
abbrev ReplyA (R Y : Type) := R × Y
abbrev ReplyB (C Z : Type) := Option (C × Z)

variable {R C Y Z : Type}

def collision (x : AskA R C Y Z) (y : AskB R C Y) (a : ReplyA R Y) (b : ReplyB C Z) : Prop :=
  a.1 = y.1 ∧ a.2 = y.2 (x a.1).1 ∧ b = some ((x a.1).1,(x a.1).2 a.2)

theorem forced (f : AskA R C Y Z → ReplyA R Y) (g : AskB R C Y → ReplyB C Z)
    (avoid : ∀ x y, ¬ collision x y (f x) (g y)) : ∃ y, g y = none := by
  classical
  let Seen (r : R) (c : C) (y : Y) (z : Z) :=
    ∃ x, f x = (r,y) ∧ (x r).1 = c ∧ (x r).2 y = z
  have row : ∃ r, ∀ c, ∃ y, ∀ z, Seen r c y z := by
    by_contra! h
    choose col hcol using h
    choose key hkey using hcol
    let x : AskA R C Y Z := fun r => (col r,key r)
    exact hkey (f x).1 (f x).2 ⟨x,rfl,rfl,rfl⟩
  obtain ⟨r,hr⟩ := row
  choose send hsend using hr
  refine ⟨(r,send),?_⟩
  cases e : g (r,send) with
  | none => rfl
  | some t =>
    obtain ⟨x,hx,ec,ez⟩ := hsend t.1 t.2
    exfalso
    apply avoid x (r,send)
    rw [hx,e]
    exact ⟨rfl,by simp [ec],by simp [ec,ez]⟩

variable [Fintype R] [Fintype C] [Fintype Y] [Fintype Z]

/-- An arbitrary finite mixture of complete deterministic tables. -/
def Mixture {X Y A B : Type} [DecidableEq A] [DecidableEq B]
    (P : X → Y → A → B → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (f : Ω → X → A) (g : Ω → Y → B),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x y a b,
      P x y a b = ∑ i, w i * (if a = f i x then if b = g i y then 1 else 0 else 0)

variable [DecidableEq R] [DecidableEq C] [DecidableEq Y] [DecidableEq Z]

omit [Fintype Z] in
theorem one_failure (P : AskA R C Y Z → AskB R C Y → ReplyA R Y → ReplyB C Z → ℝ)
    (loc : Mixture P) (zero : ∀ x y a b, collision x y a b → P x y a b = 0)
    (x₀ : AskA R C Y Z) :
    1 ≤ ∑ y, ∑ a, P x₀ y a none := by
  obtain ⟨Ω,_,w,f,g,hw,tot,hp⟩ := loc
  have avoid (i : Ω) (hi : 0 < w i) (x y) : ¬ collision x y (f i x) (g i y) := by
    intro hc
    have hh := hp x y (f i x) (g i y)
    rw [zero _ _ _ _ hc] at hh
    apply hi.not_ge
    rw [hh]
    refine le_trans ?_ (single_le_sum (f := fun j =>
      w j * (if f i x = f j x then if g i y = g j y then (1:ℝ) else 0 else 0))
      (fun j _ => mul_nonneg (hw j) (by split_ifs <;> norm_num)) (mem_univ i))
    simp
  have hf (y) : ∑ a, P x₀ y a none = ∑ i, if none = g i y then w i else 0 := by
    simp_rw [hp]
    rw [sum_comm]
    simp
  simp_rw [hf]
  rw [sum_comm,← tot]
  refine sum_le_sum fun i _ => ?_
  by_cases h : 0 < w i
  · obtain ⟨y,hy⟩ := forced (f i) (g i) (avoid i h)
    exact le_trans (by simp [hy]) (single_le_sum
      (f := fun t => if none = g i t then w i else 0)
      (fun _ _ => by split <;> simp [h.le]) (mem_univ y))
  · simp [show w i = 0 from le_antisymm (le_of_not_gt h) (hw i)]

/-- The cutoff for successful sites can be arbitrarily large. -/
theorem enough_columns (a b y : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : y*r < 1) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ n : ℕ, 0 < n ∧
      (a:ℝ) * y^n * ((q^b)⁻¹ * (q+r)^n) < 1 := by
  obtain ⟨q,hq,hq1,hq'⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ (y:ℝ) * (q+r) < 1 := by
    have hd : 0 < (y:ℝ)+1 := by positivity
    have hn : 0 < 1 - y*r := by linarith
    let q := (1-y*r) / (2*(y+1))
    have hp : 0 < q := div_pos hn (by positivity)
    refine ⟨q,hp,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) y) hr]
    · have e : q * (2*(y+1)) = 1-y*r := div_mul_cancel₀ _ (by positivity)
      nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (y:ℝ) * (q+r)) hq').const_mul ((a:ℝ) * (q^b)⁻¹)
  have hs := ht.eventually (gt_mem_nhds (by simp : (a:ℝ) * (q^b)⁻¹ * 0 < 1))
  obtain ⟨n,hn,hp⟩ := (hs.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨q,hq,hq1,n,hp,?_⟩
  exact lt_of_eq_of_lt (by rw [mul_pow]; ring) hn

end Werner.Exclusion
