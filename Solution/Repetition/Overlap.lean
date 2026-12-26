module

public import Solution.Repetition.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# A subexponential overlap criterion for Bell locality

Only uniform independent questions are needed. Both answer words may be
chosen with full knowledge of the local question word. The local mixture
can vary with the length and even with the rate in the lower bound.
-/

@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators
namespace Werner.Repetition

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

abbrev Repeated (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (N : ℕ) :=
  QIT.Bell.Behavior (Word N X) (Word N Y) (Word N A) (Word N B)

def overlap (P : QIT.Bell.Behavior X Y A B) {N : ℕ} (L : Repeated X Y A B N) : ℝ :=
  𝔼 x, 𝔼 y, ∑ a, ∑ b, min (iid P.realTable N (a,b,x,y)) (L.realTable (a,b,x,y))

theorem split (P : QIT.Bell.Behavior X Y A B) {N : ℕ} (L : Repeated X Y A B N)
    (f : Behavior X Y A B) (t : ℝ) :
    overlap P L ≤ payoff (iid P.realTable N) (fun z => 1 - gate f t N z) +
      payoff L.realTable (gate f t N) := by
  unfold overlap payoff
  simp only [← expect_add_distrib,← sum_add_distrib]
  refine expect_le_expect fun x _ => expect_le_expect fun y _ => sum_le_sum fun a _ =>
    sum_le_sum fun b _ => ?_
  simp only [gate,hit]
  split_ifs
  · simp only [sub_self,mul_zero,zero_add,mul_one]
    exact min_le_right _ _
  · simp only [sub_zero,mul_one,mul_zero,add_zero]
    exact min_le_left _ _

variable [DecidableEq A] [DecidableEq B]

def Slow (P : QIT.Bell.Behavior X Y A B) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ n₀ : ℕ, ∃ (N : ℕ), n₀ ≤ N ∧
    ∃ L : Repeated X Y A B N, QIT.Bell.IsLocal L ∧ r^N ≤ overlap P L

def Exponential (P : QIT.Bell.Behavior X Y A B) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (N : ℕ) (L : Repeated X Y A B N),
    QIT.Bell.IsLocal L → overlap P L ≤ 2*r^N

theorem Exponential.not_slow {P : QIT.Bell.Behavior X Y A B} (h : Exponential P) : ¬ Slow P := by
  obtain ⟨r,hr,hr1,h⟩ := h
  obtain ⟨q,hq,hq1⟩ := exists_between hr1
  have hq0 := hr.trans hq
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr.le hq0.le) ((div_lt_one hq0).mpr hq)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  intro slow
  obtain ⟨N,hN,L,hL,hv⟩ := slow q hq0 hq1 n
  have hi : (r/q)^N < 1/2 := hn N hN
  rw [div_pow,div_lt_iff₀ (by positivity)] at hi
  linarith [hv.trans (h N L hL)]

variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem exponential_of_nonlocal {P : QIT.Bell.Behavior X Y A B} (h : ¬ QIT.Bell.IsLocal P) :
    Exponential P := by
  obtain ⟨f,v,hf,hv,hd⟩ := separating h
  obtain ⟨t,ht,ht'⟩ := exists_between hv
  obtain ⟨r,hr,hr1,hc⟩ := threshold f hf ht hd
  obtain ⟨q,hq,hq1,hp⟩ := low_tail (nonneg P) (norm P) f ht'
  refine ⟨max q r,lt_max_of_lt_left hq,max_lt hq1 hr1,fun N L hL => ?_⟩
  have hl : payoff L.realTable (gate f t N) ≤ r^N :=
    payoff_local hL fun d => hc N d.1 d.2
  have h1 := pow_le_pow_left₀ hq.le (le_max_left q r) N
  have h2 := pow_le_pow_left₀ hr.le (le_max_right q r) N
  rw [two_mul]
  exact (split P L f t).trans (add_le_add ((hp N).trans h1) (hl.trans h2))

theorem local_of_slow {P : QIT.Bell.Behavior X Y A B} (h : Slow P) :
    QIT.Bell.IsLocal P := by
  by_contra no
  exact (exponential_of_nonlocal no).not_slow h

end Werner.Repetition
