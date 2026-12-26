module

public import Solution.Repetition.Overlap

/-!
# Independent repetition of local behavior tables
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators NNReal
namespace Werner.Repetition

variable {X Y A B I : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {N : ℕ}

def copies (P : QIT.Bell.Behavior X Y A B) (N : ℕ) : Repeated X Y A B N where
  prob a b x y := ∏ j, P.prob (a j) (b j) (x j) (y j)
  prob_mem_stdSimplex x y := by
    constructor
    · intro z
      exact zero_le
    change (∑ z : Word N A × Word N B, ∏ j, P.prob (z.1 j) (z.2 j) (x j) (y j)) = 1
    have e : (∏ j, ∑ a, ∑ b, P.prob a b (x j) (y j)) = 1 := by simp [P.sum_prob]
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.prod_sum] using e

theorem copies_real (P : QIT.Bell.Behavior X Y A B) (N : ℕ) :
    (copies P N).realTable = iid P.realTable N := by
  ext ⟨a,b,x,y⟩
  simp only [QIT.Bell.Behavior.realTable,copies,iid,NNReal.coe_prod]

theorem overlap_self [Nonempty X] [Nonempty Y] (P : QIT.Bell.Behavior X Y A B) (N : ℕ) :
    overlap P (copies P N) = 1 := by
  simp only [overlap,copies_real,min_self,product_mass,norm,prod_const_one,
    expect_const univ_nonempty]

variable [DecidableEq A] [DecidableEq B]

def parallel (d : I → Table X Y A B) (u : Word N I) :
    Table (Word N X) (Word N Y) (Word N A) (Word N B) :=
  (fun x j => (d (u j)).1 (x j),fun y j => (d (u j)).2 (y j))

theorem parallel_real (d : I → Table X Y A B) (u : Word N I) (a : Word N A) (b : Word N B)
    (x : Word N X) (y : Word N Y) :
    (QIT.Bell.deterministicBehavior (parallel d u)).realTable (a,b,x,y) =
      ∏ j, (QIT.Bell.deterministicBehavior (d (u j))).realTable (a j,b j,x j,y j) := by
  by_cases e : (parallel d u).1 x = a ∧ (parallel d u).2 y = b
  · obtain ⟨rfl,rfl⟩ := e
    simp [QIT.Bell.Behavior.realTable,QIT.Bell.deterministicBehavior,parallel]
  · have h : ∃ j, ¬ ((d (u j)).1 (x j) = a j ∧ (d (u j)).2 (y j) = b j) := by
      by_contra! h
      exact e ⟨funext fun j => (h j).1,funext fun j => (h j).2⟩
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j)]
    · simp [QIT.Bell.Behavior.realTable,QIT.Bell.deterministicBehavior,e]
    · simp [QIT.Bell.Behavior.realTable,QIT.Bell.deterministicBehavior,hj]

theorem local_copies {P : QIT.Bell.Behavior X Y A B} (h : QIT.Bell.IsLocal P) (N : ℕ) :
    QIT.Bell.IsLocal (copies P N) := by
  obtain ⟨I,hI,w,d,hw,hn,hp⟩ := h
  refine ⟨Word N I,inferInstance,fun u => ∏ j, w (u j),parallel d,
    fun _ => prod_nonneg fun _ _ => hw _,?_,?_⟩
  · rw [← Fintype.prod_sum (fun (_ : Fin N) i => w i)]
    simp only [hn, prod_const_one]
  rw [copies_real,hp]
  ext ⟨a,b,x,y⟩
  simp only [iid,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,parallel_real,
    Fintype.prod_sum,prod_mul_distrib]

theorem slow_iff [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (P : QIT.Bell.Behavior X Y A B) : Slow P ↔ QIT.Bell.IsLocal P := by
  refine ⟨local_of_slow,fun h r hr hr1 n => ⟨n,le_rfl,copies P n,local_copies h _,?_⟩⟩
  rw [overlap_self]
  exact pow_le_one₀ hr.le hr1.le

end Werner.Repetition
