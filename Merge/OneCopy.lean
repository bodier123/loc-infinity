module

public import Merge.Balance

@[expose] public section
/-! All finite POVMs on both sides at one copy. The response below
uses one prior for all settings and one probability row per Alice POVM. -/
noncomputable section
open Finset
namespace Werner.Merge.Six
variable {A : Type} [Fintype A] (M : WordPOVM 1 A)

def mid (c : Cell) : A → Axis → ℝ := Classical.choose (offsets M c)

def adjust (i : A) (c : Cell) (k : Axis) := mid M c i k - center (M.effects i) c

theorem adjust_zero (i : A) (c : Cell) : ∑ k, adjust M i c k = 0 := by
  have e := (Classical.choose_spec (offsets M c)).2.1 i
  rw [show (∑ k, adjust M i c k) = (∑ k, mid M c i k) -
      ∑ _k : Axis, center (M.effects i) c from sum_sub_distrib _ _,mid,e]
  norm_num [Axis]

def row : ListFn Seed A := fun i =>
  ⟨fun z => signed frame M i z + adjust M i z.1 z.2.1,continuous_of_discreteTopology⟩

theorem row_nonneg (i : A) (z : Seed) : 0 ≤ row M i z := by
  obtain ⟨c,k,t⟩ := z
  have cap : |dev (M.effects i) c k| ≤ mid M c i k := (Classical.choose_spec (offsets M c)).1 i k
  have b := abs_le.mp cap
  change 0 ≤ response (kernel rays) (M.effects i) (c,k,t) + (mid M c i k - center (M.effects i) c)
  cases t
  · rw [(response_center _ _ _).2]; linarith
  · rw [(response_center _ _ _).1]; linarith

theorem row_sum (z : Seed) : ∑ i, row M i z = 1 := by
  have e : ∑ i, mid M z.1 i z.2.1 = 1 := (Classical.choose_spec (offsets M z.1)).2.2 z.2.1
  change (∑ i, (response (kernel rays) (M.effects i) z + (mid M z.1 i z.2.1 - center (M.effects i) z.1))) = 1
  rw [sum_add_distrib,sum_sub_distrib,e,center_sum,sub_self,add_zero]
  exact response_sum _ M frame.trace_kernel z

theorem test_pair (D : Op 1) (c : Cell) (k : Axis) :
    observable frame D (c,k,true) + observable frame D (c,k,false) =
    observable frame D (c,0,true) + observable frame D (c,0,false) := by
  change (evalC (projector rays) D (c,k,true)).re +
      (evalC (projector rays) D (c,k,false)).re =
      (evalC (projector rays) D (c,0,true)).re + (evalC (projector rays) D (c,0,false)).re
  simp only [eval_proj]
  exact pair_same D c k

theorem discrete_apply {Z : Type} [TopologicalSpace Z] [Fintype Z] (w : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : ∑ z, w z = 1) (f : C(Z,ℝ)) :
    (discrete w hw hn).E f = ∑ z, w z * f z := rfl

theorem frame_eval (f : C(Seed,ℝ)) : frame.μ.E f = ∑ z, atom z * f z :=
  discrete_apply atom (fun z => scale_nn z.1.1) atom_sum f

theorem value_eval {Z : Type} [TopologicalSpace Z] (m : Mean Z) (p h : ListFn Z A) :
    value m p h = m.E (∑ i, p i * h i) := rfl

theorem unchanged (i : A) (D : Op 1) :
    frame.μ.E ((row M i - signed frame M i) * observable frame D) = 0 := by
  have d (z : Seed) : (row M i - signed frame M i) z = adjust M i z.1 z.2.1 :=
    add_sub_cancel_left _ _
  rw [frame_eval,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro c _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,ContinuousMap.mul_apply,d,atom]
  have e (k : Axis) :
      scale c.1 * (adjust M i c k * observable frame D (c,k,true)) +
      scale c.1 * (adjust M i c k * observable frame D (c,k,false)) =
      scale c.1 * (adjust M i c k *
        (observable frame D (c,0,true)+observable frame D (c,0,false))) := by
    rw [← mul_add,← mul_add,test_pair]
  simp only [e,← mul_sum,← sum_mul,adjust_zero,zero_mul,mul_zero]

theorem row_value (h : ListFn Seed A) (ht : h ∈ tests frame A) :
    value frame.μ (row M) h = value frame.μ (signed frame M) h := by
  rw [value_eval,value_eval,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨D,hd⟩ := ht i (Set.mem_univ _)
  have e := unchanged M i D
  rw [hd,sub_mul,map_sub] at e
  exact sub_eq_zero.mp e

variable [Nonempty A]

theorem one_exact : Exact frame M := by
  exact ⟨Joint.of_le frame.μ (value frame.μ (row M)) (prob_le (row_nonneg M) (row_sum M)),row_value M⟩

/-- Unconditional Bell locality, with unrestricted questions and outcomes
as in Werner.AllMeasurementsLocal. -/
theorem one_copy : AllMeasurementsLocal 1 := all_of_exact frame fun L => one_exact L

end Werner.Merge.Six
