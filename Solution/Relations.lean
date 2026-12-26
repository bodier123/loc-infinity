module

public import Solution.Compact
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An obstruction for two signed responses

A redundant measurement gives linear relations among its answer weights.
We keep exactly these relations. Each pair of probability vectors can be
tested with a nonnegative score agreeing with one fixed score whenever
both vectors respect the relations.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Relations

variable {X Y : Type} [Fintype X] [Fintype Y]

def Honors (E : Set (X → ℝ)) (p : X → ℝ) : Prop :=
  ∀ r ∈ E, ∑ x, p x * r x = 0

def pay (h : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  ∑ x, ∑ y, h x y * (p x * q y)

def Agrees (E : Set (X → ℝ)) (F : Set (Y → ℝ)) (h k : X → Y → ℝ) : Prop :=
  ∀ p q, Honors E p → Honors F q → pay h p q = pay k p q

def Separates (E : Set (X → ℝ)) (F : Set (Y → ℝ)) (h : X → Y → ℝ) : Prop :=
  ∀ p ∈ stdSimplex ℝ X, ∀ q ∈ stdSimplex ℝ Y, Honors E p → Honors F q → pay h p q < 0

def Usable (E : Set (X → ℝ)) (F : Set (Y → ℝ)) (g : X → Y → ℝ) : Prop :=
  ∀ p q, (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) →
    ∃ k, Agrees E F g k ∧ (∀ x y, 0 ≤ k x y) ∧ pay k p q ≤ (∑ x, p x) * (∑ y, q y)

variable {E : Set (X → ℝ)} {F : Set (Y → ℝ)} {h : X → Y → ℝ}

private theorem alter_left (h : X → Y → ℝ) (r p : X → ℝ) (q : Y → ℝ) (a : ℝ) :
    pay (fun x y => h x y - a * r x) p q =
      pay h p q - a * (∑ x, p x * r x) * ∑ y, q y := by
  unfold pay
  rw [mul_sum _ _ a,sum_mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

private theorem alter_right (h : X → Y → ℝ) (r q : Y → ℝ) (p : X → ℝ) (a : ℝ) :
    pay (fun x y => h x y - a * r y) p q =
      pay h p q - (∑ x, p x) * (a * ∑ y, q y * r y) := by
  unfold pay
  rw [mul_sum _ _ a,sum_mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

private theorem correct (hs : Separates E F h) (p : stdSimplex ℝ X) (q : stdSimplex ℝ Y) :
    ∃ k, Agrees E F h k ∧ pay k p.val q.val < 0 := by
  by_cases hp : Honors E p.val
  · by_cases hq : Honors F q.val
    · exact ⟨h,fun _ _ _ _ => rfl,hs _ p.property _ q.property hp hq⟩
    unfold Honors at hq
    push Not at hq
    obtain ⟨r,hr,hn⟩ := hq
    let a := (pay h p.val q.val + 1) / (∑ y, q.val y * r y)
    refine ⟨fun x y => h x y - a * r y,?_,?_⟩
    · intro u v _ hv
      rw [alter_right,hv r hr,mul_zero,mul_zero,sub_zero]
    · rw [alter_right,p.property.2,one_mul,show a * (∑ y, q.val y * r y) =
        pay h p.val q.val + 1 from div_mul_cancel₀ _ hn]
      linarith
  unfold Honors at hp
  push Not at hp
  obtain ⟨r,hr,hn⟩ := hp
  let a := (pay h p.val q.val + 1) / (∑ x, p.val x * r x)
  refine ⟨fun x y => h x y - a * r x,?_,?_⟩
  · intro u v hu _
    rw [alter_left,hu r hr,mul_zero,zero_mul,sub_zero]
  · rw [alter_left,q.property.2,mul_one,show a * (∑ x, p.val x * r x) =
      pay h p.val q.val + 1 from div_mul_cancel₀ _ hn]
    linarith

def raised (a : ℝ) (h : X → Y → ℝ) := fun x y => 1 + a * h x y

theorem pay_raised (a : ℝ) (h : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    pay (raised a h) p q = (∑ x, p x) * (∑ y, q y) + a * pay h p q := by
  simp only [pay,raised,add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,← sum_mul]

private theorem uniform (hs : Separates E F h) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ stdSimplex ℝ X, ∀ q ∈ stdSimplex ℝ Y,
      ∃ k, Agrees E F (raised a h) k ∧ (∀ x y, 0 ≤ k x y) ∧ pay k p q ≤ 1 := by
  classical
  let T := stdSimplex ℝ X × stdSimplex ℝ Y
  choose k hk hneg using (fun i : T => correct hs i.1 i.2)
  let V (i : T) : Set T := {j | pay (k i) j.1.val j.2.val < 0}
  have ho (i : T) : IsOpen (V i) := by
    apply isOpen_lt _ continuous_const
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (((continuous_apply x).comp
        (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply y).comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨s,hcover⟩ := (isCompact_univ (X:=T)).elim_finite_subcover V ho
    (fun j _ => Set.mem_iUnion.mpr ⟨j,hneg j⟩)
  obtain ⟨C,hC⟩ := Set.Finite.exists_le (Set.finite_range (fun i : ↥s × X × Y =>
    -k i.1.val i.2.1 i.2.2))
  let a := (max 1 C)⁻¹
  have ha : 0 < a := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨a,ha,fun p hp q hq => ?_⟩
  let j : T := (⟨p,hp⟩,⟨q,hq⟩)
  obtain ⟨i,hi,he⟩ : ∃ i ∈ s, pay (k i) p q < 0 := by
    simpa only [Set.mem_iUnion,exists_prop,V,Set.mem_ofPred_eq,j] using hcover (Set.mem_univ j)
  refine ⟨raised a (k i),?_,?_,?_⟩
  · intro u v hu hv
    rw [pay_raised,pay_raised,hk i _ _ hu hv]
  · intro x y
    have hb : -k i x y ≤ max 1 C :=
      (hC _ (Set.mem_range_self (f:=fun i : ↥s × X × Y =>
        -k i.1.val i.2.1 i.2.2) (⟨i,hi⟩,x,y))).trans (le_max_right _ _)
    have m : a * max 1 C = 1 := inv_mul_cancel₀
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    unfold raised
    linarith only [mul_le_mul_of_nonneg_left hb ha.le,m]
  · rw [pay_raised,hp.2,hq.2,one_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le he.le)

private theorem renorm (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h : 0 < ∑ i, p i) :
    (fun x => p x / ∑ i, p i) ∈ stdSimplex ℝ X := by
  refine ⟨fun x => div_nonneg (hp x) h.le,?_⟩
  rw [← sum_div,div_self h.ne']

theorem usable [Nonempty X] [Nonempty Y] (hs : Separates E F h) : ∃ a : ℝ, 0 < a ∧ Usable E F (raised a h) := by
  obtain ⟨a,ha,hk⟩ := uniform hs
  refine ⟨a,ha,?_⟩
  intro p q hp hq
  by_cases e : (∑ x, p x) * (∑ y, q y) = 0
  · have hprod (x : X) (y : Y) : p x * q y = 0 := by
      rw [sum_mul_sum] at e
      have nn (x) (y) := mul_nonneg (hp x) (hq y)
      have m := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
        nn i j)).mp e x (mem_univ x)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn x j)).mp m y (mem_univ y)
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y⟩ := ‹Nonempty Y›
    classical
    obtain ⟨k,he,hk,_⟩ := hk _ (show (fun i => if i=x then (1:ℝ) else 0) ∈
      stdSimplex ℝ X from ⟨fun i => by dsimp; split <;> norm_num,by simp⟩) _
      (show (fun i => if i=y then (1:ℝ) else 0) ∈ stdSimplex ℝ Y from ⟨fun i => by dsimp; split <;> norm_num,by simp⟩)
    exact ⟨k,he,hk,by simp only [pay,hprod,mul_zero,sum_const_zero,e,le_refl]⟩
  have hpn : 0 < ∑ x, p x := lt_of_le_of_ne (sum_nonneg fun i _ => hp i)
    (left_ne_zero_of_mul e).symm
  have hqn : 0 < ∑ y, q y := lt_of_le_of_ne (sum_nonneg fun i _ => hq i)
    (right_ne_zero_of_mul e).symm
  obtain ⟨k,he,hk,hb⟩ := hk _ (renorm p hp hpn) _ (renorm q hq hqn)
  refine ⟨k,he,hk,?_⟩
  simp only [pay,div_mul_div_comm] at hb
  simp only [← mul_div_assoc,← sum_div] at hb
  exact (div_le_one (mul_pos hpn hqn)).mp hb

end Werner.Relations
