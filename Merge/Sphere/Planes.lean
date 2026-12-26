module

public import Merge.Sphere.Rotations
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
/-! Reduction of arbitrary affine tests to the checked planes. -/

noncomputable section
open Finset
namespace Werner.Merge.Sphere

def line (a : ℝ) (d : V ℝ) (i : Index) := a + d.dot (node i)
def anchored (f : Index → ℝ) := (∃ a d, f = line a d) ∧ f 0 = 0

private theorem face_anchored (j k : Index) : anchored (face j k) ∧
    face j k j = 0 ∧ face j k k = 0 := by
  let d := ((node j).minus (node 0)).cross ((node k).minus (node 0))
  refine ⟨⟨⟨-d.dot (node 0),d,?_⟩,?_⟩,?_,?_⟩
  · funext i; change d.dot ((node i).minus (node 0)) = _
    simp only [line, V.dot, V.minus]; ring
  all_goals simp only [face,plane,V.dot,V.minus,V.cross]; ring

private theorem cramer (b c p q d : V ℝ) :
    (d.dot q)*((b.cross c).dot p) =
      (d.dot p)*((b.cross c).dot q) +
      (d.dot b)*((q.cross c).dot p) + (d.dot c)*((b.cross q).dot p) := by
  simp only [V.dot,V.cross]
  ring

private theorem on_face (v : Test) {j k : Index} (hj : 0 < j) (hk : j < k) {x y : V ℝ}
    (hx : Ball x) (hy : Ball y) {f : Index → ℝ} (hf : anchored f)
    (fj : f j = 0) (fk : f k = 0) :
    0 ≤ ∑ i, gap v x y i * |f i| := by
  obtain ⟨⟨a,d,rfl⟩,h0⟩ := hf
  have h (i) : d.dot ((node i).minus (node 0)) = line a d i := by
    simp only [line,V.dot,V.minus] at h0 ⊢
    linarith only [h0]
  obtain ⟨p,hp⟩ := nonzero_face hj hk
  have e (i) : line a d i * face j k p = line a d p * face j k i := by
    have v := cramer ((node j).minus (node 0)) ((node k).minus (node 0))
      ((node p).minus (node 0)) ((node i).minus (node 0)) d
    simp only [h,fj,fk,zero_mul,add_zero] at v
    exact v
  apply nonneg_of_mul_nonneg_left _ (abs_pos.mpr (mem_nz.mp hp))
  apply (mul_nonneg (mesh v hj hk hx hy) (abs_nonneg (line a d p))).trans_eq
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,mul_assoc,mul_comm |face j k i|, ← abs_mul,← abs_mul,e]

private theorem zeros (f : Index → ℝ) (min : ∀ g, anchored g → (nz g).Nonempty → ¬ nz g ⊂ nz f) :
    ∃ j k : Index, 0 < j ∧ j < k ∧ f j = 0 ∧ f k = 0 := by
  let s := univ.filter fun i : Index => 0 < i
  let z := s.filter fun i => f i = 0
  have many : 1 < z.card := by
    by_contra! a
    have card : 2 ≤ s.card := one_lt_card.mpr
      ⟨1,by simp [s],2,by simp [s],by decide⟩
    obtain ⟨u,zu,us,cu⟩ := exists_subsuperset_card_eq (filter_subset _ _) (by omega : z.card ≤ 2) card
    have pick : ∃ j k : Index, j < k ∧ u = {j,k} := by
      obtain ⟨j,k,ne,e⟩ := card_eq_two.mp cu
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact ⟨j,k,lt,e⟩
      · exact ⟨k,j,lt,by rw [e,pair_comm]⟩
    obtain ⟨j,k,lt,rfl⟩ := pick
    have hj := (mem_filter.mp (us (mem_insert_self _ _))).2
    obtain ⟨ok,fj,fk⟩ := face_anchored j k
    apply min _ ok (nonzero_face hj lt)
    constructor
    · intro i hi
      refine mem_nz.mpr fun e => ?_
      by_cases h : i = 0
      · exact mem_nz.mp hi (h.symm ▸ ok.2)
      have t := zu (show i ∈ z from mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,Fin.pos_of_ne_zero h⟩,e⟩)
      simp only [mem_insert,mem_singleton] at t
      apply mem_nz.mp hi
      rcases t with rfl|rfl <;> assumption
    intro sub
    have uz : ({j,k} : Finset Index) ⊆ z := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨us hi,?_⟩
      refine not_not.mp (fun b => ?_)
      apply mem_nz.mp (sub (mem_nz.mpr b))
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    exact (not_le_of_gt (by omega : z.card < ({j,k} : Finset Index).card)) (card_le_card uz)
  obtain ⟨j,p,k,q,h⟩ := one_lt_card.mp many
  obtain ⟨pj,fj⟩ := mem_filter.mp p
  obtain ⟨pk,fk⟩ := mem_filter.mp q
  rcases lt_or_gt_of_ne h with t|t
  · exact ⟨j,k,(mem_filter.mp pj).2,t,fj,fk⟩
  · exact ⟨k,j,(mem_filter.mp pk).2,t,fk,fj⟩

private theorem anchored_all (v : Test) {x y : V ℝ} (hx : Ball x) (hy : Ball y)
    (f : Index → ℝ) (hf : anchored f) : 0 ≤ ∑ i, gap v x y i * |f i| := by
  refine support_reduction _ anchored ?_ ?_ f hf
  · rintro _ _ ⟨⟨a,d,rfl⟩,p⟩ ⟨⟨b,e,rfl⟩,q⟩ u v
    refine ⟨⟨u*a-v*b,(d.scale u).minus (e.scale v),?_⟩,by simp [p,q]⟩
    funext i
    simp only [line,V.dot,V.scale,V.minus]; ring
  · intro g h _ m
    obtain ⟨j,k,p,q,t,u⟩ := zeros g m
    exact on_face v p q hx hy h t u

theorem plane_bound (v : Test) {x y : V ℝ} (hx : Ball x) (hy : Ball y) (a : ℝ) (d : V ℝ) :
    0 ≤ ∑ i, gap v x y i * |line a d i| := by
  have at_zero (b : ℝ) (i : Index) (p : line b d i = 0) :
      0 ≤ ∑ j, gap v x y j * |line b d j| := by
    have e (v j) : (move i v).dot (node (perm i j)) = v.dot (node j) := by
      rw [perm_node,move_dot]
    have h : anchored (line b (move i d)) := by
      refine ⟨⟨_,_,rfl⟩,?_⟩
      unfold line
      rw [← perm_self i, e]
      exact p
    have u := anchored_all v (move_ball hx i) (move_ball hy i) _ h
    rw [← Equiv.sum_comp (perm i)] at u
    simpa only [gap,line,e] using u
  let t := fun i => -d.dot (node i)
  by_cases h : ∃ i j, t i ≠ t j
  · obtain ⟨i,j,ne⟩ := h
    have k := Lending.Twelve.distinct_knots (gap v x y) t i j ne (fun l => by
      simpa only [t, sub_neg_eq_add,line] using at_zero (t l) l (by simp [line,t])) a
    simpa only [t,line,sub_neg_eq_add] using k
  push Not at h
  have slope : 0 ≤ ∑ i, gap v x y i := by
    let e : V ℝ := ⟨1,0,0⟩
    let w := fun i => -e.dot (node i)
    apply Lending.Twelve.knots_slope _ w 0 1
    · norm_num [w,e,node,V.real,point,coord,V.dot]
    · intro l
      have u := anchored_all v (move_ball hx l) (move_ball hy l) (line (w l) (move l e))
        ⟨⟨_,_,rfl⟩, by unfold line; rw [← perm_self l,perm_node,move_dot]; exact neg_add_cancel _⟩
      rw [← Equiv.sum_comp (perm l)] at u
      simpa only [gap,line,perm_node,move_dot,w,sub_neg_eq_add] using u
  have same (i) : line a d i = line a d 0 := by
    unfold line; rw [neg_injective (h i 0)]
  simp_rw [same,← sum_mul]
  exact mul_nonneg slope (abs_nonneg _)

end Werner.Merge.Sphere
