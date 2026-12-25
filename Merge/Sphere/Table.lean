module

public import Merge.Sphere.Rays
public import Merge.Sphere.Budget
public import Merge.PhaseSlice

@[expose] public section
/-! A joint measurement still depends affinely on one Bloch vector
when the other sites are frozen. Flipping a bit negates this vector.
The table can be unnormalized since the prior is uniform. -/

noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Sphere
open Lending (Mask toggle at_toggle away_toggle Vec pr pureVal pure_nn)
variable {n : ℕ}

private theorem aff_sum {ι : Type} [Fintype ι] (f : ι → V ℝ → ℝ) (h : ∀ i, Aff (f i)) :
    Aff (fun v => ∑ i, f i v) := by
  unfold Aff at h
  choose a b e using h
  refine ⟨∑ i, a i, ⟨∑ i, (b i).x,∑ i, (b i).y,∑ i, (b i).z⟩,fun v hv => ?_⟩
  simp only [e _ v hv,V.dot,sum_add_distrib,sum_mul]

def pick (b : Bool) (v : V ℝ) : V ℝ := if b then v else opp v

private theorem pick_true (v : V ℝ) : pick true v = v := rfl

private theorem pure_aff (M : Op n) (u : Fin n → Vec) (s : Fin n) (c : Layout) (b : Bool) :
    Aff (fun v => pureVal M (Function.update u s (ray c (pick b v)))) := by
  simp only [pureVal,Complex.re_sum]
  apply aff_sum
  intro i
  apply aff_sum
  intro j
  let m := M i j * ∏ k ∈ univ.erase s, pr (u k) (j k) (i k)
  have eq (v : V ℝ) : M i j *
      (∏ k, pr (Function.update u s (ray c (pick b v)) k) (j k) (i k)) =
      m * pr (ray c (pick b v)) (j s) (i s) := by
    rw [← prod_erase_mul _ _ (mem_univ s), Function.update_self, ← mul_assoc]
    unfold m
    congr 2
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  simp_rw [eq]
  cases b
  · exact (ray_aff m c _ _).opp
  · exact ray_aff m c _ _

abbrev Samples (n : ℕ) := Fin n → Seed
def atBit (z : Seed) (b : Bool) := ray z.1 (pick b (direction z.2))
def choice (f : Mask n) (z : Samples n) (s : Fin n) := atBit (z s) (f s)
def seen (z : Samples n) (s : Fin n) := ray (z s).1 (direction (z s).2)

def X (M : Op n) (f : Mask n) (z : Samples n) := pureVal M (choice f z)
def H (D : Op n) (z : Samples n) := pureVal D (seen z)
def term (M N D : Op n) (f g : Mask n) (z : Samples n) :=
  X M f z * X N g z * |H D z|

private theorem unchanged (f : Mask n) (z : Samples n) (s : Fin n) (c : Layout) (i : Index) :
    choice f (Function.update z s (c,i)) =
    Function.update (choice f z) s (ray c (pick (f s) (direction i))) := by
  funext j
  by_cases e : j=s
  · subst j; simp [choice, atBit]
  · simp [choice, Function.update_of_ne e]

private theorem flipped (f : Mask n) (z : Samples n) (s : Fin n) (c : Layout) (i : Index) :
    choice (toggle s f) (Function.update z s (c,i)) =
    Function.update (choice f z) s (ray c (pick (f s) (opp (direction i)))) := by
  funext j
  by_cases e : j=s
  · subst j; cases h : f s <;> simp [choice,atBit,at_toggle,pick,h]
  · simp [choice, Function.update_of_ne e, away_toggle e]

private theorem bob_update (z : Samples n) (s : Fin n) (c : Layout) (i : Index) :
    seen (Function.update z s (c,i)) = Function.update (seen z) s (ray c (direction i)) := by
  funext j
  by_cases e : j=s
  · subst j; simp [seen]
  · simp [seen,Function.update_of_ne e]

def table (M N D : Op n) (f g : Mask n) := ∑ z, term M N D f g z

private theorem average {C : Type} [Fintype C] (s : Fin n) (F : (Fin n → C × Index) → ℝ)
    (h : ∀ z c, (∑ i : Index, F (Function.update z s (c,i))) ≤ 0) : (∑ z, F z) ≤ 0 := by
  let e := Equiv.piSplitAt s (fun _ => C × Index)
  rw [← Equiv.sum_comp e.symm F,Fintype.sum_prod_type,sum_comm]
  apply sum_nonpos
  intro y _
  rw [Fintype.sum_prod_type]
  apply sum_nonpos
  intro c _
  let z := e.symm ((c,0),y)
  have eq (i : Index) : e.symm ((c,i),y) = Function.update z s (c,i) := by
    funext j
    by_cases t : j=s
    · subst j; simp [e,Equiv.piSplitAt_symm_apply]
    · simp [Function.update_of_ne t,z,e,Equiv.piSplitAt_symm_apply,t]
  simp only [eq]
  exact h z c

private def residual (v : Test) (M N D : Op n) (f g : Mask n) (s : Fin n) (z : Samples n) :=
  excess v (term M N D f g z) (term M N D (toggle s f) g z + term M N D f (toggle s g) z)

private theorem sliced (v : Test) (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (s : Fin n) (z : Samples n) (c : Layout) :
    (∑ i : Index, residual v M N D f g s (Function.update z s (c,i))) ≤ 0 := by
  have p := comparison v (pure_aff M (choice f z) s c (f s)) (pure_aff N (choice g z) s c (g s))
    (pure_aff D (seen z) s c true) (fun _ _ => pure_nn M hm _) (fun _ _ => pure_nn N hn _)
  simp only [changeCost,pick_true] at p
  simp only [residual,term,X,H,flipped,bob_update]
  simp only [unchanged]
  exact p

theorem table_loan (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef) :
    Loan (table M N D) := by
  intro f g s
  have u (v : Test) := average (C:=Layout) s (residual v M N D f g s) (sliced v M N D hm hn f g s)
  constructor
  · simpa only [table,residual,excess,sum_sub_distrib,← mul_sum,sum_add_distrib,sub_nonpos] using u .forward
  · simpa only [table,residual,excess,sum_sub_distrib,← mul_sum,sum_add_distrib,sub_nonpos] using u .reverse

theorem term_nn (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (z : Samples n) : 0 ≤ term M N D f g z :=
  mul_nonneg (mul_nonneg (pure_nn _ hm _) (pure_nn _ hn _)) (abs_nonneg _)

theorem table_margin (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef) (h : n ≤ 30) :
    1/400 * (∑ f, ∑ g, |amp f| * |amp g| * table M N D f g) ≤
      ∑ f, ∑ g, amp f * amp g * table M N D f g :=
  margin _ h (fun f g => sum_nonneg fun z _ => term_nn M N D hm hn f g z) (table_loan M N D hm hn)

end Werner.Merge.Sphere
