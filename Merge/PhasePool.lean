module

public import Merge.PhaseSlice

@[expose] public section
/-! Pass from a conditional six-phase inequality to the complete
nonnegative table indexed by the two masks. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending
variable {n : ℕ}

def mass (z : Seeds n) := ∏ i, weight (z i)
theorem mass_nn (z : Seeds n) : 0 ≤ mass z := prod_nonneg fun _ _ => weight_nn _
theorem mass_sum (n : ℕ) : ∑ z : Seeds n, mass z = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin n) z => weight z)]
  simp [weight_sum]

theorem conditional_sum {C : ℝ} (s : Fin n) (a b : Seeds n → ℝ)
    (h : ∀ z c, (∑ p, a (Function.update z s (c,p))) ≤
      C * ∑ p, b (Function.update z s (c,p))) :
    (∑ z, mass z * a z) ≤ C * ∑ z, mass z * b z := by
  let e := Equiv.piSplitAt s (fun _ => SiteSeed)
  rw [← Equiv.sum_comp e.symm (fun z => mass z * a z),
    ← Equiv.sum_comp e.symm (fun z => mass z * b z),Fintype.sum_prod_type,
    Fintype.sum_prod_type (fun x => mass (e.symm x) * b (e.symm x)),
    sum_comm,sum_comm (f:=fun x y => mass (e.symm (x,y)) * b (e.symm (x,y))),mul_sum]
  apply sum_le_sum
  intro y _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun x => mass (e.symm (x,y)) * b (e.symm (x,y))),
    mul_sum]
  apply sum_le_sum
  intro c _
  let z := e.symm ((c,(0,true)),y)
  let r := sceneWeight c/6 * ∏ j ∈ univ.erase s, weight (z j)
  have eq (p : Hex) : e.symm ((c,p),y) = Function.update z s (c,p) := by
    funext j
    by_cases t : j=s
    · subst j; simp [e,Equiv.piSplitAt_symm_apply]
    · simp [Function.update_of_ne t,z,e,Equiv.piSplitAt_symm_apply,t]
  have eqm (p : Hex) : mass (Function.update z s (c,p)) = r := by
    unfold mass r
    rw [← mul_prod_erase _ _ (mem_univ s),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [eq,eqm,← mul_sum]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h z c) (eqm (0,true) ▸ mass_nn _)

def table (M N D : Op n) (f g : Mask n) :=
  ∑ z, mass z * integrand M N D f g z

theorem table_nn (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) : 0 ≤ table M N D f g :=
  sum_nonneg fun z _ => mul_nonneg (mass_nn z)
    (mul_nonneg (mul_nonneg (pure_nn _ hm _) (pure_nn _ hn _)) (abs_nonneg _))

theorem table_symm (M N D : Op n) (f g : Mask n) :
    table M N D f g = table N M D g f := by
  unfold table integrand
  exact sum_congr rfl fun z _ => by rw [mul_comm (X M f z)]

theorem table_loan (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (s : Fin n) (hf : f s = true) :
    table M N D f g ≤ 15 * table M N D (toggle s f) g :=
  conditional_sum s _ _ fun z => slice_loan M N D hm hn f g z s hf

theorem table_bound (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (budget : 30*n ≤ 161) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * table M N D f g := by
  apply parity_bound _ (table_nn M N D hm hn) (table_loan M N D hm hn) _ budget
  intro f g i e
  rw [table_symm,table_symm M N D f (toggle i g)]
  exact table_loan _ _ _ hn hm _ _ _ e

end Werner.Merge.Lending
