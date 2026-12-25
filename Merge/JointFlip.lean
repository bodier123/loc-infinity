import Merge.Lending
import Merge.JointFlip.Phases
import Merge.JointFlip.Parity

/-! Apply the twelve-phase inequality to genuine measurement tables.
A quarter turn of every coordinate on one side of the cut is a
permutation of the existing noise. No atoms are added to the prior. -/

noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending.JointFlip
variable {n : ℕ}

private def spinNoise (a : Cut) : Equiv.Perm Six.Noise :=
  Equiv.piCongrRight (β₁:=fun _ : Letter => Fin 4) (β₂:=fun _ : Letter => Fin 4)
    (fun j => if cut a j then Equiv.refl _ else Equiv.addRight 1)

private def spin : Equiv.Perm Scene :=
  Equiv.sumCongr
    (show Equiv.Perm (Cut × Six.Noise) from
      ⟨fun p => (p.1,spinNoise p.1 p.2), fun p => (p.1,(spinNoise p.1).symm p.2),
        by intro p; simp, by intro p; simp⟩)
    (Equiv.refl _)

private theorem spin_flat (a r z) : flat a (spinNoise a r) z = flat a r (Complex.I*z) := by
  funext j
  change Six.ph ((if cut a j then Equiv.refl _ else Equiv.addRight (1:Fin 4)) (r j)) *
    ((1+Complex.I)/4) * (if cut a j then 1 else z) = _
  unfold flat
  split <;> simp [Six.ph_next]
  ring

private theorem spin_w (c : Scene) (z : ℂ) : w (spin c) z = w c (Complex.I*z) := by
  rcases c with ⟨a,r⟩|p
  · exact spin_flat _ _ _
  · rfl

private theorem spin_u (c : Scene) (z : ℂ) : u (spin c) z = u c (Complex.I*z) := by
  rcases c with ⟨a,r⟩|p
  · change flat a (spinNoise a r) (-z) = flat a r (-(Complex.I*z))
    rw [spin_flat,mul_neg]
  · rfl

private def shift (i : Fin n) : Equiv.Perm (Seeds n) :=
  Equiv.piCongrRight (β₁:=fun _ : Fin n => SiteSeed) (β₂:=fun _ : Fin n => SiteSeed)
    (fun j => if j=i then spin.prodCongr (Equiv.refl _) else Equiv.refl _)

private theorem same (i : Fin n) (z : Seeds n) : mass (shift i z) = mass z := by
  apply prod_congr rfl
  intro j _
  change weight ((if j=i then spin.prodCongr (Equiv.refl Hex) else Equiv.refl _) (z j)) = _
  split
  · rcases z j with ⟨⟨a,r⟩|p,q⟩ <;> rfl
  · rfl

private theorem update_shift (z : Seeds n) (i : Fin n) (c : Scene) (p : Hex) :
    shift i (Function.update z i (c,p)) = Function.update z i (spin c,p) := by
  funext j
  change (if j=i then spin.prodCongr (Equiv.refl Hex) else Equiv.refl _)
    (Function.update z i (c,p) j) = _
  by_cases h : j=i
  · subst j; simp
  · simp [h,Function.update_of_ne]

private theorem average (i : Fin n) (a : Seeds n → ℝ)
    (h : ∀ z c, (∑ p, (a (Function.update z i (c,p)) +
      a (Function.update z i (spin c,p)))) ≤ 0) :
    (∑ z, mass z * a z) ≤ 0 := by
  have b := conditional_sum i (fun z => a z + a (shift i z)) (fun _ => 0) (by
    intro z c
    simpa only [update_shift,sum_const_zero,mul_zero] using h z c)
  have e : (∑ z, mass z * a (shift i z)) = ∑ z, mass z * a z := by
    rw [← Equiv.sum_comp (shift i) (fun z => mass z*a z)]
    simp only [same]
  simp only [mul_add,sum_add_distrib,e,mul_zero,sum_const_zero] at b
  linarith only [b]

private theorem changed_at (f : Mask n) (z : Seeds n) (i : Fin n) (hf : f i = false)
    (c : Scene) (p : Hex) :
    selectRay (toggle i f) (Function.update z i (c,p)) =
    Function.update (selectRay f z) i (u c (-point p)) := by
  funext j
  by_cases e : j=i
  · subst j; simp [selectRay,rayAt,at_toggle,hf]
  · simp [selectRay,Function.update_of_ne e,away_toggle e]

private def difference (M N D : Op n) (f g : Mask n) (i : Fin n) (z : Seeds n) :=
  2*(integrand M N D (toggle i f) g z + integrand M N D f (toggle i g) z) -
    23*integrand M N D f g z

private theorem slice (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (i : Fin n) (hf : f i = false) (hg : g i = false)
    (z : Seeds n) (c : Scene) :
    (∑ p, (difference M N D f g i (Function.update z i (c,p)) +
      difference M N D f g i (Function.update z i (spin c,p)))) ≤ 0 := by
  have t := comparison _ _ _ (pure_wave M (selectRay f z) i (line_u c))
    (pure_wave N (selectRay g z) i (line_u c)) (pure_wave D (selectBob z) i (line_w c))
    (fun _ _ => pure_nn _ hm _) (fun _ _ => pure_nn _ hn _)
  rw [Fintype.sum_prod_type] at t
  simp only [Fintype.sum_bool,vertex,if_true,Bool.false_eq_true,if_false] at t
  simp only [difference,integrand,X,H,changed_at f z i hf,changed_at g z i hg]
  simp only [chosen,observed,hf,hg,Bool.false_eq_true,if_false,spin_u,spin_w,mul_neg]
  exact t

theorem joint_loan (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (i : Fin n) (hf : f i = false) (hg : g i = false) :
    2 * (table M N D (toggle i f) g + table M N D f (toggle i g)) ≤
    23 * table M N D f g := by
  have h := average i _ (slice M N D hm hn f g i hf hg)
  have e (z) : mass z * difference M N D f g i z =
      2*(mass z * integrand M N D (toggle i f) g z +
        mass z * integrand M N D f (toggle i g) z) -
      23*(mass z * integrand M N D f g z) := by unfold difference; ring
  simpa only [table,e,sum_sub_distrib,← mul_sum,sum_add_distrib,sub_nonpos] using h

theorem safe (hn : n ≤ 14) : PairSafe n := by
  intro M N D hm hk
  exact parity _ (table_nn M N D hm hk) (joint_loan M N D hm hk) hn

theorem through_fourteen (hn : n ≤ 14) : AllMeasurementsLocal n :=
  of_safe (safe hn)

end Werner.Merge.Lending.JointFlip
