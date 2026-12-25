module

public import Merge.TwelveWave

/-! The quarter turn is a permutation of the original seed law. In a
flat scene rotate just the coordinate phases on one side of the cut.
This interleaves the two hexagons without changing the measurement. -/
@[expose] public noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending.Twelve
open Wheel

def byCut (a : Cut) : Equiv.Perm Six.Noise :=
  Equiv.piCongrRight (β₁:=fun _ : Letter => Fin 4) (β₂:=fun _ : Letter => Fin 4)
    (fun j => if cut a j then Equiv.refl _ else Equiv.addRight 1)

def spin : Equiv.Perm Scene :=
  Equiv.sumCongr (Equiv.prodCongrRight byCut) (Equiv.refl _)

theorem rotated_flat (a r z) :
    flat a (byCut a r) z = flat a r (Complex.I*z) := by
  funext j
  have e : byCut a r j = if cut a j then r j else r j + 1 := by
    change (if cut a j then Equiv.refl _ else Equiv.addRight (1:Fin 4)) (r j) = _
    split <;> rfl
  unfold flat
  rw [e]
  split <;> simp only [Six.ph_next]
  ring

theorem rotated_u (c z) : u (spin c) z = u c (Complex.I*z) := by
  rcases c with ⟨a,r⟩|⟨i,j⟩
  · change flat a (byCut a r) (-z) = flat a r (-(Complex.I*z))
    rw [rotated_flat,mul_neg]
  · rfl

theorem rotated_w (c z) : w (spin c) z = w c (Complex.I*z) := by
  rcases c with ⟨a,r⟩|⟨i,j⟩
  · exact rotated_flat _ _ _
  · rfl

theorem interleave (F : ℂ → ℝ) :
    ∑ d, F (tick d) = ∑ p, (F (point p) + F (Complex.I*point p)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_four,Fintype.sum_bool]
  simp +decide [tick,Six.ph,point,Six.angle,mul_comm _ Complex.I]
  ring

variable {n : ℕ}
def shift (s : Fin n) : Equiv.Perm (Seeds n) :=
  Equiv.piCongrRight (β₁:=fun _ : Fin n => SiteSeed) (β₂:=fun _ : Fin n => SiteSeed)
    (fun j => if j=s then spin.prodCongr (Equiv.refl _) else Equiv.refl _)

theorem shift_update (s : Fin n) (z : Seeds n) (c p) :
    shift s (Function.update z s (c,p)) = Function.update z s (spin c,p) := by
  funext j
  change (if j=s then spin.prodCongr (Equiv.refl Hex) else Equiv.refl _)
    (Function.update z s (c,p) j) = _
  by_cases e : j=s
  · subst j; rw [ite_eq_left rfl,Function.update_self,Function.update_self]; rfl
  · rw [ite_eq_right e,Function.update_of_ne e,Function.update_of_ne e]; rfl

theorem shift_mass (s : Fin n) (z : Seeds n) : mass (shift s z) = mass z := by
  apply prod_congr rfl
  intro j _
  change weight ((if j=s then spin.prodCongr (Equiv.refl Hex) else Equiv.refl _) (z j)) = _
  split
  · rcases z j with ⟨⟨a,r⟩|⟨i,j⟩,p⟩ <;> rfl
  · rfl

theorem sum_shift (s : Fin n) (F : Seeds n → ℝ) :
    (∑ z, mass z * F (shift s z)) = ∑ z, mass z * F z := by
  have e := Equiv.sum_comp (shift s) (fun z => mass z * F z)
  simpa only [shift_mass] using e

theorem double_sum {C : ℝ} (s : Fin n) (a b : Seeds n → ℝ)
    (h : ∀ z c, (∑ p, (a (Function.update z s (c,p)) +
                         a (Function.update z s (spin c,p)))) ≤
      C * ∑ p, (b (Function.update z s (c,p)) +
                   b (Function.update z s (spin c,p)))) :
    (∑ z, mass z * a z) ≤ C * ∑ z, mass z * b z := by
  have t := conditional_sum (C:=C) s (fun z => a z + a (shift s z))
    (fun z => b z + b (shift s z)) (fun z c => by simp only [shift_update]; exact h z c)
  simp only [mul_add,sum_add_distrib,sum_shift] at t
  linarith only [t]

theorem table_twelve (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (s : Fin n) (hf : f s = false) (hg : g s = false) :
    table M N D (toggle s f) g + table M N D f (toggle s g) ≤
    23/2 * table M N D f g := by
  simp only [table,← sum_add_distrib,← mul_add]
  apply double_sum s (fun z => integrand M N D (toggle s f) g z +
    integrand M N D f (toggle s g) z) (integrand M N D f g)
  intro z c
  let x (q : ℂ) := pureVal M (Function.update (selectRay f z) s (u c q))
  let y (q : ℂ) := pureVal N (Function.update (selectRay g z) s (u c q))
  let h (q : ℂ) := pureVal D (Function.update (selectBob z) s (w c q))
  have t := phase_twelve x y h (pure_wave M (selectRay f z) s (line_u c))
    (pure_wave N (selectRay g z) s (line_u c)) (pure_wave D (selectBob z) s (line_w c))
    (fun _ _ => pure_nn _ hm _) (fun _ _ => pure_nn _ hn _)
  rw [interleave (fun q => x (-q)*y q*|h q| + x q*y (-q)*|h q|),
    interleave (fun q => x q*y q*|h q|)] at t
  simp only [integrand,Lending.X,H,add_bit f z s hf,add_bit g z s hg,chosen,observed,
    hf,hg,Bool.false_eq_true,ite_false,rotated_u,rotated_w,mul_neg]
  exact t

end Werner.Merge.Lending.Twelve
