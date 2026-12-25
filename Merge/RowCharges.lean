module

public import Merge.RowWave
public import Merge.JointCharges

@[expose] public section
/-! Equal masks allow the normalized estimate of RowWave. For unequal
parents there are at least two mismatches in either child, so a half
charge to the parent is enough. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending
open Twelve
variable {n : ℕ} {A : Type} [Fintype A]

private theorem pure_total (M : WordPOVM n A) (v : Fin n → Vec)
    (hv : ∀ s, ∑ i, pr (v s) i i = 1) :
    ∑ i, pureVal (M.effects i) v = 1 := by
  let r : Rays Unit n := fun s i => ContinuousMap.const _ (v s i)
  have e := response_sum (projector r) M (fun s _ => hv s) ()
  simp only [response,reC_eval,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,tensor,ContinuousMap.prod_apply] at e
  exact e

private theorem change_unit (f : Mask n) (z : Seeds n) (s : Fin n) (c : Scene)
    (q : ℂ) (hq : ‖q‖ = 1) (j : Fin n) :
    ∑ i, pr (Function.update (selectRay f z) s (u c q) j) i i = 1 := by
  by_cases e : j=s
  · subst j; rw [Function.update_self]; exact pure_u c q hq
  rw [Function.update_of_ne e]
  unfold selectRay rayAt
  apply pure_u
  split <;> simp [point_unit]

private theorem subtract_val (D E : Op n) (v : Fin n → Vec) :
    pureVal (D-E) v = pureVal D v - pureVal E v := by
  simp only [pureVal,Matrix.sub_apply,sub_mul,sum_sub_distrib,Complex.sub_re]

def rowTable (M : WordPOVM n A) (D : A → Op n) (f g : Mask n) :=
  ∑ i, ∑ j, table (M.effects i) (M.effects j) (D i-D j) f g

private def entry (M : WordPOVM n A) (D : A → Op n) (f g : Mask n) (z : Seeds n) :=
  part (fun i => X (M.effects i) f z) (fun i => X (M.effects i) g z) (fun i => H (D i) z)

private theorem as_entry (M : WordPOVM n A) (D : A → Op n) (f g : Mask n) :
    rowTable M D f g = ∑ z, mass z * entry M D f g z := by
  simp only [rowTable,entry,part,table,integrand,H,subtract_val,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem row_diagonal (M : WordPOVM n A) (D : A → Op n)
    (f : Mask n) (s : Fin n) (hf : f s = false) :
    rowTable M D (toggle s f) f + rowTable M D f (toggle s f) ≤
    161/15 * rowTable M D f f := by
  simp only [as_entry,← sum_add_distrib,← mul_add]
  apply double_sum s (fun z => entry M D (toggle s f) f z +
    entry M D f (toggle s f) z) (entry M D f f)
  intro z c
  let x (i : A) (q : ℂ) := pureVal (M.effects i) (Function.update (selectRay f z) s (u c q))
  let r (i : A) (q : ℂ) := pureVal (D i) (Function.update (selectBob z) s (w c q))
  have hw (i j) : Wave (fun q => r i q - r j q) := by
    simp only [r,← subtract_val]
    exact pure_wave (D i-D j) (selectBob z) s (line_w c)
  have t := phase_row x r (fun i => pure_wave (M.effects i) (selectRay f z) s (line_u c))
    hw (fun i _ _ => pure_nn _ (M.pos i) _)
    (fun q hq => pure_total M _ (change_unit f z s c q hq))
  let a (q : ℂ) := part (fun i => x i (-q)) (fun i => x i q) (fun i => r i q) +
    part (fun i => x i q) (fun i => x i (-q)) (fun i => r i q)
  let b (q : ℂ) := part (fun i => x i q) (fun i => x i q) (fun i => r i q)
  change (∑ d, a (Wheel.tick d)) ≤ 161/15 * ∑ d, b (Wheel.tick d) at t
  rw [interleave a,interleave b] at t
  simp only [entry,X,H,add_bit f z s hf,chosen,observed,hf,Bool.false_eq_true,ite_false,
    rotated_u,rotated_w,mul_neg]
  exact t

theorem row_bound (M : WordPOVM n A) (D : A → Op n) (hn : n ≤ 15) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * rowTable M D f g := by
  have pos (f g) : 0 ≤ rowTable M D f g :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      table_nn _ _ _ (M.pos i) (M.pos j) f g
  apply weighted_parity_bound (C:=161/15) _ pos (fun f g => if f=g then 1 else 1/2)
  · intro f g; split <;> norm_num
  · simp
  · intro f g s hf hg
    by_cases e : f=g
    · subst g; rw [if_pos rfl,one_mul]; exact row_diagonal _ _ _ _ hf
    rw [if_neg e]
    have h : rowTable M D (toggle s f) g + rowTable M D f (toggle s g) ≤
        23/2 * rowTable M D f g := by
      simp only [rowTable,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact table_twelve _ _ _ (M.pos i) (M.pos j) f g s hf hg
    linarith only [h,pos f g]
  · norm_num
  · have : (n:ℝ) ≤ 15 := by exact_mod_cast hn
    linarith

private theorem commute_four {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ f, ∑ g, v i j f g) = ∑ f, ∑ g, ∑ i, ∑ j, v i j f g := by
  calc
    _ = ∑ i, ∑ f, ∑ j, ∑ g, v i j f g := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = ∑ f, ∑ i, ∑ g, ∑ j, v i j f g := by
      rw [sum_comm]; apply sum_congr rfl; intro f _
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = _ := by apply sum_congr rfl; intro f _; rw [sum_comm]

theorem row_fifteen (M : WordPOVM n A) (r : ListFn (Seeds n) A)
    (hr : r ∈ testSpace n A) (hn : n ≤ 15) :
    0 ≤ (law n).E (signedTotal (signedRow M) r) := by
  have ex (i) : ∃ D, testMap n D = r i := hr i (Set.mem_univ _)
  choose D he using ex
  have e (i j) : (law n).E (signedRow M i * signedRow M j * |r i-r j|) =
      ∑ f, ∑ g, factor f * factor g * table (M.effects i) (M.effects j) (D i-D j) f g := by
    rw [← he,← he,← map_sub]
    exact pair_eq _ _ _
  simp only [signedTotal,map_sum,e]
  rw [commute_four (fun i j f g => factor f * factor g *
    table (M.effects i) (M.effects j) (D i-D j) f g)]
  simp only [← mul_sum]
  exact row_bound M D hn

end Werner.Merge.Lending
