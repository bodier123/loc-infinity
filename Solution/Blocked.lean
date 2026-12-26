module

public import Solution.Alice
import Mathlib.Tactic.Positivity

/-!
# One-sided exclusion implies failure of a local table model

All hypotheses refer to one density matrix and its marginal. The missed
probabilities need only add up to less than the number of available
programs for every nonzero vector. The conclusion has ordinary word
coordinates with a single positive copy count.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix Kronecker ComplexOrder
namespace Werner.Exclusion

variable {H K H' K' I J : Type} [Fintype H] [Fintype K] [Fintype H'] [Fintype K']
  [DecidableEq H] [DecidableEq K] [DecidableEq H'] [DecidableEq K']
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {T : Mat (H × K)}

omit [Fintype H] [Fintype H'] in
private theorem pull_sum {A : Type} [Fintype A] (e : H ≃ H') (M : A → Mat H')
    (h : ∑ a, M a = 1) : ∑ a, (M a).submatrix e e = 1 := by
  ext i j : 1
  rw [Matrix.sum_apply]
  simp only [Matrix.submatrix_apply,← Matrix.sum_apply,h,
    Matrix.one_apply,Equiv.apply_eq_iff_eq]

theorem Tables.transport {S : Mat (H' × K')} (loc : Tables T)
    (e : H ≃ H') (f : K ≃ K') (eq : T = S.submatrix (e.prodCongr f) (e.prodCongr f)) :
    Tables S := by
  intro X Y A B _ _ _ _ _ _ _ _ M D hM nM hD nD
  have law := loc (fun x a => (M x a).submatrix e e) (fun y b => (D y b).submatrix f f)
    (fun x a => (hM x a).submatrix _) (fun x => pull_sum _ _ (nM x))
    (fun y b => (hD y b).submatrix _) (fun y => pull_sum _ _ (nD y))
  let g := e.prodCongr f
  have value_eq (U : Mat H') (V : Mat K') :
      value T (U.submatrix e e) (V.submatrix f f) = value S U V := by
    have op : U.submatrix e e ⊗ₖ V.submatrix f f = (U ⊗ₖ V).submatrix g g := rfl
    rw [value,op,eq,Matrix.submatrix_mul_equiv]
    exact Equiv.sum_comp g (fun i => ((U ⊗ₖ V) * S) i i)
  simpa only [value_eq] using law

theorem Tables.rename (loc : Tables (copies I T)) (e : J ≃ I) : Tables (copies J T) := by
  apply loc.transport (e.symm.arrowCongr (Equiv.refl H)) (e.symm.arrowCongr (Equiv.refl K))
  ext ⟨u,v⟩ ⟨x,y⟩ : 1
  exact (Equiv.prod_comp e (fun i => T (u i,v i) (x i,y i))).symm

theorem Tables.blocks (loc : Tables (copies (I × J) T)) : Tables (copies I (copies J T)) := by
  apply loc.transport (Equiv.curry I J H) (Equiv.curry I J K)
  ext ⟨u,v⟩ ⟨x,y⟩ : 1
  exact Fintype.prod_prod_type (fun i => T (u i,v i) (x i,y i))

variable {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z] {r : ℕ}

/-- This holds for arbitrary, potentially very ill-conditioned spanning sets.
The classical answer tables may depend on the complete menus and length. -/
theorem Program.blocks (p : Program K Y Z) (ht : T.PosSemidef) (h1 : T.trace = 1)
    (hit : p.Hits T r) (gap : ∑ y, p.error T y < r) :
    ∃ n : ℕ, 0 < n ∧ ¬ Tables (copies (Fin n) T) := by
  classical
  obtain ⟨θ,h0,hθ,⟨t⟩⟩ := tilt (p.error_nonneg ht) (p.error_le ht h1) gap
  obtain ⟨k,hk,price,w,hw⟩ := t.cover Z h0 hθ
  let _ : NeZero (length (Fin k) Y Z) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨m,n,hm,hn,no⟩ := violates_of_spans
    (copies_psd (I:=Fin k) ht) (copies_trace h1)
    (fun j => p.accept_pos t (w j)) (fun j => p.accept_sq t (w j))
    (fun j => p.cost (w j) ht h1 t) (pow_nonneg h0 _)
    (by simpa only [Fintype.card_fin] using price)
    (fun j c => rays (p.alice t T (w j) c)) (fun j c => rays (p.bob t (w j) c))
    (p.alice_resolves t hit hw) (fun j => p.bob_resolves (w j) t)
    (fun j => p.never t ht (w j))
  let L := (Fin m × Fin n) × Fin k
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : NeZero k := ⟨hk.ne'⟩
  exact ⟨Fintype.card L,Fintype.card_pos,fun h => no (Tables.blocks (h.rename (Fintype.equivFin L)))⟩

end Werner.Exclusion
