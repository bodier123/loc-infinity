module

public import Solution.Steering.Refinement

/-!
# Positive maps on the hidden factors

Testing with a block-positive operator gives a positive map on one
register. It acts on products at any power, without any assumption
about its action on entangled inputs.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators Kronecker
namespace Werner.Steering
open Exclusion (Mat box value)
open Probes (eval eval_def kron_herm)

variable {I H K L : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype K] [Fintype L]

def reverse {H K : Type} (W : Mat (H × K)) : Mat (K × H) :=
  W.submatrix Prod.swap Prod.swap

theorem reverse_value (W : Mat (H × K)) (R : Mat K) (M : Mat H) :
    value (reverse W) R M = value W M R := by
  simp only [value,trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,reverse,Matrix.submatrix_apply,Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_comm (R _ _)]

omit [Fintype H] [Fintype K] [DecidableEq I] in
theorem reverse_copies (W : Mat (H × K)) :
    reverse (Exclusion.copies I W) = Exclusion.copies I (reverse W) := rfl

theorem reverse_pos {W : Mat (H × K)} (hw : W.IsHermitian)
    (hp : ∀ M : Mat H, M.PosSemidef → ∀ R : Mat K, R.PosSemidef → 0 ≤ (value W M R).re)
    {R : Mat K} (hr : R.PosSemidef) : (induced (reverse W) R).PosSemidef := by
  refine (psd_iff_eval (induced_herm (show (reverse W).IsHermitian from hw.submatrix _) hr.isHermitian)).mpr fun M hm => ?_
  rw [eval_comm,← value_eval,reverse_value]
  exact hp _ hm _ hr

def post (T : Mat (H × K)) (W : Mat (L × K)) : Mat (H × L) :=
  fun u v => ∑ k, ∑ l, T (u.1,k) (v.1,l) * W (u.2,l) (v.2,k)

omit [Fintype H] [Fintype L] in
theorem post_herm {T : Mat (H × K)} (ht : T.IsHermitian)
    {W : Mat (L × K)} (hw : W.IsHermitian) : (post T W).IsHermitian := by
  ext u v : 1
  simp only [post,conjTranspose_apply,star_sum,star_mul',ht.apply,hw.apply]
  rw [sum_comm]

theorem post_swap (T W : Mat (H × K)) :
    swapValue (post T W) = eval W T := by
  simp only [swapValue,post,eval_def,trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  exact congrArg Complex.re (sum_congr rfl fun i _ => sum_comm)

omit [Fintype H] [Fintype L] in
theorem post_copies (T : Mat (H × K)) (W : Mat (L × K)) :
    Exclusion.copies I (post T W) = post (Exclusion.copies I T) (Exclusion.copies I W) := by
  ext i j : 1
  simp only [post,Exclusion.copies,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype L] in
theorem induced_post (T : Mat (H × K)) (W : Mat (L × K)) (M : Mat H) :
    induced (post T W) M = induced (reverse W) (induced T M) := by
  ext u v : 1
  simp only [induced,post,reverse,Matrix.submatrix_apply,Prod.swap_prod_mk,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  simp only [sum_comm (s:=(univ : Finset H)) (t:=(univ : Finset K))]

theorem value_dual (W : Mat (H × K)) (M : Mat H) (R : Mat K) :
    eval R (induced W M) = eval (induced (reverse W) R) M := by
  rw [eval_comm,← value_eval,← value_eval,reverse_value]

theorem value_post (T : Mat (H × K)) (W : Mat (L × K)) (M : Mat H) (G : Mat L) :
    (value (post T W) M G).re = (value T M (induced W G)).re := by
  rw [value_eval,value_eval,induced_post,value_dual]

theorem Stable.post_map [DecidableEq H] {T : Mat (H × K)} (h : Stable T)
    {W : Mat (L × K)} (hw : W.IsHermitian)
    (hp : ∀ M : Mat L, M.PosSemidef → ∀ R : Mat K, R.PosSemidef → 0 ≤ (value W M R).re) :
    Stable (post T W) := by
  intro n _ X A _ _ _ _ _ M G hm hg hv
  let V := Exclusion.copies (Fin n) W
  let F x a := induced V (G x a)
  have hh (x a) : (F x a).IsHermitian := induced_herm (copies_herm hw) (hg _ _)
  have ok : ProductTest F := by
    intro d P hP
    unfold F
    rw [← induced_sum,value_dual]
    unfold V
    rw [reverse_copies,induced_box]
    exact hv d _ fun i => reverse_pos hw hp (hP i)
  simp only [cost,post_copies,value_post]
  exact h n M F hm hh ok

theorem matrix_witness [Nonempty H] [Nonempty K] [DecidableEq H] [DecidableEq K]
    {T : Mat (H × K)} (ht : T.IsHermitian) (ht1 : T.trace = 1)
    (he : T ∉ convexHull ℝ (Probes.productSet H K)) :
    ∃ W : Mat (H × K), W.IsHermitian ∧
      (∀ M : Mat H, M.PosSemidef → ∀ R : Mat K, R.PosSemidef → 0 ≤ (value W M R).re) ∧
      eval W T < 0 := by
  classical
  obtain ⟨U,hu,hp⟩ := Probes.witness ht1 he
  obtain ⟨V,_,hv⟩ := Probes.enlarge (∅ : Finset (Probes.Vec (H × K)))
  obtain ⟨W,hw,eq⟩ := (probe_frame hv).represent (-U)
  refine ⟨W,hw,fun M hm R hr => ?_,by rw [eq _ ht,LinearMap.neg_apply]; exact neg_neg_of_pos hu⟩
  change 0 ≤ eval W (M ⊗ₖ R)
  rw [eq _ (kron_herm hm.isHermitian hr.isHermitian),LinearMap.neg_apply]
  by_cases hM : M = 0
  · simp [hM]
  by_cases hR : R = 0
  · simp [hR]
  exact neg_nonneg.mpr (hp M hm hM R hr hR).le

end Werner.Steering
