module

public import Solution.Steering.StarLaw

/-!
# From one failed steering test to a negative swap

The center of a star supplies the joint POVM. Contract its leaves with a
failed steering test. This gives an auxiliary Hermitian operator with
negative swap trace passing all product-hidden-state tests.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat box value Tables)
open Probes (eval eval_def kron_herm)

variable {I X A Y B H K : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [Fintype K] [Fintype X] [Fintype A] [Fintype Y] [Fintype B]

def extract (T : Mat (H × K)) (M : X → A → Mat H) (G : X → A → Mat K) :=
  ∑ x, ∑ a, induced T (M x a) ⊗ₖ G x a

omit [Fintype K] in
theorem extract_herm {T : Mat (H × K)} (ht : T.IsHermitian)
    {M : X → A → Mat H} (hm : ∀ x a, (M x a).IsHermitian)
    {G : X → A → Mat K} (hg : ∀ x a, (G x a).IsHermitian) :
    (extract T M G).IsHermitian :=
  sum_herm fun x _ => sum_herm fun a _ => kron_herm (induced_herm ht (hm x a)) (hg x a)

theorem swap_extract (T : Mat (H × K)) (M : X → A → Mat H) (G : X → A → Mat K) :
    swapValue (extract T M G) = cost T M G := by
  simp only [extract,swapValue_sum,swapValue_prod,cost,value_eval]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => eval_comm _ _

omit [Fintype K] in
theorem copies_extract (T : Mat (H × K)) (M : X → A → Mat H) (G : X → A → Mat K) :
    Exclusion.copies I (extract T M G) =
    ∑ x : I → X, ∑ a : I → A,
      induced (Exclusion.copies I T) (listMenu M x a) ⊗ₖ listMenu G x a := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [listMenu,induced_box,extract,Exclusion.copies,Matrix.sum_apply,kronecker_apply,
    prod_mul_distrib,Fintype.prod_sum,box]

theorem extract_value {T : Mat (H × K)} (ht : T.PosSemidef) [DecidableEq H]
    {M : X → A → Mat H} (hm : Menu M) (G : X → A → Mat K)
    {D : Mat (I → K)} (hd : D.PosSemidef) (R : Mat (I → K)) :
    (value (Exclusion.copies I (extract T M G)) D R).re =
      ∑ x, ∑ a, (value (Exclusion.copies I T) (listMenu M x a) D).re *
        eval (listMenu G x a) R := by
  rw [copies_extract,value]
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum,← mul_kronecker_mul,trace_kronecker]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [Complex.mul_re,Probes.real_trace hd.isHermitian
    (induced_pos (Exclusion.copies_psd ht) (hm.list.pos x a)).isHermitian,
    zero_mul,sub_zero,value_induced]
  rfl

omit [Fintype K] in
theorem box_weighted (G : X → A → Mat K) (p : I → X → A → ℝ) :
    box (fun i => ∑ x, ∑ a, p i x a • G x a) =
    ∑ x : I → X, ∑ a : I → A, (∏ i, p i (x i) (a i)) • listMenu G x a := by
  ext u v : 1
  simp only [listMenu,box,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype B] in
theorem extract_test {G : X → A → Mat K}
    (hv : ∀ d : X → A, (∑ x, G x (d x)).PosSemidef)
    {R : Y → B → Mat (I → K)} (hr : ProductTest R)
    (d : Y → B) (p : I → X → A → ℝ) (hp : ∀ i x, Matching.Prob (p i x)) :
    0 ≤ ∑ x, ∑ a, (∏ i, p i (x i) (a i)) * ∑ y, eval (listMenu G x a) (R y (d y)) := by
  have h := hr d _ (fun i => stochastic_pos hv (hp i))
  rw [eval_comm,box_weighted] at h
  simp only [map_sum,map_smul,smul_eq_mul] at h
  refine h.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_)
  rw [eval_comm,map_sum]

variable [DecidableEq H] [DecidableEq K] [Nonempty X] [Nonempty A] [DecidableEq A]

theorem stable_extract {T : Mat (H × K)} (hp : T.PosSemidef) (ht : T.trace = 1)
    (htab : ∀ (m : ℕ) [NeZero m], Tables (Exclusion.copies (Fin m) T))
    {M : X → A → Mat H} (hm : Menu M) {G : X → A → Mat K}
    (hv : ∀ d : X → A, (∑ x, G x (d x)).PosSemidef) :
    Stable (extract T M G) := by
  intro n _ Y B _ _ _ _ _ D R hd _ hr
  have h := star_nonneg ht htab hm hd
    (fun x a y b => eval (listMenu G x a) (R y b)) (extract_test hv hr)
  simp only [cost,extract_value hp hm G (hd.pos _ _)]
  simpa only [sum_comm (s:=(univ : Finset (Fin n → A))) (t:=(univ : Finset Y)),
    sum_comm (s:=(univ : Finset (Fin n → A))) (t:=(univ : Finset B)),
    sum_comm (s:=(univ : Finset (Fin n → X))) (t:=(univ : Finset Y)),
    sum_comm (s:=(univ : Finset (Fin n → X))) (t:=(univ : Finset B))] using h

/-- First case. A state could fail a steering test even though it is Bell
local at every power. The construction switches which lab gives the POVMs. -/
theorem of_failed_test {T : Mat (H × K)} (hp : T.PosSemidef) (ht : T.trace = 1)
    (htab : ∀ (m : ℕ) [NeZero m], Tables (Exclusion.copies (Fin m) T))
    {M : X → A → Mat H} (hm : Menu M) {G : X → A → Mat K}
    (hg : ∀ x a, (G x a).IsHermitian)
    (hv : ∀ d : X → A, (∑ x, G x (d x)).PosSemidef) (neg : cost T M G < 0) :
    ∃ Z : Mat (K × K), Z.IsHermitian ∧ Stable Z ∧ swapValue Z < 0 :=
  ⟨extract T M G,extract_herm hp.isHermitian (fun x a => (hm.pos x a).isHermitian) hg,
    stable_extract hp ht htab hm hv,by rwa [swap_extract]⟩

end Werner.Steering
