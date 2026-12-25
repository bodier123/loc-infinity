module

public import Merge.Angular.Distribution

@[expose] public section
/-!
Realize the two scalar functions in the matrix model. Alice uses an
orthogonal projector and its complement. Bob's score matrix is a sum of
products, with one factor replaced in each summand.
-/

noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

def productOp (M : Fin n → Single) : Op n := fun i j => ∏ k, M k (i k) (j k)
def pairing (L : Letter → Letter → ℂ) (M : Single) := ∑ i, ∑ j, M i j * L j i

theorem eval_product (L : SiteSeed → Letter → Letter → ℂ) (R : Site (Seeds n) n)
    (hr : ∀ i a b z, R i a b z = L (z i) a b)
    (M : Fin n → Single) (z : Seeds n) :
    evalC R (productOp M) z = ∏ i, pairing (L (z i)) (M i) := by
  simp only [evalC, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    productOp, tensor, ContinuousMap.prod_apply, hr, ← prod_mul_distrib, pairing]
  rw [Fintype.prod_sum (fun i a => ∑ b, M i a b * L (z i) b a)]
  apply sum_congr rfl
  intro a _
  exact (Fintype.prod_sum (fun i b => M i (a i) b * L (z i) b (a i))).symm

def ket (i : Letter) : ℂ := if i = 0 then 1 else if i = 1 then α else 0
def proj : Single := fun i j => ket i * conj (ket j) / 2
def yes (n : ℕ) : Op n := productOp fun _ => proj

private theorem proj_sq : proj * proj = proj := by
  have norm : ∑ i, ket i * conj (ket i) = 2 := by
    simp +decide [ket, Letter, Fin.sum_univ_succ, α, Six.third_unit]
    norm_num
  ext i j : 1
  have e (k) : proj i k * proj k j = (ket i * conj (ket j) / 4) * (ket k * conj (ket k)) := by
    unfold proj; ring
  rw [Matrix.mul_apply]
  simp only [e, ← mul_sum, norm]
  unfold proj
  ring

theorem yes_sq (n : ℕ) : yes n * yes n = yes n := by
  ext i j : 1
  simp only [yes, productOp, Matrix.mul_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k a => proj (i k) a * proj a (j k))]
  exact prod_congr rfl fun k _ => congrArg (fun M : Single => M (i k) (j k)) proj_sq

theorem yes_star (n : ℕ) : (yes n)ᴴ = yes n := by
  ext i j : 1
  simp only [Matrix.conjTranspose_apply, Complex.star_def, yes, productOp, map_prod,
    proj, map_div₀, map_ofNat, map_mul, starRingEnd_self_apply]
  exact prod_congr rfl fun _ _ => by ring

/-- A two-outcome projective measurement on the entire word space. -/
def binary (n : ℕ) : WordPOVM n Bool :=
  POVM.ofMatrices (fun b => if b then yes n else 1 - yes n)
    (by
      intro b
      cases b
      · have e := posSemidef_self_mul_conjTranspose (1 - yes n)
        rw [conjTranspose_sub, conjTranspose_one, yes_star, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, yes_sq, sub_self, sub_zero] at e
        exact e
      · have e := posSemidef_self_mul_conjTranspose (yes n)
        rw [yes_star, yes_sq] at e
        exact e)
    (by simp [Fintype.sum_bool])

theorem pair_proj (L : Letter → Letter → ℂ) (h : conj (L 1 0) = L 0 1) :
    pairing L proj = (L 0 0 + L 1 1 + 2*((conj α * L 1 0).re:ℂ))/2 := by
  have e : (conj α * L 1 0) + α * L 0 1 = 2 * ((conj α * L 1 0).re : ℂ) := by
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.add_conj]
    simp [h]
  have u : α * conj α = 1 := Six.third_unit 1
  simp +decide [pairing, proj, ket, Letter, Fin.sum_univ_succ, u, -Complex.mul_re]
  linear_combination e/2

theorem pair_alice (s : SiteSeed) : pairing (K s) proj = (q s:ℂ) := by
  rw [pair_proj _ (K_star s 1 0)]
  have hr : (conj α * K s 1 0).re = Probe.gain s * cosine s / 8 := by
    rw [Probe.phase_K, show conj α * (1 / 8 * ((Probe.gain s:ℂ) * Probe.phase s)) =
      ((Probe.gain s:ℂ)/8) * (conj α * Probe.phase s) by ring]
    simp [cosine, Complex.mul_re]
    ring
  rw [hr]
  rcases s with ⟨⟨a,r⟩|⟨i,j⟩,p⟩
  · have t : Probe.active (.inl (a,r),p) ≠ 0 := one_ne_zero
    rw [Probe.diag_A _ t, Probe.diag_A _ t]
    simp only [q]; push_cast; ring
  · simp only [Probe.gain, zero_mul, zero_div, Complex.ofReal_zero, diag_K, unitEntry,
      q, if_true]
    split_ifs <;> norm_num
    all_goals subst_vars; simp_all

theorem alice_yes (z : Seeds n) : signedRow (binary n) true z = ∏ i, q (z i) := by
  change (evalC (alice n) (yes n) z).re = _
  rw [yes, eval_product K _ (by intros; rfl)]
  simp only [pair_alice, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Test for x, using the (1,0) entry of Q and its conjugate. -/
def base : Single := fun i j => unitEntry i j -
  (if i = 0 ∧ j = 1 then 4 * conj α else 0) - (if i = 1 ∧ j = 0 then 4 * α else 0)

def shift : Single := fun i j => (4053 * unitEntry i j - 3803 * base i j)/2

private theorem pair_id (s : SiteSeed) :
    (∑ i, ∑ j, unitEntry i j * Q s j i) = 1 := by
  simp [unitEntry, ite_mul, Q_unit]

theorem pair_base (s : SiteSeed) : pairing (Q s) base = (x s : ℂ) := by
  have star : conj (Q s 1 0) = Q s 0 1 := by simp [Q, pr, mul_comm]
  have e : (x s:ℂ) = 1 - 4 * conj α * Q s 1 0 - 4 * α * Q s 0 1 := by
    have h := Complex.add_conj (conj α * Probe.phase s)
    simp only [Probe.phase, map_mul, starRingEnd_self_apply, map_ofNat, star, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    simp only [x, cosine, Probe.phase, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination h/2
  rw [e]
  simp only [pairing, base, sub_mul, sum_sub_distrib, pair_id]
  simp [ite_mul, ite_and]

theorem pair_shift (s : SiteSeed) : pairing (Q s) shift = (offset (x s) : ℂ) := by
  have h : pairing (Q s) shift =
      (4053 * (∑ i, ∑ j, unitEntry i j * Q s j i) - 3803 * pairing (Q s) base)/2 := by
    simp only [pairing, shift, mul_sum, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [h, pair_id, pair_base, offset]
  push_cast; ring

def term (i : Fin n) := productOp (fun j => if j = i then shift else base)
def scoreMatrix (n : ℕ) : Op n := ∑ i : Fin n, term i

private theorem term_eval (i : Fin n) (z : Seeds n) :
    testMap n (term i) z = offset (x (z i)) * ∏ j ∈ univ.erase i, x (z j) := by
  change (evalC (bob n) _ z).re = _
  rw [term, eval_product Q _ (by intros; rfl), ← mul_prod_erase _ _ (mem_univ i),
    if_pos rfl, pair_shift]
  have t : (∏ j ∈ univ.erase i, pairing (Q (z j)) (if j = i then shift else base)) =
      ∏ j ∈ univ.erase i, (x (z j) : ℂ) := by
    apply prod_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1, pair_base]
  rw [t, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem score_eval (z : Seeds n) :
    testMap n (scoreMatrix n) z = variation x (offset ∘ x) z := by
  simp only [scoreMatrix, map_sum, ContinuousMap.sum_apply, term_eval, variation, Function.comp_apply]

end Werner.Merge.Lending.Angular
