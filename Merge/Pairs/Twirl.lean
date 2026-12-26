module

public import Merge.HaarComparison

/-!
A separable two-site comparison from a single Haar unitary.
Within each lab the two registers may be maximally entangled. Across labs
they are product for each U. The two labs use the same U.
-/
@[expose] public noncomputable section

open QIT MeasureTheory Finset
open scoped Kronecker Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Pairs
open Werner.Merge Werner.Alignment

abbrev Op2 := CMatrix (TensorPower Letter 2)
abbrev TwirlArray := (Pair × Pair) → Op2

def single (p : Pair × Pair) : Op2 :=
  Matrix.single (twoCopyTensorWord p.1.1 p.1.2) (twoCopyTensorWord p.2.1 p.2.2) 1

def integrand (U : Matrix.unitaryGroup Letter ℂ) : TwirlArray :=
  fun p => unitaryTwirlIntegrand 2 (single p) U

def moment : TwirlArray := fun p => unitaryTwirl 2 (single p)

theorem positive_moment (L : TwirlArray →ₗ[ℝ] ℝ)
    (h : ∀ U : Matrix.unitaryGroup Letter ℂ, 0 ≤ L (integrand U)) :
    0 ≤ L moment := by
  have hf : Continuous integrand := continuous_pi fun _ => unitaryTwirl_integrand_continuous _ _
  have hi : Integrable integrand (unitaryHaarMeasure (a := Letter)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : moment = ∫ U, integrand U ∂unitaryHaarMeasure (a := Letter) := by
    funext p
    let π : TwirlArray →L[ℝ] Op2 := ContinuousLinearMap.proj p
    exact π.integral_comp_comm hi
  rw [e]
  have hc : IsClosed {T | 0 ≤ L T} :=
    isClosed_le continuous_const L.continuous_of_finiteDimensional
  exact (convex_halfSpace_ge L.isLinear 0).integral_mem hc (Filter.Eventually.of_forall h) hi

theorem integrand_entry (U : Matrix.unitaryGroup Letter ℂ) (a b c d i j k l : Letter) :
    pairCoordinates Letter (integrand U ((i,j), (k,l))) (a,b) (c,d) =
      U.val a i * star (U.val c k) * (U.val b j * star (U.val d l)) := by
  rw [pairCoordinates_apply]
  simp [integrand, unitaryTwirlIntegrand, single, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul,
    unitaryTensorPowerMatrix_apply_eq_fin_prod, Fin.prod_univ_two,
    mul_comm, mul_left_comm, mul_assoc]

/-- The trace is 64 because both local vectors have squared norm eight. -/
theorem moment_entry (a b c d i j k l : Letter) :
    pairCoordinates Letter (moment ((i,j), (k,l))) (a,b) (c,d) =
      63 * family 0 (a,b) (c,d) * family 0 (i,j) (k,l) +
      81 * scaledFlip (a,b) (c,d) * scaledFlip (i,j) (k,l) := by
  rw [pairCoordinates_apply, moment, unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition,
    symmetricProjectionMatrix_two_trace, antisymmetricProjectionMatrix_two_trace,
    symmetricProjectionMatrix_two_eq_half_one_add_swap,
    antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  unfold single
  rw [Matrix.trace_mul_single, Matrix.trace_mul_single]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    flip_entry, twoCopyTensorWord_eq_iff, family, scaledFlip, flipOp, Prod.swap_prod_mk,
    Prod.mk.injEq, Complex.real_smul, smul_eq_mul, Letter, Fintype.card_fin, MulOpposite.op_one, one_smul]
  push_cast
  simp only [eq_comm (a:=k) (b:=i), eq_comm (a:=l) (b:=j), eq_comm (a:=l) (b:=i),
    eq_comm (a:=k) (b:=j), and_comm (a:=b=c) (b:=a=d)]
  ring

variable {n : ℕ}

abbrev Space (n : ℕ) := PairOp (Word n)
abbrev Amp (n : ℕ) := Word n → ℂ

/-- A spectator vector can couple all unused registers. -/
def Outside (s : Finset (Fin n)) (x : Amp n) : Prop :=
  ∀ u v : Word n, (∀ k ∉ s, u k = v k) → x u = x v

def mask (x y : Amp n) : Space n →ₗ[ℝ] Space n where
  toFun T := Matrix.of fun i j => (ray x ⊗ₖ ray y) i j * T i j
  map_add' := by intro T U; ext i j : 1; simp [mul_add]
  map_smul' := by intro c T; ext i j : 1; simp [Complex.real_smul]; ring

/-- All product spectator rays preserve the sign of this linear functional.
The vector in one lab can be entangled across the whole complement of s. -/
def Good (L : Space n →ₗ[ℝ] ℝ) (s : Finset (Fin n)) (T : Space n) : Prop :=
  ∀ x y : Amp n, Outside s x → Outside s y → 0 ≤ L (mask x y T)

def atSite (a : Fin n) (T : Space n) : PairOp Letter →ₗ[ℝ] Space n where
  toFun R := Matrix.of fun i j => T i j * R (i.1 a,i.2 a) (j.1 a,j.2 a)
  map_add' := by intro R S; ext i j : 1; simp [mul_add]
  map_smul' := by intro c R; ext i j : 1; simp [Complex.real_smul]; ring

theorem atSite_comm (a b : Fin n) (T : Space n) :
    atSite a (atSite b T (family 0)) (family 0) =
      atSite b (atSite a T (family 0)) (family 0) := by
  ext i j : 1
  simp [atSite,mul_right_comm]

theorem Outside.add_site {s : Finset (Fin n)} {x : Amp n} {a : Fin n}
    (hx : Outside (insert a s) x) (ha : a ∉ s) (v : Letter → ℂ) :
    Outside s (fun w => x w * v (w a)) := by
  intro u w h
  dsimp only
  rw [hx u w (fun k hk => h k (fun hm => hk (mem_insert_of_mem hm))), h a ha]

variable {L : Space n →ₗ[ℝ] ℝ} {s : Finset (Fin n)} {T : Space n} {a b : Fin n}

theorem Good.reference (h : Good L s T) (ha : a ∉ s) :
    Good L (insert a s) (atSite a T (family 0)) := by
  intro x y hx hy
  apply reference_nonneg ((L.comp (mask x y)).comp (atSite a T))
  intro u v
  have e : mask x y (atSite a T (ray u ⊗ₖ ray v)) =
      mask (fun i => x i * u (i a)) (fun j => y j * v (j a)) T := by
    ext i j : 1
    simp [mask,atSite,ray,Matrix.vecMulVec]
    ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  exact h _ _ (hx.add_site ha u) (hy.add_site ha v)

/-- A real-linear insertion of the matrix elements from the two-copy twirl. -/
def couple (a b : Fin n) (T : Space n) : TwirlArray →ₗ[ℝ] Space n where
  toFun C := Matrix.of fun i j =>
    T i j * pairCoordinates Letter (C ((i.1 b, i.2 b), (j.1 b, j.2 b)))
      (i.1 a, i.2 a) (j.1 a, j.2 a)
  map_add' := by intro C D; ext i j : 1; simp [mul_add]
  map_smul' := by intro c C; ext i j : 1; simp [Complex.real_smul]; ring

theorem Outside.add_pair {x : Amp n} (hx : Outside (insert a (insert b s)) x)
    (ha : a ∉ s) (hb : b ∉ s) (U : Matrix.unitaryGroup Letter ℂ) :
    Outside s (fun w => x w * U.val (w a) (w b)) := by
  intro u w h
  dsimp only
  rw [hx u w (fun k hk => h k (fun hm => hk (mem_insert_of_mem (mem_insert_of_mem hm)))),
    h a ha, h b hb]

/-- Appending the correlated two-site operator is allowed because each
integrand changes the two *local* vectors separately. -/
theorem Good.pair (h : Good L s T) (ha : a ∉ s) (hb : b ∉ s) :
    Good L (insert a (insert b s)) (couple a b T moment) := by
  intro x y hx hy
  apply positive_moment ((L.comp (mask x y)).comp (couple a b T))
  intro U
  have e : mask x y (couple a b T (integrand U)) =
      mask (fun i => x i * U.val (i a) (i b)) (fun i => y i * U.val (i a) (i b)) T := by
    ext i j : 1
    simp [mask, couple, integrand_entry, ray, Matrix.vecMulVec]
    ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  exact h _ _ (hx.add_pair ha hb U) (hy.add_pair ha hb U)

end Werner.Pairs
