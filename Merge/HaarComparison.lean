module

public import Merge.Twirl
public import Werner.AlignmentQuantum
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
/-! The two Haar averages in the block comparison, tested on arbitrary
linear scores. Only nonnegativity on product rays is needed. -/
noncomputable section
open QIT MeasureTheory Finset
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Alignment
open Werner.Merge

variable {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]

abbrev ray (u : α → ℂ) := Matrix.vecMulVec u (star u)

def pairCoordinates (α : Type) [DecidableEq α] :
    Matrix (TensorPower α 2) (TensorPower α 2) ℂ →ₗ[ℝ] PairOp α where
  toFun T := T.submatrix (fun x => twoCopyTensorWord x.1 x.2)
    (fun x => twoCopyTensorWord x.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [Nontrivial α] in
theorem pairCoordinates_apply (T : Matrix (TensorPower α 2) (TensorPower α 2) ℂ)
    (a b c d : α) : pairCoordinates α T (a,b) (c,d) =
      T (twoCopyTensorWord a b) (twoCopyTensorWord c d) := rfl

omit [Nontrivial α] in
theorem columns (U : Matrix.unitaryGroup α ℂ) (i j : α) :
    pairCoordinates α (unitaryTwirlIntegrand 2 (pairRay i j) U) =
      ray (fun a => U.val a i) ⊗ₖ ray (fun b => U.val b j) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [pairCoordinates_apply]
  simp [unitaryTwirlIntegrand,pairRay,Matrix.star_eq_conjTranspose,
    Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,ray,
    unitaryTensorPowerMatrix_apply_eq_fin_prod, Fin.prod_univ_two,
    Matrix.vecMulVec, mul_comm,mul_left_comm,mul_assoc]

theorem twirl_nonneg (L : PairOp α →ₗ[ℝ] ℝ)
    (pos : ∀ u v, 0 ≤ L (ray u ⊗ₖ ray v)) (i j : α) :
    0 ≤ L (pairCoordinates α (unitaryTwirl 2 (pairRay i j))) := by
  let f := L.comp (pairCoordinates α)
  have hc : IsClosed {T | 0 ≤ f T} :=
    isClosed_le continuous_const f.continuous_of_finiteDimensional
  refine (convex_halfSpace_ge f.isLinear 0).integral_mem hc ?_
    (unitaryTwirl_integrand_integrable 2 (pairRay i j))
  filter_upwards with U
  change 0 ≤ L (pairCoordinates α (unitaryTwirlIntegrand 2 (pairRay i j) U))
  rw [columns]
  exact pos _ _

theorem reference_nonneg (L : State →ₗ[ℝ] ℝ)
    (pos : ∀ u v, 0 ≤ L (ray u ⊗ₖ ray v)) : 0 ≤ L (family 0) := by
  rw [← twirl_reference (i:=0) (j:=1) (by decide)]
  exact twirl_nonneg L pos 0 1

def together (α : Type) [DecidableEq α] : PairOp α :=
  fun x y => (if x = y then 1 else 0) + (if x = y.swap then 1 else 0)

theorem together_nonneg (L : PairOp α →ₗ[ℝ] ℝ)
    (pos : ∀ u v, 0 ≤ L (ray u ⊗ₖ ray v)) : 0 ≤ L (together α) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty α)
  let c := ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ)+1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have h := twirl_nonneg L pos i i
  have e : pairCoordinates α (unitaryTwirl 2 (pairRay i i)) = c • together α := by
    rw [same_ray]
    ext ⟨a,b⟩ ⟨d,e⟩ : 1
    rw [pairCoordinates_apply]
    simp only [
      Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,twoCopyTensorWord_eq_iff,
      flip_entry,smul_eq_mul,Complex.real_smul,together,Prod.mk.injEq,Prod.swap_prod_mk,
      and_comm (a:=b=d) (b:=a=e),c]
    push_cast
    rfl
  rw [e,map_smul,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hc

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem slack_ray (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    {f : Behavior X Y A B} {u : ℝ} (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    (x y : Word n → ℂ) : 0 ≤ slack M D f u (ray x ⊗ₖ ray y) := by
  by_cases hx : ray x = 0
  · simp [hx]
  by_cases hy : ray y = 0
  · simp [hy]
  have px : (ray x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have py : (ray y).PosSemidef := Matrix.posSemidef_vecMulVec_self_star y
  have tx := MState.posSemidef_trace_pos_of_ne_zero px hx
  have ty := MState.posSemidef_trace_pos_of_ne_zero py hy
  let R := MState.normalizePSD (ray x) px tx.ne'
  let S := MState.normalizePSD (ray y) py ty.ne'
  have h : localRay M D (R.prod S).m :=
    ⟨_,1,zero_le_one,(one_smul ℝ _).symm,measured_product R S M D⟩
  have g := h.slack_nonneg hu
  unfold R S at g
  rw [MState.prod_m,MState.normalizePSD_matrix,MState.normalizePSD_matrix,
      Matrix.smul_kronecker,Matrix.kronecker_smul,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at g
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right g (inv_pos.mpr tx))
    (inv_pos.mpr ty)

section
variable {ι : Type} [DecidableEq ι]

/-- Multiply by the reference entries on T. Outside T the original amplitudes
need not factor across registers. -/
def surround (T : Finset ι) (x y : (ι → Letter) → ℂ) : PairOp ((ι → Letter)) := fun i j =>
  (ray x ⊗ₖ ray y) i j * ∏ k ∈ T, family 0 (i.1 k,i.2 k) (j.1 k,j.2 k)

theorem surround_nonneg (L : PairOp ((ι → Letter)) →ₗ[ℝ] ℝ)
    (pos : ∀ x y, 0 ≤ L (ray x ⊗ₖ ray y)) (T : Finset ι) (x y : (ι → Letter) → ℂ) :
    0 ≤ L (surround T x y) := by
  induction T using Finset.induction_on generalizing x y with
  | empty =>
    have e : surround ∅ x y = ray x ⊗ₖ ray y := by ext i j : 1; simp [surround]
    rw [e]
    exact pos x y
  | @insert k T hk ih =>
    let e : State →ₗ[ℝ] PairOp ((ι → Letter)) :=
      { toFun := fun R => Matrix.of fun i j => surround T x y i j * R (i.1 k,i.2 k) (j.1 k,j.2 k)
        map_add' := by intro R S; ext i j : 1; simp [mul_add]
        map_smul' := by intro c R; ext i j : 1; simp [Complex.real_smul]; ring }
    have value (R : State) (i j : (ι → Letter) × (ι → Letter)) :
        e R i j = surround T x y i j * R (i.1 k,i.2 k) (j.1 k,j.2 k) := rfl
    have E : surround (insert k T) x y = e (family 0) := by
      ext i j : 1
      simp [value,surround,prod_insert hk]
      ring
    rw [E]
    apply reference_nonneg (L.comp e)
    intro a b
    have F : e (ray a ⊗ₖ ray b) =
        surround T (fun i => x i * a (i k)) (fun j => y j * b (j k)) := by
      ext ⟨i,j⟩ ⟨p,q⟩ : 1
      simp [value,surround,ray,Matrix.vecMulVec]
      ring
    rw [LinearMap.comp_apply,F]
    exact ih _ _


end

def restrictWord (S : Finset (Fin n)) (x : Word n) : S → Letter := fun s => x s

def liftBlock (S : Finset (Fin n)) : PairOp (S → Letter) →ₗ[ℝ] PairOp (Word n) where
  toFun R := Matrix.of fun i j =>
    R (restrictWord S i.1,restrictWord S i.2) (restrictWord S j.1,restrictWord S j.2) *
    ∏ k ∈ univ \ S, family 0 (i.1 k,i.2 k) (j.1 k,j.2 k)
  map_add' := by intro R T; ext i j : 1; simp [add_mul]
  map_smul' := by intro c R; ext i j : 1; simp [Complex.real_smul,mul_assoc]

theorem liftBlock_apply (S : Finset (Fin n)) (R : PairOp (S → Letter)) (i j : Word n × Word n) :
    liftBlock S R i j =
    R (restrictWord S i.1,restrictWord S i.2) (restrictWord S j.1,restrictWord S j.2) *
    ∏ k ∈ univ \ S, family 0 (i.1 k,i.2 k) (j.1 k,j.2 k) := rfl

theorem liftBlock_nonneg (L : PairOp (Word n) →ₗ[ℝ] ℝ)
    (pos : ∀ x y, 0 ≤ L (ray x ⊗ₖ ray y)) (S : Finset (Fin n))
    (a b : (S → Letter) → ℂ) : 0 ≤ L (liftBlock S (ray a ⊗ₖ ray b)) :=
  surround_nonneg L pos (univ \ S) (a ∘ restrictWord S) (b ∘ restrictWord S)

theorem split_patch (S : Finset (Fin n)) (R : State) (i j : Word n × Word n) :
    patch S R (family 0) i j = (∏ s ∈ S, R (i.1 s,i.2 s) (j.1 s,j.2 s)) *
      ∏ k ∈ univ \ S, family 0 (i.1 k,i.2 k) (j.1 k,j.2 k) := by
  unfold patch
  rw [← prod_inter_mul_prod_sdiff univ S,univ_inter]
  congr 1
  · exact prod_congr rfl fun s hs => by rw [if_pos hs]
  · exact prod_congr rfl fun s hs => by rw [if_neg (mem_sdiff.mp hs).2]

theorem same_words (S : Finset (Fin n)) (i j p q : Word n) :
    (∏ k ∈ S, if (i k,j k) = (p k,q k) then (1 : ℂ) else 0) =
    if (restrictWord S i,restrictWord S j) = (restrictWord S p,restrictWord S q)
    then 1 else 0 := by
  simp [prod_boole,Prod.mk.injEq,restrictWord,funext_iff,Subtype.forall,forall_and]

theorem symBlock_eq (S : Finset (Fin n)) :
    symBlock S = ((1/72:ℝ)^S.card) • liftBlock S (together (S → Letter)) := by
  ext ⟨i,j⟩ ⟨p,q⟩ : 1
  simp only [symBlock,Matrix.add_apply,split_patch,white,scaledFlip,Matrix.smul_apply,
    Complex.real_smul,prod_mul_distrib,prod_const,Matrix.one_apply,flipOp,
    Prod.swap_prod_mk,same_words,liftBlock_apply,together,Complex.ofReal_pow]
  ring


/-- No assumed hidden model. The active registers use one common ray, the
others use independent orthogonal pairs. An empty block is allowed. -/
theorem symBlock_nonneg (L : PairOp (Word n) →ₗ[ℝ] ℝ)
    (pos : ∀ x y, 0 ≤ L (ray x ⊗ₖ ray y)) (S : Finset (Fin n)) :
    0 ≤ L (symBlock S) := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · have e : symBlock (∅ : Finset (Fin n)) =
        surround univ (fun _ => 1) (fun _ => 1) + surround univ (fun _ => 1) (fun _ => 1) := by
      ext i j : 1
      simp [symBlock,patch,surround,ray,Matrix.vecMulVec]
    rw [e,map_add]
    exact add_nonneg (surround_nonneg L pos _ _ _) (surround_nonneg L pos _ _ _)
  · let : Nonempty S := h.to_subtype
    rw [symBlock_eq,map_smul,smul_eq_mul]
    exact mul_nonneg (by positivity)
      (together_nonneg (L.comp (liftBlock S)) (liftBlock_nonneg L pos S))

/-- The sole remaining model input is the finite Zhang–Chen step. All masks,
including simultaneous negative coefficients, use the same two POVM menus. -/
theorem masked_measurement (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (step : ∀ S : Finset (Fin n), S.Nonempty → ∀ h : ℝ, 0 < h → h < 1 →
      localRay M D (stepBlock S h))
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (readout M D (patch ∅ scaledFlip (family 0)) +
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) :=
  masked_of_slacks M D
    (fun _ _ hu => symBlock_nonneg _ (slack_ray M D hu))
    (fun _ _ hu S hs h hp h1 => (step S hs h hp h1).slack_nonneg hu)
    m hm hn ξ hξ

end Werner.Alignment
