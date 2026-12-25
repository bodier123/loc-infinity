module

public import Merge.HaarComparison

@[expose] public section
/-! Absorb the spectator registers into the two joint POVMs. Only the
selected block is allowed to use the critical Werner model. -/
noncomputable section
open Finset
open scoped Matrix Kronecker ComplexOrder
namespace Werner.Alignment
open Werner.Merge

variable {ι κ X Y A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

omit [Fintype X] [Fintype Y] in
theorem readout_compress (M : X → POVM A κ) (D : Y → POVM B κ)
    (V W : Matrix κ ι ℂ) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) (T : PairOp ι) :
    readout M D ((V ⊗ₖ W) * T * (V ⊗ₖ W)ᴴ) =
      readout (fun x => (M x).compressByIsometry V hv)
        (fun y => (D y).compressByIsometry W hw) T := by
  funext ⟨a,b,x,y⟩
  change (((M x).effects a ⊗ₖ (D y).effects b) *
      ((V ⊗ₖ W) * T * (V ⊗ₖ W)ᴴ)).trace.re =
    (((Vᴴ * (M x).effects a * V) ⊗ₖ (Wᴴ * (D y).effects b * W)) * T).trace.re
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,← Matrix.conjTranspose_kronecker,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq κ] in
theorem product_isometry (V W : Matrix κ ι ℂ) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hv,hw,Matrix.one_kronecker_one]

omit [DecidableEq ι] in
theorem unit_multiple (x : ι → ℂ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : ι → ℂ), 0 ≤ r ∧ star u ⬝ᵥ u = 1 ∧ ray x = r • ray u := by
  let c := ∑ i, Complex.normSq (x i)
  have hc : 0 < c := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  have he : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = c := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hc.le]
  have hn : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  refine ⟨c,fun i => x i / Real.sqrt c,hc.le,?_,?_⟩
  · simp only [dotProduct,Pi.star_apply,star_div₀,Complex.star_def,Complex.conj_ofReal,
      div_mul_div_comm,he,← Finset.sum_div]
    rw [div_eq_iff (by exact_mod_cast hc.ne'),one_mul]
    simp [c,Complex.normSq_eq_conj_mul_self]
  · ext i j : 1
    simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Complex.real_smul,
      star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,he]
    field_simp

variable {n : ℕ}
abbrev Rest (S : Finset (Fin n)) := {k // k ∉ S} → Letter

def splitWord (S : Finset (Fin n)) : Word n ≃ (S → Letter) × Rest S :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Letter)

def insertRay (S : Finset (Fin n)) (x : Rest S → ℂ) : Matrix (Word n) (S → Letter) ℂ :=
  Matrix.of fun i a => if (splitWord S i).1 = a then x (splitWord S i).2 else 0

theorem insertRay_iso (S : Finset (Fin n)) {x : Rest S → ℂ} (hx : star x ⬝ᵥ x = 1) :
    (insertRay S x)ᴴ * insertRay S x = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply,← Equiv.sum_comp (splitWord S).symm,Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simpa [insertRay,ite_mul,mul_ite,Matrix.one_apply,dotProduct] using hx
  · simp [insertRay,mul_ite,h,Ne.symm h]

def attach (S : Finset (Fin n)) (R : PairOp (S → Letter)) :
    PairOp (Rest S) →ₗ[ℝ] PairOp (Word n) where
  toFun T := Matrix.of fun i j =>
    R ((splitWord S i.1).1,(splitWord S i.2).1) ((splitWord S j.1).1,(splitWord S j.2).1) *
    T ((splitWord S i.1).2,(splitWord S i.2).2) ((splitWord S j.1).2,(splitWord S j.2).2)
  map_add' := by intro T U; ext i j : 1; simp [mul_add]
  map_smul' := by intro c T; ext i j : 1; simp [Complex.real_smul]; ring

theorem attach_ray (S : Finset (Fin n)) (R : PairOp (S → Letter)) (x y : Rest S → ℂ) :
    attach S R (ray x ⊗ₖ ray y) =
      (insertRay S x ⊗ₖ insertRay S y) * R * (insertRay S x ⊗ₖ insertRay S y)ᴴ := by
  ext ⟨i,j⟩ ⟨p,q⟩ : 1
  change R ((splitWord S i).1,(splitWord S j).1) ((splitWord S p).1,(splitWord S q).1) *
    (ray x ⊗ₖ ray y) ((splitWord S i).2,(splitWord S j).2)
      ((splitWord S p).2,(splitWord S q).2) = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertRay,ray,Matrix.vecMulVec,
    ite_mul,apply_ite]
  ring

theorem liftBlock_eq_attach (S : Finset (Fin n)) (R : PairOp (S → Letter)) :
    liftBlock S R = attach S R (surround univ (fun _ => 1) (fun _ => 1)) := by
  ext i j : 1
  rw [liftBlock_apply]
  change _ = R (restrictWord S i.1,restrictWord S i.2) (restrictWord S j.1,restrictWord S j.2) *
    surround univ (fun _ => 1) (fun _ => 1) (family 0)
      ((splitWord S i.1).2,(splitWord S i.2).2) ((splitWord S j.1).2,(splitWord S j.2).2)
  congr 1
  simp only [surround,Matrix.kroneckerMap_apply,ray,Matrix.vecMulVec_apply,
    Pi.star_apply,star_one,mul_one,one_mul]
  symm
  exact Finset.prod_bij (fun k _ => k.val)
    (fun k _ => mem_sdiff.mpr ⟨mem_univ _,k.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun k hk => ⟨⟨k,(mem_sdiff.mp hk).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

/-- Isometric compression for arbitrary, possibly entangled, local spectator vectors.
Both local vectors can be unnormalized. -/
theorem attach_slack (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ) (S : Finset (Fin n)) (R : PairOp (S → Letter))
    (h : ∀ (M' : X → POVM A (S → Letter)) (D' : Y → POVM B (S → Letter)),
      0 ≤ slack M' D' f u R) (x y : Rest S → ℂ) :
    0 ≤ ((slack M D f u).comp (attach S R)) (ray x ⊗ₖ ray y) := by
  by_cases hx : x = 0
  · simp [hx,ray]
  by_cases hy : y = 0
  · simp [hy,ray]
  obtain ⟨r,a,hr,ha,ex⟩ := unit_multiple x hx
  obtain ⟨t,b,ht,hb,ey⟩ := unit_multiple y hy
  rw [ex,ey,Matrix.smul_kronecker,Matrix.kronecker_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  apply mul_nonneg hr
  apply mul_nonneg ht
  let V := insertRay S a
  let W := insertRay S b
  have hv := insertRay_iso S ha
  have hw := insertRay_iso S hb
  rw [LinearMap.comp_apply,attach_ray]
  change 0 ≤ u * ((V ⊗ₖ W) * R * (V ⊗ₖ W)ᴴ).trace.re -
    scoreMap f (readout M D ((V ⊗ₖ W) * R * (V ⊗ₖ W)ᴴ))
  rw [readout_compress M D V W hv hw,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    product_isometry V W hv hw,Matrix.one_mul]
  exact h _ _

theorem absorb (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ) (S : Finset (Fin n)) (R : PairOp (S → Letter))
    (h : ∀ (M' : X → POVM A (S → Letter)) (D' : Y → POVM B (S → Letter)),
      0 ≤ slack M' D' f u R) : 0 ≤ slack M D f u (liftBlock S R) := by
  rw [liftBlock_eq_attach]
  let L := (slack M D f u).comp (attach S R)
  apply surround_nonneg L
  exact attach_slack M D f u S R h

/-- In pair coordinates the transposition operator is the two-copy swap. -/
def exchange (ι : Type) [DecidableEq ι] : PairOp ι :=
  Matrix.of fun i j => if i = j.swap then 1 else 0

/-- Trace d². After division by d², c=1 gives the Zhang–Chen endpoint. -/
def critical (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) : PairOp ι :=
  (1+c*(Fintype.card ι : ℝ)⁻¹) • (1 : PairOp ι) - c • exchange ι

theorem criticalBlock_eq (S : Finset (Fin n)) :
    criticalBlock S = ((1/72:ℝ)^S.card) •
      liftBlock S (critical (S → Letter) 1) := by
  have e : ((Fintype.card (S → Letter) : ℝ))⁻¹ = (1/8:ℝ)^S.card := by
    simp [Letter,one_div]
  ext ⟨i,j⟩ ⟨p,q⟩ : 1
  simp only [criticalBlock,Matrix.sub_apply,split_patch,white,scaledFlip,Matrix.smul_apply,
    Complex.real_smul,prod_mul_distrib,prod_const,Matrix.one_apply,flipOp,
    Prod.swap_prod_mk,same_words,liftBlock_apply,critical,exchange,Matrix.of_apply,
    Complex.ofReal_pow,e,one_smul,one_mul]
  ring

/-- Reduction to a single pair of dimension 8^|S|. No locality assumption
for auxiliary systems, even when both measurements couple all registers. -/
theorem criticalBlock_slack (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ) (S : Finset (Fin n))
    (model : ∀ (M' : X → POVM A (S → Letter)) (D' : Y → POVM B (S → Letter)),
      0 ≤ slack M' D' f u (critical (S → Letter) 1)) :
    0 ≤ slack M D f u (criticalBlock S) := by
  rw [criticalBlock_eq,map_smul,smul_eq_mul]
  exact mul_nonneg (by positivity) (absorb M D f u S _ model)

end Werner.Alignment
