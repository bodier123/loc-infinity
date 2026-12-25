module

public import Merge.Angular.Exposed
public import Merge.Angular.Products
public import Merge.HeavyAtom
public import Merge.Normalize

@[expose] public section
/-!
The older frame construction uses K = (26 I − 27 Q)/181. With any
fixed finite law of positive weights and independent copies, its analogue
of the pooled condition also fails eventually. Shift a binary answer by
a small coin so that only the rays exactly aligned with a chosen ray
contribute negatively. No lower bound on the atom weights is needed.
-/

noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.FiniteObstruction
open Lending.Angular
open HeavyAtom (P y ynn tr idem adjoint at_one same_y y_eq)
variable {S : Type} [Fintype S] [TopologicalSpace S] {n : ℕ}

def gap (F : Frame S 1) (z s : S) := 1-y F z s

omit [Fintype S] in
theorem gap_nn (F : Frame S 1) (z s : S) : 0 ≤ gap F z s := by
  have e := response_sum _ (HeavyAtom.binary F z) F.unit s
  rw [Fintype.sum_bool] at e
  have h := bob_nonnegative F.v _ ((HeavyAtom.binary F z).pos false) s
  change 0 ≤ 1-response (projector F.v) ((HeavyAtom.binary F z).effects true) s
  linarith

omit [Fintype S] in
private theorem other (F : Frame S 1) (z : S) : ∃ s, 0 < gap F z s := by
  by_contra! u
  have h : HeavyAtom.a F z * y F z ≤ 0 := by
    apply ContinuousMap.le_def.mpr
    intro s
    apply mul_nonpos_of_nonpos_of_nonneg _ (ynn F z s)
    change response (kernel F.v) (P F z) s ≤ 0
    rw [at_one,tr,Complex.one_re]
    have p := u s
    rw [gap,y_eq] at p
    linarith
  have e := F.μ.mono h
  rw [HeavyAtom.mean,map_zero] at e
  norm_num at e

private def coin (F : Frame S 1) (z : S) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
    WordPOVM 1 Bool :=
  POVM.ofMatrices (fun i => (1-t) • (HeavyAtom.binary F z).effects i + (if i then t else 0) • (1 : Op 1))
    (fun i => (Matrix.PosSemidef.smul ((HeavyAtom.binary F z).pos i) (sub_nonneg.mpr u)).add
        (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by split; exact l; exact le_rfl)))
    (by
      have h := (HeavyAtom.binary F z).sum_eq_one
      rw [Fintype.sum_bool] at h
      rw [Fintype.sum_bool]
      simp only [if_true,Bool.false_eq_true,if_false,zero_smul,add_zero]
      rw [add_right_comm,← smul_add,h,← add_smul,sub_add_cancel,one_smul])

private theorem sign_choice (F : Frame S 1) (z : S) :
    ∃ M : WordPOVM 1 Bool, (∀ s, 0 < gap F z s → 0 < signed F M true s) ∧
      ∀ s, gap F z s = 0 → signed F M true s < 0 := by
  obtain ⟨s,hs⟩ := other F z
  obtain ⟨l,hl,low⟩ := exists_min_image (univ.filter fun i => 0 < gap F z i) (gap F z)
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have gl := (mem_filter.mp hl).2
  let d := min (gap F z l / 2) (1/54)
  have pd : 0 < d := lt_min (by linarith) (by norm_num)
  have sd : d ≤ 1/54 := min_le_right _ _
  have p : 0 < 182-27*d := by linarith
  let t := (1-27*d)/(182-27*d)
  have lo : 0 ≤ t := div_nonneg (by linarith) p.le
  have hi : t ≤ 1 := (div_le_one p).mpr (by linarith)
  let M := coin F z t lo hi
  have eq (i) : signed F M true i = 27*(gap F z i-d)/(182-27*d) := by
    change response (kernel F.v) ((1-t) • P F z + t • (1 : Op 1)) i = _
    rw [at_one,gap,y_eq]
    simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_add,Matrix.trace_smul,
      Matrix.trace_one,tr,Complex.real_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,zero_mul,sub_zero]
    norm_num [Word, Letter,Fintype.card_fun,t]
    field_simp
    ring
  refine ⟨M,fun i e => ?_,fun i e => ?_⟩
  · rw [eq]
    have a := low i (mem_filter.mpr ⟨mem_univ _,e⟩)
    have b : d ≤ gap F z l/2 := min_le_left _ _
    exact div_pos (by linarith) p
  · rw [eq,e]
    exact div_neg_of_neg_of_pos (by linarith) p

/-- The factorization used here is full independence. The mixed
second-moment identity in Frame.product alone would not suffice. -/
structure Copies (F : Frame S 1) (w : S → ℝ) (G : Frame (Fin n → S) n) : Prop where
  prior : ∀ f, G.μ.E f = ∑ z : Fin n → S, (∏ i, w (z i)) * f z
  rays : ∀ k i z, G.v k i z = F.v 0 i (z k)

variable {F : Frame S 1} {w : S → ℝ} {G : Frame (Fin n → S) n}

private theorem yes_product (copies : Copies F w G) (M : WordPOVM 1 Bool) (z : Fin n → S) :
    signed G (allYes M n) true z = ∏ i, signed F M true (z i) := by
  apply word_response (kernel F.v) (kernel G.v) _ (kernel_herm _)
    (fun _ => M.effects true) (fun _ => (M.pos true).isHermitian)
  intro i a b z
  simp [kernel,projector,copies.rays]

private theorem score_exists (copies : Copies F w G) (z : S) (a b : ℝ) :
    ∃ D : Op n, ∀ t : Fin n → S, observable G D t =
      variation (gap F z) (fun s => a - b*gap F z s) t := by
  let X := 1 - P F z
  let Y := a • (1 : Op 1) - b • X
  have hx : X.IsHermitian := by
    change (1-P F z)ᴴ = _
    rw [conjTranspose_sub,conjTranspose_one,adjoint]
  have hy : Y.IsHermitian := by
    change (a • (1 : Op 1) - b • X)ᴴ = _
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,star_trivial,star_trivial,
      conjTranspose_one,hx.eq]
  have x (s) : observable F X s = gap F z s := by rw [show X = 1-P F z by rfl,map_sub,one_obs]; rfl
  have y' (s) : observable F Y s = a-b*gap F z s := by
    unfold Y
    rw [map_sub,map_smul,map_smul,one_obs,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,x,
      smul_eq_mul,mul_one,smul_eq_mul]
  let T (i j : Fin n) := if j=i then Y else X
  have ht (i j) : (T i j).IsHermitian := by unfold T; split <;> assumption
  refine ⟨∑ i, wordOp (T i),fun t => ?_⟩
  rw [map_sum,ContinuousMap.sum_apply,variation]
  apply sum_congr rfl
  intro i hi
  have e : observable G (wordOp (T i)) t = ∏ j, observable F (T i j) (t j) :=
    word_response (projector F.v) (projector G.v) (by intros; simp [projector,copies.rays])
      (project_herm _) _ (ht i) _
  rw [e,← mul_prod_erase _ _ hi,show T i i = Y from if_pos rfl,y']
  congr 1
  exact prod_congr rfl fun j hj => by rw [show T i j = X from if_neg (mem_erase.mp hj).1,x]

/-- No fixed finite positive-weight one-site Werner frame can satisfy
the pooled condition for its independent products at all lengths. -/
theorem eventual (F : Frame S 1) (z : S) (w : S → ℝ) (hw : ∀ s, 0 < w s) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : Frame (Fin n → S) n, Copies F w G →
      ∃ (M : WordPOVM n Bool) (r : ListFn (Fin n → S) Bool),
        r ∈ tests G Bool ∧ G.μ.E (signedTotal (signed G M) r) < 0 := by
  obtain ⟨M,pos,neg⟩ := sign_choice F z
  obtain ⟨a,b,N,loss⟩ := exposed (fun s => w s * signed F M true s) (gap F z)
    (gap_nn F z) (fun s h => mul_pos (hw s) (pos s h))
    (fun s h => mul_neg_of_pos_of_neg (hw s) (neg s h))
    ⟨z,by rw [gap,same_y,sub_self]⟩ (other F z)
  refine ⟨N,fun n hn G copies => ?_⟩
  obtain ⟨D,e⟩ := score_exists copies z a b
  let q := signed G (allYes M n)
  let r : ListFn (Fin n → S) Bool := fun i => if i then observable G D else 0
  refine ⟨allYes M n,r,?_,?_⟩
  · intro i _
    cases i
    · exact ⟨0,map_zero (observable G)⟩
    · exact ⟨D,rfl⟩
  have h : G.μ.E (q true * |observable G D|) < 0 := by
    rw [copies.prior]
    simpa only [q,ContinuousMap.mul_apply,ContinuousMap.abs_apply,
      yes_product copies M,e,prod_mul_distrib,mul_assoc] using loss n hn
  have bound : signedTotal q r ≤ (2 : ℝ) • (q true * |observable G D|) := by
    apply ContinuousMap.le_def.mpr
    intro t
    have tot : ∑ i, q i t = 1 := response_sum _ _ G.trace_kernel t
    rw [Fintype.sum_bool] at tot
    have f : q false t = 1 - q true t := by linarith
    simp only [signedTotal,Fintype.sum_bool,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.abs_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
      r,if_true,Bool.false_eq_true,if_false,ContinuousMap.zero_apply,sub_self,abs_zero,
      mul_zero,zero_add,add_zero,sub_zero,zero_sub,abs_neg,f]
    linarith only [mul_nonneg (sq_nonneg (q true t)) (abs_nonneg (observable G D t))]
  apply lt_of_le_of_lt (G.μ.mono bound)
  rw [map_smul,smul_eq_mul]
  linarith only [h]

theorem six_eventual :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (M : WordPOVM n Bool) (r : ListFn (Six.BlockSeed n) Bool),
      r ∈ tests (Six.finiteFrame n) Bool ∧
      (Six.prior n).E (signedTotal (signed (Six.finiteFrame n) M) r) < 0 := by
  have p (s) : 0 < Six.atom s := by
    unfold Six.atom Six.scale Six.weight
    split <;> positivity
  obtain ⟨N,h⟩ := eventual Six.frame (((0,0),fun _ => 0),0,true) Six.atom p
  exact ⟨N,fun n hn => h n hn (Six.finiteFrame n) ⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩

end Werner.Merge.FiniteObstruction
