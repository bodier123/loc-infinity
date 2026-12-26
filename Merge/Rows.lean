module

public import Werner.SwapMenu
public import Werner.Quantum
public import Werner.Diagonal

@[expose] public section
/-! Support inequalities on the operator tests yield a single positive
functional on all continuous lists. The functional is the joint law of the
hidden input and the answer, in dual form. No Borel density is postulated. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge
variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]

abbrev ListFn (Ω A : Type) [TopologicalSpace Ω] := A → C(Ω,ℝ)
abbrev Form (Ω A : Type) [TopologicalSpace Ω] := ListFn Ω A →ₗ[ℝ] ℝ

def value (μ : Mean Ω) (p : ListFn Ω A) : Form Ω A where
  toFun h := μ.E (∑ i, p i * h i)
  map_add' h k := by simp only [Pi.add_apply, mul_add, sum_add_distrib, map_add]
  map_smul' c h := by simp only [Pi.smul_apply,mul_smul_comm,← smul_sum,map_smul,RingHom.id_apply]

def ceiling (μ : Mean Ω) (h : ListFn Ω A) := μ.E (Swap.top h)

theorem max_here (h : ListFn Ω A) (z : Ω) :
    ∃ i, Swap.top h z = h i z := by
  rw [Swap.top, ContinuousMap.sup'_apply]
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => h i z)
  exact ⟨i,hi⟩

theorem le_top (h : ListFn Ω A) (i : A) (z : Ω) : h i z ≤ Swap.top h z :=
  (ContinuousMap.le_def.mp (le_sup' h (mem_univ i))) z

theorem ceiling_smul (μ : Mean Ω) (c : ℝ) (hc : 0 < c) (h : ListFn Ω A) :
    ceiling μ (c • h) = c * ceiling μ h := by
  have he : Swap.top (c • h) = c • Swap.top h := by
    ext z
    obtain ⟨i,hi⟩ := max_here (c • h) z
    obtain ⟨j,hj⟩ := max_here h z
    apply le_antisymm
    · rw [hi]
      exact mul_le_mul_of_nonneg_left (le_top h i z) hc.le
    · rw [ContinuousMap.smul_apply,hj]
      exact le_top (c • h) j z
  rw [ceiling,he,map_smul,smul_eq_mul,ceiling]

theorem ceiling_add (μ : Mean Ω) (h k : ListFn Ω A) :
    ceiling μ (h+k) ≤ ceiling μ h + ceiling μ k := by
  unfold ceiling
  rw [← map_add]
  apply μ.mono
  apply ContinuousMap.le_def.mpr
  intro z
  obtain ⟨i,hi⟩ := max_here (h+k) z
  rw [hi]
  exact add_le_add (le_top h i z) (le_top k i z)

theorem prob_le {μ : Mean Ω} {p : ListFn Ω A} (hp : ∀ i z, 0 ≤ p i z)
    (hs : ∀ z, ∑ i, p i z = 1) (h : ListFn Ω A) :
    value μ p h ≤ ceiling μ h := by
  apply μ.mono
  apply ContinuousMap.le_def.mpr
  intro z
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  apply (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (le_top h i z) (hp i z))).trans
  rw [← sum_mul, hs, one_mul]

/-- The same functional works for every list, and has the specified marginal. -/
structure Joint (μ : Mean Ω) (A : Type) [Fintype A] [Nonempty A] where
  law : Form Ω A
  positive : ∀ h, (∀ i z, 0 ≤ h i z) → 0 ≤ law h
  marginal : ∀ f, law (fun _ => f) = μ.E f
  dominated : ∀ h, law h ≤ ceiling μ h

def Joint.of_le (μ : Mean Ω) (L : Form Ω A) (hL : ∀ h, L h ≤ ceiling μ h) :
    Joint μ A where
  law := L
  dominated := hL
  positive h hp := by
    have h0 : Swap.top (-h) ≤ 0 := by
      apply ContinuousMap.le_def.mpr
      intro z
      obtain ⟨i,hi⟩ := max_here (-h) z
      rw [hi]
      exact neg_nonpos.mpr (hp i z)
    have t := (hL (-h)).trans (μ.mono h0)
    simpa using t
  marginal f := by
    have hc (k : C(Ω,ℝ)) : L (fun _ => k) ≤ μ.E k := by
      have he : Swap.top (fun _ : A => k) = k := by
        ext z
        exact (max_here (fun _ : A => k) z).choose_spec
      simpa only [ceiling,he] using hL (fun _ => k)
    apply le_antisymm (hc _)
    have t : L (-(fun _ : A => f)) ≤ μ.E (-f) := hc (-f)
    simpa using t

/-- Hahn-Banach on the complete list. The optional retained law b is
any linear functional dominated by the same hidden maximum. -/
theorem extend_retained (μ : Mean Ω) (S : Submodule ℝ (ListFn Ω A))
    (p b : Form Ω A) (hb : ∀ h, b h ≤ ceiling μ h)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hs : ∀ h ∈ S, p h ≤ (1-α)*ceiling μ h + α*b h) :
    ∃ J : Joint μ A, (∀ h ∈ S, J.law h = p h) ∧
      ∀ h, (∀ i z, 0 ≤ h i z) → α*b h ≤ J.law h := by
  let N (h : ListFn Ω A) := (1-α)*ceiling μ h + α*b h
  have hom (c : ℝ) (hc : 0 < c) (h : ListFn Ω A) : N (c • h) = c * N h := by
    unfold N
    rw [ceiling_smul μ c hc, map_smul, smul_eq_mul]
    ring
  have add (h k : ListFn Ω A) : N (h+k) ≤ N h + N k := by
    unfold N
    rw [map_add]
    linarith only [mul_le_mul_of_nonneg_left (ceiling_add μ h k) (sub_nonneg.mpr ha')]
  obtain ⟨L,eq,dom⟩ := exists_extension_of_le_sublinear (p.toPMap S) N hom add
    (fun x => hs x.val x.property)
  have le (h) : L h ≤ ceiling μ h := by
    apply (dom h).trans
    unfold N
    linarith only [mul_le_mul_of_nonneg_left (hb h) ha]
  refine ⟨Joint.of_le μ L le,fun h hh => eq ⟨h,hh⟩,?_⟩
  intro h hpos
  have hc : ceiling μ (-h) ≤ 0 := by
    have u : Swap.top (-h) ≤ 0 := by
      apply ContinuousMap.le_def.mpr
      intro z
      obtain ⟨i,hi⟩ := max_here (-h) z
      rw [hi]
      exact neg_nonpos.mpr (hpos i z)
    exact (μ.mono u).trans_eq (map_zero _)
  have v := dom (-h)
  simp only [N,map_neg] at v
  change α*b h ≤ L h
  linarith only [v,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha') hc]

theorem extend (μ : Mean Ω) (S : Submodule ℝ (ListFn Ω A)) (p : Form Ω A)
    (hs : ∀ h ∈ S, p h ≤ ceiling μ h) :
    ∃ J : Joint μ A, ∀ h ∈ S, J.law h = p h := by
  obtain ⟨L,eq,dom⟩ := exists_extension_of_le_sublinear (p.toPMap S) (ceiling μ)
    (ceiling_smul μ) (ceiling_add μ) (fun x => hs x.val x.property)
  exact ⟨Joint.of_le μ L dom,fun h hh => eq ⟨h,hh⟩⟩

/-- All answer lists made of matrix tests, with a common hidden law. -/
def matrixTests {n : ℕ} (L : Op n →ₗ[ℝ] C(Ω,ℝ)) (A : Type) : Submodule ℝ (ListFn Ω A) :=
  Submodule.pi Set.univ (fun _ => LinearMap.range L)

theorem row_of_pairs {n : ℕ} (μ : Mean Ω) (p : ListFn Ω A)
    (hp : ∀ z, ∑ i, p i z = 1) (L : Op n →ₗ[ℝ] C(Ω,ℝ))
    (pair : ∀ i j D, 0 ≤ μ.E (p i * p j * |L D|))
    (r : ListFn Ω A) (hr : r ∈ matrixTests L A) :
    value μ p r ≤ ceiling μ r := by
  refine Werner.support μ p r (Swap.top r) hp (le_top r) ?_
  intro i j
  obtain ⟨D,hd⟩ := (LinearMap.range L).sub_mem
    (hr i (Set.mem_univ _)) (hr j (Set.mem_univ _))
  rw [← hd]
  exact pair _ _ D

/-- The same passage from rows to local tables for every signed prior.
The law and Bob's responses are fixed across every Alice question. -/
theorem local_of_matrix_rows {n : ℕ} {X Y B : Type} [Fintype X] [Fintype Y]
    [Fintype B] [Nonempty B] (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (p : X → ListFn Ω A) (L : Op n →ₗ[ℝ] C(Ω,ℝ))
    (born_eq : ∀ x a y b, P (a,b,x,y) = μ.E (p x a * R.p y b))
    (test : ∀ y b, R.p y b ∈ LinearMap.range L)
    (bound : ∀ x r, r ∈ matrixTests L A → value μ (p x) r ≤ ceiling μ r) :
    InLocalHull P := by
  apply local_of_rows _ μ R
  intro g x
  rw [score_identity _ μ R p born_eq]
  apply bound x (answerScore R g x)
  intro a _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ (test y b)

variable {n : ℕ} (F : Frame Ω n)

/-- Real parts of all matrix evaluations on the same hidden product rays. -/
def observable : Op n →ₗ[ℝ] C(Ω,ℝ) := responseMap (projector F.v)

def tests (F : Frame Ω n) (A : Type) : Submodule ℝ (ListFn Ω A) :=
  matrixTests (observable F) A

def signed (M : WordPOVM n A) : ListFn Ω A := fun a => response (kernel F.v) (M.effects a)

def Exact (M : WordPOVM n A) : Prop :=
  ∃ J : Joint F.μ A, ∀ h ∈ tests F A, J.law h = value F.μ (signed F M) h

theorem exact_iff (M : WordPOVM n A) :
    Exact F M ↔ ∀ h ∈ tests F A, value F.μ (signed F M) h ≤ ceiling F.μ h := by
  constructor
  · rintro ⟨J,he⟩ h hh
    rw [← he h hh]
    exact J.dominated h
  · exact extend _ _ _

theorem all_of_exact (h : ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A),
    Exact F M) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  exact local_of_matrix_rows _ F.μ (bobResponse F D) (fun y => signed F (M y))
    (observable F) (fun x a y b => signed_identity F _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b, rfl⟩) fun x => (exact_iff F (M x)).mp (h (M x))

end Werner.Merge
