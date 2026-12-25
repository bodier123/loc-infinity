module

public import Werner.Transfer
public import QuantumLib.LeanQIT.Nonlocality.Bell
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
/-!
Finite Bell locality as membership in the convex hull of full deterministic
tables. No table law is fixed in advance. Separation uses arbitrary real
scores, with the question weights absorbed into the scores.
-/
noncomputable section
open Finset
namespace Werner

abbrev Cells := QIT.Bell.BellIndex.{0,0,0,0}
abbrev Table := QIT.Bell.DeterministicStrategy.{0,0,0,0}
/-- Signed arrays are needed for variations and for real Bell functionals. -/
abbrev Behavior (X Y A B : Type) := Cells X Y A B → ℝ

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

open Classical in
abbrev deterministic (f : Table X Y A B) : Behavior X Y A B :=
  (QIT.Bell.deterministicBehavior f).realTable

open Classical in
/-- QuantumLib's local polytope, also applicable before positivity is known. -/
abbrev InLocalHull (P : Behavior X Y A B) : Prop :=
  P ∈ convexHull ℝ QIT.Bell.deterministicTables

theorem deterministic_apply (f : Table X Y A B) (x : X) (a : A) (y : Y) (b : B)
    [DecidableEq A] [DecidableEq B] :
    deterministic f (a,b,x,y) = if a = f.1 x then (if b = f.2 y then 1 else 0) else 0 := by
  simp only [deterministic, QIT.Bell.Behavior.realTable, QIT.Bell.deterministicBehavior]
  split_ifs <;> simp_all

theorem local_iff [dA : DecidableEq A] [dB : DecidableEq B] (p : QIT.Bell.Behavior X Y A B) :
    InLocalHull p.realTable ↔ QIT.Bell.IsLocal p := by
  rw [QIT.Bell.isLocal_iff_mem_convexHull]
  unfold InLocalHull
  have eq (d e : DecidableEq A) (f g : DecidableEq B) :
      @QIT.Bell.deterministicTables X Y A B _ _ _ _ d f =
      @QIT.Bell.deterministicTables X Y A B _ _ _ _ e g := by
    rw [Subsingleton.elim d e, Subsingleton.elim f g]
  exact iff_of_eq (congrArg (fun S => p.realTable ∈ convexHull ℝ S) (eq _ _ _ _))

def rowScore (P g : Behavior X Y A B) (x : X) :=
  ∑ a, ∑ y, ∑ b, P (a,b,x,y) * g (a,b,x,y)

def score (P g : Behavior X Y A B) := ∑ x, rowScore P g x

theorem score_det (f : Table X Y A B) (g : Behavior X Y A B) :
    score (deterministic f) g = ∑ x, ∑ y, g (f.1 x,f.2 y,x,y) := by
  classical
  unfold score rowScore
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f.1 x)]
  · simp [deterministic_apply,ite_mul]
  · intro a _ h; simp [deterministic_apply,h]
  · simp

theorem score_linear (L : Behavior X Y A B →L[ℝ] ℝ) :
    ∃ g : Behavior X Y A B, ∀ P, L P = score P g := by
  classical
  refine ⟨fun c => L (Pi.single c 1), fun P => ?_⟩
  have he : P = ∑ c, P c • (Pi.single c 1 : Behavior X Y A B) := by
    ext c
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]
  let e : Cells X Y A B ≃ X × A × Y × B :=
    ⟨fun ⟨a,b,x,y⟩ => (x,a,y,b), fun ⟨x,a,y,b⟩ => (a,b,x,y), fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, score, rowScore]

/-- Quantifier exchange: a possibly different winning strategy for each
linear test implies existence of one distribution for all tests. -/
theorem local_of_tests (P : Behavior X Y A B)
    (h : ∀ (g : Behavior X Y A B) (u : ℝ),
      (∀ f : Table X Y A B, score (deterministic f) g ≤ u) → score P g ≤ u) :
    InLocalHull P := by
  classical
  change P ∈ convexHull ℝ (Set.range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B)))
  by_contra hn
  obtain ⟨L,u,hL,hP⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (((Set.finite_range _).isCompact_convexHull ℝ).isClosed) hn
  obtain ⟨g,hg⟩ := score_linear L
  rw [hg] at hP
  apply (not_le.mpr hP)
  apply h g
  intro f
  rw [← hg]
  exact (hL _ (subset_convexHull ℝ _ (Set.mem_range_self f))).le

variable {Ω : Type} [TopologicalSpace Ω]
/-- Bob can have arbitrary joint responses on the entire seed. -/
structure Bob (Ω Y B : Type) [TopologicalSpace Ω] [Fintype B] where
  p : Y → B → C(Ω,ℝ)
  nonneg : ∀ y b z, 0 ≤ p y b z
  norm : ∀ y z, ∑ b, p y b z = 1

def answerScore (R : Bob Ω Y B) (g : Behavior X Y A B) (x : X) (a : A) : C(Ω,ℝ) :=
  ∑ y, ∑ b, g (a,b,x,y) • R.p y b

variable [Nonempty A] [Nonempty B]

def best (R : Bob Ω Y B) (g : Behavior X Y A B) (x : X) : C(Ω,ℝ) :=
  univ.sup' univ_nonempty (answerScore R g x)

omit [Fintype X] [Nonempty B] in
theorem answer_le_best (R : Bob Ω Y B) (g : Behavior X Y A B) (x : X)
    (a : A) (z : Ω) : answerScore R g x a z ≤ best R g x z :=
  (ContinuousMap.le_def.mp (Finset.le_sup' (answerScore R g x) (mem_univ a))) z

theorem best_le (R : Bob Ω Y B) (g : Behavior X Y A B) (u : ℝ)
    (h : ∀ f : Table X Y A B, score (deterministic f) g ≤ u) (z : Ω) :
    ∑ x, best R g x z ≤ u := by
  classical
  have ha (x : X) : ∃ a, best R g x z = answerScore R g x a z := by
    rw [best,ContinuousMap.sup'_apply]
    obtain ⟨a,_,h⟩ := exists_mem_eq_sup' (univ_nonempty (α:=A)) (fun a => answerScore R g x a z)
    exact ⟨a,h⟩
  choose s hs using ha
  let v y b := ∑ x, g (s x,b,x,y)
  have hb (y : Y) : ∃ b, ∀ c, v y c ≤ v y b := by
    obtain ⟨b,_,hb⟩ := exists_max_image univ (v y) univ_nonempty
    exact ⟨b,fun c => hb c (mem_univ _)⟩
  choose t ht using hb
  have bound := h (s,t)
  rw [score_det,sum_comm] at bound
  apply le_trans _ bound
  simp only [hs, answerScore, ContinuousMap.sum_apply, ContinuousMap.smul_apply,smul_eq_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [sum_comm]
  change (∑ b, ∑ x, g (s x,b,x,y) * R.p y b z) ≤ v y (t y)
  calc
    _ ≤ ∑ b, v y (t y) * R.p y b z := by
      apply sum_le_sum
      intro b _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (ht _ _) (R.nonneg _ _ _)
    _ = v y (t y) := by rw [← mul_sum,R.norm,mul_one]

/-- A common prior and the per-question support inequalities imply ordinary
Bell locality, including a *single* joint law of the two full answer tables. -/
theorem local_of_rows (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (h : ∀ (g : Behavior X Y A B) (x : X), rowScore P g x ≤ μ.E (best R g x)) :
    InLocalHull P := by
  apply local_of_tests
  intro g u hu
  apply (sum_le_sum (s:=univ) (fun x _ => h g x)).trans
  rw [← map_sum]
  calc
    _ ≤ μ.E (ContinuousMap.const Ω u) := by
      apply μ.mono
      apply ContinuousMap.le_def.mpr
      intro z
      rw [ContinuousMap.sum_apply]
      exact best_le R g u hu z
    _ = u := μ.const u

omit [Fintype X] [Nonempty A] [Nonempty B] in
theorem score_identity (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (p : X → A → C(Ω,ℝ))
    (h : ∀ x a y b, P (a,b,x,y) = μ.E (p x a * R.p y b))
    (g : Behavior X Y A B) (x : X) :
    rowScore P g x = μ.E (∑ a, p x a * answerScore R g x a) := by
  simp only [rowScore,answerScore,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,h]
  simp only [mul_comm]

/-- Conditional 231-copy theorem. The moment identity, normalization and
one-site analytic comparison witnesses must be supplied by a concrete model. -/
theorem local_of_certificates (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (p : X → A → C(Ω,ℝ)) {n : ℕ} (hn : n ≤ 231)
    (norm : ∀ x z, ∑ a, p x a z = 1)
    (repr : ∀ x a y b, P (a,b,x,y) = μ.E (p x a * R.p y b))
    (cert : ∀ (g : Behavior X Y A B) (x : X), PairData μ n (p x) (answerScore R g x)) :
    InLocalHull P := by
  apply local_of_rows P μ R
  intro g x
  rw [score_identity P μ R p repr g x]
  exact certified_support hn μ _ _ _ (norm x) (answer_le_best R g x) (cert g x)

end Werner
