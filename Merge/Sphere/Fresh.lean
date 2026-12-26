module

public import Merge.Sphere.Factor

@[expose] public section
/-!
Unconditional locality at arbitrary total length for adaptive measurements
on fresh blocks of at most thirty sites. The sphere prior is the same
for every tree, including trees which split the sites differently.
-/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Sphere
open Fresh
local instance : TopologicalSpace Seed := ⊥
local instance : DiscreteTopology Seed := ⟨rfl⟩
variable {n k m : ℕ} {A I : Type} [Fintype A] [Fintype I]
    (e : Fin n ≃ Fin k ⊕ Fin m)

def restrict (r : ListFn (Samples n) A) (x : Samples k) : ListFn (Samples m) A :=
  fun a => (r a).comp (embed e x)

def continuation (D : I → WordPOVM m A) (r : ListFn (Samples n) A) :
    ListFn (Samples k) I :=
  fun i => ⟨fun x => value (law m) (signedRow (D i)) (restrict e r x),
    continuous_of_discreteTopology⟩

omit [Fintype A] in
theorem restrict_mem (r : ListFn (Samples n) A) (hr : r ∈ testSpace n A) (x : Samples k) :
    restrict e r x ∈ testSpace m A := by
  intro a _
  obtain ⟨D,h⟩ : r a ∈ LinearMap.range (testMap n) := hr a (Set.mem_univ _)
  refine ⟨rightMatrix e D x,?_⟩
  ext y
  rw [restrict,ContinuousMap.comp_apply,← h]
  exact (right_test e D x y).symm

omit [Fintype I] in
theorem continuation_mem (D : I → WordPOVM m A) (r : ListFn (Samples n) A)
    (hr : r ∈ testSpace n A) : continuation e D r ∈ testSpace k I := by
  have matrix (a : A) : ∃ H, testMap n H = r a := hr a (Set.mem_univ _)
  choose H h using matrix
  intro i _
  refine ⟨∑ y : Samples m, mass y • ∑ a, signedRow (D i) a y • leftMatrix e (H a) y,?_⟩
  ext x
  change _ = (law m).E (∑ a, signedRow (D i) a * restrict e r x a)
  simp only [law,Six.discrete_apply]
  simp only [map_sum,map_smul,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,restrict,
    ContinuousMap.comp_apply,embed,ContinuousMap.coe_mk,← left_test, h]

theorem signed_branch (M : WordPOVM k I) (D : I → WordPOVM m A) (a : A)
    (x : Samples k) (y : Samples m) :
    signedRow (branch e M D) a (join e x y) =
      ∑ i, signedRow M i x * signedRow (D i) a y := by
  change responseMap (alice n) (∑ i, effect e (M.effects i) ((D i).effects a)) (join e x y) = _
  rw [map_sum,ContinuousMap.sum_apply]
  exact sum_congr rfl fun i _ => response_effect e _ _ (M.pos i).isHermitian x y

theorem branch_value (M : WordPOVM k I) (D : I → WordPOVM m A) (r : ListFn (Samples n) A) :
    value (law n) (signedRow (branch e M D)) r =
      (law k).E (∑ i, signedRow M i * continuation e D r i) := by
  change (law n).E (∑ a, signedRow (branch e M D) a * r a) = _
  rw [← (independent e).tower]
  congr 1
  ext x
  rw [(independent e).slice]
  change (law m).E ((∑ a, signedRow (branch e M D) a * r a).comp (embed e x)) = _
  have v (i : I) : continuation e D r i x =
      (law m).E (∑ a, signedRow (D i) a * restrict e r x a) := rfl
  have term (i : I) : signedRow M i x * continuation e D r i x =
      (law m).E (signedRow M i x • ∑ a, signedRow (D i) a * restrict e r x a) := by
    rw [v,map_smul,smul_eq_mul]
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,term,← map_sum]
  congr 1
  ext y
  simp only [ContinuousMap.comp_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    restrict,embed,ContinuousMap.coe_mk,signed_branch,sum_mul,ContinuousMap.smul_apply,
    smul_eq_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable [Nonempty A]

private theorem top_restrict (r : ListFn (Samples n) A) (x : Samples k) :
    (Swap.top r).comp (embed e x) = Swap.top (restrict e r x) := by
  ext y
  obtain ⟨a,h⟩ := max_here r (embed e x y)
  obtain ⟨b,t⟩ := max_here (restrict e r x) y
  change Swap.top r (embed e x y) = _
  exact le_antisymm (h.trans_le (le_top (restrict e r x) a y))
    (t.trans_le (le_top r b (embed e x y)))

/-- A physical realization of the abstract score induction. The only
constructors used are finish and pairs, so no reserve data are needed. -/
theorem play {M : WordPOVM n A} (h : Protocol 30 M)
    (r : ListFn (Samples n) A) (hr : r ∈ testSpace n A) :
    Play 231 (law n) (value (law n) (signedRow M) r) (Swap.top r) := by
  induction h with
  | finish n a =>
    classical
    have u (z : Samples n) : response (alice n) 1 z = 1 := by
      let P : WordPOVM n Unit := POVM.ofMatrices (fun _ => 1) (fun _ => .one) (by simp)
      simpa only [Fintype.sum_unique,P,POVM.effects_ofMatrices] using response_sum (alice n) P
        (fun _ _ => K_unit _) z
    have h (b : A) (z) : signedRow (stop n a) b z = if a=b then 1 else 0 := by
      by_cases t : a=b
      · simp [signedRow,stop,t,u]
      · simp [signedRow,stop,t,response,evalC]
    have eq : value (law n) (signedRow (stop n a)) r = (law n).E (r a) := by
      change (law n).E (∑ b, signedRow (stop n a) b * r b) = _
      congr 1
      ext z
      simp [h]
    rw [eq]
    exact .finish _ _ _ (ContinuousMap.le_def.mpr (le_top _ _))
  | @next n k m J _ e small M D _ ih =>
    rw [branch_value]
    apply Play.pairs (independent e) _ (signedRow M) (continuation e D r)
      (response_sum (alice k) M (fun _ _ => K_unit _))
    · intro i j
      have t := continuation_mem e D r hr
      obtain ⟨B,hb⟩ := (LinearMap.range (testMap k)).sub_mem
        (t i (Set.mem_univ _)) (t j (Set.mem_univ _))
      rw [← hb]
      exact pair_nonnegative _ _ B (M.pos i) (M.pos j) small
    · intro i x
      change Play _ _ _ ((Swap.top r).comp (embed e x))
      rw [top_restrict]
      exact ih i _ (restrict_mem e r hr x)

theorem adaptive_row {M : WordPOVM n A} (h : Protocol 30 M)
    (r : ListFn (Samples n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r :=
  (play h r hr).sound handles231

theorem adaptive_joint {M : WordPOVM n A} (h : Protocol 30 M) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A,
      J.law r = value (law n) (signedRow M) r :=
  extend _ _ _ (adaptive_row h)

theorem local_protocol {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B] [Nonempty B]
    (M : X → WordPOVM n A) (D : Y → WordPOVM n B) (h : ∀ x, Protocol 30 (M x)) :
    InLocalHull (experiment M D) := by
  exact local_of_matrix_rows _ (law n) (answers D) (fun y => signedRow (M y)) (testMap n)
    (fun x a y b => reproduce _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b,rfl⟩) fun x => adaptive_row (h x)

end Werner.Merge.Sphere
