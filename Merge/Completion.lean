module

public import Merge.Damped
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
/-!
An all-length class of local experiments. At a site we may identify any two
letters whose off-diagonal entries are never tested. Each positive summand
of an effect may make a different choice. The seven-letter correlation matrix
has diagonal 1, off-diagonal −3/20 and eigenvalues 23/20 and 1/10.
-/

noncomputable section
open Finset
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Damped
variable {n : ℕ}

abbrev Color := Fin 7

private def scale := Real.sqrt (23/20)
private def offset := (Real.sqrt (1/10) - scale)/7
private def vector (a j : Color) := (if a=j then scale else 0) + offset

private theorem gram (a b : Color) :
    ∑ j, vector a j * vector b j = if a=b then 1 else -3/20 := by
  have h : 2*scale*offset + 7*offset^2 = -3/20 := by
    unfold offset scale
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/10),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23/20)]
  have e : scale^2 = 23/20 := Real.sq_sqrt (by norm_num)
  simp only [vector,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Color]
  by_cases u : a=b
  · subst b; simp; linarith
  · simp [u,Ne.symm u]; linarith

private def component (c : Letter → Color) (j : Color) (s : SiteSeed) : Vec :=
  match s.1 with
  | .inl _ => fun i => (vector (c i) j:ℂ) * bobAt s i
  | .inr (x,_) => if j = 0 then unitEntry x else 0

private theorem completion (s : SiteSeed) (c : Letter → Color) (i k : Letter)
    (h : i = k ∨ c i ≠ c k) :
    L s i k = ∑ j, pr (component c j s) i k := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [match_flat]
    have g : (∑ j, (vector (c i) j:ℂ) * (vector (c k) j:ℂ)) =
        if i=k then (1:ℂ) else -3/20 := by
      simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
      rcases h with rfl|d
      · simp [gram]
      have ne : i ≠ k := fun e => d (congrArg c e)
      simp [gram,d,ne]
    rw [← g,sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [component,pr,bobAt,w,map_mul,Complex.conj_ofReal]
    ring
  · rw [match_diag,diag_K]
    have e (j : Color) :
        pr (component c j (.inr (x,y),p)) i k =
          if j = 0 then (if x=i then unitEntry i k else 0) else 0 := by
      by_cases o : j = 0
      · subst j
        by_cases u : x=i
        · subst i
          simp [component,pr,unitEntry]
        · simp [component,pr,unitEntry,u]
      simp [component,pr,o]
    simp [e]

/-- The coloring can vary with the effect, its summand and the site. -/
def Supported (M : Op n) (c : Fin n → Letter → Color) : Prop :=
  ∀ i k, M i k ≠ 0 → ∀ s, i s = k s ∨ c s (i s) ≠ c s (k s)

private def identify (a b i : Letter) : Color :=
  let j := if i=a then b else i
  ⟨if j.val < a.val then j.val else j.val-1, by have := a.isLt; have := j.isLt; split <;> omega⟩

private theorem collision (a b i k : Letter) (ne : a ≠ b)
    (h : identify a b i = identify a b k) :
    i = k ∨ (i=a ∧ k=b) ∨ (i=b ∧ k=a) := by
  revert a b i k
  decide +kernel

/-- At each site the matrix leaves some unordered pair of letters unused.
The pair may depend on both the site and the positive summand. -/
def Missing (M : Op n) : Prop :=
  ∀ s : Fin n, ∃ a b : Letter, a ≠ b ∧ ∀ i k, M i k ≠ 0 →
    ¬ ((i s = a ∧ k s = b) ∨ (i s = b ∧ k s = a))

theorem missing_iff (M : Op n) :
    Missing M ↔ ∃ c, Supported M c := by
  constructor
  · intro h
    choose a b spec using h
    refine ⟨fun s => identify (a s) (b s),?_⟩
    intro i k nz s
    by_cases eq : i s = k s
    · exact Or.inl eq
    refine Or.inr fun ce => ?_
    exact (spec s).2 i k nz ((collision _ _ _ _ (spec s).1 ce).resolve_left eq)
  · rintro ⟨c,h⟩ s
    obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (c s) (by norm_num [Color,Letter])
    refine ⟨a,b,ne,?_⟩
    intro i k nz bad
    have p := h i k nz s
    rcases bad with ⟨r,t⟩|⟨r,t⟩ <;> simp [r,t,e,ne,Ne.symm ne] at p

private theorem expand (M : Op n) (c : Fin n → Letter → Color) (h : Supported M c)
    (z : Seeds n) :
    response (field n) M z =
      ∑ j : Fin n → Color, pureVal M fun s => component (c s) (j s) (z s) := by
  simp only [pureVal,← Complex.re_sum,response,reC_eval,evalC,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,tensor,ContinuousMap.prod_apply]
  congr 1
  rw [sum_comm (f:=fun (j : Fin n → Color) (i : Word n) =>
    ∑ k, M i k * ∏ s, pr (component (c s) (j s) (z s)) (k s) (i s))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f:=fun (j : Fin n → Color) (k : Word n) =>
    M i k * ∏ s, pr (component (c s) (j s) (z s)) (k s) (i s))]
  apply sum_congr rfl
  intro k _
  by_cases e : M i k = 0
  · simp [e]
  have eq (s : Fin n) : L (z s) (k s) (i s) =
      ∑ j, pr (component (c s) j (z s)) (k s) (i s) :=
    completion _ _ _ _ ((h i k e s).imp Eq.symm Ne.symm)
  change M i k * (∏ s, L (z s) (k s) (i s)) = _
  simp_rw [eq]
  rw [Fintype.prod_sum,mul_sum]

/-- Finite sums of positive operators with the specified support. -/
inductive Admissible : Op n → Prop where
  | piece (M : Op n) (c : Fin n → Letter → Color) (hm : M.PosSemidef)
      (hc : Supported M c) : Admissible M
  | add {P Q : Op n} (hp : Admissible P) (hq : Admissible Q) : Admissible (P+Q)

theorem Admissible.smul {M : Op n} (h : Admissible M) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (t • M) := by
  induction h with
  | piece M c hm hc =>
    refine .piece _ c (Matrix.PosSemidef.smul hm ht) ?_
    intro i k h
    exact hc i k (by intro e; exact h (by simp [e]))
  | add _ _ a b =>
    rw [smul_add]
    exact .add a b

theorem Admissible.sum {I : Type} (s : Finset I) (f : I → Op n)
    (h : ∀ i ∈ s, Admissible (f i)) : Admissible (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact .piece _ (fun _ _ => 0) .zero (by simp [Supported])
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih fun a ha => h a (mem_insert_of_mem ha))

theorem Admissible.nonneg {M : Op n} (h : Admissible M) (z : Seeds n) :
    0 ≤ response (field n) M z := by
  induction h with
  | piece M c hm hc =>
    rw [expand M c hc]
    exact sum_nonneg fun _ _ => pure_nn M hm _
  | @add P Q _ _ a b =>
    change 0 ≤ responseMap (field n) (P+Q) z
    rw [map_add,ContinuousMap.add_apply]
    exact add_nonneg a b

variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

def probabilities (M : WordPOVM n A) : ListFn (Seeds n) A := fun a => response (field n) (M.effects a)

theorem probabilities_sum (M : WordPOVM n A) (z : Seeds n) : ∑ a, probabilities M a z = 1 :=
  response_sum _ M (fun i y => normalized (y i)) z

theorem same_value (M : WordPOVM n A) (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    value (law n) (probabilities M) r = value (law n) (signedRow M) r := by
  change (law n).E (∑ a, probabilities M a * r a) = (law n).E (∑ a, signedRow M a * r a)
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  obtain ⟨D,e⟩ : r a ∈ LinearMap.range (testMap n) := hr a (Set.mem_univ _)
  rw [← e]
  exact (reproduce _ D (M.pos a).isHermitian).symm.trans
    (Lending.reproduce _ D (M.pos a).isHermitian)

variable [Nonempty A]

theorem below_ceiling (M : WordPOVM n A) (hm : ∀ a, Admissible (M.effects a))
    (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r := by
  rw [← same_value M r hr]
  exact prob_le (fun a => (hm a).nonneg) (probabilities_sum M) r

theorem simulated (M : WordPOVM n A) (hm : ∀ a, Admissible (M.effects a)) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A,
      J.law r = value (law n) (signedRow M) r :=
  ⟨Joint.of_le _ (value (law n) (probabilities M))
    (prob_le (fun a => (hm a).nonneg) (probabilities_sum M)), same_value M⟩

/-- Arbitrarily many copies and settings, with unrestricted joint POVMs for Bob. -/
theorem local_of_admissible [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (hm : ∀ x a, Admissible ((M x).effects a)) : InLocalHull (experiment M D) := by
  exact local_of_matrix_rows _ (law n) (answers D) (fun y => signedRow (M y)) (testMap n)
    (fun x a y b => Lending.reproduce _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b, rfl⟩) fun x => below_ceiling _ (hm x)

end Werner.Merge.Lending.Damped
