module

public import Merge.AllN.Test
public import Werner.SeparableLocal

@[expose] public section
/-! Which direction of the equivalence can fail? A separable state stays
separable after regrouping any number of copies by laboratory. -/
noncomputable section
open Finset Filter
open scoped Kronecker ComplexOrder
namespace Werner.AllN
open Werner.Merge

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Each term of the expanded ensemble may use a different state at each site. -/
private theorem word_state {n : ℕ} (R : Fin n → MState ι) :
    ∃ P : MState (Fin n → ι), ∀ i k, P.m i k = ∏ s, (R s).m (i s) (k s) := by
  induction n with
  | zero =>
    refine ⟨MState.ofMatrix 1 Matrix.PosSemidef.one (by simp [Matrix.trace_one]), ?_⟩
    intro i k
    simp [MState.matrix_ofMatrix,Subsingleton.elim i k]
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (fun s => R s.succ)
    refine ⟨((R 0).prod P).reindex (Fin.consEquiv (fun _ : Fin (n+1) => ι)), ?_⟩
    intro i k
    rw [MState.reindex_matrix,MState.prod_m,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Fin.prod_univ_succ]
    exact congrArg ((R 0).m (i 0) (k 0) * ·) (hP (fun s => i s.succ) (fun s => k s.succ))

theorem separable_onWords {ρ : MState (ι × κ)} (h : QIT.IsSeparable.{0,0,0} ρ) (n : ℕ) :
    QIT.IsSeparable.{0,0,0} (onWords ρ n) := by
  classical
  obtain ⟨I, fI, w, t, hw, hs, ht, he⟩ :=
    mem_convexHull_iff_exists_fintype.mp ((separable_iff_hull _).mp h)
  change ∀ i, ∃ (R : MState ι) (S : MState κ), t i = (R.prod S).m at ht
  choose R S hRS using ht
  choose P hP using fun f : Fin n → I => word_state (R ∘ f)
  choose Q hQ using fun f : Fin n → I => word_state (S ∘ f)
  apply (separable_iff_hull _).mpr
  refine mem_convexHull_of_exists_fintype (fun f : Fin n → I => ∏ s, w (f s))
    (fun f => ((P f).prod (Q f)).m) (fun f => prod_nonneg fun _ _ => hw _) ?_
    (fun f => ⟨P f,Q f,rfl⟩) ?_
  · rw [← Fintype.prod_sum (fun _ : Fin n => w)]
    simp [hs]
  · ext ⟨i,j⟩ ⟨k,l⟩ : 1
    rw [onWords_apply,← he]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,hRS,MState.prod_m,
      Matrix.kroneckerMap_apply,hP,hQ,Function.comp_apply,Complex.ofReal_prod]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun f _ => by simp only [prod_mul_distrib]

theorem separable_localPowersOn {ρ : MState (ι × κ)} (h : QIT.IsSeparable.{0,0,0} ρ) :
    localPowersOn ρ :=
  fun n _ _ _ _ _ _ _ _ _ _ _ _ _ M D => measured_separable (separable_onWords h n) M D

/-- A direct refutation must exhibit the entangled-local direction, even
if its proof never displays a witness. Extraction here is classical. -/
theorem n12_iff_counterexample : (¬ LocEqSep8) ↔
    ∃ ρ : MState Pair, localPowers ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ := by
  constructor
  · intro h
    by_contra hn
    exact h fun ρ => ⟨fun loc => by
      by_contra ent
      exact hn ⟨ρ,loc,ent⟩, fun sep => separable_localPowersOn sep⟩
  · rintro ⟨ρ,loc,ent⟩
    exact refute_of_state loc ent

def FiniteCounterexample : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
    (ρ : MState (ι × κ)), localPowersOn ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ

theorem any_iff_counterexample : (¬ LocEqSep) ↔ FiniteCounterexample := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro ι κ _ _ _ _ ρ
    refine ⟨fun loc => ?_,separable_localPowersOn⟩
    by_contra ent
    exact hn ⟨ι,κ,_,_,_,_,ρ,loc,ent⟩
  · rintro ⟨ι,κ,_,_,_,_,ρ,loc,ent⟩
    exact refute_any loc ent

/-- Mathematical readings of the five questions, independent of the runner. -/
def Gate.Intent : Gate → Prop
  | .scale => ∃ s, Certified s ∧ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, C ≤ (n:ℝ) * s n
  | .werner => ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ ρ : MState Pair, ρ.m = family t ∧
      localPowers ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ
  | .w => localPowers wernerState ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState
  | .n12 => ∃ ρ : MState Pair, localPowers ρ ∧ ¬ QIT.IsSeparable.{0,0,0} ρ
  | .any => FiniteCounterexample

theorem Gate.claim_iff_intent (g : Gate) : g.Claim ↔ g.Intent := by
  cases g with
  | scale => exact exists_congr fun _ => and_congr_right fun _ => unbounded_iff
  | werner =>
    refine someWerner_iff.trans ⟨?_,?_⟩
    · rintro ⟨t,ht,ρ,e,h⟩
      exact ⟨t,ht,ρ,e,h,entangled_family ht.1 e⟩
    · rintro ⟨t,ht,ρ,e,h,_⟩
      exact ⟨t,ht,ρ,e,h⟩
  | w => exact ⟨fun h => ⟨h,witness.2.2⟩,fun h => h.1⟩
  | n12 => exact n12_iff_counterexample
  | any => exact any_iff_counterexample

theorem Gate.counterexample {g : Gate} (solves : g ≠ .scale) (h : g.Claim) :
    FiniteCounterexample :=
  any_iff_counterexample.mp (Gate.sound (b := .any) (by cases g <;> simp_all [Gate.meets]) h)

end Werner.AllN
