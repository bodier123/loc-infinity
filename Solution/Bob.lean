module

public import Solution.Masks

/-!
# Bob's resolutions

A label records a mask and two strings of replies. Each elementary
vector in the label uses one of those strings at all the retained
sites. This lets every pair of elementary vectors in the same mask
share a label, without any orthogonality requirement on the strings.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Werner.Exclusion

abbrev Label (I Z : Type) := Finset I × (I → Z) × (I → Z)

namespace Program
variable {K I Y Z : Type} [Fintype K] [Fintype I]
  [DecidableEq K] [DecidableEq I] {r : ℕ} {q : Y → ℝ} {θ : ℝ}
  (p : Program K Y Z) (w : I → Y)

def pool (F : Finset I) (i : I) : Set (Vec K) :=
  if i ∈ F then {v | p.miss (w i) *ᵥ v = v}
    else {v | ∃ z, v ∈ p.X (w i) z}

def uses (F : Finset I) (a : I → Z) (u : I → Vec K) :=
  ∀ i ∉ F, u i ∈ p.X (w i) (a i)

omit [Fintype I] in
theorem can_name [Nonempty Z] {F : Finset I} {u : I → Vec K}
    (hu : ∀ i, u i ∈ p.pool w F i) : ∃ a : I → Z, p.uses w F a u := by
  classical
  have h (i) : ∃ z, i ∉ F → u i ∈ p.X (w i) z := by
    by_cases hi : i ∈ F
    · exact ⟨Classical.arbitrary _,fun no => (no hi).elim⟩
    · obtain ⟨z,hz⟩ := (show ∃ z, u i ∈ p.X (w i) z by simpa [pool,hi] using hu i)
      exact ⟨z,fun _ => hz⟩
  choose a ha using h
  exact ⟨a,ha⟩

theorem mask_keeps {F : Finset I} {u : I → Vec K}
    (hu : ∀ i, u i ∈ p.pool w F i) : p.mask w F *ᵥ tensor u = tensor u := by
  rw [mask,box_vec]
  congr 1
  funext i
  by_cases hi : i ∈ F
  · simpa only [factor,pool,if_pos hi,Set.mem_ofPred_eq] using hu i
  · obtain ⟨z,hz⟩ := (show ∃ z, u i ∈ p.X (w i) z by simpa [pool,hi] using hu i)
    simpa only [factor,if_neg hi] using p.fix _ _ _ hz

theorem mask_col (F : Finset I) (j : I → K) :
    (p.mask w F).col j ∈ Submodule.span ℂ (words (p.pool w F)) := by
  rw [mask,tensor_col]
  apply tensor_span
  intro i
  rw [← mulVec_single_one]
  by_cases hi : i ∈ F
  · apply Submodule.subset_span
    simp only [factor,pool,if_pos hi,Set.mem_ofPred_eq,mulVec_mulVec,p.miss_sq]
  · simp only [factor,pool,if_neg hi]
    exact p.span _ _

variable [Fintype Y] [DecidableEq Y] (t : Tilt q r θ)

/-- Inactive masks have no allowed vector. -/
def bob (w : I → Y) (c : Label I Z) : Set (Vec (I → K)) :=
  {v | t.charge w c.1 < 1 ∧ ∃ u, v = tensor u ∧ (∀ i, u i ∈ p.pool w c.1 i) ∧
    (p.uses w c.1 c.2.1 u ∨ p.uses w c.1 c.2.2 u)}

theorem bob_resolves [Nonempty Z] :
    Resolves (p.accept t w) (fun c => rays (p.bob t w c)) := by
  apply resolves_of_pairs (p.accept_pos t w).isHermitian
  · rintro c _ ⟨h, u,rfl,hu,_⟩
    have e := congrArg (fun M : Mat (I → K) => M *ᵥ tensor u) (p.accept_mask t w h)
    change (p.accept t w * p.mask w c.1) *ᵥ tensor u = p.mask w c.1 *ᵥ tensor u at e
    rwa [← mulVec_mulVec,p.mask_keeps w hu] at e
  · intro L hL
    by_contra! h
    apply hL
    rw [accept,map_sum]
    apply sum_eq_zero
    intro F hF
    have hf := (mem_filter.mp hF).2
    have van : ∀ u ∈ words (p.pool w F), ∀ v ∈ words (p.pool w F), L (dyad u v) = 0 := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      obtain ⟨a,ha⟩ := p.can_name w hu
      obtain ⟨b,hb⟩ := p.can_name w hv
      exact h (F,a,b) _ ⟨hf,u,rfl,hu,Or.inl ha⟩ _ ⟨hf,v,rfl,hv,Or.inr hb⟩
    rw [← projection_columns (p.mask_pos w F).isHermitian (p.mask_sq w F),map_sum]
    exact sum_eq_zero fun j _ => dyad_span van (p.mask_col w F j) (p.mask_col w F j)

end Program
end Werner.Exclusion
