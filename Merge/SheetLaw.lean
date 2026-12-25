module

public import Werner.Alignment

@[expose] public section
/-! Lift the two endpoints on each axis to a common law on deterministic
strategies. Both marginals and total mass are carried by one linear map. -/
noncomputable section
open Finset Classical
namespace Werner.Alignment
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def decode : (Table X Y A B → ℝ) →ₗ[ℝ] ℝ × Behavior X Y A B where
  toFun p := ∑ t, p t • ((1:ℝ), deterministic t)
  map_add' p q := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c p := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,
    mul_smul,Finset.smul_sum]

theorem decode_iff (p : Table X Y A B → ℝ) (P : Behavior X Y A B) :
    decode p = (1,P) ↔ ∑ t, p t = 1 ∧ ∑ t, p t • deterministic t = P := by
  rw [Prod.ext_iff]
  simp [decode,Prod.fst_sum,Prod.snd_sum]

theorem full_law {P : Behavior X Y A B} (h : InLocalHull P) :
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,P) := by
  change P ∈ convexHull ℝ (Set.range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B))) at h
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,h₁,rfl⟩ := h
  let p := (s : Set (Table X Y A B)).indicator w
  have hp : ∑ i, p i = 1 := by simpa [p,Finset.sum_indicator_subset _ s.subset_univ] using h₁
  refine ⟨p,?_,(decode_iff _ _).mpr ⟨hp,?_⟩⟩
  · intro i
    by_cases hi : i ∈ s <;> simp [p,hi,hw]
  · rw [Finset.affineCombination_indicator_subset _ _ s.subset_univ,
      Finset.affineCombination_eq_linear_combination _ _ _ hp]

theorem one_law {ι : Type} (s : Finset ι) (P : Behavior X Y A B)
    (D : ι → Behavior X Y A B) (k : ι → ℝ) (pos : ∀ i, 0 < k i)
    (budget : 2 * ∑ i ∈ s, k i ≤ 1) (base : InLocalHull P)
    (ends : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ 1 → InLocalHull (P + (t/k i) • D i)) :
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,P) ∧
      ∀ ξ : ι → ℝ, (∀ i ∈ s, |ξ i| ≤ 1) → ∃ q : Table X Y A B → ℝ,
        0 ≤ q ∧ decode q = (1,P + ∑ i ∈ s, ξ i • D i) ∧
        ∀ t, p t/2 ≤ q t ∧ q t ≤ 3*p t/2 := by
  obtain ⟨p₀,h₀,e₀⟩ := full_law base
  have both (i) (t : ℝ) (ht : |t| ≤ 1) : ∃ a : Table X Y A B → ℝ,
      0 ≤ a ∧ (i ∈ s → decode a = (1,P + (t/k i) • D i)) := by
    by_cases hi : i ∈ s
    · obtain ⟨a,ha,ea⟩ := full_law (ends i hi t ht)
      exact ⟨a,ha,fun _ => ea⟩
    exact ⟨p₀,h₀,fun h => (hi h).elim⟩
  choose a ha ea using fun i => both i 1 (by norm_num)
  choose b hb eb using fun i => both i (-1) (by norm_num)
  let R := (1-2*∑ i ∈ s, k i) • p₀
  let p := R + ∑ i ∈ s, k i • (a i + b i)
  have hr : 0 ≤ R := smul_nonneg (sub_nonneg.mpr budget) h₀
  have hp : 0 ≤ p := add_nonneg hr (sum_nonneg fun i _ =>
    smul_nonneg (pos i).le (add_nonneg (ha i) (hb i)))
  have ep : decode p = (1,P) := by
    have e (i) (hi : i ∈ s) : decode (k i • (a i + b i)) = k i • ((1:ℝ),P) + k i • ((1:ℝ),P) := by
      rw [map_smul,map_add,ea i hi,eb i hi]
      ext <;> simp [neg_div,neg_smul] <;> ring
    rw [show p = R + ∑ i ∈ s, k i • (a i + b i) from rfl, map_add,map_sum,
      sum_congr rfl e,sum_add_distrib,← Finset.sum_smul]
    unfold R
    rw [map_smul,e₀]
    module
  refine ⟨p,hp,ep,?_⟩
  intro ξ hξ
  let q := p + (1/2:ℝ) • ∑ i ∈ s, (k i * ξ i) • (a i - b i)
  have limits (t) : p t/2 ≤ q t ∧ q t ≤ 3*p t/2 := by
    have h := reweight s k (fun i => a i t) (fun i => b i t) ξ (R t) (hr t)
      (fun i _ => (pos i).le) (fun i _ => ha i t) (fun i _ => hb i t) hξ
    simpa only [p,q,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
      one_div,inv_mul_eq_div] using h
  refine ⟨q,fun t => le_trans (div_nonneg (hp t) (by norm_num)) (limits t).1,?_,limits⟩
  have e (i) (hi : i ∈ s) :
      (1/2:ℝ) • decode ((k i * ξ i) • (a i - b i)) = ((0:ℝ),ξ i • D i) := by
    rw [map_smul,map_sub,ea i hi,eb i hi]
    ext <;> simp
    field_simp [(pos i).ne']
    ring
  unfold q
  rw [map_add,ep,map_smul,map_sum,Finset.smul_sum,sum_congr rfl e]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

end Werner.Alignment
