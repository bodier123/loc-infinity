module

public import Merge.Normalize
public import Merge.Lending

@[expose] public section
/-!
Every list of allowed scores has the same pair differences as the
probabilities of a single Bob POVM up to a common positive factor.
The signed total is homogeneous in those differences. Consequently
a negative pooled sum survives the restriction to unit reward for a match.
-/
noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Merge
variable {n : ℕ} {A : Type} [Fintype A] [Nonempty A]

theorem matching_povm (H : A → Op n) (hh : ∀ i, (H i).IsHermitian) :
    ∃ (D : WordPOVM n A) (c : ℝ), 0 < c ∧
      ∀ i j, D.effects i - D.effects j = c • (H i - H j) := by
  let m : ℝ := Fintype.card A
  have hm : 0 < m := by unfold m; positivity
  let avg := m⁻¹ • (∑ i, H i)
  let B (i) := H i - avg
  have herm (i : A) : (B i).IsHermitian := by
    simp only [IsHermitian,B,avg,conjTranspose_sub,conjTranspose_smul,star_trivial,
      conjTranspose_sum,(hh _).eq]
  have centered : ∑ i, B i = 0 := by
    simp only [B,sum_sub_distrib,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    change (∑ i, H i) - m • avg = 0
    unfold avg
    rw [smul_smul,mul_inv_cancel₀ hm.ne',one_smul,sub_self]
  let R := ∑ i, ∑ k, |(herm i).eigenvalues k|
  let K := 1+R
  have nr : 0 ≤ R := by unfold R; positivity
  have hk : 0 < K := by unfold K; positivity
  let t := 1/(2*K)
  have ht : 0 < t := by unfold t; positivity
  have tk : t*K = 1/2 := by unfold t; field_simp
  let op (i) : Op n := (2/m) • ((1/2:ℝ) • (1 : Op n) + t • B i)
  have pos (i : A) : (op i).PosSemidef := by
    apply Matrix.PosSemidef.smul _ (show 0 ≤ 2/m by positivity)
    apply shifted_positive (herm i)
    intro k
    have absle : |(herm i).eigenvalues k| ≤ K := by
      apply le_add_of_nonneg_of_le zero_le_one
      exact (single_le_sum (f:=fun j => |(herm i).eigenvalues j|)
        (fun _ _ => abs_nonneg _) (mem_univ k)).trans
        (single_le_sum (f:=fun a => ∑ j, |(herm a).eigenvalues j|)
          (fun _ _ => by positivity) (mem_univ i))
    have a := mul_le_mul_of_nonneg_left (abs_le.mp absle).1 ht.le
    rw [mul_neg,tk] at a
    linarith only [a]
  have total : ∑ i, op i = 1 := by
    unfold op
    rw [← Finset.smul_sum,sum_add_distrib,sum_const,← Finset.smul_sum,centered,smul_zero,add_zero,
      card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
    change (2/m * m * (1/2)) • (1:Op n) = 1
    rw [show 2/m * m * (1/2) = 1 by field_simp,one_smul]
  refine ⟨POVM.ofMatrices op pos total,(2/m)*t,by positivity,?_⟩
  intro i j
  change op i - op j = _
  simp only [op,← smul_sub,add_sub_add_left_eq_sub, B, sub_sub_sub_cancel_right,smul_smul]

namespace Lending

/-- A score change only has to hold on the support of the signed row. -/
theorem signedTotal_scale {Ω B : Type} [TopologicalSpace Ω] [Fintype B]
    (p g r : ListFn Ω B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j z, p i z ≠ 0 → p j z ≠ 0 → g i z - g j z = c * (r i z - r j z)) :
    signedTotal p g = c • signedTotal p r := by
  ext z
  simp only [signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.abs_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases a : p i z = 0
  · simp [a]
  by_cases b : p j z = 0
  · simp [b]
  rw [h _ _ _ a b,abs_mul,abs_of_nonneg hc,mul_left_comm]

theorem matching_total (M : WordPOVM n A) (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    ∃ (D : WordPOVM n A) (c : ℝ), 0 < c ∧
      (law n).E (signedTotal (signedRow M) (fun i => response (bob n) (D.effects i))) =
        c * (law n).E (signedTotal (signedRow M) r) := by
  obtain ⟨H,hh,hH⟩ := ray_hermitian_list (raysB n) (h:=r) (fun i => hr i (Set.mem_univ _))
  obtain ⟨D,c,hc,hD⟩ := matching_povm H hh
  refine ⟨D,c,hc,?_⟩
  let g := fun i => testMap n (D.effects i)
  have diff (i j) : g i - g j = c • (r i-r j) := by
    change testMap n (D.effects i) - testMap n (D.effects j) = _
    rw [← map_sub,hD,map_smul,map_sub]
    exact congrArg (fun x => c • x) (congrArg₂ (· - ·) (hH i) (hH j))
  have e : signedTotal (signedRow M) g = c • signedTotal (signedRow M) r := by
    apply signedTotal_scale _ _ _ hc.le
    intro i j z _ _
    exact congrArg (fun f : C(Seeds n,ℝ) => f z) (diff i j)
  change (law n).E (signedTotal _ g) = _
  rw [e,map_smul,smul_eq_mul]

theorem negative_matching (M : WordPOVM n A) (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A)
    (neg : (law n).E (signedTotal (signedRow M) r) < 0) :
    ∃ D : WordPOVM n A, (law n).E (signedTotal (signedRow M)
      (fun i => response (bob n) (D.effects i))) < 0 := by
  obtain ⟨D,c,hc,hd⟩ := matching_total M r hr
  exact ⟨D, hd.trans_lt (mul_neg_of_pos_of_neg hc neg)⟩

end Lending
end Werner.Merge
