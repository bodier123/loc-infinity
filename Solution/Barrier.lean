module

public import Solution.Cones
import Mathlib.Tactic.Positivity

/-!
# Two-sided obstruction for every entangled finite matrix

Both sides may use arbitrary signed weights, correlated across the
entire word. Only the local linear relations are required at each site.
The obstruction therefore does not apply to unrestricted Bell tables.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder Kronecker Matrix
namespace Werner.Probes
open Werner.Relations
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Pass (V : Finset (Vec ι)) (A : Mat ι) := ∀ v ∈ V, 0 ≤ eval (proj v) A

theorem Pass.smul {V : Finset (Vec ι)} {A : Mat ι} (h : Pass V A) {c : ℝ} (hc : 0 ≤ c) :
    Pass V (c • A) := by
  intro v hv
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg hc (h _ hv)

theorem finite_sign {H : Mat (ι × κ) →ₗ[ℝ] ℝ} (h : signOnProducts H) :
    ∃ (V : Finset (Vec ι)) (W : Finset (Vec κ)),
      ∀ (A : Mat ι) (B : Mat κ), A.IsHermitian → A ≠ 0 → B.IsHermitian → B ≠ 0 →
      Pass V A → Pass W B → H (A ⊗ₖ B) < 0 := by
  classical
  let K := (sphere ι ×ˢ sphere κ) ∩ {p | 0 ≤ H (p.1 ⊗ₖ p.2)}
  have hc : IsCompact K := ((sphere_compact ι).prod (sphere_compact κ)).inter_right
    (isClosed_le continuous_const (H.continuous_of_finiteDimensional.comp continuous_kron))
  let U (x : Vec ι × Vec κ) : Set (Mat ι × Mat κ) :=
    {p | eval (proj x.1) p.1 < 0} ∪ {p | eval (proj x.2) p.2 < 0}
  have op (x) : IsOpen (U x) :=
    (isOpen_lt ((eval (proj x.1)).continuous_of_finiteDimensional.comp continuous_fst)
      continuous_const).union (isOpen_lt
        ((eval (proj x.2)).continuous_of_finiteDimensional.comp continuous_snd) continuous_const)
  have cov : K ⊆ ⋃ x, U x := by
    intro p hp
    by_contra hn
    have h1 (x : Vec ι) : 0 ≤ eval (proj x) p.1 := le_of_not_gt fun hx =>
      hn (Set.mem_iUnion.mpr ⟨(x,0),Or.inl hx⟩)
    have h2 (y : Vec κ) : 0 ≤ eval (proj y) p.2 := le_of_not_gt fun hy =>
      hn (Set.mem_iUnion.mpr ⟨(0,y),Or.inr hy⟩)
    exact (h _ (psd_of_tests hp.1.1.1 h1) (sphere_ne hp.1.1) _
      (psd_of_tests hp.1.2.1 h2) (sphere_ne hp.1.2)).not_ge hp.2
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U op cov
  refine ⟨s.image Prod.fst,s.image Prod.snd,?_⟩
  intro A B ha hna hb hnb hv hw
  by_contra! hn
  have hk : (‖A‖⁻¹ • A, ‖B‖⁻¹ • B) ∈ K := by
    refine ⟨⟨on_sphere ha hna,on_sphere hb hnb⟩,?_⟩
    change 0 ≤ H ((‖A‖⁻¹ • A) ⊗ₖ (‖B‖⁻¹ • B))
    rw [smul_kronecker,kronecker_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hn)
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs hk)
  obtain ⟨hxs,he⟩ := Set.mem_iUnion.mp hx
  rcases he with he|he
  · exact (hv.smul (by positivity : 0 ≤ ‖A‖⁻¹) x.1 (mem_image_of_mem _ hxs)).not_gt he
  · exact (hw.smul (by positivity : 0 ≤ ‖B‖⁻¹) x.2 (mem_image_of_mem _ hxs)).not_gt he

variable [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

omit [Nonempty ι] in
private theorem from_prob {V V' : Finset (Vec ι)} (h : V ⊆ V') (p : Out V' → ℝ)
    (hp : p ∈ stdSimplex ℝ (Out V')) (he : Honors (equations (probe V')) p) :
    ∃ A : Mat ι, A.IsHermitian ∧ A ≠ 0 ∧ Pass V A ∧ ∀ x, eval (probe V' x) A = p x := by
  obtain ⟨A,ha,hA⟩ := (honors_iff _ (fun x => (probe_psd V' x).isHermitian) _).mp he
  have hn : A ≠ 0 := by
    intro e
    have ht := hp.2
    simp only [← hA,e,map_zero,sum_const_zero] at ht
    exact zero_ne_one ht
  have hv := prob_nonneg (V:=V') (A:=A) (fun i => by rw [hA]; exact hp.1 _)
  exact ⟨A,ha,hn,fun v hv' => hv v (h hv'),hA⟩

theorem separated_measurements {T : Mat (ι × κ)} (ht : T ∈ density (ι × κ))
    (he : T ∉ convexHull ℝ (productSet ι κ)) :
    ∃ (V : Finset (Vec ι)) (W : Finset (Vec κ)), V.Nonempty ∧ W.Nonempty ∧
      ∃ h, Separates (equations (probe V)) (equations (probe W)) h ∧
      0 < score h (joint (probe V) (probe W) T) := by
  obtain ⟨H,hH,hw⟩ := witness ht.2 he
  obtain ⟨A,B,hab⟩ := finite_sign hw
  obtain ⟨V,hv,hV⟩ := enlarge A
  obtain ⟨W,hw,hW⟩ := enlarge B
  obtain ⟨h,hh⟩ := score_representation hV hW H
  refine ⟨V,W,hV.nonempty,hW.nonempty,h,?_,by rw [hh T ht.1.isHermitian]; exact hH⟩
  intro p hp q hq ep eq
  obtain ⟨R,hr,nr,pr,er⟩ := from_prob hv p hp ep
  obtain ⟨S,hs,ns,ps,es⟩ := from_prob hw q hq eq
  have hneg := hab R S hr nr hs ns pr ps
  rw [← hh _ (kron_herm hr hs)] at hneg
  simp only [score,joint_product _ _ (fun x => (probe_psd V x).isHermitian) R S hr,er,es] at hneg
  exact hneg

def Costly {X Y : Type} [Fintype X] [Fintype Y] (M : X → Mat ι) (D : Y → Mat κ)
    (T : Mat (ι × κ)) (r : ℝ) : Prop :=
  ∀ (n : ℕ) {Z : Type} [Fintype Z] (w : Z → ℝ) (p : Z → Seq X n → ℝ) (q : Z → Seq Y n → ℝ),
      (∀ z, LinearSlices M (p z)) → (∀ z, LinearSlices D (q z)) →
      (∀ x y, (∑ z, w z * (p z x * q z y)) = repeatScore n (joint M D T) x y) →
      r^n ≤ ∑ z, |w z| * (tv (p z) * tv (q z))

theorem barrier {T : Mat (ι × κ)} (ht : T ∈ density (ι × κ))
    (he : T ∉ convexHull ℝ (productSet ι κ)) :
    ∃ (V : Finset (Vec ι)) (W : Finset (Vec κ)), V.Nonempty ∧ W.Nonempty ∧
      ∃ r : ℝ, 1 < r ∧ Costly (probe V) (probe W) T r := by
  obtain ⟨V,W,hv,hw,h,hs,hg⟩ := separated_measurements ht he
  let _ : Nonempty ↥V := hv.to_subtype
  let _ : Nonempty ↥W := hw.to_subtype
  have total := (joint_total _ _ (probe_sum hv) (probe_sum hw) T).trans
    (show T.trace.re = 1 by rw [ht.2,Complex.one_re])
  obtain ⟨r,hr,hb⟩ := explosion hs hg total
  refine ⟨V,W,hv,hw,r,hr,?_⟩
  intro n Z _ w p q hp hq
  exact hb n w p q (fun z => satisfies_linear (hp z)) (fun z => satisfies_linear (hq z))

end Werner.Probes
