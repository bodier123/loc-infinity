module

public import Solution.Probabilities
public import Solution.Select
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allowing the signed identities to miss part of Bob's space

Write Q+F=I for the target and its complement. On a word with fewer
than r targets we can always report failure. Multiplying by q^r and
expanding a product bounds this probability uniformly over the menu.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Werner.Exclusion
variable {H K I A B : Type} [Fintype H] [Fintype K] [Fintype I]
  [DecidableEq H] [DecidableEq K] [DecidableEq I] [Fintype A] [Fintype B]
  {T : Mat (H × K)} {e q : ℝ} {r : ℕ}

private theorem cost_bound (hT : T.PosSemidef) (h1 : T.trace = 1)
    (Q F : I → Mat K) (hQ : ∀ i, (Q i).PosSemidef) (hF : ∀ i, (F i).PosSemidef)
    (norm : ∀ i, Q i + F i = 1) (cost : ∀ i, marginal T (F i) ≤ e)
    (hq : 0 < q) (hq' : q ≤ 1)
    (S t : Finset I) (ht : t ⊆ S) (hl : t.card < r) :
    q^r * marginal (copies I T)
      (box (fun i => if i ∈ t then Q i else if i ∈ S then F i else 1)) ≤
      (∏ _i ∈ t, q) * ∏ _i ∈ S \ t, e := by
  let w (i) := if i ∈ t then Q i else if i ∈ S then F i else 1
  have hw (i) : (w i).PosSemidef := by
    unfold w
    split_ifs
    · exact hQ i
    · exact hF i
    · exact PosSemidef.one
  let f (i) := marginal T (w i)
  have nonneg (i) : 0 ≤ f i := marginal_pos hT (hw i)
  have hu : ∏ i, f i = (∏ i ∈ S \ t, f i) * ∏ i ∈ t, f i := by
    rw [prod_sdiff ht,← prod_sdiff (subset_univ S)]
    have eq : ∏ i ∈ univ \ S, f i = 1 := by
      refine prod_eq_one fun i hi => ?_
      have h := (mem_sdiff.mp hi).2
      simp only [f,w,if_neg (mt (@ht i) h),if_neg h,marginal_one _ h1]
    rw [eq,one_mul]
  have lo : (∏ i ∈ S \ t, f i) ≤ ∏ _i ∈ S \ t, e := by
    apply prod_le_prod (fun i _ => nonneg i)
    intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    simpa only [f,w,if_neg hn,if_pos hs] using cost i
  have hi : (∏ i ∈ t, f i) ≤ 1 := by
    apply prod_le_one (fun i _ => nonneg i)
    intro i hi
    have eq := congrArg (marginal T) (norm i)
    rw [map_add,marginal_one _ h1] at eq
    simp only [f,w,if_pos hi]
    exact (le_add_of_nonneg_right (marginal_pos hT (hF i))).trans_eq eq
  rw [marginal_box hT hw,hu]
  have hpow : q^r ≤ ∏ _i ∈ t, q := by
    rw [prod_const]
    exact pow_le_pow_of_le_one hq.le hq' hl.le
  have low := prod_nonneg (s:=S \ t) (fun i _ => nonneg i)
  exact mul_le_mul hpow ((mul_le_of_le_one_right low hi).trans lo)
    (mul_nonneg low (prod_nonneg (fun i _ => nonneg i)))
    (prod_nonneg (fun _ _ => hq.le))

theorem with_failure {p : A → I → Mat K → Prop} (hT : T.PosSemidef) (h1 : T.trace = 1)
    (o : I → Offer K B r) (F : I → Mat K) (hF : ∀ i, (F i).PosSemidef)
    (norm : ∀ i, (o i).target + F i = 1) (cost : ∀ i, marginal T (F i) ≤ e)
    (he : 0 ≤ e) (hq : 0 < q) (hq' : q ≤ 1)
    (S : Finset I) (h : ∀ i ∈ S, Fits p o i) (hr : 0 < r) :
    ∃ M : Option A → Mat (I → K), (∀ a, (M a).PosSemidef) ∧ (∑ a, M a = 1) ∧
      (∀ a, Piece (p a) (M (some a))) ∧
      marginal (copies I T) (M none) ≤ (q^r)⁻¹ * (q+e)^S.card := by
  let W (i) := if i ∈ S then F i else 1
  have hw (i) : (W i).PosSemidef := by
    unfold W
    split
    · exact hF i
    · exact PosSemidef.one
  let f (t : Finset I) := box (fun i => if i ∈ t then (o i).target else W i)
  let good := S.powerset.filter (fun t => r ≤ t.card)
  let bad := S.powerset.filter (fun t => ¬ r ≤ t.card)
  have full : (∑ t ∈ good, f t) + (∑ t ∈ bad, f t) = 1 := by
    unfold good bad f W
    rw [sum_filter_add_sum_filter_not,← box_expand]
    simp only [norm,ite_self,box_one]
  have valid : Plays p (∑ t ∈ good, f t) := by
    apply Plays.sum
    intro t ht
    obtain ⟨ht',hr'⟩ := mem_filter.mp ht
    exact select_site o t W hw (fun i hi => h i (mem_powerset.mp ht' hi)) hr hr'
  obtain ⟨g,hg,eg⟩ := valid
  let fail := ∑ t ∈ bad, f t
  refine ⟨fun opt => Option.elim opt fail g,?_,?_,hg,?_⟩
  · rintro (_|a)
    · apply Matrix.posSemidef_sum
      intro t _
      apply box_psd
      intro i
      split
      · exact (o i).target_pos
      · exact hw i
    · exact (hg a).psd
  · rw [Fintype.sum_option]
    change fail + (∑ a, g a) = 1
    rw [eg,add_comm]; exact full
  · change marginal (copies I T) fail ≤ _
    rw [le_inv_mul_iff₀ (by positivity)]
    unfold fail
    rw [map_sum,mul_sum]
    have eq : (q+e)^S.card = ∑ t ∈ S.powerset, (∏ _i ∈ t, q) * ∏ _i ∈ S \ t, e := by
      rw [← prod_add,prod_const]
    rw [eq]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun t => ¬ r ≤ t.card) S.powerset)
      (fun _ _ _ => by positivity))
    intro t ht
    obtain ⟨ht',hl⟩ := mem_filter.mp ht
    exact cost_bound hT h1 _ F (fun i => (o i).target_pos) hF norm cost hq hq'
      S t (mem_powerset.mp ht') (not_le.mp hl)

end Werner.Exclusion
