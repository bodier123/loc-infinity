module

public import Solution.Matching.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Predictions on the unexposed positions

A sample is obtained by choosing addresses uniformly with replacement and
reading a record at each address. A prefix determines conditional marginals
at every fresh address. Only those particular kernels have to pass a test.
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Steering
open Matching

variable {I O Ω : Type} [Fintype I] [Fintype O] [Fintype Ω]
  [Nonempty I] [Nonempty O] {n : ℕ}

private theorem prefix_bound (D : Source Ω I O) {w : Ω → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hm : mass w = 1)
    {δ C B : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 < M * δ^2)
    (he : ∀ v, D.leak v = 0) (hc : 0 ≤ C)
    {F : (Fin n → I × O) → ℝ} (hF : ∀ z, |F z| ≤ C)
    (hB : ∀ s ≤ M*n, ∀ z : Fin s → I × O,
       let v := fun u => w u * iid (D.law u) z
       0 < mass v → (∑ r, iid (recordLaw (D.predict v)) r * F r) ≤ B) :
    ∑ z, D.word w z * F z ≤ B + n * (0 + Fintype.card O * δ + δ) * C := by
  obtain ⟨s,hs,hg⟩ := D.slow_block hw hm hM n
  have leak (i) : D.walk i D.leak w ≤ 0 := by simp only [Source.walk_eq,he,sum_const_zero,le_refl]
  have hd := D.dist_avg hw hm hδ (fun i _ => leak i) hg
  rw [sq,mul_inv_cancel_right₀ hδ.ne'] at hd
  have bound :
      D.walk s (fun v => ∑ z, D.word v z * F z) w ≤
      D.walk s (fun v => mass v * B + D.dist v v n * C) w := by
    rw [Source.walk_eq,Source.walk_eq]
    refine sum_le_sum fun z _ => ?_
    let v (u) := w u * iid (D.law u) z
    have hv : 0 ≤ mass v := expect_nonneg fun u _ => mul_nonneg (hw u) (((D.prob u).iidLaw s).1 z)
    refine (D.cost_le hF v).trans (add_le_add_left ?_ _)
    rcases hv.eq_or_lt with hv | hv
    · rw [← hv,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hB s (by omega) z hv) hv.le
  simp only [Source.walk_sum,Source.walk_mul,Source.walk_word,Source.walk_add,
    Source.walk_mass,hm,one_mul] at bound
  exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right hd hc) _)

omit [Nonempty O] in
theorem touch (a : Fin n → I) (m : ℕ) (C : ℝ) (hc : 0 ≤ C) {F : (Fin m → I) → ℝ}
    (h0 : ∀ s, (∀ i j, s i ≠ a j) → F s ≤ 0) (h1 : ∀ s, F s ≤ C) :
    (𝔼 s, F s) ≤ m * n * (1 / (Fintype.card I : ℝ)) * C := by
  classical
  let b (s : Fin m → I) (i : Fin m) (j : Fin n) := if s i = a j then (1:ℝ) else 0
  have hb (s i j) : 0 ≤ b s i j := by unfold b; split <;> norm_num
  have h (s) : F s ≤ (∑ i, ∑ j, b s i j) * C := by
    by_cases hs : ∀ i j, s i ≠ a j
    · exact (h0 s hs).trans (mul_nonneg (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => hb _ _ _) hc)
    push Not at hs
    obtain ⟨i,j,hij⟩ := hs
    have h2 : 1 ≤ ∑ i, ∑ j, b s i j := by
      rw [← show b s i j = 1 by simp [b,hij]]
      refine le_trans ?_ (single_le_sum
        (f:=fun i => ∑ j, b s i j) (fun _ _ => sum_nonneg fun _ _ => hb _ _ _) (mem_univ i))
      exact single_le_sum (f:=b s i) (fun _ _ => hb _ _ _) (mem_univ j)
    exact (h1 s).trans (le_mul_of_one_le_left hc h2)
  refine (expect_le_expect fun s _ => h s).trans_eq ?_
  have e (i j) : (𝔼 s, b s i j) = 1 / (Fintype.card I : ℝ) := by
    unfold b
    rw [avg_eval (fun x => if x = a j then (1:ℝ) else 0) i,
      Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq']
  simp only [← expect_mul,expect_sum_comm,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_assoc]


namespace Record
variable [DecidableEq I] [DecidableEq O]

def reader : Source (I → O) I O where
  law u := freq (fun i => (i,u i))
  prob u := freq_prob (fun i => (i,u i))

omit [Nonempty O] in
theorem reader_apply (u : I → O) (z : I × O) :
    reader.law u z = flat I z.1 * if u z.1 = z.2 then (1:ℝ) else 0 := by
  rcases z with ⟨i,o⟩
  simp only [reader,freq,Fintype.expect_eq_sum_div_card,Prod.mk.injEq,ite_and,
    Fintype.sum_ite_eq',flat,div_eq_mul_inv,mul_comm]

omit [Nonempty O] in
theorem reader_input (v : (I → O) → ℝ) (i : I) :
    reader.input v i = mass v * flat I i := by
  simp only [Source.input,Source.joint,mass,Source.update,reader_apply,← expect_sum_comm,
    ← Finset.mul_sum,Fintype.sum_ite_eq,mul_one,← expect_mul]

omit [Nonempty O] in
theorem reader_leak (v : (I → O) → ℝ) : reader.leak v = 0 := by
  simp only [Source.leak,reader_input,sub_self,abs_zero,sum_const_zero]

/-- Every way of reweighting by records away from i gives an admissible
one-site vector at i. Nonnegative unnormalized vectors are allowed. -/
def Conditional (p : (I → O) → ℝ) (K : (O → ℝ) → Prop) : Prop :=
  ∀ i : I, ∀ f : (I → O) → ℝ, (∀ u, 0 ≤ f u) →
    (∀ u v, (∀ j, j ≠ i → u j = v j) → f u = f v) →
    K (fun o => ∑ u, p u * f u * if u i = o then 1 else 0)

theorem valid_on_fresh {p : (I → O) → ℝ} {K : (O → ℝ) → Prop}
    (hp : Prob p) (hk : Conditional p K) (z : Fin n → I × O) (i : I)
    (hi : ∀ j, i ≠ (z j).1)
    (v : (I → O) → ℝ)
    (hv : ∀ u, v u = (↑(Fintype.card (I → O)) * p u) * iid (reader.law u) z)
    (hm : 0 < mass v) : K (reader.predict v i) := by
  let f (u : I → O) := iid (reader.law u) z / mass v
  have hn (u) : 0 ≤ f u := div_nonneg (((reader.prob u).iidLaw n).1 z) hm.le
  have hf (u v' : I → O) (e : ∀ j, j ≠ i → u j = v' j) : f u = f v' := by
    unfold f iid
    congr 1
    exact prod_congr rfl fun j _ => by rw [reader_apply,reader_apply,e _ (hi j).symm]
  suffices reader.predict v i =
      fun o => ∑ u, p u * f u * if u i = o then 1 else 0 by
    rw [this]
    exact hk i f hn hf
  have hv0 (u) : 0 ≤ v u := by
    rw [hv]
    exact mul_nonneg (mul_nonneg (by positivity) (hp.1 u)) (((reader.prob u).iidLaw n).1 z)
  have ht : 0 < reader.input v i := by rw [reader_input,flat]; positivity
  funext o
  apply mul_left_cancel₀ ht.ne'
  rw [reader.weighted hv0,reader_input,Source.joint,mass,
    Fintype.expect_eq_sum_div_card,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Source.update,hv,reader_apply]
  unfold f flat
  field_simp



omit [DecidableEq O] in
private theorem observed {p : (I → O) → ℝ} (F : (Fin n → I) → (Fin n → O) → ℝ) :
    (∑ z, reader.word (fun u => (↑(Fintype.card (I → O)) * p u)) z *
      F (Prod.fst ∘ z) (Prod.snd ∘ z)) =
    𝔼 s, ∑ u, p u * F s (u ∘ s) := by
  simp only [Source.word,expect_mul,← expect_sum_comm,reader,mul_assoc,← Finset.mul_sum]
  simp only [iid_test]
  rw [Fintype.expect_eq_sum_div_card,expect_sum_comm]
  simp only [← mul_expect]
  rw [← Finset.mul_sum,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem sampled (O : Type) [Fintype O] [DecidableEq O] [Nonempty O]
    (n : ℕ) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    m ≤ Fintype.card I → ∀ (K : (O → ℝ) → Prop) (p : (I → O) → ℝ)
    (F : (Fin n → I) → (Fin n → O) → ℝ), Prob p → Conditional p K →
    (∀ s u, |F s u| ≤ C) →
    (∀ s, ∀ q : Fin n → O → ℝ, (∀ j, K (q j)) →
      (∑ u, (∏ j, q j (u j)) * F s u) ≤ 0) →
    (𝔼 s, ∑ u, p u * F s (u ∘ s)) ≤ ε := by
  let d := (ε/2) / (1 + n * (Fintype.card O + 1) * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / d^2)
  obtain ⟨m,hm⟩ := exists_nat_gt (↑n * ↑(M*n) * C / (ε/2))
  refine ⟨m,fun I _ _ _ hi K p F hp hk hF ht => ?_⟩
  let w (u : I → O) := ↑(Fintype.card (I → O)) * p u
  have hw (u) : 0 ≤ w u := mul_nonneg (by positivity) (hp.1 _)
  have hw1 : mass w = 1 := by
    rw [mass,Fintype.expect_eq_sum_div_card]
    simp only [w,← Finset.mul_sum,hp.2,mul_one,div_self (by positivity : (↑(Fintype.card (I → O)):ℝ) ≠ 0)]
  rw [← observed]
  let G (z : Fin n → I × O) := F (Prod.fst ∘ z) (Prod.snd ∘ z)
  refine le_trans (prefix_bound reader hw hw1 hd ((div_lt_iff₀ (by positivity)).mp hM)
    reader_leak hc (F:=G) (fun z => hF _ _) (B:=ε/2) ?_) ?_
  rotate_left
  · have e : d * (1 + n * (Fintype.card O + 1) * C) = ε/2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  intro r hr z v hv
  have hv0 (u) : 0 ≤ v u := mul_nonneg (hw u) (((reader.prob u).iidLaw r).1 z)
  let q := reader.predict v
  have hq (i) : Prob (q i) := reader.predict_prob hv0 i
  have htouch : n * (r:ℝ) * (1 / (Fintype.card I : ℝ)) * C ≤ ε/2 := by
    have h := (div_lt_iff₀ (half_pos he)).mp (hm.trans_le (Nat.cast_le.mpr hi))
    have h' : n * (r:ℝ) * C ≤ ↑n * ↑(M*n) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr)
        (by positivity)) hc
    rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  rw [joined F]
  refine (touch (Prod.fst ∘ z) n C hc (fun s hs => ?_) (fun s => ?_)).trans htouch
  · exact ht s (q ∘ s) (fun i => valid_on_fresh hp hk z (s i) (hs i) v (fun _ => rfl) hv)
  · exact (le_abs_self _).trans ((responses_prob hq s).sum_bound (hF s))

end Record
end Werner.Steering
