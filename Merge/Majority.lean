module

public import Merge.Converse
public import Merge.State

@[expose] public section
/-! The decision can be fixed once for all measurements. Bring both
scores equally close to 1/2 and mix every effect with a scalar coin.
Every positive reciprocal pair of odds with win factor greater than
one now accepts the very same paths, including ties. -/
noncomputable section
open Finset Real Filter
open scoped ComplexOrder
namespace Werner.Merge
open Binary

variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
    {m n : ℕ} {p q b credit : ℝ}

theorem majority_rule (hb : 1 < b) (v : Fin n → Bool) :
    1 ≤ bet b⁻¹ b v ↔ n ≤ 2 * #(univ.filter (fun i => v i = true)) := by
  have e := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => v i = true)
  rw [card_univ,Fintype.card_fin] at e
  unfold bet weight
  rw [prod_ite (fun _ => b) (fun _ => b⁻¹),prod_const,prod_const,inv_pow,
    ← div_eq_mul_inv,one_le_div (by positivity),pow_le_pow_iff_right₀ hb]
  omega

theorem majority_accept (hb : 1 < b) (x : Fin n → ℝ) :
    accept b⁻¹ b x = accept (1/2) 2 x := by
  rw [one_div]
  apply sum_congr rfl
  intro v _
  simp only [majority_rule hb,majority_rule (by norm_num : (1:ℝ) < 2)]

theorem majority_transfer {μ : Mean Ω} {h : ListFn Ω A} (hb : 1 < b)
    (e : Evidence μ p h (1/2) 2 n credit) : Evidence μ p h b⁻¹ b n credit := by
  have te : target p b⁻¹ b n = target p (1/2) 2 n := majority_accept hb _
  have re : responseN (n:=n) h b⁻¹ b = responseN h (1/2) 2 :=
    funext fun _ => funext fun _ => majority_accept hb _
  rcases e with ⟨⟨s⟩⟩|⟨⟨s⟩⟩|s
  · have se : success s.s h b⁻¹ b s.r = success s.s h (1/2) 2 s.r := by
      unfold success
      rw [re]
    exact .inl ⟨⟨s.s,s.r,s.w,s.normalized,s.range,s.cap,s.int_w,
      by rw [se]; exact s.int_failure,by rw [se,te]; exact s.quadratic,s.lower⟩⟩
  · have ke : peak (n:=n) h b⁻¹ b = peak h (1/2) 2 := by
      unfold peak
      rw [re]
    exact .inr (.inl ⟨⟨s.s,by rw [ke]; exact s.hi,s.k,s.w,s.nonnegative,s.decreasing,
      s.Q,s.L,s.fee,s.trials,by rw [te,ke]; exact s.approx,s.lower⟩⟩)
  · exact .inr (.inr s)

theorem balanced_odds (hq : 0 < q) (gap : q < p) (symm : p+q = 1) :
    ∃ o : Odds p q, o.a = o.b⁻¹ ∧ 1 < o.b := by
  have hp := hq.trans gap
  have x := sqrt_pos.mpr hp
  have y := sqrt_pos.mpr hq
  have large : 1 < √p/√q := (one_lt_div y).mpr (sqrt_lt_sqrt hq.le gap)
  have e : q*(√p/√q) = √p*√q := by
    rw [← mul_div_assoc,div_eq_iff y.ne',mul_assoc,← sq,sq_sqrt hq.le,mul_comm]
  have d : p*(√q/√p) = √q*√p := by
    rw [← mul_div_assoc,div_eq_iff x.ne',mul_assoc,← sq,sq_sqrt hp.le,mul_comm]
  have u : 1-p = q := by linarith
  have v : 1-q = p := by linarith
  refine ⟨⟨√q/√p,√p/√q,div_pos y x,?_,?_,?_⟩, (inv_div _ _).symm,large⟩
  · exact ((div_le_one x).mpr (sqrt_le_sqrt gap.le)).trans large.le
  · simp only [affinity,u,v,d,e,le_refl]
  · rw [div_eq_mul_inv (1-p),div_eq_mul_inv p (√p/√q),inv_div,inv_div]
    simp only [affinity,u,v,d,e,add_comm,le_refl]

theorem majority_bound {μ : Mean Ω} {h : ListFn Ω A}
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < ceiling μ h) (gap : ceiling μ h < p) (symm : p+ceiling μ h = 1)
    (e : Evidence μ p h (1/2) 2 n credit) :
    credit ≤ 3 * affinity p (ceiling μ h)^n := by
  obtain ⟨o,eq,lt⟩ := balanced_odds hq gap symm
  apply common_bound o he hq (by linarith) gap
  rw [eq]
  exact majority_transfer lt e

theorem translate_ceiling (μ : Mean Ω) (h : ListFn Ω A) (d : ℝ) :
    ceiling μ (d • (1 : ListFn Ω A) + h) = d + ceiling μ h := by
  have he : Swap.top (d • (1 : ListFn Ω A) + h) = d • (1 : C(Ω,ℝ)) + Swap.top h := by
    ext z
    obtain ⟨i,hi⟩ := max_here (d • (1 : ListFn Ω A) + h) z
    obtain ⟨j,hj⟩ := max_here h z
    apply le_antisymm
    · rw [hi]
      exact add_le_add (le_refl (d*1)) (le_top h i z)
    · rw [ContinuousMap.add_apply,hj]
      exact le_top (d • (1 : ListFn Ω A) + h) j z
  unfold ceiling
  rw [he,map_add,map_smul,μ.norm,smul_eq_mul,mul_one]

variable (F : Frame Ω m)

/-- Mix a physical test with a common scalar coin. All the resulting
effects lie between I/4 and 3I/4. -/
def Mixed (h : ListFn Ω A) : Prop :=
  ∃ (f : ListFn Ω A) (d : ℝ), IsEffectList F f ∧ d ∈ Set.Icc (1/4:ℝ) (1/2) ∧
    h = d • (1 : ListFn Ω A) + (1/4:ℝ) • f

omit [Fintype A] [Nonempty A] in
theorem mixed_effect {h : ListFn Ω A} (mix : Mixed F h) : IsEffectList F h := by
  obtain ⟨f,d,⟨E,he,eq⟩,⟨lo,hi⟩,rfl⟩ := mix
  have unit := Matrix.PosSemidef.one (n:=Word m) (R:=ℂ)
  refine ⟨fun i => d • (1 : Op m) + (1/4:ℝ) • E i,?_,?_⟩
  · intro i
    refine ⟨(Matrix.PosSemidef.smul unit (show 0 ≤ d by linarith)).add
      (Matrix.PosSemidef.smul (he i).1 (by norm_num)),?_⟩
    have key : (1 : Op m) - (d • (1 : Op m) + (1/4:ℝ) • E i) =
        (3/4-d) • (1 : Op m) + (1/4:ℝ) • (1-E i) := by
      rw [smul_sub,← add_sub_assoc,← add_smul,show 3/4-d+1/4 = 1-d by ring,
        sub_smul,one_smul,sub_add_eq_sub_sub]
    rw [key]
    exact (Matrix.PosSemidef.smul unit (by linarith)).add (Matrix.PosSemidef.smul (he i).2 (by norm_num))
  intro i
  rw [map_add,map_smul,map_smul,one_obs,eq]
  rfl

/-- A restricted set of lists around the fair coin. The scores are
centered together, with no lower bound on their difference. -/
def Centered (M : WordPOVM m A) (h : ListFn Ω A) : Prop :=
  Mixed F h ∧ value F.μ (signed F M) h + ceiling F.μ h = 1 ∧
    3/8 < ceiling F.μ h ∧ value F.μ (signed F M) h < 5/8

theorem centered_separator (M : WordPOVM m A) (bad : ¬ Exact F M) :
    ∃ h : ListFn Ω A, Centered F M h ∧ ceiling F.μ h < value F.μ (signed F M) h := by
  obtain ⟨f,hf,hq,hp,gap⟩ := interior_separator F M bad
  let d := 1/2 - (value F.μ (signed F M) f + ceiling F.μ f)/8
  let h := d • (1 : ListFn Ω A) + (1/4:ℝ) • f
  have hi : d ∈ Set.Icc (1/4:ℝ) (1/2) := by unfold d; constructor <;> linarith
  have x : value F.μ (signed F M) h = d + (1/4)*value F.μ (signed F M) f := by
    unfold h
    rw [map_add,map_smul,map_smul,signed_unit,smul_eq_mul,smul_eq_mul,mul_one]
  have y : ceiling F.μ h = d + (1/4)*ceiling F.μ f := by
    unfold h
    rw [translate_ceiling,ceiling_smul _ _ (by norm_num : (0:ℝ)<1/4)]
  refine ⟨h,⟨⟨f,d,hf,hi,rfl⟩,?_,?_,?_⟩,?_⟩ <;>
    unfold d at x y <;> linarith only [x,y,hp,hq,gap]

/-- Only weak majority, always with the same tie rule. -/
def Majority (M : WordPOVM m A) : Prop :=
  ∀ h : ListFn Ω A, Centered F M h → Subexp F.μ (value F.μ (signed F M) h) h (1/2) 2

theorem majority_obstruction (M : WordPOVM m A) (bad : ¬ Exact F M) :
    ∃ h : ListFn Ω A, Centered F M h ∧ ceiling F.μ h < value F.μ (signed F M) h ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n credit,
        Evidence F.μ (value F.μ (signed F M) h) h (1/2) 2 n credit → credit ≤ 3*r^n := by
  obtain ⟨h,hc,gap⟩ := centered_separator F M bad
  have hq : 0 < ceiling F.μ h := lt_trans (by norm_num) hc.2.2.1
  have hp : value F.μ (signed F M) h < 1 := lt_trans hc.2.2.2 (by norm_num)
  obtain ⟨lo,hi⟩ := affinity_range hq hp gap
  exact ⟨h,hc,gap,_,lo,hi,fun _ _ =>
    majority_bound (effect_range F (mixed_effect F hc.1)) hq gap hc.2.1⟩

theorem majority_exact (M : WordPOVM m A) (test : Majority F M) : Exact F M := by
  by_contra bad
  obtain ⟨h,hc,gap⟩ := centered_separator F M bad
  have hq : 0 < ceiling F.μ h := lt_trans (by norm_num) hc.2.2.1
  have hp : value F.μ (signed F M) h < 1 := lt_trans hc.2.2.2 (by norm_num)
  obtain ⟨o,eq,lt⟩ := balanced_odds hq gap hc.2.1
  apply no_subexp o (effect_range F (mixed_effect F hc.1)) hq hp gap
  rw [eq]
  intro ε hε
  exact (test h hc ε hε).mono fun _ e => majority_transfer lt e

theorem majority_of_repeated (M : WordPOVM m A) (test : Repeated F M) : Majority F M :=
  fun h hc => test h (mixed_effect F hc.1) (lt_trans (by norm_num) hc.2.2.1)
    (lt_trans hc.2.2.2 (by norm_num)) _ _ (by norm_num) (by norm_num)

theorem majority_iff (sample : Sampling F.μ) (M : WordPOVM m A) :
    Majority F M ↔ Exact F M :=
  ⟨majority_exact F M,fun e => majority_of_repeated F M ((repeated_iff F sample M).mpr e)⟩

end Werner.Merge
