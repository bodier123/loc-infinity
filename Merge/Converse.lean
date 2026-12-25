module

public import Merge.Union

@[expose] public section
/-! Converse. If there are ordinary samples realizing product moments,
one exact dual row yields a positive signed-test certificate with weight
one. This needs no inverse theorem for measures. Optimize one binary list
at a time by interpolating the smallest and largest hidden scores. -/
noncomputable section
open Finset MeasureTheory Filter
namespace Werner.Merge
open Binary
variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
  {μ : Mean Ω} {n : ℕ}

/-- Independent samples realizing the mixed (not just identical) moments. -/
def Full (s : Sample μ n) : Prop :=
  ∀ f : Fin n → C(Ω,ℝ), Integrable (fun z => ∏ i, f i (s.word z i)) s.ν ∧
    (∫ z, ∏ i, f i (s.word z i) ∂s.ν) = ∏ i, μ.E (f i)
def Sampling (μ : Mean Ω) : Prop := ∀ n, ∃ s : Sample μ n, Full s

theorem interpolate (J : Joint μ A) (h : ListFn Ω A) :
    ∃ (x : C(Ω,ℝ)) (r : Ω → A → ℝ), μ.E x = J.law h ∧
      (∀ z i, 0 ≤ r z i) ∧ (∀ z, ∑ i, r z i = 1) ∧
      ∀ z, ∑ i, r z i*h i z = x z := by
  classical
  let l := -Swap.top (-h)
  let u := Swap.top h
  let p := J.law h
  have hlo : μ.E l ≤ p := by
    have t := J.dominated (-h)
    rw [map_neg] at t
    unfold l p
    rw [map_neg]
    exact neg_le.mp t
  have hhi : p ≤ μ.E u := J.dominated h
  obtain ⟨c,hc,hc',eq⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ (1-c)*μ.E l + c*μ.E u = p := by
    rcases (hlo.trans hhi).eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    have d := sub_pos.mpr e
    refine ⟨(p-μ.E l)/(μ.E u-μ.E l),div_nonneg (sub_nonneg.mpr hlo) d.le,
      (div_le_one d).mpr (by linarith),?_⟩
    field_simp
    ring
  choose i hi using max_here (-h)
  choose j hj using max_here h
  let r := fun z k => (if k = i z then 1-c else 0) + (if k = j z then c else 0)
  refine ⟨(1-c) • l + c • u, r, ?_,?_,?_,?_⟩
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact eq
  · intro z k
    unfold r
    split_ifs <;> linarith
  · intro z
    simp [r,sum_add_distrib]
  intro z
  have eil : l z = h (i z) z := by
    simp only [l,ContinuousMap.neg_apply,hi,Pi.neg_apply,neg_neg]
  have eju : u z = h (j z) z := hj z
  simp [r,add_mul,ite_mul,sum_add_distrib,eil,eju]

omit [Nonempty A] in
theorem coin_average (r y : A → ℝ) (hn : ∑ i, r i = 1) {x : ℝ}
    (hx : ∑ i, r i*y i = x) (v : Bool) : ∑ i, r i * coin (y i) v = coin x v := by
  cases v <;> simp [coin,mul_sub,sum_sub_distrib,hn,hx]

def prodRow (r : Ω → A → ℝ) (z : Fin n → Ω) (v : Fin n → A) := ∏ i, r (z i) (v i)

omit [TopologicalSpace Ω] [Nonempty A] in
theorem prodRow_mass (r : Ω → A → ℝ) (z : Fin n → Ω) (hn : ∀ y, ∑ i, r y i = 1) :
    ∑ v, prodRow r z v = 1 := by
  unfold prodRow
  rw [← Fintype.prod_sum (fun i k => r (z i) k)]
  simp [hn]

omit [Nonempty A] in
theorem prodRow_eval (r : Ω → A → ℝ) (h : ListFn Ω A) (x : C(Ω,ℝ))
    (hn : ∀ y, ∑ i, r y i = 1) (hx : ∀ y, ∑ i, r y i*h i y = x y)
    (z : Fin n → Ω) (a b : ℝ) :
    (∑ v, prodRow r z v * responseN h a b v z) = accept a b (fun i => x (z i)) := by
  simp only [responseN,accept,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro path _
  by_cases ok : 1 ≤ bet a b path
  · simp only [if_pos ok,prodRow,mass,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i k => r (z i) k * coin (h k (z i)) (path i))]
    exact prod_congr rfl fun i _ => coin_average _ _ (hn _) (hx _) _
  · simp [ok]

theorem accept_range {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) :
    accept a b x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun v _ => by split <;> first | exact mass_pos hx _ | exact le_rfl
  apply le_trans _ (mass_sum x).le
  apply sum_le_sum
  intro v _
  split
  · exact le_rfl
  · exact mass_pos hx _

theorem accept_integral {s : Sample μ n} (full : Full s) (x : C(Ω,ℝ)) (a b : ℝ) :
    Integrable (fun z => accept a b (fun i => x (s.word z i))) s.ν ∧
    (∫ z, accept a b (fun i => x (s.word z i)) ∂s.ν) = target (μ.E x) a b n := by
  let f (v : Fin n → Bool) (i : Fin n) : C(Ω,ℝ) := if v i then x else 1-x
  have h1 (v : Fin n → Bool) (i : Fin n) (z : Ω) : f v i z = coin (x z) (v i) := by
    unfold f coin
    split <;> rfl
  have h2 (v : Fin n → Bool) (i : Fin n) : μ.E (f v i) = coin (μ.E x) (v i) := by
    unfold f coin
    split <;> simp [μ.norm]
  have mom (v : Fin n → Bool) := full (f v)
  simp only [h1,h2] at mom
  let g (v : Fin n → Bool) (z : s.Z) :=
    if 1 ≤ bet a b v then mass (fun i => x (s.word z i)) v else 0
  have hg (v) (_ : v ∈ univ) : Integrable (g v) s.ν := by
    by_cases hv : 1 ≤ bet a b v
    · simpa only [g,if_pos hv,mass] using (mom v).1
    · simp [g,hv]
  refine ⟨integrable_finset_sum _ hg,?_⟩
  change (∫ z, ∑ v, g v z ∂s.ν) = _
  rw [integral_finset_sum _ hg]
  apply sum_congr rfl
  intro v _
  by_cases hv : 1 ≤ bet a b v
  · simpa only [g,if_pos hv,mass] using (mom v).2
  · simp [g,hv]

theorem full_weight {s : Sample μ n} (full : Full s)
    (J : Joint μ A) (h : ListFn Ω A) (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (a b credit : ℝ) (hc : credit ≤ 1) :
    Nonempty (Survival μ (J.law h) h a b n credit) := by
  obtain ⟨x,r,mean,nn,hn,hx⟩ := interpolate J h
  have inx (y : Ω) : x y ∈ Set.Icc (0:ℝ) 1 := by
    rw [← hx]
    refine ⟨sum_nonneg fun i _ => mul_nonneg (nn _ _) (he _ _).1,?_⟩
    apply le_trans _ (hn y).le
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (nn _ _) (he _ _).2
  let R := fun (v : Fin n → A) (z : s.Z) => prodRow r (s.word z) v
  let S := fun z => accept a b (fun i => x (s.word z i))
  have good (z : s.Z) : S z ∈ Set.Icc (0:ℝ) 1 := accept_range (fun i => inx _) a b
  have e : success s h a b R = S := funext fun _ => prodRow_eval r h x hn hx _ a b
  have mom := accept_integral full x a b
  have ig : Integrable (fun z => 1-S z) s.ν := (integrable_const _).sub mom.1
  have ig2 : Integrable (fun z => (1-S z)^2) s.ν := by
    simp only [sq]
    apply ig.bdd_mul (c := 1) ig.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (good z).2)]
    exact sub_le_self _ (good z).1
  refine ⟨⟨s,R,fun _ => 1,Eventually.of_forall (fun z => prodRow_mass r _ hn),
    Eventually.of_forall (fun _ => ⟨zero_le_one,le_rfl⟩),?_,integrable_const _,?_,?_,?_⟩⟩
  · apply Eventually.of_forall
    intro z
    have pos (v) : 0 ≤ R v z := prod_nonneg fun _ _ => nn _ _
    simp only [one_mul,abs_of_nonneg (pos _)]
    exact (prodRow_mass r _ hn).le
  · rw [e]
    exact ig2
  · rw [e,← mean,← mom.2]
    have l : (∫ z, (1-S z)^2 ∂s.ν) ≤ ∫ z, 1-S z ∂s.ν :=
      integral_mono ig2 ig fun z => by
        change (1-S z)^2 ≤ 1-S z
        rw [sq]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (good z).2) (sub_le_self _ (good z).1)
    rw [integral_sub (integrable_const _) (show Integrable S s.ν from mom.1)] at l
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using l
  · simpa using hc

variable {m : ℕ} (F : Frame Ω m)
theorem repeated_iff (sample : Sampling F.μ) (M : WordPOVM m A) :
    Repeated F M ↔ Exact F M := by
  refine ⟨repeated_exact F M,?_⟩
  rintro ⟨J,matchJ⟩ h hE _ _ a b _ _ ε hε
  have mem : h ∈ tests F A := by
    obtain ⟨E,_,he⟩ := hE
    exact fun i _ => ⟨E i,he i⟩
  rw [← matchJ h mem]
  apply Eventually.frequently
  apply Eventually.of_forall
  intro N
  obtain ⟨s,full⟩ := sample N
  exact Or.inl (full_weight full J h (effect_range F hE) a b _
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

end Werner.Merge
