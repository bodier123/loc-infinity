module

public import Merge.AbsKnots
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! For a linear space of functions on a finite set, a signed weighted
sum of absolute values is nonnegative if it is so on the functions with
minimal nonempty support. The argument splits a putative counterexample
into two shorter ones without cancellation at any coordinate. -/

noncomputable section
open Finset
namespace Werner.Merge.Sphere
variable {ι : Type} [Fintype ι]

def nz (f : ι → ℝ) := univ.filter fun i => f i ≠ 0
@[simp] theorem mem_nz {f : ι → ℝ} {i : ι} : i ∈ nz f ↔ f i ≠ 0 := by simp [nz]

theorem support_reduction (W : ι → ℝ) (P : (ι → ℝ) → Prop)
    (sub : ∀ f g, P f → P g → ∀ a b : ℝ, P (fun i => a*f i-b*g i))
    (check : ∀ f, P f → (nz f).Nonempty →
      (∀ g, P g → (nz g).Nonempty → ¬ nz g ⊂ nz f) → 0 ≤ ∑ i, W i * |f i|)
    (f : ι → ℝ) (hf : P f) : 0 ≤ ∑ i, W i * |f i| := by
  classical
  by_contra! bad
  have ex : ∃ k : ℕ, ∃ u, P u ∧ (∑ i, W i * |u i|) < 0 ∧ (nz u).card = k :=
    ⟨_,f,hf,bad,rfl⟩
  obtain ⟨u,hu,neg,card⟩ := Nat.find_spec ex
  have shorter (h) (ph : P h) (s : nz h ⊂ nz u) : 0 ≤ ∑ i, W i * |h i| := by
    by_contra! b
    exact (Nat.find_min ex ((card_lt_card s).trans_eq card)) ⟨h,ph,b,rfl⟩
  have nonempty : (nz u).Nonempty := by
    by_contra e
    have v (i) : u i = 0 := by by_contra a; exact e ⟨i, mem_nz.mpr a⟩
    simp [v] at neg
  apply not_lt.mpr (check u hu nonempty ?_) neg
  intro g pg ng lt
  have compat (i) (h : u i = 0) : g i = 0 := by
    by_contra p
    exact (mem_nz.mp (lt.1 (mem_nz.mpr p))) h
  let t (i) := g i / u i
  have eq (i) : g i = t i * u i := by
    by_cases h : u i = 0
    · simp [compat i h,h]
    · exact (div_mul_cancel₀ _ h).symm
  obtain ⟨l,hl,lo⟩ := exists_min_image _ t nonempty
  obtain ⟨r,hr,hi⟩ := exists_max_image _ t nonempty
  have diff : t l < t r := by
    by_contra! rev
    obtain ⟨y,hy,hn⟩ := exists_of_ssubset lt
    have gy : g y = 0 := not_not.mp (mt mem_nz.mpr hn)
    have ty : t y = 0 := by simp [t,gy]
    obtain ⟨z,hz⟩ := ng
    have zz : t z = 0 := by linarith [lo z (lt.1 hz),hi z (lt.1 hz),lo y hy,hi y hy]
    exact mem_nz.mp hz (by rw [eq z,zz,zero_mul])
  have strict (a b : ℝ) (i) (h : i ∈ nz u) (e : a*u i-b*g i = 0) :
      nz (fun j => a*u j-b*g j) ⊂ nz u := by
    refine ⟨fun j hj => mem_nz.mpr (fun d => mem_nz.mp hj ?_),fun s => mem_nz.mp (s h) e⟩
    simp [d,compat j d]
  have a := shorter _ (sub u g hu pg (t r) 1) (strict _ _ r hr (by rw [one_mul,← eq,sub_self]))
  have b := shorter _ (sub u g hu pg (t l) 1) (strict _ _ l hl (by rw [one_mul,← eq,sub_self]))
  apply not_lt.mpr (add_nonneg a b)
  have e : (∑ i, W i * |t r * u i-1*g i|) + (∑ i, W i * |t l * u i-1*g i|) =
      (t r-t l) * ∑ i, W i * |u i| := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : u i = 0
    · simp [h, compat i h]
    rw [one_mul,eq i,← sub_mul,← sub_mul,abs_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hi i (mem_nz.mpr h))),
      abs_of_nonpos (sub_nonpos.mpr (lo i (mem_nz.mpr h)))]
    ring
  exact e.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr diff) neg)

end Werner.Merge.Sphere
