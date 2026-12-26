module

public import Solution.Resolution
import Mathlib.Tactic.Positivity

/-!
# Selecting a certified site

Expanding every target as C+D leaves an all-D term. Distribute it
uniformly among the terms that contain exactly one C. Each pair then
has a positive resolution at its one selected site.
-/
@[expose] public noncomputable section
open Finset Function Matrix
open scoped Matrix ComplexOrder
namespace Werner.Exclusion
variable {H I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] {r : ℕ}

omit [Fintype I] in
private theorem regroup (S : Finset I) (hs : 0 < S.card) (f : Finset I → Mat H) :
    ∑ t ∈ S.powerset, f t =
      (∑ t ∈ S.powerset \ insert ∅ (S.image fun i => {i}), f t) +
        ∑ i ∈ S, (f {i} + (S.card:ℝ)⁻¹ • f ∅) := by
  have sub : insert ∅ (S.image fun i => ({i}:Finset I)) ⊆ S.powerset := by
    intro t ht
    rcases mem_insert.mp ht with rfl|hi
    · exact mem_powerset.mpr (empty_subset _)
    obtain ⟨i,h,rfl⟩ := mem_image.mp hi
    exact mem_powerset.mpr (singleton_subset_iff.mpr h)
  rw [← sum_sdiff sub]
  congr 1
  have hem : (∅:Finset I) ∉ S.image (fun i => {i}) := by simp
  have hinj : Set.InjOn (fun i => ({i}:Finset I)) S := by
    intro a _ b _ e
    simpa using e
  rw [sum_insert hem,sum_image hinj,sum_add_distrib,sum_const]
  have hc : (S.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul,add_comm]

theorem select_site {p : A → I → Mat H → Prop} (o : I → Offer H B r)
    (S : Finset I) (W : I → Mat H) (hw : ∀ i, (W i).PosSemidef)
    (h : ∀ s ∈ S, Fits p o s) (hr : 0 < r) (hs : r ≤ S.card) :
    Plays p (box (fun i => if i ∈ S then (o i).target else W i)) := by
  let D (i) := if i ∈ S then (o i).D else W i
  let m (t : Finset I) (i : I) := if i ∈ t then (o i).C else D i
  have dp (i) : (D i).PosSemidef := by
    unfold D
    split
    · exact (o i).psdD
    · exact hw _
  have mp (t i) : (m t i).PosSemidef := by
    unfold m
    split
    · exact (o i).psdC
    · exact dp _
  have e : box (fun i => if i ∈ S then (o i).target else W i) =
      ∑ t ∈ S.powerset, box (m t) :=
    box_expand S (fun i => (o i).C) (fun i => (o i).D) W
  rw [e,regroup S (hr.trans_le hs)]
  apply Plays.add
  · apply Plays.sum
    intro t ht
    have ne : t.Nonempty := nonempty_iff_ne_empty.mpr (fun e =>
      (mem_sdiff.mp ht).2 (mem_insert.mpr (Or.inl e)))
    obtain ⟨s,hs'⟩ := ne
    have hss := mem_powerset.mp (mem_sdiff.mp ht).1 hs'
    have ha := (split_slot (h s hss) (mp t)).1
    rwa [show (o s).C = m t s from (if_pos hs').symm,slot_self] at ha
  · apply Plays.sum
    intro s hss
    have ha := blended_slot (h s hss) dp hr hs
    have he : m {s} = update D s (o s).C := by
      ext i : 1
      by_cases h' : i = s
      · subst i; simp [m]
      · simp [m,h']
    have hd : D s = (o s).D := if_pos hss
    rw [map_add,map_smul,← hd,slot_self] at ha
    rw [he,show m ∅ = D from by ext i : 1; simp [m]]
    exact ha

end Werner.Exclusion
