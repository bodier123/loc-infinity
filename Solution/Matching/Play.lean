module

public import Solution.Matching.Decode

/-!
# A joint measurement on the entire list

If this lab's input uses an index twice, the lab gives a fixed reply
list. Each choice uses only this lab's input.
-/
@[expose] public noncomputable section
open Finset Matrix Function
open scoped Matrix BigOperators ComplexOrder

namespace Werner.Matching.Game
open Exclusion (Mat box box_one)

variable {k r m : ℕ} {D X Y C H : Type}
  [Fintype D] [DecidableEq D] [DecidableEq H] [Nonempty Y] [DecidableEq Y]

open scoped Classical in
def play (M : Menu k X Y H) (w : LabList k m D X) (a : Replies m Y) : Mat (D → H) :=
  if Injective (addresses w) then together M (addresses w) (Prod.snd ∘ w) a
    else if a = (fun _ => Classical.arbitrary Y) then 1 else 0

variable [Fintype X] [Fintype Y] {F : Score k X Y C} {M : Menu k X Y H} {A : C → Mat H}

theorem Decodes.play_pos [Fintype H] (h : Decodes F M A) (w : LabList k m D X) (a : Replies m Y) :
    (play M w a).PosSemidef := by
  unfold play
  split
  next hi => exact pack_pos hi fun _ => h.pos _ _
  split
  · exact PosSemidef.one
  · exact PosSemidef.zero

theorem Decodes.play_total (h : Decodes F M A) (w : LabList k m D X) :
    ∑ a, play M w a = 1 := by
  by_cases hi : Injective (addresses w)
  · simp only [play,if_pos hi,together]
    rw [pack_sum (addresses w) (fun i y => M ((Prod.snd ∘ w) i) y)]
    simp only [h.total,pack_one hi]
  simp only [play,if_neg hi,Fintype.sum_ite_eq']

theorem Decodes.left_test (h : Decodes F M A)
    {d : Labels k r m D} (hd : Injective d) {s : Picks r m} (hs : Injective s)
    (σ : Perms k r) (u : Fin m → X) (c : Fin r → Fin k → C) (i j : D → H) :
    (𝔼 x, ∑ a, (row F x (a ∘ s) (shuffle σ c):ℂ) *
      play M (listA d s σ u x) a i j) = edgeTest A d c i j := by
  simp only [play,addressA,settingsA,if_pos (sites_inj hd hs σ Sum.inl_injective)]
  exact h.scattered hd hs σ Sum.inl_injective u c i j

theorem Decodes.right_test (h : Decodes F M A)
    {d : Labels k r m D} (hd : Injective d) {s : Picks r m} (hs : Injective s)
    (u : Fin m → X) (c : Fin r → Fin k → C) (i j : D → H) :
    (𝔼 x, ∑ a, (row F x (a ∘ s) c:ℂ) *
      play M (listB d s u x) a i j) = edgeTest A d c i j := by
  simp only [play,addressB,settingsB,if_pos (sites_inj hd hs (ident k r) Sum.inr_injective)]
  exact h.scattered hd hs (ident k r) Sum.inr_injective u c i j

end Werner.Matching.Game
