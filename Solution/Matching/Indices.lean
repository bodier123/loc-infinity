module

public import Solution.Matching.Coins
public import Solution.Matching.Placement

/-!
# Physical sites of the active measurements

On collision-free coins the two selected groups meet at precisely the
sites given by the private permutation at each port.
-/
@[expose] public noncomputable section
open Finset Function
open scoped BigOperators

namespace Werner.Matching.Game

variable {k r m : ℕ} {D X C : Type}

def addresses (w : LabList k m D X) (a : Fin m × Fin k) := (w a.1).1 a.2

def sites (d : Labels k r m D) (s : Picks r m) (σ : Perms k r)
    (p : Fin m → Fin m ⊕ Fin m) (a : Fin m × Fin k) :=
  plant s (fun b i => d (.inr (p b),i)) (shuffle σ (activeIndex d)) a.1 a.2

def edges (d : Labels k r m D) (a : Fin r × Fin k) := d (.inl a.1,a.2)

def ident (k r : ℕ) : Perms k r := fun _ => Equiv.refl _

def embedRows (s : Picks r m) (a : Fin r × Fin k) : Fin m × Fin k := (s a.1,a.2)

def permuteRows (σ : Perms k r) : Equiv.Perm (Fin r × Fin k) where
  toFun a := (σ a.2 a.1,a.2)
  invFun a := ((σ a.2).symm a.1,a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem edges_inj {d : Labels k r m D} (hd : Injective d) : Injective (edges d) := by
  rintro ⟨j,i⟩ ⟨a,b⟩ h
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst (hd h))) (congrArg (fun z : Places k r m => z.2) (hd h))

theorem embedRows_inj {s : Picks r m} (hs : Injective s) : Injective (embedRows (k:=k) s) :=
  fun _ _ h => Prod.ext (hs (congrArg Prod.fst h)) (congrArg (fun z : Fin m × Fin k => z.2) h)

theorem sites_at (d : Labels k r m D) {s : Picks r m} (hs : Injective s)
    (σ : Perms k r) (p : Fin m → Fin m ⊕ Fin m) (a : Fin r × Fin k) :
    sites d s σ p (embedRows s a) = edges d (permuteRows σ a) := by
  simp only [sites,embedRows,plant_apply hs]
  rfl

theorem sites_inj {d : Labels k r m D} (hd : Injective d)
    {s : Picks r m} (hs : Injective s) (σ : Perms k r)
    {p : Fin m → Fin m ⊕ Fin m} (hp : Injective p) : Injective (sites d s σ p) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simp only [sites] at h
  by_cases ha : ∃ l, s l = a
  · obtain ⟨l,rfl⟩ := ha
    rw [plant_apply hs] at h
    by_cases hb : ∃ l, s l = b
    · obtain ⟨l',rfl⟩ := hb
      rw [plant_apply hs] at h
      have e := (permuteRows σ).injective (edges_inj hd
        (show edges d (permuteRows σ (l,i)) = edges d (permuteRows σ (l',j)) from h))
      exact congrArg (embedRows s) e
    · rw [plant_outside _ _ hb] at h
      cases congrArg Prod.fst (hd h)
  · rw [plant_outside _ _ ha] at h
    by_cases hb : ∃ l, s l = b
    · obtain ⟨l',rfl⟩ := hb
      rw [plant_apply hs] at h
      cases congrArg Prod.fst (hd h)
    · rw [plant_outside _ _ hb] at h
      exact Prod.ext (hp (Sum.inr.inj (congrArg Prod.fst (hd h)))) (congrArg (fun z : Places k r m => z.2) (hd h))

theorem addressA (d : Labels k r m D) (s : Picks r m) (σ : Perms k r)
    (u : Fin m → X) (x : Fin r → X) :
    addresses (listA d s σ u x) = sites d s σ Sum.inl := by
  funext ⟨a,i⟩
  simp only [addresses,listA,sites,plant]
  split <;> rfl

theorem addressB (d : Labels k r m D) (t : Picks r m) (v : Fin m → X) (z : Fin r → X) :
    addresses (listB d t v z) = sites d t (ident k r) Sum.inr := by
  funext ⟨a,i⟩
  simp only [addresses,listB,sites,plant]
  split <;> rfl

theorem settingsA (d : Labels k r m D) (s : Picks r m) (σ : Perms k r)
    (u : Fin m → X) (x : Fin r → X) :
    Prod.snd ∘ listA d s σ u x = plant s u x := by
  funext a
  simp only [Function.comp_apply,listA,plant]
  split <;> rfl

theorem settingsB (d : Labels k r m D) (t : Picks r m) (v : Fin m → X) (z : Fin r → X) :
    Prod.snd ∘ listB d t v z = plant t v z := by
  funext a
  simp only [Function.comp_apply,listB,plant]
  split <;> rfl

theorem place_active [One C] {d : Labels k r m D} (hd : Injective d)
    {s : Picks r m} (hs : Injective s) (σ : Perms k r)
    {p : Fin m → Fin m ⊕ Fin m} (hp : Injective p) (c : Fin r → Fin k → C) :
    plant (sites d s σ p) (fun _ => 1)
      (plant (embedRows s) (fun _ => 1) (uncurry (shuffle σ c))) =
    plant (edges d) (fun _ => 1) (uncurry c) := by
  have hi := sites_inj hd hs σ hp
  funext i
  by_cases e : ∃ a, edges d a = i
  · obtain ⟨a,rfl⟩ := e
    rw [plant_apply (edges_inj hd)]
    obtain ⟨b,rfl⟩ := (permuteRows σ).surjective a
    rw [← sites_at d hs σ p,plant_apply hi,plant_apply (embedRows_inj hs)]
    rfl
  rw [plant_outside _ _ e]
  by_cases e' : ∃ a, sites d s σ p a = i
  · obtain ⟨a,rfl⟩ := e'
    rw [plant_apply hi,plant_outside]
    rintro ⟨j,rfl⟩
    exact e ⟨_,(sites_at d hs σ p j).symm⟩
  exact plant_outside _ _ e'

end Werner.Matching.Game
