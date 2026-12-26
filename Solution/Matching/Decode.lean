module

public import Solution.Matching.Indices

/-!
# Reconstructing a product of single-port observables

A menu is required to reproduce the operator-valued first moment of a
vector of scores. This section propagates the identity through dummy
groups, arbitrary injection of the ports, and unused registers.
-/
@[expose] public noncomputable section
open Finset Matrix Function
open scoped Matrix BigOperators ComplexOrder

namespace Werner.Matching.Game
open Exclusion (Mat box box_one)

private theorem sum_active {I J Y : Type} [Fintype I] [Fintype J] [DecidableEq I] [Fintype Y]
    {s : J → I} (hs : Injective s) (f : J → Y → ℂ) (g : I → Y → ℂ) :
    (∑ a : I → Y, (∏ j, f j (a (s j))) * ∏ i, g i (a i)) =
      (∏ j, ∑ y, f j y * g (s j) y) * ∏ i ∈ univ \ univ.image s, ∑ y, g i y := by
  let h := plant s (fun _ _ => (1:ℂ)) f
  have e (a : I → Y) : (∏ j, f j (a (s j))) = ∏ i, h i (a i) := by
    simpa using (prod_plant hs (fun _ _ => (1:ℂ)) f (fun i F => F (a i))).symm
  simp only [e,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => h i y * g i y)]
  simpa only [one_mul] using prod_plant hs (fun _ _ => (1:ℂ)) f
    (fun i F => ∑ y, F y * g i y)

variable {k r m : ℕ} {D X Y C H : Type}
abbrev Menu (k : ℕ) (X Y H : Type) := X → Y → Mat (Fin k → H)

variable [DecidableEq H] [Fintype X] [Fintype Y]

structure Decodes (F : Score k X Y C) (M : Menu k X Y H) (A : C → Mat H) : Prop where
  pos : ∀ x y, (M x y).PosSemidef
  total : ∀ x, (∑ y, M x y) = 1
  mean : ∀ (c : Fin k → C) i j,
    (𝔼 x, ∑ y, (F x y c:ℂ) * M x y i j) = box (A ∘ c) i j

variable {F : Score k X Y C} {M : Menu k X Y H} {A : C → Mat H}
  [Fintype D] [DecidableEq D]

def together (M : Menu k X Y H) (l : Fin m × Fin k → D)
    (x : Fin m → X) (a : Replies m Y) :=
  pack l (fun i => M (x i) (a i))

private theorem Decodes.sum_rows (h : Decodes F M A)
    (l : Fin m × Fin k → D) {s : Picks r m} (hs : Injective s) (u : Fin m → X)
    (x : Fin r → X) (c : Fin r → Fin k → C) (i j : D → H) :
    (∑ a, (row F x (a ∘ s) c : ℂ) * together M l (plant s u x) a i j) =
      ((∏ b, ∑ y, (F (x b) y (c b):ℂ) *
        M (x b) y (groupAt l i (s b)) (groupAt l j (s b))) *
       ∏ a ∈ univ \ univ.image s, (1 : Mat (Fin k → H)) (groupAt l i a) (groupAt l j a)) *
         unused l i j := by
  simp only [row,Complex.ofReal_prod,together,pack,Function.comp_apply,← mul_assoc,
    ← Finset.sum_mul]
  rw [sum_active hs (fun b y => (F (x b) y (c b):ℂ))
      (fun a y => M (plant s u x a) y (groupAt l i a) (groupAt l j a))]
  simp only [plant_apply hs,← Matrix.sum_apply,h.total]

private theorem packed_rows (l : Fin m × Fin k → D) {s : Picks r m} (hs : Injective s)
    (T : Fin r → Fin k → Mat H) :
    pack l (plant s (fun _ => 1) (fun b => box (T b))) =
    pack l (fun i => box (fun j => plant (embedRows s) (fun _ => 1) (uncurry T) (i,j))) := by
  congr 1
  funext i
  by_cases e : ∃ j, s j = i
  · obtain ⟨j,rfl⟩ := e
    rw [plant_apply hs]
    refine congrArg box (funext fun a => ?_)
    exact (plant_apply (embedRows_inj hs) _ (uncurry T) (j,a)).symm
  rw [plant_outside _ _ e,← box_one (I:=Fin k)]
  refine congrArg box (funext fun a => (plant_outside (s:=embedRows s) (i:=(i,a))
    (fun _ => 1) (uncurry T) ?_).symm)
  rintro ⟨⟨b,a'⟩,h⟩
  exact e ⟨b,congrArg Prod.fst h⟩

def edgeTest (A : C → Mat H) (d : Labels k r m D) (c : Fin r → Fin k → C) :=
  box (plant (edges d) (fun _ => 1) (uncurry (fun j i => A (c j i))))

theorem Decodes.scattered (h : Decodes F M A)
    {d : Labels k r m D} (hd : Injective d) {s : Picks r m} (hs : Injective s)
    (σ : Perms k r) {p : Fin m → Fin m ⊕ Fin m} (hp : Injective p)
    (u : Fin m → X) (c : Fin r → Fin k → C) (i j : D → H) :
    (𝔼 x, ∑ a, (row F x (a ∘ s) (shuffle σ c):ℂ) *
      together M (sites d s σ p) (plant s u x) a i j) = edgeTest A d c i j := by
  let l := sites d s σ p
  let T (b : Fin r) := A ∘ shuffle σ c b
  have e : pack l (plant s (fun _ => 1) (fun b => box (T b))) = edgeTest A d c := by
    rw [packed_rows l hs,pack_box (sites_inj hd hs σ hp) (plant (embedRows s)
      (fun _ => 1) (uncurry T))]
    exact congrArg box (place_active hd hs σ hp (fun j i => A (c j i)))
  rw [← e]
  simp only [h.sum_rows l hs,← expect_mul,l]
  rw [avg_prod (fun b x => ∑ y, (F x y (shuffle σ c b):ℂ) *
      M x y (groupAt l i (s b)) (groupAt l j (s b)))]
  simp only [h.mean]
  rw [pack,prod_plant hs (fun _ => (1 : Mat (Fin k → H))) (fun b => box (T b))
    (fun a P => P (groupAt l i a) (groupAt l j a))]

end Werner.Matching.Game
