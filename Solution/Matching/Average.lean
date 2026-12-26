module

public import Solution.Matching.Play
import Mathlib.Tactic.Ring

/-!
# Averaging a scored joint Born probability

The left and right settings are independent. The effects averaged
against the scores therefore enter separately in the bilinear pairing.
-/
@[expose] public noncomputable section
open Finset Function Matrix
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace Werner.Matching.Game
open Exclusion (Mat value box_value copies)

variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H]

theorem mean_value (T : Mat (H × H)) (P Q : X → Y → Mat H)
    (f g : X → Y → ℝ) (A B : Mat H)
    (hA : ∀ i j, (𝔼 x, ∑ a, (f x a : ℂ) * P x a i j) = A i j)
    (hB : ∀ i j, (𝔼 z, ∑ b, (g z b : ℂ) * Q z b i j) = B i j) :
    (𝔼 x, 𝔼 z, ∑ a, ∑ b, (value T (P x a) (Q z b)).re * (f x a * g z b)) =
      (value T A B).re := by
  have e : (𝔼 x, 𝔼 z, ∑ a, ∑ b, (↑(f x a * g z b):ℂ) * value T (P x a) (Q z b)) =
      value T A B := by
    let cell (x z : X) (a b : Y) (p : (H × H) × (H × H)) :=
      (↑(f x a * g z b):ℂ) * (P x a p.1.1 p.2.1 * Q z b p.1.2 p.2.2 * T p.2 p.1)
    have split (x z : X) (a b : Y) :
        (↑(f x a * g z b):ℂ) * value T (P x a) (Q z b) = ∑ p, cell x z a b p := by
      rw [Fintype.sum_prod_type]
      simp only [cell,value,trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
      rfl
    simp only [split,sum_comm (s:=(univ : Finset Y)) (t:=(univ : Finset ((H × H) × (H × H)))),
      expect_sum_comm univ (univ : Finset ((H × H) × (H × H)))]
    rw [Fintype.sum_prod_type]
    simp only [value,trace,Matrix.diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ = A i.1 j.1 * B i.2 j.2 * T j i
    rw [← hA,← hB,expect_mul_expect]
    simp only [expect_mul,Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    exact expect_congr rfl fun x _ => expect_congr rfl fun z _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        simp only [cell,Complex.ofReal_mul]; ring
  rw [← e]
  simp only [Complex.re_expect,Complex.re_sum,Complex.re_ofReal_mul,mul_comm]

variable {k r m : ℕ} {D C : Type} [Fintype D] [DecidableEq D] [DecidableEq H]
  [Nonempty Y] [DecidableEq Y] [Fintype C]

def experiment (M : Menu k X Y H) (T : Mat (H × H)) : Law k m D X Y :=
  fun w v a b => (value (copies D T) (play M w a) (play M v b)).re

theorem Decodes.test_value {F : Score k X Y C} {M : Menu k X Y H} {A : C → Mat H}
    (h : Decodes F M A) (T : Mat (H × H)) {d : Labels k r m D} (hd : Injective d)
    {s t : Picks r m} (hs : Injective s) (ht : Injective t)
    (σ : Perms k r) (u v : Fin m → X) :
    (𝔼 x, 𝔼 z, scored F (experiment M T) d s t σ u v x z) =
      ∑ c : Fin r → Fin k → C, (value (copies D T) (edgeTest A d c) (edgeTest A d c)).re := by
  simp only [scored,points,Finset.mul_sum,
    sum_comm (s:=(univ : Finset (Replies m Y))) (t:=(univ : Finset (Fin r → Fin k → C))),
    expect_sum_comm univ (univ : Finset (Fin r → Fin k → C))]
  refine sum_congr rfl fun c _ => ?_
  exact mean_value (copies D T) (fun x => play M (listA d s σ u x))
    (fun z => play M (listB d t v z)) (fun x a => row F x (a ∘ s) (shuffle σ c))
    (fun z b => row F z (b ∘ t) c) _ _ (h.left_test hd hs σ u c) (h.right_test hd ht v c)

end Werner.Matching.Game
