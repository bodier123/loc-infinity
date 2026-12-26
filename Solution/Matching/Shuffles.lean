module

public import Solution.Matching.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averages over independent matchings

Each port number has its own uniform matching of the rows. Wick's
formula identifies the sum of the scores with a single mixed moment.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Werner.Matching

variable {I J K G : Type} {k r : ℕ}

def shuffle (σ : I → Equiv.Perm J) (b : J → I → K) (j : J) (i : I) := b (σ i j) i

def shuffleEquiv (σ : I → Equiv.Perm J) : (J → I → K) ≃ (J → I → K) where
  toFun := shuffle σ
  invFun := shuffle (fun i => (σ i).symm)
  left_inv b := by ext; simp [shuffle]
  right_inv b := by ext; simp [shuffle]

variable [Fintype G] [Fintype K] [DecidableEq K]

namespace Quad

variable (Q : Quad r G)

theorem pair_words [Fintype J] [DecidableEq J] (hj : Fintype.card J ≤ r)
    (a b : J → Fin k → K) :
    (∑ u, (Q.weight u:ℂ) * wordProd (pureTest (Q.draw ∘ u)) a *
      conj (wordProd (pureTest (Q.draw ∘ u)) b)) =
      ∑ σ : Fin k → Equiv.Perm J, if a = shuffle σ b then (1:ℂ) else 0 := by
  let term (i : Fin k) (g : K → G) := (Q.density g:ℂ) *
    (∏ j, Q.draw g (a j i)) * conj (∏ j, Q.draw g (b j i))
  calc
    _ = ∏ i, ∑ g, term i g := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [wordProd,pureTest,Function.comp_apply,weight,Complex.ofReal_prod,
        term,prod_mul_distrib,map_prod]
      rw [prod_comm (f:=fun j i => Q.draw (u i) (a j i)),
        prod_comm (f:=fun j i => conj (Q.draw (u i) (b j i)))]
    _ = _ := by
      have e (i) := Q.wick hj (fun j => a j i) (fun j => b j i)
      simp only [term,e,Fintype.prod_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [Fintype.prod_boole]
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      exact ⟨fun h => funext fun j => funext fun i => h i j,
        fun h i j => congrFun (congrFun h j) i⟩

theorem paired (T S : (Fin k → K) → ℂ) :
    (∑ u, (Q.weight u:ℂ) * (ev T (Q.draw ∘ u))^r * conj ((ev S (Q.draw ∘ u))^r)) =
      ∑ σ : Fin k → Equiv.Perm (Fin r), ∑ b : Fin r → Fin k → K,
        wordProd T (shuffle σ b) * conj (wordProd S b) := by
  simp only [ev,dotProduct,sum_pow_word]
  rw [cross_sum Q.weight _ _ (fun u a => wordProd (pureTest (Q.draw ∘ u)) a)]
  simp only [Q.pair_words (J:=Fin r) (by simp),mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (f:=fun σ b => wordProd T (shuffle σ b) * conj (wordProd S b))]
  exact sum_congr rfl fun b _ => by rw [sum_comm]; simp only [Fintype.sum_ite_eq']

private theorem mixed_le (z w : ℂ) (p : ℝ) (hp : 0 ≤ p) :
    2*((p:ℂ)*z*conj w).re ≤ p*Complex.normSq z + p*Complex.normSq w := by
  have hn := Complex.normSq_nonneg (z-w)
  rw [Complex.normSq_sub] at hn
  rw [mul_assoc,Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left hn hp]

theorem paired_le (T S : (Fin k → K) → ℂ) :
    2*(∑ σ : Fin k → Equiv.Perm (Fin r), ∑ b : Fin r → Fin k → K,
        wordProd T (shuffle σ b) * conj (wordProd S b)).re ≤ Q.mean T + Q.mean S := by
  rw [← Q.paired T S,Complex.re_sum,mean,mean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  simpa only [map_pow] using mixed_le ((ev T (Q.draw ∘ u))^r)
    ((ev S (Q.draw ∘ u))^r) (Q.weight u) (Q.weight_nonneg u)

end Quad

/-- Real tensors evaluated on complex product vectors. -/
def liftReal {D : Type} (T : D → ℝ) : D → ℂ := fun a => (T a : ℂ)

omit [DecidableEq K] in
theorem lift_size (T : K → ℝ) : sizeSq (liftReal T) = ∑ a, T a ^ 2 := by
  simp [sizeSq,liftReal,sq]

/-- Uniform over the alphabet and the two tensors. -/
theorem shuffle_eventually (k : ℕ) {W V : ℝ} (hw : 0 ≤ W) (h : W < V) (R : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {K : Type} [Fintype K] (T S : (Fin k → K) → ℝ),
      Bound (liftReal T) W → (∑ a, T a ^ 2) ≤ R →
      Bound (liftReal S) W → (∑ a, S a ^ 2) ≤ R →
      (𝔼 σ : Fin k → Equiv.Perm (Fin r), ∑ b : Fin r → Fin k → K,
        (∏ j, T (shuffle σ b j)) * ∏ j, S (b j)) ≤ V^r := by
  classical
  refine (mean_eventually k hw h R).mono ?_
  intro r hr K _ T S hT hR hS hR'
  obtain ⟨Q⟩ := Quad.exists_quad r
  rw [← lift_size] at hR hR'
  have e := (Q.paired_le (liftReal T) (liftReal S)).trans
    (add_le_add (hr Q hT hR) (hr Q hS hR'))
  simp only [wordProd,liftReal,← Complex.ofReal_prod,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.re_sum,Complex.ofReal_re] at e
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [e])

end Werner.Matching
