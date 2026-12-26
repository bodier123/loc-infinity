module

public import Dichotomy.Controls

@[expose] public section
/-! The eight-dimensional product row. Haar integration enters only
through the ordinary first moment and the moment of the minimum rule. -/
noncomputable section
open Finset Filter Topology
namespace Dichotomy.Product
abbrev J := Fin 8
abbrev Word (m : ℕ) := Fin m → J

def δ (i j : J) : ℂ := if i = j then 1 else 0

structure Site where
  Ω : Type
  pick : Ω → J
  ray : J → J → Ω → ℂ
  avg : (Ω → ℂ) →ₗ[ℂ] ℂ
  first : ∀ j k, avg (ray j k) = δ j k / 8
  least : ∀ i j k, avg (fun u => (if pick u = i then (1:ℂ) else 0) * ray j k u) =
      if j = k then (if i = j then 1/512 else 9/512) else 0

def row (S : Site) (u : S.Ω) (i : J) : ℝ :=
  (157/181)/8 + (24/181)*(if S.pick u = i then 1 else 0)

theorem row_ok (S : Site) (u : S.Ω) :
    (∀ i, 0 ≤ row S u i) ∧ ∑ i, row S u i = 1 := by
  constructor
  · intro i
    unfold row
    split <;> norm_num
  · simp only [row, sum_add_distrib,← mul_sum]
    simp
    norm_num

def target (i j k : J) : ℂ := (23*δ j k - 3*δ i j * δ i k)/1448

def moment (S : Site) (i j k : J) : ℂ :=
  S.avg (fun u => (row S u i : ℂ) * S.ray j k u)

theorem site (S : Site) (i j k : J) : moment S i j k = target i j k := by
  let a : ℂ := (157/181)/8
  let b : ℂ := 24/181
  have eq : (fun u => (row S u i : ℂ) * S.ray j k u) =
      a • S.ray j k + b • (fun u => (if S.pick u = i then (1:ℂ) else 0)*S.ray j k u) := by
    funext u
    simp [row,a,b]
    split <;> norm_num
    all_goals ring
  unfold moment target
  rw [eq,map_add,map_smul,map_smul,S.first,S.least]
  simp only [smul_eq_mul,δ,a,b]
  by_cases h : j = k
  · subst k
    by_cases e : i = j <;> norm_num [e]
  · by_cases e : i = j
    · subst j; norm_num [h]
    · norm_num [e,h]

def response {m : ℕ} (S : Fin m → Site) (u : ∀ j, (S j).Ω) (w : Word m) :=
  ∏ j, row (S j) (u j) (w j)

theorem response_ok {m : ℕ} (S : Fin m → Site) (u : ∀ j, (S j).Ω) :
    (∀ w, 0 ≤ response S u w) ∧ ∑ w, response S u w = 1 := by
  constructor
  · exact fun w => prod_nonneg fun j _ => (row_ok (S j) (u j)).1 _
  · unfold response Word
    rw [← Fintype.prod_sum (fun j i => row (S j) (u j) i)]
    exact prod_eq_one fun j _ => (row_ok (S j) (u j)).2

def targetList (m : ℕ) (i j k : Word m) := ∏ s, target (i s) (j s) (k s)
def simulated {m : ℕ} (S : Fin m → Site) (i j k : Word m) :=
  ∏ s, moment (S s) (i s) (j s) (k s)

theorem product_moments {m : ℕ} (S : Fin m → Site) :
    simulated S = targetList m := by
  funext i j k
  simp only [simulated,targetList,site]

/-- Dictionary between the product integral and test scores. eval is
the evaluation of an effect list against the outcome matrices. -/
theorem product_one {L : Law} (G : Game L) {m : ℕ} (S : Fin m → Site)
    (eval : (Word m → Word m → Word m → ℂ) → G.T 1 → ℝ)
    (target_eval : ∀ u, G.P u = eval (targetList m) u)
    (row_eval : (∀ u, (∀ w, 0 ≤ response S u w) ∧ ∑ w, response S u w = 1) →
      ∃ r : G.Row 1, ∀ u, G.R r u = eval (simulated S) u) :
    ∀ n t, G.U n t = 1 := by
  obtain ⟨r,h⟩ := row_eval (response_ok S)
  apply G.exact_one
  exact ⟨r,fun u => by rw [h,product_moments,target_eval]⟩

end Dichotomy.Product
