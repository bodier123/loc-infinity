module

public import Solution.Matching.Clean
public import Solution.Matching.Average
public import Solution.ExclusionBell

/-!
# From a single vector of scores to a Bell violation

This is an obstruction for the ordinary bipartite quantum locality
predicate on tensor powers. There is no independence hypothesis on the
classical model and no constraint on the Hilbert space dimension.
-/
@[expose] public noncomputable section
open Finset Matrix Function
open scoped Matrix BigOperators ComplexOrder

namespace Werner.Matching.Game
open Exclusion (Mat value box_value value_one tables_on_words)
open Werner.Merge (localPowersOn)

variable {H C D X Y : Type} [Fintype H] [DecidableEq H] [Fintype C]
    [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]
    {k r m : ℕ} {A : C → Mat H} {T : Mat (H × H)} {v : ℝ}

omit [Fintype C] in
theorem edge_pair (hT : T.trace = 1) (A : C → Mat H)
    {d : Labels k r m D} (hd : Injective d) (c : Fin r → Fin k → C) :
    value (Exclusion.copies D T) (edgeTest A d c) (edgeTest A d c) =
      ∏ j, ∏ i, value T (A (c j i)) (A (c j i)) := by
  rw [edgeTest,box_value,prod_plant (edges_inj hd) (fun _ => (1:Mat H))
    (uncurry fun j i => A (c j i)) (fun _ P => value T P P),Fintype.prod_prod_type]
  simp only [value_one T hT,prod_const_one,mul_one,uncurry_apply_pair]

theorem edges_sum (hT : T.trace = 1)
    (hv : ∑ c, value T (A c) (A c) = (v:ℂ))
    {d : Labels k r m D} (hd : Injective d) :
    (∑ c : Fin r → Fin k → C, (value (Exclusion.copies D T) (edgeTest A d c) (edgeTest A d c)).re) =
      (v^k)^r := by
  rw [← Complex.re_sum,← Complex.ofReal_re ((v^k)^r)]
  simp only [edge_pair hT A hd,Complex.ofReal_pow,← hv]
  have eq (n : ℕ) {Z : Type} [Fintype Z] (f : Z → ℂ) :
      (∑ z, f z)^n = ∑ w : Fin n → Z, ∏ j, f (w j) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using Fintype.prod_sum (fun _ : Fin n => f)
  rw [eq k,eq r]

variable [Nonempty X] [Nonempty Y] [DecidableEq Y]
    {F : Score k X Y C} {M : Menu k X Y H}

theorem Decodes.clean (h : Decodes F M A) (hT : T.trace = 1)
    (hv : ∑ c, value T (A c) (A c) = (v:ℂ)) :
    Clean F (experiment (m:=m) (D:=D) M T) r ((v^k)^r) := by
  intro d s t hd hs ht
  simp only [tested,h.test_value T hd hs ht,edges_sum hT hv hd,expect_const univ_nonempty,
    le_refl]

/-- A strict comparison against product-vector tests yields a finite
Bell violation, including both parties' whole-list strategies. -/
theorem Decodes.nonlocal (h : Decodes F M A) {ρ : MState (H × H)}
    (hv : ∑ c, value ρ.m (A c) (A c) = (v:ℂ)) {W : ℝ} (hw : 0 ≤ W)
    (hF : ProductBound F W) (gap : W < v^k) : ¬ localPowersOn ρ := by
  intro loc
  obtain ⟨r,m,n,_,_,hn,fail⟩ := hF.obstruction hw gap
  have mix : Exclusion.Mixture (experiment (m:=m) (D:=Fin n) M ρ.m) :=
    tables_on_words loc n hn (play M) (play M) h.play_pos h.play_total h.play_pos h.play_total
  exact fail _ mix (h.clean ρ.tr' hv)

end Werner.Matching.Game
