module

public import Solution.Steering.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform control of random marginals by product states

A different product-positive test can be chosen for *every* ordered
placement. The error is uniform over joint states on the long list.
The finite family of tests and the sample size are fixed first.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd)
open Probes (eval eval_def)

variable {I J O H A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype A] {n : ℕ}

def BlockPositive (M : Mat (J → H)) : Prop :=
  ∀ R : J → Mat H, (∀ j, (R j).PosSemidef) → 0 ≤ eval (box R) M

open scoped Classical in
def liftTest {I J H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq H]
    (s : J → I) (M : Mat (J → H)) : Mat (I → H) :=
  if Function.Injective s then pad s M else 0

omit [Fintype H] [DecidableEq J] in
theorem liftTest_herm (s : J → I) {M : Mat (J → H)} (hm : M.IsHermitian) :
    (liftTest s M).IsHermitian := by
  unfold liftTest
  split
  · exact pad_herm s hm
  · exact isHermitian_zero

namespace Frame

variable {P : O → Mat H} (h : Frame P)
include h

omit [DecidableEq O] in
theorem independent {G : Mat (J → H)} (hg : BlockPositive G)
    {f : (J → O) → ℝ} (hf : (∑ u, f u • box (P ∘ u)) = G)
    {q : J → O → ℝ} (hq : ∀ j, physical P (q j)) :
    0 ≤ ∑ u, (∏ j, q j (u j)) * f u := by
  choose R hr he using hq
  have ok := hg R hr
  rw [← hf,map_sum] at ok
  refine ok.trans_eq (sum_congr rfl fun u _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm,eval_def,box_pair]
  simp only [Function.comp_apply,real_pair (h.pos _).isHermitian (hr _).isHermitian,
    ← Complex.ofReal_prod,Complex.ofReal_re,he]

theorem measured {G : Mat (J → H)} {f : (J → O) → ℝ}
    (hf : (∑ u, f u • box (P ∘ u)) = G)
    {s : J → I} (hs : Function.Injective s) (R : Mat (I → H)) :
    eval R (pad s G) = ∑ u, law P R u * f (u ∘ s) := by
  classical
  have hmenu : Menu (fun _ : Unit => P) := ⟨fun _ => h.pos,fun _ => h.total⟩
  have e (v : J → O) : pad s (box (P ∘ v)) =
      ∑ u : I → O, if u ∘ s = v then box (P ∘ u) else 0 :=
    (list_marginal hmenu hs (fun _ => ()) v).symm
  rw [← hf]
  simp only [map_sum,LinearMap.map_smul_of_tower,e,map_smul,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by simp [law,apply_ite (eval R),mul_ite,mul_comm]

end Frame

theorem random_marginal [Nonempty H] {G : A → Mat (Fin n → H)}
    (hg : ∀ a, (G a).IsHermitian) (hv : ∀ a, BlockPositive (G a))
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      m ≤ Fintype.card I → ∀ (d : (Fin n → I) → A) (R : Mat (I → H)),
      R.PosSemidef → R.trace = 1 →
      (𝔼 s, -eval R (liftTest s (G (d s)))) ≤ ε := by
  classical
  obtain ⟨V,_,hV⟩ := Probes.enlarge (∅ : Finset (Probes.Vec H))
  let O := Probes.Out V
  have : Nonempty O := ⟨⟨Classical.choose hV.nonempty,Classical.choose_spec hV.nonempty⟩,true⟩
  let P := Probes.probe V
  have hp : Frame P := probe_frame hV
  choose f hf using fun a => hp.full.expand (hg a)
  let C := ∑ a, ∑ u, |f a u|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨m,hm⟩ := Record.sampled O n hc he
  refine ⟨m,fun I _ _ _ hi d R hr ht => ?_⟩
  let F (s : Fin n → I) (u) := if Function.Injective s then -f (d s) u else 0
  have eq (s : Fin n → I) :
      -eval R (liftTest s (G (d s))) = ∑ u, Frame.law P R u * F s (u ∘ s) := by
    by_cases hs : Function.Injective s
    · simp only [F,liftTest,if_pos hs,hp.measured (hf _) hs,mul_neg,sum_neg_distrib]
    · simp [F,liftTest,hs]
  simp only [eq]
  refine hm I hi _ _ F (hp.prob hr ht) (hp.conditional hr) (fun s u => ?_) (fun s q hq => ?_)
  · unfold F
    split
    · rw [abs_neg]
      exact (single_le_sum (f:=fun v => |f (d s) v|) (fun _ _ => abs_nonneg _) (mem_univ u)).trans
        (single_le_sum (f:=fun a => ∑ v, |f a v|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ (d s)))
    simpa using hc
  · by_cases hs : Function.Injective s
    · simp only [F,if_pos hs,mul_neg,sum_neg_distrib]
      exact neg_nonpos.mpr (hp.independent (hv _) (hf _) hq)
    simp [F,hs]

omit [DecidableEq H] in
theorem psd_of_density {T : Mat H} (ht : T.IsHermitian)
    (h : ∀ R : Mat H, R.PosSemidef → R.trace = 1 → 0 ≤ eval R T) : T.PosSemidef := by
  refine (psd_iff_eval ht).mpr fun R hr => ?_
  rw [eval_comm]
  by_cases h0 : R = 0
  · rw [h0,map_zero]
  have h' := Probes.scale_density hr h0
  have hh := h _ h'.1 h'.2
  rw [eval_comm,map_smul,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr (Probes.trace_pos hr h0))

theorem random_psd [Nonempty H] {G : A → Mat (Fin n → H)}
    (hg : ∀ a, (G a).IsHermitian) (hv : ∀ a, BlockPositive (G a))
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      m ≤ Fintype.card I → ∀ (d : (Fin n → I) → A),
      (∑ s, (liftTest s (G (d s)) + ε • 1)).PosSemidef := by
  obtain ⟨m,hm⟩ := random_marginal hg hv he
  refine ⟨m,fun I _ _ _ hi d => psd_of_density (sum_herm fun s _ =>
    (liftTest_herm _ (hg _)).add (isHermitian_one.smul (by simp [IsSelfAdjoint]))) ?_⟩
  intro R hr ht
  have h := hm I hi d R hr ht
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),sum_neg_distrib] at h
  simp only [map_sum,map_add,map_smul,smul_eq_mul]
  simp only [eval_def,Matrix.one_mul,ht,Complex.one_re,
    mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [eval_def] at h
  linarith

end Werner.Steering
