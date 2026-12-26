module

public import Solution.Steering.Marginal
import Mathlib.Tactic.Positivity

/-!
# A finite measurement spanning every tensor power

The same measurement is used on all registers. Joint Hermitian tests
have real coefficients in its product expansion.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat box)
open Probes (eval eval_def Vec Out probe Complete proj)

variable {I O H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype O]

structure Frame (P : O → Mat H) : Prop where
  pos : ∀ o, (P o).PosSemidef
  total : ∑ o, P o = 1
  spans : ∀ M : Mat H, ∃ f : O → ℂ, (∑ o, f o • P o) = M

theorem probe_frame [Nonempty H] {V : Finset (Vec H)} (hv : Complete V) :
    Frame (probe V) := by
  classical
  refine ⟨Probes.probe_psd _,Probes.probe_sum hv.nonempty,fun M => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  by_contra hn
  obtain ⟨L,hL,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have h (v : Vec H) (h : v ∈ V) : L (proj v) = 0 := by
    let i : Out V := (⟨v,h⟩,true)
    have e : L (probe V i) = 0 := by
      apply (Submodule.mem_bot ℂ).mp
      rw [← he]
      exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    have s (x : ℝ) (R : Mat H) : x • R = (x:ℂ) • R := by
      ext a b : 1
      simp [Complex.real_smul]
    simp only [probe,i,if_true,s,map_smul,smul_eq_mul] at e
    simpa [mul_eq_zero,(card_pos.mpr hv.nonempty).ne',(Probes.damping_pos v).ne'] using e
  apply hL
  rw [matrix_eq_sum_single M]
  simp only [map_sum]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    have e : Matrix.single i j (M i j) = M i j • Matrix.single i j (1:ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,Probes.complete_eval hv L h,smul_zero]

omit [Fintype H] [DecidableEq H] in
theorem frame_box (M : I → O → Mat H) (f : I → O → ℂ) :
    box (fun i => ∑ o, f i o • M i o) =
    ∑ u : I → O, (∏ i, f i (u i)) • box (fun i => M i (u i)) := by
  ext a b : 1
  simp only [box,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.prod_sum,prod_mul_distrib]

namespace Frame
variable {P : O → Mat H} (h : Frame P)
include h

theorem spans_word (M : Mat (I → H)) :
    ∃ f : (I → O) → ℂ, (∑ u, f u • box (P ∘ u)) = M := by
  induction M using by_boxes with
  | hz => exact ⟨fun _ => 0,by simp⟩
  | ha X Y hx hy =>
    obtain ⟨f,rfl⟩ := hx
    obtain ⟨g,rfl⟩ := hy
    exact ⟨fun u => f u + g u,by simp only [add_smul,sum_add_distrib]⟩
  | hr c X hx =>
    obtain ⟨f,rfl⟩ := hx
    exact ⟨fun u => c * f u,by simp only [Finset.smul_sum,smul_smul]⟩
  | hb M =>
    choose f hf using fun i => h.spans (M i)
    exact ⟨fun u => ∏ i, f i (u i),by
      change (∑ u : I → O, (∏ i, f i (u i)) • box (fun i => P (u i))) = _
      rw [← frame_box (fun _ => P)]
      simp only [hf]⟩

omit [Fintype H] in
theorem expand {M : Mat H} (hm : M.IsHermitian) :
    ∃ f : O → ℝ, (∑ o, f o • P o) = M := by
  obtain ⟨g,hg⟩ := h.spans M
  refine ⟨fun o => (g o).re,?_⟩
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • (∑ o, (g o).re • P o) = (2:ℝ) • M
  conv_rhs => rw [two_smul]; rhs; rw [← hm.eq]
  rw [← hg,conjTranspose_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [conjTranspose_smul,(h.pos o).isHermitian.eq,← add_smul,Complex.star_def,
    Complex.add_conj,smul_smul]
  ext i j : 1
  simp [Complex.real_smul]

theorem full : Frame (fun u : I → O => box (P ∘ u)) where
  pos u := Exclusion.box_psd fun _ => h.pos _
  total := by
    change (∑ u : I → O, box (fun i => P (u i))) = _
    rw [← box_sum (fun _ : I => P)]
    simp only [h.total,Exclusion.box_one]
  spans := h.spans_word

theorem represent (L : Mat H →ₗ[ℝ] ℝ) :
    ∃ R : Mat H, R.IsHermitian ∧ ∀ M : Mat H, M.IsHermitian → eval R M = L M := by
  obtain ⟨R,hr,e⟩ := (Probes.honors_iff P (fun o => (h.pos o).isHermitian) _).mp
    (Probes.honors_linear P L)
  refine ⟨R,hr,fun M hm => ?_⟩
  obtain ⟨f,rfl⟩ := h.expand hm
  simp only [map_sum,map_smul]
  exact sum_congr rfl fun o _ => congrArg (f o • ·) ((eval_comm _ _).trans (e o))

end Frame
end Werner.Steering
