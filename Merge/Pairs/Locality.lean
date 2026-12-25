module

public import Merge.Pairs.Propagation
public import Merge.Masked
public import Merge.SheetLaw

/-!
Bell locality for W through 119 copies. The initial condition uses the
eight-dimensional critical model only once. The induction uses separable
two-site averages and allows arbitrary correlations inside either lab.
-/

@[expose] public noncomputable section
open Finset
open scoped Kronecker ComplexOrder
namespace Werner.Pairs
open Werner.Merge Werner.Alignment
open scoped Matrix

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem Outside.rest {s : Finset (Fin n)} {x : Amp n} (h : Outside s x) :
    ∃ z : Rest s → ℂ, ∀ w, x w = z (splitWord s w).2 := by
  refine ⟨fun j => x ((splitWord s).symm (fun _ => 0, j)), fun w => ?_⟩
  apply h
  intro a ha
  change (splitWord s w).2 ⟨a,ha⟩ =
    (splitWord s ((splitWord s).symm (fun _ => 0, (splitWord s w).2))).2 ⟨a,ha⟩
  rw [Equiv.apply_symm_apply]

theorem at_singleton (a : Fin n) (x y : Amp n) (hx : Outside {a} x) (hy : Outside {a} y) :
    ∃ z w : Rest {a} → ℂ, mask x y (atSite a (active ∅) (critical Letter 1)) =
      Alignment.attach {a} (critical (({a} : Finset (Fin n)) → Letter) 1) (ray z ⊗ₖ ray w) := by
  obtain ⟨z,hz⟩ := hx.rest
  obtain ⟨w,hw⟩ := hy.rest
  refine ⟨z,w,?_⟩
  have eq (i j : Word n) :
      (splitWord {a} i).1 = (splitWord {a} j).1 ↔ i a = j a := by
    constructor
    · exact fun h => congrFun h ⟨a, mem_singleton_self a⟩
    · intro h
      funext ⟨b,hb⟩
      change i b = j b
      rwa [mem_singleton.mp hb]
  have card : Fintype.card (({a} : Finset (Fin n)) → Letter) = Fintype.card Letter := by
    simp
  ext ⟨i,j⟩ ⟨p,q⟩ : 1
  have c :
      critical (({a} : Finset (Fin n)) → Letter) 1
        ((splitWord {a} i).1, (splitWord {a} j).1)
        ((splitWord {a} p).1, (splitWord {a} q).1) =
      critical Letter 1 (i a, j a) (p a, q a) := by
    simp only [critical, card, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      exchange, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, eq]
  change (x i * star (x p) * (y j * star (y q))) *
      (active (n := n) ∅ (i,j) (p,q) * critical Letter 1 (i a,j a) (p a,q a)) =
    critical (({a} : Finset (Fin n)) → Letter) 1
      ((splitWord {a} i).1, (splitWord {a} j).1)
      ((splitWord {a} p).1, (splitWord {a} q).1) *
    (z (splitWord {a} i).2 * star (z (splitWord {a} p).2) *
      (w (splitWord {a} j).2 * star (w (splitWord {a} q).2)))
  rw [c, hz, hz, hw, hw]
  simp only [active, Matrix.of_apply, prod_empty, one_mul, mul_comm]

/-- This matrix identity fixes the initial ratio at the actual eight-dimensional
endpoint. -/
theorem start_identity :
    Z - ratio 0 • family 0 = (8/55:ℝ) • critical Letter 1 := by
  have e : exchange Letter = flipOp := rfl
  rw [first, Z_eq, critical, e, scaledFlip, family]
  simp only [Letter, Fintype.card_fin, Nat.cast_ofNat]
  module

variable [Nonempty A] [Nonempty B]
  (M : X → WordPOVM n A) (D : Y → WordPOVM n B) (f : Behavior X Y A B)
  (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
include hu

theorem start (a : Fin n) : Increase (slack M D f u) ∅ a := by
  intro x y hx hy
  obtain ⟨z,w,e⟩ := at_singleton a x y hx hy
  rw [card_empty, active_insert (notMem_empty _), ← map_smul, ← map_sub,
    start_identity, map_smul, map_smul, e, map_smul, smul_eq_mul]
  exact mul_nonneg (by norm_num) (attach_slack M D f u _ _
    (fun M' D' => critical_slack (haar_shift _) M' D' f u hu zero_le_one le_rfl) z w)

/-- The reference is the tensor of the separable zero-swap state.
The comparison controls even arbitrarily small classical gaps. -/
theorem gap (hn : n ≤ 119) :
    let P := readout M D (patch ∅ scaledFlip (family 0))
    0 ≤ u - score P f ∧
      (g n:ℝ) * (u - score P f) ≤
        55 * 1448^n * (u - score (experiment M D) f) := by
  intro P
  let L := slack M D f u
  let R := patch (∅ : Finset (Fin n)) scaledFlip (family 0)
  have base : Good L ∅ (active ∅) := by
    intro x y _ _
    have e : mask x y (active ∅) = ray x ⊗ₖ ray y := by
      ext i j : 1
      simp [mask, active]
    rw [e]
    exact slack_ray M D hu x y
  let v : Amp n := fun _ => 1
  have hv : Outside univ v := by intro _ _ _; rfl
  have h := cumulative base (start M D f u hu) univ (by simpa using hn) v v hv hv
  have e : mask v v (active univ) = ((1448:ℝ)^n) • (onWords wernerState n).m := by
    ext ⟨i,j⟩ ⟨p,q⟩ : 1
    simp [v, mask, ray, Matrix.vecMulVec, active, Z, onWords_apply, wernerState_matrix,
      Complex.real_smul, prod_mul_distrib]
  have r : mask v v (reference univ) = R := by
    ext i j : 1
    simp [R, v, mask, ray, Matrix.vecMulVec, reference, patch]
  have l : L R = u - score P f := by
    change u * R.trace.re - score P f = _
    simp [R, trace_patch, family_trace]
  have t : L (onWords wernerState n).m = u - score (experiment M D) f := by
    change u * (onWords wernerState n).m.trace.re -
      score (readout M D (onWords wernerState n).m) f = _
    rw [(onWords wernerState n).tr', Complex.one_re, mul_one, readout_state, experiment_eq]
  simp only [map_sub, map_smul, e, r, l, t, smul_eq_mul, sub_nonneg, card_univ,
    Fintype.card_fin] at h
  refine ⟨?_, by rwa [mul_assoc]⟩
  rw [← l]
  have q : R = surround univ v v := by
    ext i j : 1
    simp [R, patch, surround, ray, Matrix.vecMulVec, v]
  rw [q]
  exact surround_nonneg L (slack_ray M D hu) _ _ _

omit hu in
/-- The full, unrestricted finite-menu statement. -/
theorem through_119 (hn : n ≤ 119) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_tests
  intro f u hu
  obtain ⟨p,e⟩ := gap M D f u hu hn
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (pos n hn).le p).trans e) (by positivity)

omit hu in
theorem local_119 [DecidableEq A] [DecidableEq B] (hn : n ≤ 119)
    (M : X → WordPOVM n A) (D : Y → WordPOVM n B) :
    QIT.Bell.IsLocal (measured (onWords wernerState n) M D) := by
  rw [← local_iff, ← experiment_eq]
  exact through_119 hn M D

open Classical in
omit hu in
/-- Raw PSD effects, with one probability distribution over full response
tables chosen before the settings and outcomes. This also checks the index
order, completeness conditions and normalization at the API boundary. -/
theorem raw_119 (hn : n ≤ 119)
    (M : X → A → Op n) (D : Y → B → Op n)
    (hm : ∀ x a, (M x a).PosSemidef) (hd : ∀ y b, (D y b).PosSemidef)
    (sm : ∀ x, ∑ a, M x a = 1) (sd : ∀ y, ∑ b, D y b = 1) :
    ∃ p : ((X → A) × (Y → B)) → ℝ, (∀ t, 0 ≤ p t) ∧ (∑ t, p t = 1) ∧
      ∀ x a y b, (∑ i, ∑ k, ∑ j, ∑ l, M x a i k * D y b j l *
        ∏ s, W (k s) (l s) (i s) (j s)).re =
        ∑ t, p t * if a = t.1 x then (if b = t.2 y then 1 else 0) else 0 := by
  let E : X → WordPOVM n A := fun x => POVM.ofMatrices (M x) (hm x) (sm x)
  let F : Y → WordPOVM n B := fun y => POVM.ofMatrices (D y) (hd y) (sd y)
  obtain ⟨p,hp,e⟩ := full_law (through_119 hn E F)
  obtain ⟨h1,hP⟩ := (decode_iff _ _).mp e
  refine ⟨p, hp, h1, ?_⟩
  intro x a y b
  have h := congrFun hP.symm (a,b,x,y)
  simpa only [experiment, born, Wpow, E, F, POVM.effects_ofMatrices, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, deterministic_apply] using h

omit hu in
/-- Combine the insertion bound with the earlier simultaneous mask theorem.
The perturbation is now centered at the actual experiment on W. -/
theorem perturb (hn : n ≤ 119) (m : ℕ) (hm : 1 ≤ m) (hk : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (experiment M D + ((g n:ℝ) / (55 * 1448^n)) •
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) := by
  apply local_of_tests
  intro f u hu
  obtain ⟨_,e⟩ := gap M D f u hu hn
  have h := ceiling (masked M D m hm hk ξ hξ) hu
  let F := scoreMap f
  change F (_ + _) ≤ u at h ⊢
  rw [map_add, add_comm, ← le_sub_iff_add_le] at h
  rw [map_add, map_smul, smul_eq_mul, add_comm, ← le_sub_iff_add_le,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (u - _)]
  exact (mul_le_mul_of_nonneg_left h (pos n hn).le).trans e

end Werner.Pairs
