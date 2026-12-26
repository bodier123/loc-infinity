module

public import Solution.SpinCuts

/-!
# The same observed probabilities pass Bell and fail the product-state test

Bob can answer a binary question for each spin word. Differences of the
two entries recover precisely the profile from SpinLimit. The law on the
Bell table includes all Alice and Bob questions simultaneously.
-/
@[expose] public noncomputable section
open Finset Matrix Filter
open scoped ComplexOrder Kronecker Matrix
namespace Werner.Spin.Two
open Exclusion (box_mul box_one)
open Limit

variable {I : Type} [Fintype I] [DecidableEq I]

theorem comm_nonneg {s : ℝ} (hs : 3*s^2 ≤ 5) {M : Mat (Reg I)} (hp : M.PosSemidef)
    (d : Directions I) (he : ∀ a, sector d a * M = M * sector d a)
    (u : Hidden I) : 0 ≤ prob s M u := by
  have good (a : Signs I) : 0 ≤ prob s (sector d a * M * sector d a) u := by
    refine nonneg hs ?_ d a ?_ u
    · simpa only [sector_adj] using hp.mul_mul_conjTranspose_same (sector d a)
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,sector_idem,Matrix.mul_assoc,
        Matrix.mul_assoc,sector_idem,Matrix.mul_assoc]
  have e : (∑ a, sector d a * M * sector d a) = M := by
    simp only [he,Matrix.mul_assoc,sector_idem,← Matrix.mul_sum,sector_total,Matrix.mul_one]
  have h := sum_nonneg (s := univ) (fun a _ => good a)
  simp only [prob,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,e] at h
  exact h

abbrev Query (I : Type) := Directions I × Limit.Word I

def reading (q : Query I) (b : Bool) : Mat (Reg I) :=
  (1/2:ℝ) • (1 + eps b • word q.1 q.2)

theorem reading_pos (q : Query I) (b : Bool) : (reading q b).PosSemidef := by
  let C := eps b • word q.1 q.2
  have h : Cᴴ = C := by simp [C,word_adj]
  have k : C*C = 1 := by
    simp only [C,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq (eps b),eps_sq,one_smul,
      word,box_mul,letter_sq,box_one]
  have hp := (posSemidef_conjTranspose_mul_self (1+C)).smul (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [conjTranspose_add,conjTranspose_one,h,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,k] at hp
  change ((1/2:ℝ) • (1+C)).PosSemidef
  convert hp using 1
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit [DecidableEq I] in
theorem reading_total (q : Query I) : ∑ b, reading q b = 1 := by
  rw [Fintype.sum_bool]
  ext i j : 1
  simp [reading,eps,Complex.real_smul]
  ring

omit [DecidableEq I] in
theorem reading_sub (q : Query I) :
    reading q false - reading q true = word q.1 q.2 := by
  ext i j : 1
  simp [reading,eps,Complex.real_smul]
  ring

def testBob (q : Query I) : POVM Bool (Reg I) :=
  POVM.ofMatrices (reading q) (reading_pos q) (reading_total q)

theorem bob_passes {s : ℝ} (hs : 3*s^2 ≤ 5) (n : ℕ) :
    passes s (testBob (I := Fin n)) := by
  intro q b u
  refine comm_nonneg hs (reading_pos q b) q.1 ?_ u
  intro a
  simp only [reading,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,Matrix.one_mul,sector,word,box_mul,letter_comm]


def table (ρ : MState Joint) (n : ℕ) := measured (onWords ρ n) probe testBob

def momentsOf {n : ℕ} (P : QIT.Bell.Behavior (Setting (Fin n)) (Query (Fin n))
    (Answer (Fin n)) Bool) : Profile (Fin n) :=
  fun d g h o x => P.realTable (o,false,(d,g,h),(d,x)) - P.realTable (o,true,(d,g,h),(d,x))

theorem extract {ρ : MState Joint} {t : ℝ} (hm : ρ.m = state t) (n : ℕ) :
    momentsOf (table ρ n) = Limit.experiment t := by
  have hw : (onWords ρ n).m = Exclusion.copies (Fin n) (state t) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    rw [onWords_apply,hm]
    rfl
  funext d g h o x
  rw [momentsOf,table,measured_entry,measured_entry,hw]
  change (((effect d g h o ⊗ₖ reading (d,x) false) * _).trace.re -
    ((effect d g h o ⊗ₖ reading (d,x) true) * _).trace.re) = _
  have erase (A B C : Mat (Reg (Fin n))) :
      A ⊗ₖ B - A ⊗ₖ C = A ⊗ₖ (B - C) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [Matrix.sub_apply,kronecker_apply,mul_sub]
  rw [← Complex.sub_re,← trace_sub,← Matrix.sub_mul,erase,reading_sub]
  rfl

theorem table_local {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) {ρ : MState Joint}
    (hm : ρ.m = state t) (n : ℕ) : QIT.Bell.IsLocal (table ρ n) := by
  have h : (Real.sqrt (5*t))^2 = 5*t := Real.sq_sqrt (by positivity)
  have k : 3*(Real.sqrt (5*t))^2 ≤ 5 := by linarith
  apply bell (Real.sqrt (5*t)) _ _ _ (probe_passes k n) (bob_passes k n)
  rw [hm,h,show 5*t/5 = t by ring]

/-- The product-state obstruction holds for the very same observed
probabilities that are obtained by stochastic Bell responses. -/
theorem separation {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) (hc : 1 < 15*t^2)
    {ρ : MState Joint} (hm : ρ.m = state t) :
    (∀ n, QIT.Bell.IsLocal (table ρ n)) ∧
      ∀ᶠ n : ℕ in atTop, momentsOf (table ρ n) ∉ honest (Fin n) := by
  refine ⟨table_local ht hu hm,?_⟩
  simpa only [extract hm] using eventually_excluded hc

theorem at_endpoint :
    ∃ ρ : MState Joint, ρ.m = state (1/3) ∧
      (∀ n, QIT.Bell.IsLocal (measured (onWords ρ n) probe probe)) ∧
      (∀ n, QIT.Bell.IsLocal (table ρ n)) ∧
      ∀ᶠ n : ℕ in atTop, momentsOf (table ρ n) ∉ honest (Fin n) := by
  let ρ := MState.ofMatrix (state (1/3)) (positive (by norm_num) le_rfl) (normalized _)
  have h : ρ.m = state (1/3) := MState.matrix_ofMatrix _ _ _
  exact ⟨ρ,h,probe_bell (by norm_num) le_rfl h,separation (by norm_num) le_rfl (by norm_num) h⟩

end Werner.Spin.Two
