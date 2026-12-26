module

public import Solution.SpinTwo
public import Solution.SpinLimit

/-!
# Both sides may measure all active registers jointly

The two omitted generators exchange the spectator sectors. This makes the
compressed signed state positive, independently of the sign pattern.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin.Two
open Exclusion (box box_mul box_psd)
open Limit

def omitAxis (d j : Axis) : Prop := j = d+3 ∨ j = d+4

instance (d j : Axis) : Decidable (omitAxis d j) := by
  unfold omitAxis
  infer_instance

theorem missing_anti {d j : Axis} (h : omitAxis d j) :
    spectator d * G j = -(G j * spectator d) := by
  have k : d+3 ≠ d+4 := fun e => (show (3:Axis) ≠ 4 by decide) (add_left_cancel e)
  rcases h with rfl|rfl
  · rw [spectator,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,anticomm k.symm,
      Matrix.mul_neg,← Matrix.mul_assoc,invol,Matrix.one_mul,smul_neg]
  · rw [spectator,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,invol,Matrix.mul_one,
      ← Matrix.mul_assoc,anticomm k.symm,Matrix.neg_mul,Matrix.mul_assoc,invol,Matrix.mul_one,
      smul_neg,neg_neg]

theorem missing_cut {d j : Axis} (h : omitAxis d j) (b : Bool) :
    cut d b * G j * cut d b = 0 := by
  have e : cut d b * G j = G j * (1 - cut d b) := by
    rw [cut,signedSpectator,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,
      Matrix.smul_mul,missing_anti h,smul_neg,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    ext i k : 1
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [e,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,cut_idem,sub_self,Matrix.mul_zero]

def trim (d : Axis) (u : Label) (j : Axis) : ℝ :=
  if omitAxis d j then 0 else dir u j

theorem trim_sq (d : Axis) (u : Label) : ∑ j, trim d u j ^ 2 = 3/5 := by
  have one (j : Axis) : dir u j ^ 2 = 1/5 := by
    have raw : ∀ (v : Label) (k : Axis), signs v k ^ 2 = 1 := by decide +kernel
    simp only [dir,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),← Int.cast_pow,
      raw,Int.cast_one]
  simp only [trim,ite_pow,one]
  have card : ∀ a : Axis, ∑ j : Axis, (if omitAxis a j then 0 else 1 : ℕ) = 3 := by
    decide +kernel
  have eq (j : Axis) : (if omitAxis d j then (0:ℝ)^2 else 1/5) =
      (↑(if omitAxis d j then 0 else 1 : ℕ) : ℝ)/5 := by split <;> norm_num
  simp only [eq,← sum_div,← Nat.cast_sum,card,Nat.cast_ofNat]

theorem trim_eq (d : Axis) (u : Label) (b : Bool) :
    cut d b * obs (dir u) * cut d b = cut d b * obs (trim d u) * cut d b := by
  simp only [obs,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : omitAxis d j
  · simp only [missing_cut h,smul_zero]
  · rw [trim,if_neg h]


theorem trim_pos {s : ℝ} (hs : 3*s^2 ≤ 5) (d : Axis) (u : Label) :
    ((1:Mat Lab) + s • obs (trim d u)).PosSemidef := by
  let C := s • obs (trim d u)
  have ha : Cᴴ = C := by simp [C,obs_herm]
  have hc : C*C = (s^2*(3/5)) • (1 : Mat Lab) := by
    rw [show C = s • obs (trim d u) from rfl,Matrix.smul_mul,Matrix.mul_smul,obs_sq,trim_sq,smul_smul,smul_smul,sq]
  have p := posSemidef_conjTranspose_mul_self (1+C)
  rw [conjTranspose_add,conjTranspose_one,ha,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,hc] at p
  have q := (p.add (PosSemidef.one.smul
    (by linarith : 0 ≤ 1-s^2*(3/5)))).smul (by norm_num : (0:ℝ) ≤ 1/2)
  change (1+C).PosSemidef
  convert q using 1
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

theorem frame_compression {s : ℝ} (hs : 3*s^2 ≤ 5) (d : Axis) (u : Label) (b : Bool) :
    (cut d b * frame s u * cut d b).PosSemidef := by
  have p := ((trim_pos hs d u).mul_mul_conjTranspose_same (cut d b)).smul
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [cut_adj] at p
  simp only [frame,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,trim_eq d u b] at p ⊢
  exact p


variable {I : Type} [Fintype I] [DecidableEq I]

theorem sector_pos {s : ℝ} (hs : 3*s^2 ≤ 5) (d : Directions I) (a : Signs I)
    (u : Hidden I) : (sector d a * hidden s u * sector d a).PosSemidef := by
  rw [sector,hidden,box_mul,box_mul]
  exact box_psd fun i => frame_compression hs (d i) (u i) (a i)

theorem nonneg {s : ℝ} (hs : 3*s^2 ≤ 5) {M : Mat (Reg I)} (hp : M.PosSemidef)
    (d : Directions I) (a : Signs I) (he : sector d a * M * sector d a = M)
    (u : Hidden I) : 0 ≤ prob s M u := by
  have h := Dichotomy.Mat.pay_pos hp (sector_pos hs d a u)
  have e : (M * (sector d a * hidden s u * sector d a)).trace =
      (M * hidden s u).trace := by
    rw [trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  rwa [prob,← e]

theorem effect_nonneg {s : ℝ} (hs : 3*s^2 ≤ 5) (d : Directions I)
    (g h : Seed I) (o : Answer I) (u : Hidden I) :
    0 ≤ prob s (effect d g h o) u := by
  apply nonneg hs (effect_pos d g h o) d o.1 _ u
  simp only [effect,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,sector_idem]
  rw [← Matrix.mul_assoc,sector_idem]

abbrev Setting (I : Type) := Directions I × Seed I × Seed I

def probe (x : Setting I) : POVM (Answer I) (Reg I) :=
  POVM.ofMatrices (effect x.1 x.2.1 x.2.2) (effect_pos _ _ _) (effect_total _ _ _)

theorem probe_passes {s : ℝ} (hs : 3*s^2 ≤ 5) (n : ℕ) :
    passes s (probe (I := Fin n)) :=
  fun x => effect_nonneg hs x.1 x.2.1 x.2.2


/-- The complete menus on both sides can include every setting of
the honest-state obstruction, even at the physical endpoint. -/
theorem probe_bell {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) {ρ : MState Joint}
    (hm : ρ.m = state t) (n : ℕ) :
    QIT.Bell.IsLocal (measured (onWords ρ n) probe probe) := by
  have h : (Real.sqrt (5*t))^2 = 5*t := Real.sq_sqrt (by positivity)
  have k : 3*(Real.sqrt (5*t))^2 ≤ 5 := by linarith
  apply bell (Real.sqrt (5*t)) _ _ _ (probe_passes k n) (probe_passes k n)
  rw [hm,h,show 5*t/5 = t by ring]

end Werner.Spin.Two
