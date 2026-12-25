module

public import Merge.WheelRow
public import Merge.Concavity
public import Merge.Matching

@[expose] public section
/-!
The redundant measurement on words and phases is a recorded uniform
mixture of twelve projective measurements. At least one component has a
pooled value no larger than the mixture. This argument does not give a
negative Bell value for any of the components.
-/
noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Wheel
open Probe (dyad)
variable {n : ℕ}

/-- The partner's phase has to be the negative conjugate. -/
private def turn (d : Dial) : Dial := (-d.1,2-d.2)

private theorem turn_turn : ∀ d, turn (turn d) = d := by decide +kernel

private def reflected : Equiv.Perm Dial := ⟨turn,turn,turn_turn,turn_turn⟩

private theorem tick_reflected (d : Dial) : tick (reflected d) = -conj (tick d) := by
  have a (k : Six.Axis) : Six.third (-k) = conj (Six.third k) := by
    fin_cases k <;> apply Complex.ext <;> simp +decide [Six.third,Six.Axis,neg_div]
  have b (k : Fin 4) : Six.ph (2-k) = -conj (Six.ph k) := by
    fin_cases k <;> simp +decide [Six.ph]
  change Six.third (-d.1) * Six.ph (2-d.2) = _
  rw [a,b,tick,map_mul,mul_neg]

private def orient (i : Fin n) (x : Word n) : Equiv.Perm Dial :=
  if (x i).val % 2 = 0 then Equiv.refl _ else reflected

private theorem partner (i : Fin n) (x : Word n) (d : Dial) :
    tick (orient i (other x) d) = -conj (tick (orient i x d)) := by
  have e : ∀ a, (step a).val % 2 = 0 ↔ ¬ a.val % 2 = 0 := by decide
  simp only [orient,other,e]
  split_ifs <;> first | contradiction | simp [tick_reflected]

private theorem other_other (x : Word n) : other (other x) = x :=
  funext fun _ => step_step _

private def arm (i : Fin n) (d : Dial) (x : Word n) :=
  (12:ℝ) • (measure n).effects (x,orient i x d)

private theorem arm_eq (i : Fin n) (d : Dial) (x : Word n) :
    arm i d x = (1/2:ℝ) • (dyad x x + dyad (other x) (other x) +
      off x (other x) (tick (orient i x d)) +
      off (other x) x (conj (tick (orient i x d)))) := by
  change (12:ℝ) • piece x (other x) (tick (orient i x d)) = _
  rw [piece, smul_smul]
  norm_num

private theorem one_pair (i : Fin n) (d : Dial) (x : Word n) :
    arm i d x + arm i d (other x) = dyad x x + dyad (other x) (other x) := by
  rw [arm_eq,arm_eq,other_other,partner]
  ext a b
  simp only [Matrix.smul_apply,Matrix.add_apply,off,Complex.real_smul,smul_eq_mul,
    map_neg,starRingEnd_self_apply]
  push_cast
  ring

def basis (i : Fin n) (d : Dial) : WordPOVM n (Word n) :=
  POVM.ofMatrices (arm i d)
    (fun x => by
      unfold arm
      exact Matrix.PosSemidef.smul ((measure n).pos _) (by positivity))
    (by
      have e := sum_congr (s₁:=univ) (s₂:=univ) rfl fun x _ => one_pair i d x
      have a := Equiv.sum_comp (flipWords n) (arm i d)
      have b := Equiv.sum_comp (flipWords n) (fun x => dyad x x)
      change ∑ x, arm i d (other x) = _ at a
      change ∑ x, dyad (other x) (other x) = _ at b
      rw [sum_add_distrib,sum_add_distrib,a,b,sum_dyad] at e
      ext x y
      have := congrArg (fun M : Op n => M x y) e
      simp only [Matrix.add_apply] at this
      apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
      rwa [two_mul,two_mul])

private theorem dyad_mul (x y z w : Word n) :
    dyad x y * dyad z w = if y=z then dyad x w else 0 := by
  ext i j
  by_cases h : y=z
  · subst z
    by_cases p : i=x <;> simp [dyad,Matrix.mul_apply,p,ite_mul,mul_ite]
  · by_cases p : i=x <;> simp [dyad,Matrix.mul_apply,p,h,Ne.symm h,ite_mul,mul_ite]

/-- Every outcome is a projection. -/
theorem projective (i : Fin n) (d : Dial) (x : Word n) :
    (basis i d).effects x * (basis i d).effects x = (basis i d).effects x := by
  have ne : other x ≠ x := fun e => step_ne (x i) (congrFun e i)
  change arm i d x * arm i d x = arm i d x
  rw [arm_eq]
  simp only [off,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,dyad_mul,if_true,
    if_neg ne,if_neg (Ne.symm ne),smul_zero,zero_add,add_zero]
  ext a b
  simp only [Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  have h := unit_tick (orient i x d)
  linear_combination ((dyad x x a b + dyad (other x) (other x) a b)/4)*h

theorem trace_basis (i : Fin n) (d : Dial) (x : Word n) :
    ((basis i d).effects x).trace = 1 := by
  have tr (a b : Word n) : (dyad a b).trace = if a=b then 1 else 0 := by
    simp [Matrix.trace,dyad]
  have ne : other x ≠ x := fun e => step_ne (x i) (congrFun e i)
  change (arm i d x).trace = _
  simp [arm_eq,off,tr,ne,Ne.symm ne,Complex.real_smul]
  norm_num

def selected (i : Fin n) (d : Dial) : ListFn (Seeds n) (Word n) :=
  fun x => scores n (x,orient i x d)

theorem selected_test (i : Fin n) (d : Dial) : selected i d ∈ testSpace n (Word n) :=
  fun x _ => allowed n (x,orient i x d) (Set.mem_univ _)

theorem basis_admissible (i : Fin n) (d : Dial) (x : Word n) :
    Damped.Admissible ((basis i d).effects x) :=
  (measure_admissible n (x,orient i x d)).smul (by norm_num : (0:ℝ) ≤ 12)

private theorem row_scale (i : Fin n) (d : Dial) (x : Word n) (z : Seeds n) :
    signedRow (basis i d) x z =
      Fintype.card Dial * signedRow (measure n) (x,orient i x d) z := by
  change responseMap (alice n) ((12:ℝ) • (measure n).effects (x,orient i x d)) z = _
  have c : Fintype.card Dial = 12 := by simp [Dial,Six.Axis]
  rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul,c]
  norm_num
  rfl

/-- The sum over the twelve components is bounded by twelve times the
recorded sum in the full prior. -/
theorem component_bound (i : Fin n) :
    (∑ d, (law n).E (signedTotal (signedRow (basis i d)) (selected i d))) ≤
    Fintype.card Dial * fullValue n := by
  unfold fullValue
  rw [← map_sum,← smul_eq_mul,← map_smul]
  apply (law n).mono
  apply ContinuousMap.le_def.mpr
  intro z
  have q (d) : ∑ x, signedRow (basis i d) x z = 1 :=
    response_sum (alice n) _ (fun _ _ => K_unit _) z
  have p : ∑ a, signedRow (measure n) a z = 1 :=
    response_sum (alice n) _ (fun _ _ => K_unit _) z
  simp only [signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.abs_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact recorded_average (orient i) (fun a => signedRow (measure n) a z)
    (fun a => scores n a z) (fun d x => signedRow (basis i d) x z)
    q p (fun x d => row_scale i d x z)

/-- On the coordinate sites the word must match the Alice letter. -/
private def compatible (z : Seeds n) (x : Word n) : Prop :=
  ∀ j, K (z j) (x j) (x j) ≠ 0

private theorem absent (z : Seeds n) (x : Word n) (h : ¬compatible z x) (y : Word n) :
    tensor (alice n) x y z = 0 := by
  unfold compatible at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [tensor,ContinuousMap.prod_apply]
  apply prod_eq_zero (mem_univ j)
  change K (z j) (x j) (y j) = 0
  by_cases p : Probe.active (z j) ≠ 0
  · rw [Probe.diag_A _ p] at hj
    norm_num at hj
  generalize z j = s at p hj ⊢
  rcases s with ⟨⟨a,r⟩|⟨u,v⟩,e⟩
  · simp [Probe.active] at p
  simp [diag_K,unitEntry] at hj
  simp [diag_K,hj]

private theorem supported (d : Dial) (x : Word n) (z : Seeds n)
    (h : signedRow (measure n) (x,d) z ≠ 0) :
    compatible z x ∨ compatible z (other x) := by
  by_contra! bad
  apply h
  have a := absent z x bad.1
  have b := absent z (other x) bad.2
  change response (alice n) (piece x (other x) (tick d)) z = _
  rw [piece_eval _ _ _ _ _ 0 0 0 (by simpa using a x) (by simpa using b (other x))
    (b x) (by simpa using a (other x))]
  simp

private theorem supported_diag (z : Seeds n) (x y : Word n)
    (h : compatible z x) (g : compatible z y) (f : Letter → Letter) :
    tensor (bob n) (f ∘ x) (f ∘ x) z = tensor (bob n) (f ∘ y) (f ∘ y) z := by
  rw [tensor,tensor,ContinuousMap.prod_apply,ContinuousMap.prod_apply]
  apply prod_congr rfl
  intro j _
  change Q (z j) (f (x j)) (f (x j)) = Q (z j) (f (y j)) (f (y j))
  by_cases p : Probe.active (z j) ≠ 0
  · rw [Probe.diag_B _ p,Probe.diag_B _ p]
  specialize h j
  specialize g j
  generalize z j = s at p h g ⊢
  rcases s with ⟨⟨a,r⟩|⟨u,v⟩,e⟩
  · simp [Probe.active] at p
  simp [diag_K,unitEntry] at h g
  rw [← h,← g]

private def diagPart (z : Seeds n) (x : Word n) : ℝ :=
  ((tensor (bob n) x x z).re + (tensor (bob n) (other x) (other x) z).re)/2

private theorem common_diag (z : Seeds n) (x y : Word n) (d e : Dial)
    (h : signedRow (measure n) (x,d) z ≠ 0) (g : signedRow (measure n) (y,e) z ≠ 0) :
    diagPart z x = diagPart z y := by
  have symm (w : Word n) : diagPart z (other w) = diagPart z w := by
    simp only [diagPart,other_other,add_comm]
  have eq (v w : Word n) (p : compatible z v) (q : compatible z w) :
      diagPart z v = diagPart z w := by
    have a : tensor (bob n) v v z = tensor (bob n) w w z := supported_diag z v w p q id
    have b : tensor (bob n) (other v) (other v) z =
        tensor (bob n) (other w) (other w) z := supported_diag z v w p q step
    rw [diagPart,diagPart,a,b]
  rcases supported d x z h with u|u <;> rcases supported e y z g with v|v
  · exact eq _ _ u v
  · exact (eq _ _ u v).trans (symm y)
  · exact (symm x).symm.trans (eq _ _ u v)
  · exact (symm x).symm.trans ((eq _ _ u v).trans (symm y))

private theorem readout (z : Seeds n) (x : Word n) (d : Dial) :
    response (bob n) ((measure n).effects (x,d)) z =
      (diagPart z x + scores n (x,d) z)/12 := by
  let A := off x (other x) (tick d)
  have adj : Aᴴ = off (other x) x (conj (tick d)) := by
    ext a b
    simp [A,off,dyad,Matrix.conjTranspose_apply,Complex.star_def,and_comm]
    split_ifs <;> simp
  have ht : testMap n (off (other x) x (conj (tick d))) = testMap n A := by
    rw [← adj]
    exact adj_response (raysB n) A
  have dy (y : Word n) : testMap n (dyad y y) z = (tensor (bob n) y y z).re := by
    change response (bob n) (dyad y y) z = _
    rw [response,reC_eval,Probe.dyad_eval]
  change testMap n (piece x (other x) (tick d)) z = (diagPart z x + testMap n A z)/12
  simp only [piece,map_smul,map_add,ht,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,dy,diagPart,A]
  ring

/-- Use the same recorded measurement and unit reward for an exact match.
The score gap on every contributing pair is 1/12 of the original gap. -/
theorem recorded_matching (n : ℕ) :
    (law n).E (signedTotal (signedRow (measure n))
      (fun x => response (bob n) ((measure n).effects x))) = (1/12:ℝ) * fullValue n := by
  rw [fullValue,← smul_eq_mul,← map_smul]
  congr 1
  apply signedTotal_scale _ _ _ (by norm_num)
  rintro ⟨x,d⟩ ⟨y,e⟩ z h g
  rw [readout,readout,common_diag z x y d e h g]
  ring

/-- For a basis the score shift is constant on the support, with no scaling. -/
theorem basis_matching (i : Fin n) (d : Dial) :
    signedTotal (signedRow (basis i d)) (fun x => response (bob n) ((basis i d).effects x)) =
      signedTotal (signedRow (basis i d)) (selected i d) := by
  have eq (x : Word n) (z : Seeds n) :
      response (bob n) ((basis i d).effects x) z = diagPart z x + selected i d x z := by
    change responseMap (bob n) ((12:ℝ) • (measure n).effects (x,orient i x d)) z = _
    rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
    change 12 * response (bob n) ((measure n).effects (x,orient i x d)) z = _
    rw [readout,selected]
    ring
  refine (signedTotal_scale _ _ _ (zero_le_one' ℝ) ?_).trans (one_smul ℝ _)
  intro x y z h g
  rw [row_scale] at h g
  rw [eq,eq,common_diag z x y _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul g)]
  ring

/-- Both laboratories can use the identical rank-one projective measurement
with one point for an exact match and zero otherwise. -/
theorem same_basis_failure (hn : 76 ≤ n) (i : Fin n) :
    ∃ d, (law n).E (signedTotal (signedRow (basis i d))
      (fun x => response (bob n) ((basis i d).effects x))) < 0 := by
  simp_rw [basis_matching]
  by_contra! h
  exact not_lt.mpr ((sum_nonneg fun d _ => h d).trans (component_bound i))
    (mul_neg_of_pos_of_neg (by positivity) ((full_iff n).mpr hn))

end Werner.Merge.Lending.Wheel
