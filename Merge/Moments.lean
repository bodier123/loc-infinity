module

public import Merge.Design

@[expose] public section
/-! Coordinate phase averaging kills all unmatched moments. The resulting
finite prior is common to all measurements. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Six

def scale (u : Shape) : ℝ := weight u / (Fintype.card Noise * 6)
def atom (z : Seed) : ℝ := scale z.1.1
theorem scale_nn (u : Shape) : 0 ≤ scale u := by
  unfold scale weight
  split <;> positivity

theorem shape_mean (f : Shape → ℝ) :
    ∑ z, atom z * f z.1.1 = ∑ u, weight u * f u := by
  rw [Fintype.sum_prod_type]
  have six : Fintype.card (Axis × Bool) = 6 := by simp [Axis]
  simp only [atom,sum_const,card_univ,nsmul_eq_mul,six]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [sum_const,card_univ,nsmul_eq_mul,scale]
  have nn : (Fintype.card Noise:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem atom_sum : ∑ z, atom z = 1 := by
  simpa only [mul_one,weight_sum] using shape_mean (fun _ => 1)

def discrete {Z : Type} [TopologicalSpace Z] [Fintype Z] (w : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : ∑ z, w z = 1) : Mean Z where
  E := {
    toFun := fun f => ∑ z, w z * f z
    map_add' := by intro f g; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun z _ => mul_left_comm _ _ _ }
  mono := fun _ _ h => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hw z)
  norm := by simp [hn]

theorem discrete_complex {Z : Type} [TopologicalSpace Z] [Fintype Z] (w : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : ∑ z, w z = 1) (f : C(Z,ℂ)) :
    (discrete w hw hn).complex f = ∑ z, (w z:ℂ) * f z := by
  apply Complex.ext <;> simp [Mean.complex,discrete,Complex.re_sum,Complex.im_sum,
    reC,imC,Complex.mul_re,Complex.mul_im]

def avg (f : Seed → ℂ) := ∑ z, (atom z:ℂ) * f z
theorem avg_shape (f : Shape → ℝ) :
    avg (fun z => (f z.1.1 : ℂ)) = ((∑ u, weight u * f u : ℝ):ℂ) := by
  rw [← shape_mean]
  simp only [avg,Complex.ofReal_sum,Complex.ofReal_mul]

def shift (i : Letter) : Equiv.Perm Seed :=
  ((Equiv.refl Shape).prodCongr (Equiv.piCongrRight (β₁:=fun _ : Letter => Fin 4)
    (β₂:=fun _ : Letter => Fin 4)
    (fun j => if j=i then Equiv.addRight 1 else Equiv.refl _))).prodCongr (Equiv.refl _)

theorem phase_shift (z : Seed) (i j : Letter) :
    ray (shift i z) j = (if j=i then Complex.I else 1) * ray z j := by
  change ph ((if j=i then Equiv.addRight (1:Fin 4) else Equiv.refl _) (z.1.2 j)) *
    (Real.sqrt (mass z.1.1 j) : ℂ) * (if side z.1.1 j then 1 else angle z.2.1 z.2.2) = _
  split <;> simp [ph_next,ray,amp,mul_assoc]

theorem vanish {f : Seed → ℂ} (i : Letter) {a : ℂ} (ha : a ≠ 1)
    (h : ∀ z, f (shift i z) = a * f z) : avg f = 0 := by
  have e : a * avg f = avg f := by
    conv_rhs => unfold avg; rw [← Equiv.sum_comp (shift i) (fun z => (atom z:ℂ) * f z)]
    unfold avg
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [h,mul_left_comm]
    rfl
  exact (mul_eq_zero.mp (show (a-1)*avg f = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

theorem ii : Complex.I ≠ 1 := by
  intro e
  have h := congrArg Complex.re e
  norm_num at h

theorem avg_first (i k : Letter) :
    avg (fun z => entry z i k) = unitEntry i k / 8 := by
  by_cases e : i=k
  · subst k
    simp only [diag,avg_shape (fun u => mass u i),first_mass,unitEntry,ite_true]
    norm_num
  rw [show unitEntry i k = 0 from if_neg e,zero_div]
  apply vanish i ii
  intro z
  simp [entry,phase_shift,Ne.symm e,mul_assoc]

theorem unmatched (i k j l : Letter) (e : i ≠ k) (f : i ≠ l) :
    avg (fun z => entry z i k * entry z j l) = 0 := by
  by_cases t : j=i
  · subst j
    apply vanish i (a:=-1) (by norm_num)
    intro z
    simp only [entry,phase_shift,ite_true,Ne.symm e,Ne.symm f,ite_false,one_mul]
    rw [← Complex.I_mul_I]
    ring
  apply vanish i ii
  intro z
  simp [entry,phase_shift,Ne.symm e,Ne.symm f,t,mul_assoc]

theorem matched (i j : Letter) :
    avg (fun z => entry z i i * entry z j j) =
      (1 + (if i=j then 1 else 0))/72 := by
  simp only [diag,← Complex.ofReal_mul]
  rw [avg_shape (fun u => mass u i * mass u j)]
  simp_rw [← mul_assoc]
  rw [second_mass]
  split <;> norm_num

theorem mixed (i j l : Letter) (e : j ≠ l) :
    avg (fun z => entry z i i * entry z j l) = 0 := by
  apply vanish j ii
  intro z
  rw [diag,diag]
  change (mass z.1.1 i:ℂ) * entry (shift j z) j l = _
  simp [entry,phase_shift,Ne.symm e,mul_assoc,mul_left_comm,mul_comm]

theorem avg_second (i k j l : Letter) :
    avg (fun z => entry z i k * entry z j l) =
      (unitEntry i k*unitEntry j l+unitEntry i l*unitEntry j k)/72 := by
  have swap (z : Seed) : entry z i k * entry z j l = entry z i l * entry z j k := by
    unfold entry
    ring
  by_cases h : i=k
  · subst k
    by_cases g : j=l
    · subst l
      rw [matched]
      by_cases b : i=j
      · subst j; simp [unitEntry]
      · simp [unitEntry,b]
    rw [mixed i j l g]
    by_cases b : i=l
    · subst l; simp [unitEntry,g]
    · simp [unitEntry,b,g]
  by_cases g : i=l
  · simp_rw [swap]
    subst l
    by_cases b : j=k
    · subst k; rw [matched]; simp [unitEntry,h]
    · rw [mixed i j k b]; simp [unitEntry,h,b]
  rw [unmatched _ _ _ _ h g]
  simp [unitEntry,h,g]
end Werner.Merge.Six
