module

public import Merge.PhaseBase

@[expose] public section
/-! Exact entrywise verification of the new signed representation. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending
open Six (Noise)

def turn (i : Letter) : Equiv.Perm Noise :=
  Equiv.piCongrRight (β₁:=fun _ : Letter => Fin 4) (β₂:=fun _ : Letter => Fin 4)
    (fun j => if j=i then Equiv.addRight 1 else Equiv.refl _)

theorem flat_turn (a r z i j) :
    flat a (turn i r) z j = (if j=i then Complex.I else 1) * flat a r z j := by
  change Six.ph ((if j=i then Equiv.addRight (1:Fin 4) else Equiv.refl _) (r j)) *
    ((1+Complex.I)/4) * (if cut a j then 1 else z) = _
  split <;> simp [Six.ph_next,flat,mul_assoc]

theorem zero_sum {f : Noise → ℂ} (i : Letter) {a : ℂ} (ha : a ≠ 1)
    (h : ∀ r, f (turn i r) = a * f r) : ∑ r, f r = 0 := by
  have e := Equiv.sum_comp (turn i) f
  simp only [h,← mul_sum] at e
  exact (mul_eq_zero.mp (show (a-1)*∑ r, f r = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

theorem noise_moment (a : Cut) (z : ℂ) (hz : ‖z‖ = 1) (i k j l : Letter) :
    (∑ r, pr (flat a r z) i k * pr (flat a r z) j l) =
    if (i=k ∧ j=l) ∨ (i=l ∧ j=k) then (Fintype.card Noise:ℂ)/64 else 0 := by
  have swap (r : Noise) : pr (flat a r z) i k * pr (flat a r z) j l =
      pr (flat a r z) i l * pr (flat a r z) j k := by unfold pr; ring
  have diag (x y : Letter) : (∑ r, pr (flat a r z) i i * pr (flat a r z) x y) =
      if x=y then (Fintype.card Noise:ℂ)/64 else 0 := by
    by_cases t : x=y
    · subst y
      simp only [flat_diag _ _ _ hz,sum_const,card_univ,nsmul_eq_mul,ite_true]; ring
    rw [if_neg t]
    apply zero_sum x Six.ii
    intro r
    rw [flat_diag _ _ _ hz,flat_diag _ _ _ hz]
    simp [pr,flat_turn,Ne.symm t,mul_left_comm,mul_assoc,mul_comm]
  by_cases t : i=k
  · subst k
    rw [diag]
    split_ifs <;> first | rfl | tauto | (exfalso; simp_all)
  by_cases s : i=l
  · subst l
    simp_rw [swap]
    rw [diag]
    simp [t]
  rw [if_neg (by simp [s,t])]
  by_cases e : j=i
  · subst j
    apply zero_sum i (a:=-1) (by norm_num)
    intro r
    simp only [pr,flat_turn,ite_true,Ne.symm t,Ne.symm s,ite_false,one_mul]
    rw [← Complex.I_mul_I]
    ring
  apply zero_sum i Six.ii
  intro r
  simp [pr,flat_turn,Ne.symm t,Ne.symm s,e,mul_assoc]

def multiplier (a : Cut) (i k : Letter) : ℂ :=
  if cut a i = cut a k then 1 else -162/160

theorem flat_K (a r p i k) :
    K (.inl (a,r),p) i k = multiplier a i k * pr (flat a r (point p)) i k := by
  simp only [K,rayAt,u,coef,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,neg_neg,
    multiplier,pr,flat]
  push_cast
  cases hi : cut a i <;> cases hk : cut a k <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,map_mul,map_neg,map_one] <;> ring

theorem mult_sum (i k : Letter) :
    (∑ a, multiplier a i k) = if i=k then 7 else -21/20 := by
  by_cases e : i=k
  · subst k; simp [multiplier,Cut]
  have h : (∑ a : Cut, if cut a i = cut a k then (1:ℂ) else 0) = 3 := by
    exact_mod_cast cuts_count i k e
  have v (a : Cut) : multiplier a i k =
      (322/160)*(if cut a i = cut a k then (1:ℂ) else 0) - 162/160 := by
    unfold multiplier; split <;> ring
  simp only [v,sum_sub_distrib,← mul_sum,h,if_neg e,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Cut]

theorem flat_total (p i k j l) :
    (∑ d : Cut × Noise, (sceneWeight (.inl d):ℂ) * (K (.inl d,p) i k * Q (.inl d,p) j l)) =
      if (i=k ∧ j=l) ∨ (i=l ∧ j=k) then
        (if i=k then (20:ℂ)/1448 else -3/1448) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [sceneWeight,flat_K,Q,bobAt,w,mul_assoc,← mul_sum,
    noise_moment _ _ (point_unit _),← sum_mul,mult_sum]
  have hn : (Fintype.card Noise:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  split_ifs <;> field_simp <;> ring

theorem diag_K (x y p i k) : K (.inr (x,y),p) i k =
    if x=i then unitEntry i k else 0 := by
  simp only [K,rayAt,u,coef,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    pr,unitEntry]
  push_cast
  split_ifs <;> simp <;> first | ring1 | (exfalso; subst_vars; simp_all)

theorem diag_Q (x y p j l) : Q (.inr (x,y),p) j l =
    if y=j then unitEntry j l else 0 := by
  simp only [Q,bobAt,w,pr,unitEntry]
  split_ifs <;> simp <;> (exfalso; subst_vars; simp_all)

theorem scene_moment (p : Hex) (i k j l : Letter) :
    (∑ c, (sceneWeight c:ℂ) * (K (c,p) i k * Q (c,p) j l)) = W i j k l := by
  rw [Fintype.sum_sum_type,flat_total,Fintype.sum_prod_type]
  simp only [diag_K,diag_Q,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,
    ite_true,sum_ite_eq]
  simp only [sceneWeight,W,unitEntry]
  split_ifs <;> push_cast <;> first | ring1 | (exfalso; subst_vars; simp_all)

theorem moment (i k j l : Letter) :
    (∑ s, (weight s:ℂ) * (K s i k * Q s j l)) = W i j k l := by
  rw [Fintype.sum_prod_type,sum_comm]
  have h (p : Hex) : (∑ c, (weight (c,p):ℂ) * (K (c,p) i k * Q (c,p) j l)) =
      W i j k l / 6 := by
    rw [← scene_moment p,Finset.sum_div]
    apply sum_congr rfl
    intro c _
    simp only [weight,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have card : Fintype.card Hex = 6 := by simp [Hex,Six.Axis]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,card]
  push_cast
  ring
end Werner.Merge.Lending
