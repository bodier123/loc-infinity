module

public import Merge.TwelfthRoots

@[expose] public section
/-! The two coordinates of the probe and their moments under the
entire prior, including the extra diagonal atoms. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe

def active (s : SiteSeed) : ℝ := match s.1 with
  | .inl _ => 1
  | .inr _ => 0
def gain (s : SiteSeed) : ℝ := match s.1 with
  | .inl (a,_) => if cut a 1 = cut a 0 then 1 else -81/80
  | .inr _ => 0
def phase (s : SiteSeed) : ℂ := 8 * Q s 1 0

theorem phase_zero (x y p) : phase (.inr (x,y),p) = 0 := by
  rw [phase,diag_Q]
  simp [unitEntry]

theorem phase_flat (a r p) : phase (.inl (a,r),p) =
    Six.ph (r 1) * conj (Six.ph (r 0)) * (if cut a 1 then 1 else point p) := by
  have b : cut a 0 = true := by revert a; decide
  have e : (1+Complex.I)/4 * conj ((1+Complex.I)/4) = 1/8 := by
    rw [map_div₀,map_ofNat,map_add,map_one,Complex.conj_I]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  simp only [phase,Q,bobAt,w,pr,flat,b,ite_true,mul_one]
  rw [mul_right_comm (Six.ph _ * _),map_mul,mul_mul_mul_comm (Six.ph _),e]
  ring

theorem phase_K (s : SiteSeed) : K s 1 0 = (1/8) * ((gain s:ℂ) * phase s) := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [flat_K,multiplier]
    simp only [phase,Q,bobAt,w,gain]
    split <;> push_cast <;> ring
  · rw [diag_K,phase_zero]; simp [unitEntry]

theorem phase_Q (s : SiteSeed) : Q s 1 0 = (1/8) * phase s := by unfold phase; ring

theorem ph4 (i : Fin 4) : Six.ph i ^ 4 = 1 := by
  have e : Complex.I ^ 2 = -1 := by rw [sq,Complex.I_mul_I]
  have u : Complex.I ^ 4 = 1 := by rw [show 4=2*2 by rfl,pow_mul,e]; norm_num
  unfold Six.ph
  split_ifs <;> first | exact u | rw [Even.neg_pow (by decide : Even 4),u] | norm_num

theorem p4 (p : Hex) : point p ^ 4 = Six.third p.1 := by
  unfold point Six.angle
  split <;> (try rw [Even.neg_pow (by decide : Even 4)]) <;> rw [show 4=3+1 by rfl,pow_succ,cube,one_mul]

theorem phase_four (a r p) : phase (.inl (a,r),p) ^ 4 =
    if cut a 1 = cut a 0 then 1 else Six.third p.1 := by
  have b : cut a 0 = true := by revert a; decide
  rw [phase_flat,b,mul_pow,mul_pow,← map_pow,ph4,ph4,map_one,one_mul,one_mul]
  split <;> simp [p4]

theorem phase_root (s : SiteSeed) (h : active s ≠ 0) : phase s ^ 12 = 1 := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [show 12=4*3 by rfl,pow_mul,phase_four]; split <;> simp [cube]
  · exact False.elim (h rfl)

theorem diag_A (s : SiteSeed) (h : active s ≠ 0) (i : Letter) : K s i i = 1/8 := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [flat_K,multiplier,if_pos rfl,one_mul]
    exact flat_diag _ _ _ (point_unit _) _
  · exact False.elim (h rfl)

theorem diag_B (s : SiteSeed) (h : active s ≠ 0) (i : Letter) : Q s i i = 1/8 := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · exact flat_diag _ _ _ (point_unit _) _
  · exact False.elim (h rfl)

def avgC (f : SiteSeed → ℂ) := ∑ s, (weight s:ℂ)*f s

theorem by_cut (f : SiteSeed → ℂ)
    (zero : ∀ x y p, f (.inr (x,y),p) = 0)
    (s : Cut → ℂ)
    (hs : ∀ a r, (∑ p, f (.inl (a,r),p)) = 6*s a) :
    avgC f = (160/181) * ((∑ a, s a)/7) := by
  rw [avgC,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type (fun d : Letter × Letter => ∑ p, (weight (.inr d,p):ℂ)*f (.inr d,p))]
  simp only [zero,mul_zero,sum_const_zero,add_zero,weight,sceneWeight,← mul_sum,hs,
    sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card Six.Noise:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

theorem avg_active : avgC (fun s => (active s:ℂ)) = 160/181 := by
  rw [by_cut _ (by intros; simp [active]) (fun _ => 1) (by intros; simp [active,Hex,Six.Axis])]
  norm_num [Cut]

theorem avg_gain : avgC (fun s => (gain s:ℂ)^2) = (160/181)*(1623/1600) := by
  let f (a : Cut) : ℂ := if cut a 1 = cut a 0 then 1 else (-81/80)^2
  have h (a : Cut) (r : Six.Noise) : (∑ p : Hex, (gain (.inl (a,r),p):ℂ)^2) = 6*f a := by
    simp only [gain,sum_const,card_univ,nsmul_eq_mul,f]; split <;> norm_num [Hex,Six.Axis]
  rw [by_cut _ (by intros; norm_num [gain]) f h]
  norm_num [f,cut,Cut,Fin.sum_univ_succ]

theorem avg_four (b : Bool) :
    avgC (fun s => (if b then (gain s:ℂ)^2 else 1) * phase s ^ 4) = (160/181)*(3/7) := by
  let f (a : Cut) : ℂ := if cut a 1 = cut a 0 then 1 else 0
  have h (a : Cut) (r : Six.Noise) :
      (∑ p : Hex, (if b then (gain (.inl (a,r),p):ℂ)^2 else 1) *
        phase (.inl (a,r),p)^4) = 6*f a := by
    simp only [phase_four,gain,f]
    by_cases e : cut a 1 = cut a 0
    · simp [e,Hex,Six.Axis]
    · rw [Fintype.sum_prod_type]
      simp only [e,ite_false,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Six.third_sum,mul_zero]
  rw [by_cut _ (by intros; simp [phase_zero]) f h]
  have sum : (∑ a, f a) = 3 := by unfold f; exact_mod_cast cuts_count 1 0 (by decide)
  rw [sum]
end Werner.Merge.Lending.Probe
