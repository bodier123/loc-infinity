module

public import Merge.Hexagon
public import Merge.Charges

@[expose] public section
/-! Flat rays and seven cuts.  At a flat input the two Alice rays
are antipodal in phase. On the extra diagonal atoms they coincide. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending

abbrev Cut := Fin 7
abbrev Scene := (Cut × Six.Noise) ⊕ (Letter × Letter)
abbrev SiteSeed := Scene × Hex
abbrev Vec := Letter → ℂ

def cut (a : Cut) (i : Letter) : Bool :=
  decide (((a.val+1)%2 * (i.val%2) + (a.val+1)/2%2 * (i.val/2%2) +
     (a.val+1)/4 * (i.val/4)) % 2 = 0)

theorem cuts_count : ∀ i j : Letter, i ≠ j →
    (∑ a : Cut, if cut a i = cut a j then (1:ℕ) else 0) = 3 := by
  decide +kernel

def flat (a : Cut) (r : Six.Noise) (z : ℂ) (i : Letter) : ℂ :=
  Six.ph (r i) * ((1+Complex.I)/4) * (if cut a i then 1 else z)

def w : Scene → ℂ → Vec
  | .inl (a,r),z => flat a r z
  | .inr (_,j),_ => fun i => unitEntry i j

def u : Scene → ℂ → Vec
  | .inl (a,r),z => flat a r (-z)
  | .inr (j,_),_ => fun i => unitEntry i j

def rayAt (s : SiteSeed) (b : Bool) : Vec := u s.1 (if b then -point s.2 else point s.2)
def bobAt (s : SiteSeed) : Vec := w s.1 (point s.2)
def pr (v : Vec) (i j : Letter) : ℂ := v i * conj (v j)
def K (s : SiteSeed) (i j : Letter) : ℂ :=
  ∑ b : Bool, (coef b:ℂ) * pr (rayAt s b) i j
def Q (s : SiteSeed) := pr (bobAt s)

theorem flat_diag (a r) (z : ℂ) (hz : ‖z‖ = 1) (i : Letter) :
    pr (flat a r z) i i = 1/8 := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  have e : (1+Complex.I)/4 * conj ((1+Complex.I)/4) = 1/8 := by
    rw [map_div₀,map_ofNat,map_add,map_one,Complex.conj_I]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  unfold pr flat
  rw [map_mul,map_mul,mul_mul_mul_comm,mul_mul_mul_comm (Six.ph _),Six.ph_unit,e]
  split <;> simp [h]

theorem pure_u (c : Scene) (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, pr (u c z) i i = 1 := by
  rcases c with ⟨a,r⟩|⟨a,b⟩
  · simp only [u,flat_diag _ _ _ (by simpa using hz : ‖-z‖=1),sum_const,card_univ,nsmul_eq_mul]
    norm_num [Letter]
  · simp [u,pr,unitEntry,ite_mul]

theorem pure_w (c : Scene) (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, pr (w c z) i i = 1 := by
  rcases c with ⟨a,r⟩|⟨a,b⟩
  · simp only [w,flat_diag _ _ _ hz,sum_const,card_univ,nsmul_eq_mul]
    norm_num [Letter]
  · simp [w,pr,unitEntry,ite_mul]

theorem K_unit (s : SiteSeed) : ∑ i, K s i i = 1 := by
  unfold K rayAt
  rw [sum_comm,Fintype.sum_bool]
  simp only [← mul_sum,ite_true,Bool.false_eq_true,ite_false,
    pure_u _ _ (point_unit _),pure_u _ _ (by simp [point_unit] : ‖-point s.2‖=1)]
  norm_num [coef]

theorem Q_unit (s : SiteSeed) : ∑ i, Q s i i = 1 := pure_w _ _ (point_unit _)

theorem K_star (s : SiteSeed) (i j : Letter) : conj (K s i j) = K s j i := by
  simp only [K,pr,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

def sceneWeight : Scene → ℝ
  | .inl _ => 160/(181*7*Fintype.card Six.Noise)
  | .inr (i,j) => if i=j then 0 else 3/1448
def weight (s : SiteSeed) := sceneWeight s.1/6

theorem scene_nn (c : Scene) : 0 ≤ sceneWeight c := by
  rcases c with l|⟨i,j⟩
  · unfold sceneWeight; positivity
  · simp only [sceneWeight]; split <;> norm_num

theorem weight_nn (s : SiteSeed) : 0 ≤ weight s := div_nonneg (scene_nn _) (by norm_num)

theorem scene_sum : ∑ c, sceneWeight c = 1 := by
  have r (i j : Letter) : sceneWeight (.inr (i,j)) =
      3/1448 - (if i=j then 3/1448 else 0) := by simp only [sceneWeight]; split <;> ring
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [r]
  simp only [r,sceneWeight,sum_const,sum_sub_distrib,card_univ,nsmul_eq_mul,sum_ite_eq,
    mem_univ,ite_true]
  have hn : (Fintype.card Six.Noise:ℝ) ≠ 0 := by positivity
  norm_num [Cut,Letter]

theorem weight_sum : ∑ s, weight s = 1 := by
  rw [Fintype.sum_prod_type]
  have card : Fintype.card Hex = 6 := by simp [Hex,Six.Axis]
  simp only [weight,sum_const,card_univ,card,nsmul_eq_mul,← mul_sum,← sum_div,scene_sum]
  norm_num

end Werner.Merge.Lending
