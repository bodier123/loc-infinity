module

public import Solution.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A comparison uniform in the incoming error

The two grids have different jobs. The fixed one bounds the reference
absolute mass away from zero. The second one makes exceptional triples
arbitrarily scarce without changing that lower bound.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Triad

def exceptions (r : ℝ) (x y h : Tri) :=
  ∑ j, (small r (x j) + small r (y j) + small r (h j))

theorem exceptions_nn (r : ℝ) (x y h : Tri) : 0 ≤ exceptions r x y h :=
  sum_nonneg fun _ _ => add_nonneg (add_nonneg (small_nn _ _) (small_nn _ _)) (small_nn _ _)

private theorem regular_or {r : ℝ} {x y h : Tri} :
    Regular r x y h ∨ 1 ≤ exceptions r x y h := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have k (j) : small r (x j) + small r (y j) + small r (h j) < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun i => small r (x i) + small r (y i) + small r (h i))
      (fun _ _ => add_nonneg (add_nonneg (small_nn _ _) (small_nn _ _)) (small_nn _ _))
      (mem_univ j)) (lt_of_not_ge hn)
  have a (j) : r ≤ |x j| ∧ r ≤ |y j| ∧ r ≤ |h j| := by
    have p := k j
    unfold small at p
    split_ifs at p <;> first | norm_num at p; done | exact ⟨le_of_not_gt (by assumption),
      le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩
  exact ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2⟩

private theorem base {r : ℝ} (hr : 0 ≤ r) (x y h : Tri) :
    r^3 * (1 - exceptions r x y h) ≤ mass x y h := by
  rcases regular_or (r:=r) (x:=x) (y:=y) (h:=h) with p|p
  · exact (mul_le_of_le_one_right (by positivity : 0 ≤ r^3)
      (sub_le_self _ (exceptions_nn _ _ _ _))).trans (mass_lower hr p)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr p)).trans
      (mass_nn _ _ _)

private theorem step {x y h : Tri} {t b r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hr : t ≤ r) (hs : 60*t ≤ r^3)
    (hx : Bound x) (hy : Bound y) (hh : Bound h) :
    result t b x y h - (1+t)^2 * bill b x y h ≤
      15*b*t + 30*t * exceptions r x y h := by
  rcases regular_or (r:=r) (x:=x) (y:=y) (h:=h) with p|p
  · linarith only [fine ht ht' hb hb' hx hy hh hr hs p,
      mul_nonneg ht (exceptions_nn r x y h)]
  · linarith only [coarse ht ht' hb hb' hx hy hh,
      mul_le_mul_of_nonneg_left p ht, mul_nonneg hb ht,
      sum_nonneg (s:=univ) (fun i _ => loss_nn x y h i)]

variable {m : ℕ}

abbrev Phases := Fin 3 → ℂ

def UnitPhases (u : Phases) := ∀ i, ‖u i‖ = 1

def triple (x : ℂ → ℝ) (u : Phases) (z : ℂ) : Tri := fun j => x (z * u j)

theorem Shape.bound {x} {u} {z : ℂ} (hx : Shape x) (hu : UnitPhases u) (hz : ‖z‖ = 1) :
    Bound (triple x u z) := fun j => hx.le (by rw [norm_mul,hz,hu j,one_mul])

def errors (r : ℝ) (x y h : ℂ → ℝ) (u : Phases) (z : ℂ) :=
  exceptions r (triple x u z) (triple y u z) (triple h u z)

def reserve (x y h : ℂ → ℝ) (u : Phases) (z : ℂ) :=
  mass (triple x u z) (triple y u z) (triple h u z)

def change (t a b : ℝ) (x y h : ℂ → ℝ) (u : Phases) (z : ℂ) :=
  result t b (triple x u z) (triple y u z) (triple h u z)
    - (1+t)^2 * bill a (triple x u z) (triple y u z) (triple h u z)

theorem scarce {x y h : ℂ → ℝ} {u : Phases}
    (hx : Shape x) (hy : Shape y) (hh : Shape h) (hu : UnitPhases u)
    (m : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    (∑ i : Fin m, errors (cut m) x y h u (node i.val * w)) ≤ 36 := by
  unfold errors exceptions triple
  rw [sum_comm]
  simp only [mul_assoc, sum_add_distrib]
  have sm {f} (hf : Shape f) :
      (∑ j, ∑ i : Fin m, small (cut m) (f (node i.val * (w * u j)))) ≤ 12 := by
    have d := sum_le_sum (s:=univ) (fun j _ =>
      small_sum hf m (w * u j) (by rw [norm_mul,hw,hu j,one_mul]))
    norm_num at d
    exact d
  linarith only [sm hx,sm hy,sm hh]

/-- The scale of the lower bound stays fixed as m increases. -/
def floorMass := 36 * (cut 72)^3

theorem floor_pos : 0 < floorMass :=
  mul_pos (by norm_num) (pow_pos (cut_pos _) _)

private theorem reserve_lower {x y h : ℂ → ℝ} {u : Phases}
    (hx : Shape x) (hy : Shape y) (hh : Shape h) (hu : UnitPhases u)
    {w : ℂ} (hw : ‖w‖ = 1) :
    floorMass ≤ ∑ i : Fin 72, reserve x y h u (node i.val * w) := by
  have p := sum_le_sum (s:=univ) (fun (i : Fin 72) _ =>
    base (cut_pos 72).le (triple x u (node i.val * w)) (triple y u (node i.val * w))
      (triple h u (node i.val * w)))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at p
  apply le_trans _ p
  change floorMass ≤ cut 72 ^ 3 * ((↑(72:ℕ):ℝ)*1 -
    ∑ i : Fin 72, errors (cut 72) x y h u (node i.val * w))
  unfold floorMass
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (scarce hx hy hh hu 72 hw) (pow_pos (cut_pos 72) 3).le]

private theorem change_upper {x y h : ℂ → ℝ} {u : Phases}
    (hx : Shape x) (hy : Shape y) (hh : Shape h) (hu : UnitPhases u)
    {w : ℂ} (hw : ‖w‖ = 1) {t b : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hr : t ≤ cut m) (hs : 60*t ≤ (cut m)^3) (hm : 36 ≤ m*b) :
    (∑ i : Fin m, change t b b x y h u (node i.val * w)) ≤ 45*b*t*m := by
  have p (i : Fin m) : change t b b x y h u (node i.val * w) ≤
      15*b*t + 30*t * errors (cut m) x y h u (node i.val * w) := by
    have hz : ‖node i.val * w‖ = 1 := by rw [norm_mul,node_unit,hw,one_mul]
    exact step ht ht' hb hb' hr hs (hx.bound hu hz) (hy.bound hu hz) (hh.bound hu hz)
  apply (sum_le_sum (fun i _ => p i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ((scarce hx hy hh hu m hw).trans hm) ht]

def rate := 3240 / floorMass

theorem rate_pos : 0 < rate := div_pos (by norm_num) floor_pos

def grid (i : Fin 72) (k : Fin m) := node i.val * node k.val

theorem grid_unit (i : Fin 72) (k : Fin m) : ‖grid i k‖ = 1 := by
  rw [grid,norm_mul,node_unit,node_unit,one_mul]

structure Move (m : ℕ) (t a b : ℝ) : Prop where
  pos : 0 ≤ t
  cap : t ≤ 1
  low : 0 ≤ b
  high : b ≤ 1/2
  small : t ≤ cut m
  cube : 60*t ≤ (cut m)^3
  many : 36 ≤ m*b
  grow : rate*b*t ≤ b-a

private theorem normalized {x y h : ℂ → ℝ} {u : Phases}
    (hx : Shape x) (hy : Shape y) (hh : Shape h) (hu : UnitPhases u)
    {t a b : ℝ} (p : Move m t a b) :
    (∑ i, ∑ k : Fin m, change t a b x y h u (grid i k)) ≤ 0 := by
  have upper : (∑ i, ∑ k : Fin m, change t b b x y h u (grid i k)) ≤ 3240*b*t*m := by
    have v (i : Fin 72) :
        (∑ k : Fin m, change t b b x y h u (grid i k)) ≤ 45*b*t*m := by
      unfold grid
      simp_rw [mul_comm (node i.val)]
      exact change_upper hx hy hh hu (node_unit _) p.pos p.cap p.low p.high p.small p.cube p.many
    apply (sum_le_sum (fun i _ => v i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  have lower : m * floorMass ≤ ∑ i, ∑ k : Fin m, reserve x y h u (grid i k) := by
    rw [sum_comm]
    simpa only [grid,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun (k : Fin m) _ => reserve_lower hx hy hh hu (node_unit k.val))
  have e (z : ℂ) : change t a b x y h u z =
      change t b b x y h u z - (1+t)^2 * (b-a) * reserve x y h u z := by
    unfold change reserve
    rw [bill_change _ _ _ a b]
    ring
  simp only [e,sum_sub_distrib,← mul_sum]
  have nn := mul_nonneg (mul_nonneg rate_pos.le p.low) p.pos
  have hh' : rate*b*t ≤ (1+t)^2 * (b-a) := by
    have ht : 1 ≤ (1+t)^2 := by nlinarith [p.pos]
    exact p.grow.trans (le_mul_of_one_le_left (nn.trans p.grow) ht)
  have cost := mul_le_mul hh' lower (mul_nonneg (Nat.cast_nonneg _) floor_pos.le)
    (nn.trans hh')
  have eq : rate*b*t*(m*floorMass) = 3240*b*t*m := by
    unfold rate
    have hz := floor_pos.ne'
    field_simp
  rw [eq] at cost
  exact sub_nonpos.mpr (upper.trans cost)

private theorem scale_tri (s : ℝ) {x y : ℂ → ℝ} (u : Phases) (hu : UnitPhases u)
    {z : ℂ} (hz : ‖z‖ = 1) (e : ∀ v : ℂ, ‖v‖ = 1 → x v = s * y v) :
    triple x u z = fun j => s * triple y u z j := by
  funext j
  exact e _ (by rw [norm_mul,hz,hu,one_mul])

private theorem scale_change {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {x y h X Y H : ℂ → ℝ} {u : Phases} (hu : UnitPhases u)
    (ex : ∀ z : ℂ, ‖z‖ = 1 → x z = s * X z)
    (ey : ∀ z : ℂ, ‖z‖ = 1 → y z = v * Y z)
    (eh : ∀ z : ℂ, ‖z‖ = 1 → h z = w * H z)
    {z : ℂ} (hz : ‖z‖ = 1) (t a b : ℝ) :
    change t a b x y h u z = s*v*w * change t a b X Y H u z := by
  have mid' (c : ℝ) (f : Tri) (i : Fin 3) :
      mid (fun j => c*f j) i = c * mid f i := by unfold mid; ring
  have mag' (c : ℝ) (hc : 0 ≤ c) (f : Tri) (i : Fin 3) :
      mag (fun j => c*f j) i = c * mag f i := by
    simp only [mag,abs_mul,abs_of_nonneg hc,mid']
  have move' (c : ℝ) (f : Tri) (i : Fin 3) :
      move t (fun j => c*f j) i = c * move t f i := by unfold move; rw [mid']; ring
  unfold change result bill
  rw [scale_tri s u hu hz ex,scale_tri v u hu hz ey,scale_tri w u hu hz eh]
  simp only [mul_sub,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [after,before,fee,move',mid',mag' _ hs,mag' _ hv,abs_mul,abs_of_nonneg hs,
    abs_of_nonneg hv,abs_of_nonneg hw]
  ring

theorem comparison {x y h : ℂ → ℝ} {u : Phases}
    (hx : Line x) (hy : Line y) (hh : Line h) (hu : UnitPhases u)
    {t a b : ℝ} (p : Move m t a b) :
    (∑ i, ∑ k : Fin m, change t a b x y h u (grid i k)) ≤ 0 := by
  obtain ⟨s,hs,X,hX,ex⟩ := hx.normalize
  obtain ⟨v,hv,Y,hY,ey⟩ := hy.normalize
  obtain ⟨w,hw,H,hH,eh⟩ := hh.normalize
  simp_rw [fun (i : Fin 72) (k : Fin m) =>
    scale_change hs hv hw hu ex ey eh (grid_unit i k) t a b]
  simp only [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (normalized hX hY hH hu p)

end Werner.Triad
