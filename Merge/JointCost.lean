module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! A simultaneous bound for the two possible changes at one site.
The three axes are recorded together. Their deviations sum to zero
and their squared norms are at most 3/2 after normalizing the waves. -/
@[expose] public noncomputable section
namespace Werner.Merge.Lending.JointCost

structure AxisData where
  u : ℝ
  v : ℝ
  h : ℝ
  u_lo : -1 ≤ u
  u_hi : u ≤ 1
  v_lo : -1 ≤ v
  v_hi : v ≤ 1

variable (a b c : AxisData)

def A := 25 + 33 * a.u * a.v
def B := 29 * (a.u + a.v)
def term (t : ℝ) :=
  (A a + B a) * |t + a.h| + (A a - B a) * |t - a.h|

structure Good : Prop where
  su : a.u + b.u + c.u = 0
  sv : a.v + b.v + c.v = 0
  sh : a.h + b.h + c.h = 0
  cu : a.u^2 + b.u^2 + c.u^2 ≤ 3/2
  cv : a.v^2 + b.v^2 + c.v^2 ≤ 3/2

variable {a b c}

theorem Good.rot (g : Good a b c) : Good b c a := by
  rcases g with ⟨_,_,_,_,_⟩
  constructor <;> linarith

theorem Good.swap (g : Good a b c) : Good a c b := by
  rcases g with ⟨_,_,_,_,_⟩
  constructor <;> linarith

theorem edge (g : Good a b c) : 0 ≤ A a + A b := by
  unfold A
  linarith [g.cu,g.cv,sq_nonneg c.u,sq_nonneg c.v,sq_nonneg (a.u+a.v),sq_nonneg (b.u+b.v)]

theorem adjacent (g : Good a b c) :
    0 ≤ A a + A b + A c + B a - B b := by
  unfold A B
  linarith only [g.cu, g.cv, sq_nonneg (a.u + a.v + (b.u + b.v)), sq_nonneg (c.u + c.v),
    sq_nonneg (33 * (a.u+a.v-(b.u+b.v)) + 58)]

theorem spaced (g : Good a b c) :
    0 ≤ 2*A a + A b + A c + B a - B b - B c := by
  have H : a.u + a.v = -(b.u+b.v+(c.u+c.v)) := by linarith only [g.su,g.sv]
  have s := congrArg (fun x : ℝ => x^2) H
  dsimp at s
  unfold A B
  linarith only [g.cu, g.cv, H, s, sq_nonneg (b.u+b.v-(c.u+c.v)),
    mul_nonneg (show 0 ≤ 1+a.u by linarith [a.u_lo]) (show 0 ≤ 1+a.v by linarith [a.v_lo]),
    sq_nonneg (99*(a.u+a.v)+50)]

/-- Sort the two negative deviations by magnitude. The four intervals
for t give nonnegative combinations of the three boundary estimates. -/
theorem ordered (g : Good a b c) {t : ℝ} (ht : 0 ≤ t)
    (bc : b.h ≤ c.h) (hc : c.h ≤ 0) :
    0 ≤ term a t + term b t + term c t := by
  have ha : a.h = -b.h-c.h := by linarith [g.sh]
  have e₁ := edge g
  have e₂ := edge g.swap
  have d₁ := adjacent g
  have d₂ := adjacent g.swap
  have s := spaced g
  have total : 0 ≤ A a + A b + A c := by linarith [edge g.rot]
  unfold term
  rw [abs_of_nonneg (show 0 ≤ t+a.h by linarith),
    abs_of_nonneg (show 0 ≤ t-b.h by linarith),
    abs_of_nonneg (show 0 ≤ t-c.h by linarith)]
  by_cases h : t ≤ -c.h
  · rw [abs_of_nonpos (show t-a.h ≤ 0 by linarith),abs_of_nonpos (show t+b.h ≤ 0 by linarith),
      abs_of_nonpos (show t+c.h ≤ 0 by linarith),ha]
    linarith only [mul_nonneg (show 0 ≤ -b.h-t by linarith) e₁,
      mul_nonneg (show 0 ≤ -c.h-t by linarith) e₂, mul_nonneg ht s]
  by_cases k : t ≤ -b.h
  · rw [abs_of_nonpos (show t-a.h ≤ 0 by linarith),abs_of_nonpos (show t+b.h ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ t+c.h by linarith),ha]
    linarith only [mul_nonneg (show 0 ≤ -b.h-t by linarith) e₁,
      mul_nonneg (show 0 ≤ t+c.h by linarith) d₁,mul_nonneg (neg_nonneg.mpr hc) s]
  rw [abs_of_nonneg (show 0 ≤ t+b.h by linarith),abs_of_nonneg (show 0 ≤ t+c.h by linarith)]
  rcases le_total t a.h with l | l
  · rw [abs_of_nonpos (show t-a.h ≤ 0 by linarith),ha]
    linarith only [mul_nonneg (show 0 ≤ -b.h-c.h-t by linarith) s,
      mul_nonneg (show 0 ≤ t+c.h by linarith) d₁, mul_nonneg (show 0 ≤ t+b.h by linarith) d₂]
  · rw [abs_of_nonneg (show 0 ≤ t-a.h by linarith),ha]
    linarith only [mul_nonneg (show 0 ≤ t+b.h+c.h by linarith) total,
      mul_nonneg (show 0 ≤ -b.h by linarith) d₁,mul_nonneg (neg_nonneg.mpr hc) d₂]

theorem two_neg (g : Good a b c) {t : ℝ} (ht : 0 ≤ t) (hb : b.h ≤ 0) (hc : c.h ≤ 0) :
    0 ≤ term a t + term b t + term c t := by
  rcases le_total b.h c.h with h|h
  · exact ordered g ht h hc
  · linarith only [ordered g.swap ht h hb]

def flip (a : AxisData) : AxisData :=
  ⟨-a.u,-a.v,-a.h,by linarith [a.u_hi],by linarith [a.u_lo],
    by linarith [a.v_hi],by linarith [a.v_lo]⟩

theorem flip_term (a : AxisData) (t : ℝ) : term (flip a) t = term a t := by
  simp only [term,A,B,flip,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem two_pos (g : Good a b c) {t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b.h) (hc : 0 ≤ c.h) :
    0 ≤ term a t + term b t + term c t := by
  have q : Good (flip a) (flip b) (flip c) := by
    rcases g with ⟨_,_,_,_,_⟩
    constructor <;> simp only [flip] <;> linarith
  simpa only [flip_term] using two_neg q ht (neg_nonpos.mpr hb) (neg_nonpos.mpr hc)

theorem bound (g : Good a b c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ term a t + term b t + term c t := by
  rcases le_total a.h 0 with ha|ha <;> rcases le_total b.h 0 with hb|hb <;>
    rcases le_total c.h 0 with hc|hc <;>
    first | exact two_neg g ht hb hc | exact two_pos g ht hb hc |
      linarith only [two_neg g.rot ht hc ha] | linarith only [two_pos g.rot ht hc ha] |
      linarith only [two_neg g.rot.rot ht ha hb] | linarith only [two_pos g.rot.rot ht ha hb]

end Werner.Merge.Lending.JointCost
