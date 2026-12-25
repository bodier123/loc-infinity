module

public import Dichotomy.Interval
/-! A direct central limit calculation at zero by replacement with reflected increments. -/
@[expose] public noncomputable section
open Filter Topology Real
namespace Dichotomy.Law
variable (L : Law)

def cube (x : ℝ) := (max x 0)^3
def poly (x y : ℝ) := cube x + 3 * (max x 0)^2 * y + 3 * max x 0 * y^2

private theorem rem (x y : ℝ) : |cube (x+y) - poly x y| ≤ |y|^3 := by
  have bound : |y^3| ≤ |y|^3 := (abs_pow y 3).le
  unfold poly cube
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 (x+y) with hz|hz
  · rw [max_eq_left hx, max_eq_left hz]
    convert bound using 2; ring
  · rw [max_eq_left hx,max_eq_right hz,abs_of_nonpos (by linarith : y ≤ 0)]
    have h₁ : y^3 ≤ (x+y)^3 := by
      have h : (-(x+y))^3 ≤ (-y)^3 := by gcongr <;> linarith
      linarith
    have h₂ : (x+y)^3 ≤ 0 := by linarith [pow_nonneg (by linarith : 0 ≤ -(x+y)) 3]
    rw [abs_le]; constructor <;> linarith
  · rw [max_eq_right hx,max_eq_left hz,abs_of_nonneg (by linarith : 0 ≤ y)]
    simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
      add_zero,sub_zero,abs_of_nonneg (pow_nonneg hz 3)]
    gcongr
    linarith
  · rw [max_eq_right hx,max_eq_right hz]
    simp

theorem Eerr {f g : ℝ → ℝ} {r : ℝ} (h : ∀ y, |y| ≤ L.K → |f y - g y| ≤ r) :
    |L.E f - L.E g| ≤ r := by
  have a := L.Emo (f:=f) (g:=fun y => g y+r) fun y hy => by dsimp; linarith [(abs_le.mp (h y hy)).2]
  have b := L.Emo (f:=g) (g:=fun y => f y+r) fun y hy => by dsimp; linarith [(abs_le.mp (h y hy)).1]
  simp only [Eadd,Ec] at a b
  rw [abs_le]; constructor <;> linarith

theorem Werr (n : ℕ) {f g : ℝ → ℝ} {r : ℝ} (h : ∀ x, |f x - g x| ≤ r) :
    |L.W n f - L.W n g| ≤ r := by
  have a := L.Wmo n (f:=f) (g:=fun y => g y+r) fun y => by dsimp; linarith [(abs_le.mp (h y)).2]
  have b := L.Wmo n (f:=g) (g:=fun y => f y+r) fun y => by dsimp; linarith [(abs_le.mp (h y)).1]
  simp only [Wadd,Wc] at a b
  rw [abs_le]; constructor <;> linarith

private theorem replaceOne (a : ℝ) :
    |L.E (fun y => cube (a+y)) - L.E (fun y => cube (a-y))| ≤ 2*L.K^3 := by
  have h1 : |L.E (fun y => cube (a+y)) - L.E (fun y => poly a y)| ≤ L.K^3 :=
    L.Eerr fun y hy => (rem a y).trans (by gcongr)
  have h2 : |L.E (fun y => cube (a-y)) - L.E (fun y => poly a (-y))| ≤ L.K^3 := by
    apply L.Eerr
    intro y hy
    rw [sub_eq_add_neg]
    exact (rem a (-y)).trans (by rw [abs_neg]; gcongr)
  have same : L.E (fun y => poly a y) = L.E (fun y => poly a (-y)) := by
    unfold poly
    have eq (r : ℝ) : L.E (fun x => r*x) = 0 := by
      rw [L.Emul r (fun x => x), Ey, mul_zero]
    simp only [neg_sq,mul_neg,Eadd,eq]
    have eq' (r : ℝ) : L.E (fun x => -(r*x)) = 0 := by
      simp only [← neg_mul,eq]
    rw [eq']
  rw [same] at h1
  rw [abs_le] at *
  constructor <;> linarith

theorem reflection (n : ℕ) (a : ℝ) :
    |L.W n (fun x => cube (a+x)) - L.W n (fun x => cube (a-x))| ≤ 2*n*L.K^3 := by
  induction n generalizing a with
  | zero => simp [W]
  | succ n ih =>
    let mid := L.E fun y => L.W n fun x => cube (a-x+y)
    have h : |L.W (n+1) (fun x => cube (a+x)) - mid| ≤ 2*n*L.K^3 := by
      rw [W]
      apply L.Eerr
      intro y _
      simp only [show ∀ x : ℝ, a+(x+y)=a+y+x from fun x => by ring,
        show ∀ x : ℝ, a-x+y=a+y-x from fun x => by ring]
      exact ih _
    have j : |mid - L.W (n+1) (fun x => cube (a-x))| ≤ 2*L.K^3 := by
      unfold mid
      rw [L.swap n (fun x y => cube (a-x+y)),Wnext]
      apply L.Werr
      intro x
      simp only [← sub_sub]
      exact L.replaceOne _
    rw [abs_le] at h j ⊢
    rw [Nat.cast_succ]
    constructor <;> linarith

end Dichotomy.Law
