import Std

/-!
Integer reflection for pp. 13 and 17. The three rows encode
(p, e, p-δ+e) with a common denominator. The analytic file checks this
interpretation over the reals. No floating point or native evaluator is needed.
-/
namespace Werner

structure Row where
  ell : Nat
  u : Nat
  v : Nat
  c : Nat
  scale : Nat

def early : Row := ⟨500, 186396755394131639585430280000000, 13023047821010757702543,
  171119135497765771015923397702543, 325576195525268942563575000000000⟩
def middle : Row := ⟨100, 335570383202512501177560000000, 23603602213432782261,
  307880485433722894486712782261, 590090055335819556525000000000⟩
def late : Row := ⟨22, 45476051581876515480000000, 3291675843637629,
  41614515246272238403637629, 82291896090940725000000000⟩

def row (i : Nat) : Row := if i ≤ 190 then early else if i ≤ 210 then middle else late

/-- Numerator and positive denominator, deliberately left unreduced. -/
structure Fr where
  num : Nat
  den : Nat

def start : Fr := ⟨0,1⟩

def step (r : Row) (x : Fr) : Fr :=
  ⟨r.u * x.num + r.v * x.den, r.c * x.den⟩

def ratio : Nat → Fr
  | 0 => start
  | n+1 => step (row (n+1)) (ratio n)

/-- Sufficient block counts. Zero means this particular row was not tabulated. -/
def copies (n : Nat) : Nat :=
  match n with
  | 2 => 4192739794 | 3 => 4011131142 | 8 => 3185451603 | 16 => 2136405656
  | 25 => 1306618030 | 32 => 866944550 | 64 => 105507542 | 100 => 7556638
  | 128 => 882162 | 160 => 71446 | 200 => 2901 | 230 => 239 | _ => 0

def test (i : Nat) (r : Row) (x : Fr) : Bool :=
  let b := r.u * x.num + r.v * x.den
  let den := r.c * x.den
  let a := r.c * x.num
  decide (0 < r.c) && decide (a < b) && decide (3 * b < den) &&
    decide ((1+r.ell) * b ≤ den + r.ell * a) &&
    decide ((i+1)*a ≤ i*b) && decide (3 * copies (i+1) * b < (i+1)*den)

/-- Run forward to keep the kernel's computation linear in the number of rows. -/
def checkFrom : Nat → Nat → Fr → Bool
  | 0, _, _ => true
  | n+1, i, x =>
    let r := row (i+1)
    test i r x && checkFrom n (i+1) (step r x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : checkFrom 230 0 start = true := by decide +kernel

theorem checkFrom_at {m i : Nat} (hc : checkFrom m i (ratio i) = true)
    (j : Nat) (lo : i ≤ j) (hi : j < i + m) :
    test j (row (j+1)) (ratio j) = true := by
  induction m generalizing i with
  | zero => omega
  | succ n ih =>
    rw [checkFrom, Bool.and_eq_true] at hc
    by_cases h : i = j
    · subst j; exact hc.1
    · exact ih (i := i+1) hc.2 (by omega) (by omega)

theorem checked {i : Nat} (hi : i < 230) :
    test i (row (i+1)) (ratio i) = true :=
  checkFrom_at (i := 0) (m := 230) certificate i (Nat.zero_le i) hi

end Werner
