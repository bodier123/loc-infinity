module

public import Std

/-!
Integer reflection for pp. 13 and 17. The five rows encode
(p, e, p-δ+e) with a common denominator. The analytic file checks this
interpretation over the reals. No floating point or native evaluator is needed.
-/
@[expose] public section

namespace Werner

structure Row where
  ell : Nat
  u : Nat
  v : Nat
  c : Nat
  scale : Nat

def firstPhase : Row := ⟨5000, 184678443858706439494196676030280000000,
  12883308529024791353332113543, 169564755157011035119196090585972113543,
  322082713225619783833302838575000000000⟩
def early : Row := ⟨500, 186396755394131639585430280000000, 13023047821010757702543,
  171119135497765771015923397702543, 325576195525268942563575000000000⟩
def middle : Row := ⟨100, 335570383202512501177560000000, 23603602213432782261,
  307880485433722894486712782261, 590090055335819556525000000000⟩
def penultimate : Row := ⟨40, 1483192555431251281560000000, 105621707617538301,
  1359285439066182025697538301, 2640542690438457525000000000⟩
def late : Row := ⟨22, 45476051581876515480000000, 3291675843637629,
  41614515246272238403637629, 82291896090940725000000000⟩

def row (i : Nat) : Row :=
  if i ≤ 174 then firstPhase else if i ≤ 200 then early else
  if i ≤ 218 then middle else if i ≤ 226 then penultimate else late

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
  | 2 => 4200016404 | 3 => 4018385665 | 8 => 3192468401 | 16 => 2142662575
  | 25 => 1311672656 | 32 => 870994907 | 64 => 106435189 | 100 => 7660285
  | 128 => 897677 | 160 => 73020 | 200 => 2989 | 230 => 254 | 231 => 233 | _ => 0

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
theorem certificate : checkFrom 231 0 start = true := by decide +kernel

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

theorem checked {i : Nat} (hi : i < 231) :
    test i (row (i+1)) (ratio i) = true :=
  checkFrom_at (i := 0) (m := 231) certificate i (Nat.zero_le i) hi

end Werner
