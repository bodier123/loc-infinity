"""Exact checks of the phase prior, dodecagon prices and atom bounds.

Pairs (a,b) mean a + b sqrt(3). The signs, moments and threshold use no
floating point. Lean proves the matrix realization and the all-length result.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions to run this check.")


class Q3(tuple):
    def __new__(cls, a, b=0):
        return tuple.__new__(cls, (F(a), F(b)))

    def __add__(self, other):
        c, d = other if isinstance(other, Q3) else (other, 0)
        return Q3(self[0] + c, self[1] + d)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self[0], -self[1])

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        a, b = self
        c, d = other if isinstance(other, Q3) else (other, 0)
        return Q3(a*c + 3*b*d, a*d + b*c)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        return prod([self]*exponent, start=Q3(1))

    def __truediv__(self, other):
        c, d = other if isinstance(other, Q3) else (F(other), F(0))
        norm = c*c - 3*d*d
        return self * Q3(c/norm, -d/norm)

    def negative(self):
        a, b = self
        if a < 0:
            return b <= 0 or a*a > 3*b*b
        return b < 0 and a*a < 3*b*b

    def __abs__(self):
        return -self if self.negative() else self


# cos(k pi/6) for k=0,...,11. The projector uses relative phase 2 pi/3.
root = Q3(0, 1)
half = Q3(F(1, 2))
cos = [Q3(1), root/2, half, Q3(0), -half, -root/2]
cos += [-c for c in cos]
# Keep the two coordinates of Q(1,0) and all diagonal entries as a
# separate check on the positive replacement. Any other off-diagonal
# entry has an independent spectator phase of mean zero.
sin = [cos[(k-3) % 12] for k in range(12)]
moments = [[Q3(0) for _ in range(10)] for _ in range(2)]
mass = defaultdict(lambda: Q3(0))
total = F(0)
# The other six independent quarter phases disappear from both tests.
for a, r0, r1, j in product(range(1, 8), range(4), range(4), range(6)):
    cut = (a & 1).bit_count() % 2
    c = cos[(3*(r1-r0) + 2*j*cut - 4) % 12]
    # Evaluate K=(161 P_flip - P_same)/160 before combining atoms.
    q = (161*(1 + (-1)**cut*c) - (1+c)) / (160*8)
    prob = F(160, 181*7*4**2*6)
    adjusted = (1 - 3*c/20)/8
    assert not adjusted.negative() and not (1-adjusted).negative()
    k = (3*(r1-r0) + 2*j*cut) % 12
    for row, value in zip(moments, [q, adjusted]):
        # All eight diagonal entries have the same value.
        row[0] += prob*value/8
        row[8] += prob*value*cos[k]/8
        row[9] += prob*value*sin[k]/8
    mass[1-c] += prob*q
    total += prob

for row in moments:
    row[1:8] = [row[0]]*7

for i, j, _ in product(range(8), range(8), range(6)):
    prob = F(3*(i != j), 1448*6)
    for row in moments:
        row[j] += prob*F(i in (0, 1), 2)
    mass[Q3(1)] += prob*F(i in (0, 1), 2)
    total += prob

assert moments[0] == moments[1] == [
    Q3(F(43, 2896)), Q3(F(43, 2896)), *[Q3(F(23, 1448))]*6, -3*cos[4]/2896, -3*sin[4]/2896
]
print("The adjusted response lies in [0,1]. Both give Bob's subnormalized state (23 I - 3 P)/1448.")
assert total == 1 and sum(mass.values()) == Q3(F(1, 8))
counts = {x: w*15204 for x, w in mass.items()}
assert counts == {Q3(0): Q3(-1), Q3(2): Q3(161), Q3(1): Q3(F(761, 2)),
                  half: Q3(349), 3*half: Q3(331), 1-root/2: 340+9*root,
                  1+root/2: 340-9*root}
print("Full prior, seven bins. Counts in units of 1/15204, pairs mean a + b sqrt(3).")
for x, w in counts.items():
    print("  (%s, %s) -> (%s, %s)" % (*x, *w))

A = sum(w*x for x, w in counts.items())
B = sum(w for x, w in counts.items() if x != Q3(0))
C = sum(w/x for x, w in counts.items() if x != Q3(0))
assert (A, B, C) == (Q3(F(4053, 2)), Q3(F(3803, 2)), Q3(F(12623, 3)))
p = {x: w*x/A for x, w in counts.items() if x != Q3(0)}
assert sum(p.values()) == Q3(1) and all(not a.negative() for a in p.values())
Y = {x: A-B*x for x in counts}
U = {x: Y[x]/x for x in p}
assert sum(p[x]*U[x] for x in p) == Q3(0)
variance = sum(p[x]*U[x]*U[x] for x in p)
assert variance == A*C-B*B == Q3(F(19644537, 4))
assert 4_911_134 < variance[0] < 4_911_135
print("Tilted mean 0, variance 19644537/4. Strict bound from n = 4911135.")

# Direct expansion against the signed weights and independent computation
# on the no-zero words. The difference must be exactly -n, including n=0.
for n in range(5):
    raw = Q3(0)
    for z in product(counts, repeat=n):
        H = sum((Y[x]*prod(z[:i]+z[i+1:]) for i, x in enumerate(z)), Q3(0))
        raw += prod(counts[x]/A for x in z) * abs(H)
    remainder = sum((prod(p[x] for x in z)*abs(sum((U[x] for x in z), Q3(0)))
                     for z in product(p, repeat=n)), Q3(0))
    assert raw == remainder - n
print("Direct signed-word identity verified for n = 0 through 4.")


def positive(z):
    return (-z).negative()


def test_prices(h):
    # Integrate the quadratic in paper/main.tex directly in the original
    # coordinates (Re w, -Im w, t), without reducing by chord symmetries.
    W = sum(h)
    D = sum(t*x for t, x in zip(h, cos))
    E = sum(t*y for t, y in zip(h, sin))
    A = sum(t*x*x for t, x in zip(h, cos))
    B = sum(t*x*y for t, x, y in zip(h, cos, sin))
    C = sum(t*y*y for t, y in zip(h, sin))
    assert A+C == W and positive(W)
    for a, b, c, d in [(108, -32, 184, 108), (764, -240, 1048, 524)]:
        p, q, r = a*A+b*W, a*B, c*D/2
        s, t, u = a*C+b*W, c*E/2, d*W
        minor = p*s-q*q
        det = minor*u - p*t*t + 2*q*r*t - s*r*r
        assert positive(p) and positive(minor) and positive(det)
    return W, D, E, A, B, C


test_prices([Q3(1)]*12)
# Every unordered pair of zero vertices of a testing line. Compute the
# old Schur certificate as a separate check for the pair case.
multipliers = [374000, 320000, 124000, 722000, 77600, 78000]
cot = [2+root, root, Q3(1), root/3, 2-root, Q3(0)]
scales = [1, 2, 2, 6, 2, 2]
count = 0
for i in range(12):
    test_prices([1-cos[l-i] for l in range(12)])
    for j in range(i+1, 12):
        k = min(j-i, 12+i-j)
        u = cot[k-1] if j-i <= 6 else -cot[k-1]
        h = [scales[k-1]*abs(u*(1-cos[l-i])-sin[l-i]) for l in range(12)]
        assert [l for l in range(12) if h[l] == Q3(0)] == [i, j]
        W, D, E, A, B, C = test_prices(h)
        mu = multipliers[k-1]
        c = (19*W)**2-(23*D)**2-(23*E)**2-mu
        p = (23*D)**2-(27*A)**2-(27*B)**2+mu
        q = (23*E)**2-(27*B)**2-(27*C)**2+mu
        r = 23**2*D*E - 27**2*B*(A+C)
        a = 19*23*W*D - 23*27*(D*A+E*B)
        b = 19*23*W*E - 23*27*(D*B+E*C)
        minor = p*q-r*r
        det = minor*c - (q*a*a-2*r*a*b+p*b*b)
        assert positive(c) and positive(p) and positive(minor) and positive(det)
        count += 1
assert count == 66 and 14*23 == 2*161 < 15*23
print("Checked all 66 pairs of zero vertices. The two-flip budget covers 14 copies.")
print("Both price tables pass all 66 chords, 12 tangents and the constant weight.")

# A single heavy atom rules out both first-step estimates on this frame.
tau = F(3, 625)
delta = 1-(1-tau)*F(181, 189)
fee = F(4, 10**11)
reserve = tau + (1-tau)*F(4, 7)*(1-F(1, 7*5001))**6
rate1 = fee/(reserve-delta+fee)
assert rate1 == F(12883308529024791353332113543, 169564755157011035119196090585972113543)
err1 = F(465, 10**13)
bound = F(1, 5_000_000_000)
assert F(1, 216*4**8*6) > bound
joint = F(20, 1448)
assert bound/181 > rate1*joint/(1-rate1)
assert bound*F(182, 181**2) > err1*joint/(1-2*err1)
print("One-copy capacity exceeded in both schedules for atom mass >= 1/5000000000.")

# Use the complementary outcome and Jensen's inequality for the stronger
# test in Merge/HeavyAtom.lean. The reserve uses odds e/(1-e).
reserve_err = F(7598, 10**14)
assert rate1/(1+rate1) <= reserve_err
cap = joint*(1-8*joint)
for N, e in [(5_950_000_000, reserve_err), (9_720_000_000, err1), (22_380_000_000, F(202, 10**13))]:
    assert (1-2*e)*F(364, 181**2)/N > 2*e*cap
    print(f"Complement test rules out support size <= {N:,} at e = {e}.")
