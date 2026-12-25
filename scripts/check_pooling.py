"""Exact checks for the product-measurement obstruction in paper/pooling.tex.

Only integer and rational arithmetic. No full tensor powers are built.
The input convention is X = 16 s Re(exp(-i pi/3) * Q[j+1,j]).
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Pairs p,q stand for p+q*sqrt(3). The entries are 2*cos(k*pi/6).
circle = [(2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1),
          (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]
letters = circle[6::-1]
weights = [(322, 0), (680, -18), (662, 0), (761, 0),
           (698, 0), (680, 18), (-2, 0)]


def cut(c, i):
    return (c & i).bit_count() % 2


def one_site():
    # For each term the other six fourth roots sum out. The off-diagonal
    # operator Q[j+1,j] sees only the two indicated roots and the cut.
    w = defaultdict(lambda: [F(0), F(0)])
    for j, s in product(range(0, 8, 2), (1, -1)):
        for c, u, v, z in product(range(1, 8), range(4), range(4), range(6)):
            e = cut(c, j+1) - cut(c, j)
            angle = 3*(v-u) + 2*z*e - 2 + (6 if s < 0 else 0)
            a, b = x = circle[angle % 12]
            gamma = -F(81, 80) if e else F(1)
            prob = F(160, 181*7*4*4*6)
            w[x][0] += prob*(1+gamma*a/2)/8
            w[x][1] += prob*gamma*b/16
        for i, k in product(range(8), repeat=2):
            if i != k and i in (j, j+1):
                w[0, 0][0] += F(3, 1448*2)
    assert set(w) == set(letters)
    assert [(3801*w[x][0], 3801*w[x][1]) for x in letters] == weights
    assert sum(a for a, b in weights) == 3801 and sum(b for a, b in weights) == 0
    assert sum(a*c + 3*b*d for (a, b), (c, d) in zip(weights, letters)) == -504
    assert sum(a*d+b*c for (a, b), (c, d) in zip(weights, letters)) == 0
    print("Checked 8 labels, 7 cuts, all relative phases, and the coordinate atoms.")
    print("Signed weights times 3801 in Q(sqrt(3)):", weights)


# Rational enclosures for sqrt(3), the log expansion and the real part
# after one common phase rotation. All terminating decimals are exact.
lo = F("1.73205080756887729352")
hi = F("1.73205080756887729353")
t = F("0.02169668111440126")
w = F("1141748391.8556542")
centers = [-50651394, -43733619, -25044839, 0, 24507239, 42120059, F(96998947, 2)]
errors = [49, 274, 192, 625, 1186, 467, 25805]
roots = [97806269, 98103019, 98909216, 100000000, 101079012, 101861658, 102146628]


def log_poly(y):
    # |y| < 1/20. Bound the terms from index 17 by a geometric series.
    assert abs(y) < F(1, 20)
    return -sum((-y)**j / j for j in range(1, 17))


def check_gain():
    assert 0 < lo < hi and lo*lo < 3 < hi*hi
    assert 0 < 2*t < F(1, 20) and w > 0
    remainder = F(1, 20)**17 * F(20, 19)
    L = F(0)
    for (a, b), q, k, e, r in zip(letters, weights, centers, errors, roots):
        root, err = F(r, 10**8), F(e, 10**6)
        for endpoint in (lo, hi):
            y = t*(a+b*endpoint)
            assert 0 < root and root**2 <= 1+y
            assert abs(w*log_poly(y) + F(1, 1600) - k) + (w*remainder if y else 0) <= err
        # When the quantized phase contributes a minus sign, bound the
        # negated weight from below. This also handles irrational weights.
        assert k.denominator in (1, 2)
        sign = -1 if k.denominator == 2 else 1
        mass = min(sign*(q[0]+q[1]*endpoint) for endpoint in (lo, hi))
        assert mass > 0
        assert 1-20*err**2 > 0
        L += mass * root * (1-20*err**2) / 3801
    B = 1-F(24, 181)*t
    rho = F("1.001916")
    assert 0 < B and L**2 > rho * B
    print("Squared Mellin ratio exceeds 1.001916.")
    n = 28000
    cost = 1 + (F(1, 4) + 40*w*w) * n * 4*t/(1-2*t)
    # A small rational certificate also works without a large exponent.
    assert rho**100 > F(121, 100)
    assert F(121, 100)**280 > cost
    print("The full pooled sum is negative for the product test at n = 28000.")


if __name__ == "__main__":
    one_site()
    check_gain()
