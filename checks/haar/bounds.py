"""Exact fixed-point inequalities in paper/haar.tex.

All real endpoints are integers in units 1/Q. A lower endpoint is rounded
down, an upper endpoint up. The audit repeats the tests with more digits
and a different partition. The estimates use the perpendicular-ray method
of checks/extra/Werner_Correction_Checks/check_repair.py.
"""

from fractions import Fraction
from math import comb, isqrt
from bisect import bisect_right
from functools import lru_cache
from types import SimpleNamespace
import sys
from triangle import VERTICES

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
audit = "--audit" in sys.argv
Q = 10 ** (28 if audit else 23)
half = Q // 2


def lo(n, d=1):
    return (n * Q) // d


def hi(n, d=1):
    return -((-n * Q) // d)


def mul(a, b):
    return a * b // Q


def up(a, b):
    return -((-a * b) // Q)


def cup(a, b, c):
    return -((-a * b * c) // (Q * Q))


def pos(a):
    return max(0, a)


def sq(a):
    return a * a // Q


def sqh(a):
    return -((-a * a) // Q)


def rt(a):
    return isqrt(a * Q)


def rth(a):
    return isqrt(a * Q) + 1


def root(a, k):
    """Floor of a kth root in fixed point."""
    if not a:
        return 0
    assert a > 0
    target = a * Q ** (k - 1)
    w = 1 << ((target.bit_length() + k - 1) // k)
    while True:
        z = ((k - 1) * w + target // w ** (k - 1)) // k
        if z >= w:
            break
        w = z
    assert w**k <= target < (w + 1) ** k
    return w


def pluspow(a, k):
    return -((-(a**k)) // (Q ** (k - 1)))


def out(a):
    return format(a / Q, ".10g")  # printing only


b = hi(1, 7)
g = hi(27, 181)
g0 = lo(27, 181)
ll = isqrt(9 * Q**2 // 7)
l = ll + 1
assert 7 * ll**2 <= 9 * Q**2 < 7 * l**2
s2 = hi(1155, 1000)
s = rth(s2)
w = rth(Q + s2)
k = hi(s + w, 2 * Q)
D = hi(1106, 100)
K = Q + 2 * s
L = lo(189, 181)
Lh = L + 1
cc = hi(8, 181)
# The very last interval includes every larger mean after rescaling.
SIDE = lo(24, 10)
assert 7 * l * g < lo(12, 10) * Q
assert (D + Q) ** 8 < 2 * D**8  # D better than the cap 1/(2^(1/8)-1)


class LowerHull:
    """Minimum of lines intercept + slope*t. Exact check in audit mode."""

    def __init__(self, lines):
        if audit:
            self.full = lines
        cuts = []
        keep = []
        for n, inter in lines[::-1]:
            while keep:
                m, v = keep[-1]
                assert m > n
                cut = -((v - inter) * Q // (m - n))
                if cut > cuts[-1]:
                    break
                keep.pop()
                cuts.pop()
            if not keep:
                cut = -10 * Q
            cuts.append(cut)
            keep.append((n, inter))
        self.keep = keep
        self.cuts = cuts

    def low(self, t):
        assert 0 <= t <= Q
        m, v = self.keep[bisect_right(self.cuts, t) - 1]
        if audit:
            assert mul(m, t) + v == min(mul(mm, t) + vv for mm, vv in self.full)
        return mul(m, t) + v


def nlower(r):
    """Lower bound on n/x at given sum r of negative eigenvalues divided by trace."""
    out = Q
    for a in range(1, 8):
        d = 8 - a
        t = d * r
        z = a * Q + 8 * r
        # r*I_{t/z}(d,a+1) - (1+r)*I_{t/z}(d+1,a)
        v = r * comb(8, d) * t**d * (z - t) ** a - Q * sum(
            comb(8, i) * t**i * (z - t) ** (8 - i) for i in range(d + 1, 9)
        )
        out = min(out, v // z**8)
    return out


def vertex_cost(a, c):
    # Subtract (33/200)(17/40) times unweighted variance on the vertex.
    return hi(c, 10000) - lo(
        33 * 17 * (7 * 10**6 + 16 * a * (1000 + a)), 200 * 40 * 9 * 10**6
    )


def make_table():
    result = []
    N = 15 if audit else 12
    for (a, c), (b1, d) in zip(VERTICES, VERTICES[1:]):
        for m in range(1, N + 1):
            # Both vertices and interpolation use rational values. A
            # downward-rounded r is safe since the lower bound increases.
            u = lo((N - m) * a + m * b1, N * 1000)
            cost = hi((N - m) * vertex_cost(a, c) + m * vertex_cost(b1, d), N * Q)
            result.append((nlower(u), cost))
    assert result == sorted(result) and result[0][1] >= vertex_cost(0, 4238)
    assert all(a[1] <= b[1] for a, b in zip(result, result[1:]))
    return result


T = make_table()


def neg_lower(y):
    """Minimum negative mean at variance one. Valid at the cap as well."""
    if y >= ll:
        return 0
    t = y + 7 * ll
    n = lo(t**8, 8 * Q * (8 * l) ** 7) - y
    if y < lo(1, 4):
        n = min(n, (lo(75, 100) - y) // 2)
    return max(0, n)


# Additional points for the concave-root secant estimate.
PIVOTS = [(lo(i, 20), neg_lower(lo(i, 20))) for i in range(6, 23, 2)]
PIVOTS.insert(0, (0, lo(3, 8)))


def pos_upper(x):
    """Upper estimates on U=(gamma*xi-x)_+."""
    t = pos(up(7 * l, g) - x)
    frac = hi(t, 8 * mul(ll, g0))
    f7 = pluspow(frac, 7)
    u2 = hi(t * t * f7, 36 * Q**3)
    u1 = hi(2 * 9**9 * t * f7, 36 * 8**9 * Q**2)
    if x >= 7 * g:
        u1 = min(u1, hi(t * f7, 8 * Q**2))
    u = min(up(D, u1), u1 + up(s, rth(u2)), up(w, rth(u2)))
    u4 = hi(t**4 * f7, 330 * Q**5)
    uw2 = min(up(D, u2), u2 + up(s, rth(u4)))
    cross = up(g, min(up(7 * l, u), rth(up(K, uw2))))
    return u1, u2, u, cross


# Fixed upper grid for the secant denominator. Rounding a proposed h
# upward only weakens its bound. Precompute once for all x-intervals.
@lru_cache(None)
def secants(h):
    out = []
    for t, pivot in PIVOTS:
        if h < pivot:
            z = root(lo(pivot, h), 8)
            if z > Q:
                out.append((t, hi(2 * Q, 9 * (z - Q))))
    return out


def round_up(h):
    shift = max(0, h.bit_length() - (10 if audit else 9))
    return ((h - 1) >> shift << shift) + (1 << shift)


@lru_cache(None)
def cells(x, y, n, u2):
    """Subdivide possible negative means, allowing either measurement."""
    minimum = Q
    lines = []
    prices = {}
    a = n
    while a < half:
        h = min(half, a + max(lo(1, 10**14), min(lo(1, 1500), a // 72 + 1)))
        # Upper bounds on E(negative part)^2.
        c = hi(11, 6)
        if y < SIDE:
            for t, coef in secants(round_up(h)):
                if t < y:
                    c = min(c, up(y - t, coef))
        r = up(h, c)
        disc = Q - 4 * mul(a, a + x)
        if disc < 0:
            break
        r = min(r, (Q - 2 * mul(x, a) + rth(disc) + 1) // 2)
        if r >= sq(a):
            v = r - sq(a)
            sd = rth(hi(v, 49 * Q))
            if a and r and 2 * sd * s > a * Q:
                z = root(min(Q, lo(16 * a * a, 9 * r * Q)), 7)
                alpha = 63 * sqh(Q - 8 * z // 9)
                v1 = min(v, up(alpha, sqh(h)))
                sd = min(sd, rth(hi(v + 15 * v1, 784 * Q)))
            nw = max(a - up(s, sd), mul(lo(21, 100), mul(a, root(a // 56, 6))))
            minimum = min(minimum, nw)
            err = rth(hi(v, 49 * Q) + hi(16 * u2, 15 * Q))
            lines.append((a, -up(k, err)))
            if x >= lo(8, 10):
                price = hi(s, x) + hi(up(hi(165, 1000), K), sq(x))
                z = bisect_right(T, (hi(h, x), 10 * Q))
                if z < len(T):
                    price = min(price, T[z][1] + hi(hi(33 * 17, 200 * 40), sq(x)))
                prices[-price] = min(nw, prices.get(-price, Q))
        a = h
    assert lines
    return minimum, LowerHull(lines), LowerHull(sorted(prices.items()))


@lru_cache(maxsize=None)
def profile(x, y):
    n = neg_lower(y)
    u1, u2, u, cross = pos_upper(x)
    nw, hull, cost = cells(x, y, n, hi(u2, sq(L)))
    a = x + 2 * n
    sy = min(Q, rth(pos(Q + sqh(y) - sq(a))))
    q = x + n
    sy1 = min(Q, rth(pos(Q + sqh(y) - sq(q))))
    z = hi(k * sy1, 7 * q * Q)
    v = q - rth(hi(sqh(sy1), 14 * Q))
    assert z < Q and v > 0
    B = rth(sqh(y) + 2 * cup(g, s, y) + up(sqh(g), K))
    return SimpleNamespace(
        x=x,
        y=y,
        a=a,
        da=sy,
        q=q,
        z=z,
        v=v,
        nw=nw,
        hull=hull,
        cost=cost,
        u=u,
        u1=hi(u1, L),
        cross=cross,
        B=B,
    )


def slack(P, R):
    """Ordered negative contribution at the multiplier L."""
    if P.u == 0:
        return 0
    near = P.hull.low(Q - R.z) - P.u1 - cup(hi(cc, L), P.y, R.z)
    near = mul(near, R.q if near >= 0 else R.y + half)
    far = mul(L, mul(P.nw, R.v)) - up(P.u, R.y) - P.cross
    return max(mul(L if near >= 0 else Lh, near) - up(hi(cc, L), P.cross), far)
