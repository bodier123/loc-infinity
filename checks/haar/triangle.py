"""Bernstein checks for diagonal tilted Dirichlet moments."""

from fractions import Fraction as F
from math import comb, factorial, prod, lcm
from functools import lru_cache


def times(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            r[i + k, j + l] = r.get((i + k, j + l), 0) + a * b
    return r


@lru_cache(None)
def parts(s, r, j, upper, kind=0):
    # polynomial t,u,v^5. s distinguished vertex, cyclic order
    a = [{(0, 0): 1, (1, 0): -1, (0, 1): -1}, {(1, 0): 1}, {(0, 1): 1}]
    v, t, u = a[(2 - s) % 3], a[-s % 3], a[(1 - s) % 3]
    z = {(0, 0): -1}
    for m, c in ((t, 8 * (1 + r)), (u, -8 * r)):
        for d, e in m.items():
            z[d] = z.get(d, 0) + c * e
    x = times(z, z)
    d = {k: -j * b for k, b in x.items()}
    d[0, 0] += upper
    for k, b in z.items():
        d[k] += b
    if kind:
        d = times(t, u) if kind == 2 else t.copy()
        d = {k: c * (72 if kind == 2 else 8) for k, c in d.items()}
        d[0, 0] = d.get((0, 0), 0) - upper
    for _ in range(5):
        d = times(d, v)
    out = {}

    def add(i, k, c):
        out[i, k] = out.get((i, k), 0) + c

    # orientation exceptional vertex sign positive h=ab - b*x-a*y. abs h = b*x+a*y-ab+2[ab-b*x-a*y]_+
    for (i, k), coeff in d.items():
        c = coeff * F(factorial(i) * factorial(k), factorial(i + k + 3))
        # note general h with a=x intercept, b=y intercept
        add(0, 1, (i + 1) * c)
        add(1, 0, (k + 1) * c)
        add(1, 1, -(i + k + 3) * c)
        add(i + 2, k + 2, 2 * c)
    return out


def bern(p, N=9):
    N = max([N] + [max(k) for k in p])
    D = lcm(*(a.denominator * comb(N, i) * comb(N, j) for (i, j), a in p.items()))
    A = [
        (i, j, a.numerator * (D // (a.denominator * comb(N, i) * comb(N, j))))
        for (i, j), a in p.items()
    ]
    return [
        [
            sum(u * comb(x, i) * comb(y, j) for i, j, u in A if x >= i and y >= j)
            for y in range(N + 1)
        ]
        for x in range(N + 1)
    ]


def subs(C):
    hi = []
    lo = []
    n = len(C) - 1
    for row in C:
        u = []
        v = []
        a = row
        while a:
            u.append(a[0] << (len(a) - 1))
            v.append(a[-1] << (len(a) - 1))
            a = [i + j for i, j in zip(a, a[1:])]
        hi.append(v[::-1])
        lo.append(u)
    return (list(map(list, zip(*a))) for a in (lo, hi))


def cert(C, depth=25):
    if min(map(min, C)) >= 0:
        return 1
    if depth <= 0 or min(C[0][0], C[-1][0], C[0][-1], C[-1][-1]) < 0:
        return -1
    a, b = subs(C)
    z = cert(a, depth - 1)
    if z < 0:
        return -1
    y = cert(b, depth - 1)
    return z + y if y >= 0 else -1


def check(r, j, upper):
    a = [cert(bern(parts(s, r, j, upper))) for s in range(3)]
    return max(a) if min(a) >= 0 else -1


# Pairs (1000 r, 10000 upper). Indexed vertices for convex interpolation.
VERTICES = [
    (0, 4238),
    (25, 4402),
    (50, 4589),
    (75, 4799),
    (100, 5034),
    (125, 5294),
    (150, 5576),
    (175, 5880),
    (200, 6204),
    (225, 6547),
    (250, 6905),
    (275, 7279),
    (300, 7666),
    (325, 8065),
    (350, 8477),
    (375, 8899),
    (400, 9332),
    (450, 10226),
    (500, 11156),
    (600, 13118),
    (700, 15208),
    (800, 17419),
    (1000, 22205),
    (1200, 27472),
]


def verify_vertices():
    for kind, low in [(1, F(681, 1000)), (2, F(1, 2))]:
        for vertex in range(3):
            assert cert(bern(parts(vertex, 0, 0, low, kind))) > 0
    for r, b in VERTICES:
        assert check(F(r, 1000), F(165, 1000), F(b, 10000)) > 0
    print(
        "Diagonal moment certificates checked for",
        len(VERTICES),
        "vertices and three orientations.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_vertices()
