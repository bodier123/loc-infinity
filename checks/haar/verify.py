"""Verify the two inequalities of the Haar calculation in paper/haar.tex.

Run python3 -B checks/haar/verify.py, optionally appending --audit.
Only integer and rational calculations can affect acceptance.
"""

from bounds import *
from moments import estimates, second
from triangle import verify_vertices


def high(P, R, J, d, em):
    # theta(n) is a bound on the diagonal quadratic cost.
    # For this order pay d*xy*theta from (1-2em) J V_y n_w.
    t = mul(mul(J, Q - 2 * em), R.v)
    assert t > 0
    tt = hi(cup(d, P.y, R.y), t)
    assert 0 <= tt <= Q
    return mul(t, P.cost.low(tt)) - up(P.u, R.y) - P.cross


def raise_mass(P, R, J, n):
    # A bound with at least one negative mean >= n.
    w0 = mul(lo(21, 100), mul(n, root(n // 56, 6)))
    a = mul(max(w0, P.nw), R.v) + mul(R.nw, P.v)
    b0 = mul(max(w0, R.nw), P.v) + mul(P.nw, R.v)
    return mul(J, min(a, b0)) - up(P.u, R.y) - P.cross - up(R.u, P.y) - R.cross


def scale_signed(a, l0, h0):
    return mul(a, l0 if a >= 0 else h0)


def test(P, R, delta, C, emax, eps, threshold):
    x, y = P.x, R.x
    X, Y = P.y, R.y
    xylo = mul(x, y)
    xyhi = up(X, Y)
    J = L - delta
    # kappa = 189/181 - delta. delta is an exact rational fixed-point number.
    c_low = lo(8, 181)
    assert 0 <= delta < c_low
    dlinear = cup(up(delta, b), s, X + Y)
    dquad = up(cup(cc, b, g) + up(delta, sqh(b)), K)
    d = up(cc - delta, xyhi) + dlinear + dquad
    dm = pos(-mul(c_low - delta, xylo) + dlinear + dquad)
    # Direct comparison via the two norms, first for small means.
    R1 = hi(P.da, P.a)
    R2 = hi(R.da, R.a)
    c1 = up(s, b)
    c2 = hi(K + hi(D, 16 * Q), 196 * Q)
    assert 2 * up(c2, R1 + R2) < c1
    Af = Q - up(c1, R1 + R2) - up(c2, sqh(R1 - R2))
    assert Af > 0
    A = mul(mul(P.a, R.a), Af)
    direct = mul(Q - 2 * emax, mul(J, A) - up(P.B, R.B)) - d
    if direct >= 0:
        return 0, direct

    # Bound t = kappa N0 - N and B. Stage endpoints suffice by affinity.
    a0 = slack(P, R) + slack(R, P)
    t = a0 - up(hi(delta, L), pos(a0 + up(P.u, Y) + P.cross + up(R.u, X) + R.cross))
    blo = pos(xylo - cup(g, s, X + Y) - up(sqh(g), K))
    lower, upper, lower2, upper2, offset, ceiling = estimates(delta, C, threshold)
    cor = mul(C, blo) - d
    if min(x, y) >= half:
        T0 = (hi(Q, sq(x)) + hi(Q, sq(y)) + 1) // 2
        w1 = second(T0, lower, upper, lower2, upper2, offset)
        cor = max(cor, scale_signed(w1, xylo, xyhi))
        m = up(s, rth(T0))
        if cup(g, Q + hi(K, s2), m) <= Q:
            blo = max(blo, mul(xylo, sq(Q - up(g, m))))
    cor = max(cor, mul(C, blo) - d)

    if min(x, y) >= lo(112, 100):
        # The corner. If both n <= 10^-7, normalized negative spectral
        # masses are <= .04. The two positive factors are then <= 1.2 times
        # their respective means. If either n is larger, use raise_mass.
        small = -up(hi(12, 10), up(P.u, Y) + up(R.u, X))
        big = raise_mass(P, R, J, lo(1, 10**7))
        t = max(t, min(small, big))
    first = t + mul(eps, blo)
    last = mul(Q - 2 * emax, t) + mul(emax, cor) + mul(eps, blo)
    typ = 1
    if threshold and last < 0:
        t1 = max(t, raise_mass(P, R, J, threshold))
        large = mul(Q - 2 * emax, t1) + mul(emax, cor) + mul(eps, blo)
        small = (
            mul(Q - 2 * emax, t)
            + mul(emax, max(cor, scale_signed(ceiling, xylo, xyhi)))
            + mul(eps, blo)
        )
        last = max(last, min(large, small))
        typ = 2
    # Second sign of the comparison.
    ordinary = min(
        first - dm,
        mul(Q - 2 * emax, t) + mul(eps + mul(emax, C), blo) - up(Q - emax, dm),
    )
    if ordinary < 0 and min(x, y) >= lo(8, 10):
        j = hi(g * cc, 2 * Q * delta) + hi(1, 14) if delta else Q
        if j <= lo(165, 1000):
            extra = high(P, R, J, up(b, delta), emax) + high(
                R, P, J, up(b, delta), emax
            )
            extra += mul(c_low - delta, xylo)
            ordinary = max(ordinary, extra)
            typ += 2
    return typ, min(first, last, ordinary)


def scan(delta, C, emax, eps, threshold):
    count = [0] * 5
    least = Q

    def visit(x, X, y, Y, depth):
        nonlocal least
        branch, m = test(profile(x, X), profile(y, Y), delta, C, emax, eps, threshold)
        if m > 0:
            count[branch] += 1
            least = min(least, m)
            return
        assert depth > 0, (x, X, y, Y, m)
        for a, d0 in ((x, (x + X) // 2), ((x + X) // 2, X)):
            for c, e in ((y, (y + Y) // 2), ((y + Y) // 2, Y)):
                if a <= c:
                    visit(a, d0, c, e, depth - 1)

    step = Q // (125 if audit else 100)
    split = lo(12, 10)
    assert split % step == 0 and (SIDE - split) % (step * 5) == 0
    grid = list(range(0, split, step)) + list(range(split, SIDE, step * 5)) + [SIDE]
    for ix, x in enumerate(grid[:-1]):
        for iy in range(ix, len(grid) - 1):
            visit(x, grid[ix + 1], grid[iy], grid[iy + 1], 10)
    return count, least


def inputs(j, c, top, fee, d):
    return (lo(j, 100000), lo(c, 100000), lo(top, 10**9), lo(fee, 10**13), lo(d, 10**9))


# A row (a,b,c,d) encodes delta=(4420-a)/1e5, C=b/1e5, maximum
# incoming e=c/1e9, and optional small-negative threshold d/1e9.
STAGES = [
    (650, 1838, 1000, 350),
    (650, 1855, 10000, 2600),
    (650, 1865, 30000, 7700),
    (650, 1880, 100000, 21000),
    (650, 1900, 300000, 45000),
    (650, 1930, 1000000, 140000),
    (650, 1960, 2000000, 280000),
    (650, 2010, 5000000, 600000),
    (650, 2070, 10000000, 0),
    (655, 2110, 20000000, 0),
    (670, 2160, 50000000, 0),
    (680, 2200, 100000000, 0),
    (720, 2290, 150000000, 0),
    (745, 2380, 200000000, 0),
    (780, 2510, 250000000, 0),
    (830, 2740, 300000000, 0),
    (890, 3200, 350000000, 0),
    (895, 3800, 400000000, 0),
    (1350, 4300, 440000000, 0),
]
FEE = 202


def verify():
    from scalar import verify_constants

    verify_constants()
    verify_vertices()
    print("Q", Q, "audit", audit, "fee", FEE, "/ 10^13")
    print("parameters | boxes by branch | least integer slack | steps | outgoing error")
    e = Fraction(0)
    n = 0
    ends = []
    for a, c, t, d in STAGES:
        args = inputs(4420 - a, c, t, FEE, d)
        assert all(
            Fraction(w, Q) == Fraction(u, v)
            for w, u, v in zip(
                args, [4420 - a, c, t, FEE, d], [10**5, 10**5, 10**9, 10**13, 10**9]
            )
        )
        counts, m = scan(*args)
        assert m > 0
        limit = Fraction(t, 10**9)
        fee = Fraction(FEE, 10**13)
        growth = 1 + Fraction(c, 10**5)
        assert e <= limit and limit * growth + fee < Fraction(1, 2)
        old = e
        start = n
        while e <= limit:
            e = e * growth + fee
            n += 1
        steps = n - start
        assert e == old * growth**steps + fee * (growth**steps - 1) / (growth - 1)
        ends.append(n)
        if len(ends) == 18:
            assert n == 1024 and Fraction(41452, 10**5) < e < Fraction(41453, 10**5)
            assert (1 - 2 * e) / (1 - e) > Fraction(29, 100)
        print((a, c, t, d), counts, m, n, float(e), flush=True)
    print("Stage ends", ends)
    assert n == 1026 and Fraction(45094, 10**5) < e < Fraction(45095, 10**5)
    assert (1 - 2 * e) / (1 - e) > Fraction(178, 1000)
    print("Positive pair coefficient through 1026. Retention above 29% through 1024 and 17.8% through 1026.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--audit"]):
        raise SystemExit(__doc__)
    verify()
