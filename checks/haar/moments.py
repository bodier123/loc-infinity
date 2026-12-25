"""A uniform estimate when both ordinary negative means are small."""

from bounds import *


def third(v, V, r):
    # Lower bound on E Z^3 for v <= Var Z <= V and spectral negative mass <= r.
    b = pos((Q + 9 * v) // 8 - sqh(r))
    p = Q + r
    top = lo(b, p)
    if 2 * b > sqh(p):
        top = max(top, (p + rt(2 * b - sqh(p))) // 2)
    raw = max(lo(sq(b), p), mul(sq(top), top)) - up(sqh(r), r)
    return max((64 * raw - Q - 27 * V) // 45, -cup(hi(1361, 1000), V, rth(V)))


def cubic_cell(v, V, T, r, j, J):
    """Upper bound on Ew(U+V-J'UV), j <= J' <= J."""
    mv = third(v, V, r)
    mix = max(
        (4 * mv - cup(hi(1361, 1000), T, rth(T))) // 3,
        mv - cup(hi(1588, 1000), rth(V), T - v),
    )
    c = 2 * v - T
    c2 = max(sqh(c), sqh(2 * V - T))
    cmin = 0 if c <= 0 <= 2 * V - T else min(sq(c), sq(2 * V - T))
    last = min(5 * sqh(T) - cmin, hi(288 * sqh(T) + 250 * c2, 110 * Q))
    var = 4 * V - 4 * mul(j if mix >= 0 else J, mix) + up(sqh(J), last)
    if var < 0:
        return -10 * Q
    return -mul(J if c < 0 else j, c) + up(s, rth(var))


@lru_cache(None)
def cubic(T, r, v1, u1, v2, u2):
    """All intervals in v have their own evaluation."""
    j = lo(v2, u1)
    J = hi(u2, v1)
    N = 2000 if audit else 1200
    return max(cubic_cell(i * T // N, (i + 1) * T // N, T, r, j, J) for i in range(N))


@lru_cache(None)
def estimates(delta, C, threshold):
    # delta=L-kappa, where L=189/181.
    v1 = mul(C, g0) + mul(delta, lo(1, 7))
    u1 = up(C, g) + up(delta, b)
    v2 = mul(C, sq(g0)) + mul(lo(8, 181), mul(lo(1, 7), g0)) + mul(delta, sq(lo(1, 7)))
    u2 = up(C, sqh(g)) + cup(cc, b, g) + up(delta, sqh(b))
    offset = C - cc + delta
    value = -Q
    if threshold:
        # Find a threshold x0 for the ordinary means and an upper
        # bound r0 for the normalized spectral negative mass.
        z1, z2 = Q, lo(1134, 1000)
        assert neg_lower(z1) > threshold
        for _ in range(20):
            z = (z1 + z2) // 2
            if neg_lower(z) > threshold:
                z1 = z
            else:
                z2 = z
        r1, r2 = 0, half
        target = hi(threshold, z1)
        assert nlower(r2) > target
        for _ in range(20):
            r = (r1 + r2) // 2
            if nlower(r) > target:
                r2 = r
            else:
                r1 = r
        T0 = hi(Q, sq(z1))
        loss = cubic(T0, r2, v1, u1, v2, u2)
        value = offset - up(u1, pos(loss))
    return (v1, u1, v2, u2, offset, value)


def second(T, m1, M1, m2, M2, offset):
    # Vertex of offset-2 M1*m + m2(1+K/s²)m²-M2*K*T for m <= s sqrt(T).
    v3 = mul(m2, Q + lo(K, s2))
    mmax = rth(up(s2, T))
    if up(v3, mmax) <= M1:
        return offset - 2 * up(M1, mmax) + mul(v3, sq(mmax)) - cup(M2, K, T)
    return offset - hi(sqh(M1), v3) - cup(M2, K, T)
