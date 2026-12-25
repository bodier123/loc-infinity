"""Exact scalar polynomial and parameter bounds for the Haar proof."""

from fractions import Fraction as F
from math import comb
from bounds import *


def add(p, q):
    return [
        a + b
        for a, b in zip(
            p + [0] * max(0, len(q) - len(p)), q + [0] * max(0, len(p) - len(q))
        )
    ]


def scale(p, a):
    return [a * x for x in p]


def product(p, q):
    a = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        for j, u in enumerate(q):
            a[i + j] += v * u
    return a


def power(p, n):
    q = [1]
    for _ in range(n):
        q = product(q, p)
    return q


def certify(p, depth=15):
    if min(p) >= 0:
        return 1
    assert depth > 0 and min(p[0], p[-1]) >= 0
    a = []
    b = []
    while p:
        a.append(p[0])
        b.append(p[-1])
        p = [F(x + y, 2) for x, y in zip(p, p[1:])]
    return certify(a, depth - 1) + certify(b[::-1], depth - 1)


def on_interval(p, r):
    n = len(p) - 1
    return certify(
        [
            sum(p[j] * r**j * F(comb(k, j), comb(n, j)) for j in range(k + 1))
            for k in range(n + 1)
        ]
    )


def ratio(d, c):
    # d-dimensional singleton positive eigenvalue, x = ell * t, 0 <= t <= 1.
    # E |X| / ell = 2*(d-1+t)^d / d^d - t.
    a = add(scale(power([d - 1, 1], d), F(2, d**d)), [0, -1])
    t = F(d + 1, d - 1)
    p = add(scale(power(a, 2), t * c), [-1, 0, -t])
    return on_interval(p, F(1))


def verify_constants():
    assert ratio(8, F(2155, 1000)) > 0
    assert ratio(7, F(5, 2)) > 0
    # The two-value branch in dimension eight and the sup norm of the
    # normalized weight (Section 5). The latter uses the weighted median.
    assert (1 + F(1, 4)**2) <= F(2155, 1000) * F(3, 4)**2
    assert (1 + 1/F("11.06"))**8 < 2
    assert F(s2, Q) == F(1155, 1000)
    assert F(s, Q)**2 >= F(1155, 1000)
    assert F(w, Q)**2 >= F(2155, 1000)
    assert F(L, Q) <= F(189, 181) < F(Lh, Q)
    # Two distinct negative eigenvalues with one positive, d=8.
    # x = 6*z(1-6z)/((1+z)*sqrt(1+48z^2)).
    tail = add(
        scale(product(power([0, 1, -6], 2), [1]), -576),
        product(power([1, 1], 2), [1, 0, 48]),
    )
    assert on_interval(tail, F(1, 8))
    # E|X| = 3/4 * p(z)/((1+z)^8 sqrt(1+48z^2)).
    p = add(power([1, 8], 2), scale(product([0, 1, -6], power([1, 1], 7)), -8))
    assert p == [1, 8, 56, 168, 728, 1400, 1512, 952, 328, 48]
    assert on_interval(
        add(power(p, 2), scale(product(power([1, 1], 16), [1, 0, 48]), -1)), F(1, 8)
    )
    # General d=7 case, two distinct negative eigenvalues.
    # a=(1-5z)/(1+7z), 0<=z<=1/7. t=positive eigenvalue.
    # E|X|/t = 2/(7(1+a)(1+z)^5)-a*z. E X^2/t^2 from the trace data.
    z1 = [1, 1]
    h = [1, 7]
    l7 = [1, -5]
    u = add(power(h, 2), scale(product([0, 1, -5], power(z1, 6)), -7))
    v = add(
        add(power(h, 2), power(l7, 2)),
        product([0, 0, 1], add(scale(power(h, 2), 5), scale(power(l7, 2), 49))),
    )
    # denominator of u is 7*h*(1+z)^6, that of v is 56*h^2
    assert on_interval(
        add(scale(power(u, 2), 140), scale(product(v, power(z1, 12)), -49)), F(1, 7)
    )
    assert F(7, 8) ** 7 * F(63, 36) <= F(11, 6) * F(3, 8)
    assert F(36, 35) * (1 + F(3, 72)) == 1 + F(1, 14)
    assert F(8 * 6, 31 * 7) > F(21, 100)
    assert (2*9*F(681, 1000)-8)/10 > F(17, 40)
    assert F(336, 360) ** 2 * F(9, 7) ** 3 < F(1361, 1000) ** 2
    assert F(1588, 1000) ** 2 >= F(63, 25)
    assert (3 * 72**2 + 6 * F(9, 7) ** 2 * (7**4 + 7)) / 7920 < 5
    assert nlower(lo(4, 100)) > hi(1, 10**7)
    assert F(27, 181) * (1 + 8 * F(4, 100)) < F(1, 5)
    assert Q % 10**13 == 0 and Q % 125 == 0
    print("Scalar Bernstein bounds, radial moments and small spectral tail passed.")


if __name__ == "__main__":
    verify_constants()
