"""Exact full-pool calculation for the word-pair POVM in Merge/FullPool.lean.

A pair (a,b) represents a+b*sqrt(3). Integer arithmetic suffices before
the last division and the two comparisons. No use of floating point.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# 2*cos(k*pi/6), in cyclic order.
circle = [(2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1),
          (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(c, x):
    return c*x[0], c*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+3*b*d, a*d+b*c


def sign(x):
    a, b = x
    if a == b == 0:
        return 0
    if a*a > 3*b*b:
        return 1 if a > 0 else -1
    return 1 if b > 0 else -1


def cut(c, i):
    return (c & i).bit_count() % 2


def law():
    # Each word's mate flips the same bit. A phase at an entry is a
    # fourth root times the ratio of two sixth roots. For every cut and
    # site, it rotates the dial, and every word has the same multiplier.
    assert sorted((4*i+3*j) % 12 for i, j in product(range(3), range(4))) == list(range(12))
    assert tuple(map(sum, zip(*circle))) == (0, 0)
    g = []
    for c in range(1, 8):
        split = cut(c, 1) != cut(c, 0)
        g.append(-F(81, 80) if split else F(1))
        for i, r, z in product(range(8), range(4), range(6)):
            j = i ^ 1
            assert i != j and (j ^ 1) == i
            e = cut(c, j)-cut(c, i)
            assert bool(e) == split
            angle = 3*r+2*z*e
            assert sorted((k+angle) % 12 for k in range(12)) == list(range(12))
    assert sum(g)/7 == -F(3, 20)
    assert sum(x*x for x in g)/7 == F(1623, 1600)
    assert 2*12*F(1, 24) == 1   # both word orders, 12 diagonal terms per order
    assert F(160, 181)+8*7*F(3, 1448) == 1
    print("Checked phase rotations, word-pair normalization, cuts and coordinate mass.")


def dial():
    a = b = c = (0, 0)
    for x, y in product(circle, repeat=2):
        diff = add(x, scale(-1, y))
        dist = scale(sign(diff), diff)
        a = add(a, dist)
        b = add(b, mul(dist, add(x, y)))
        c = add(c, mul(dist, mul(x, y)))
    a = scale(F(1, 2*144), a)
    b = scale(F(1, 4*144), b)
    c = scale(F(-1, 8*144), c)
    assert a == (F(5, 12), F(2, 9))
    assert b == (0, 0)
    assert c == (F(11, 72), F(5, 72))
    assert sign(c) == 1
    # After removal of the positive factor 8^(-n)*(160/181)^n.
    values = [add(a, scale(-F(1623, 1600)**n, c)) for n in (75, 76)]
    assert list(map(sign, values)) == [1, -1]
    print("All 144 ordered pairs checked. After the positive factor the value is")
    print("5/12 + 2*sqrt(3)/9 - (11+5*sqrt(3))/72 * (1623/1600)^n.")
    print("Positive at 75, negative at 76, strictly decreasing after scaling.")


def projective():
    # On a pair, use phases u and -conj(u). Squaring the unscaled
    # 2-by-2 matrix with diagonal 1 gives twice that matrix.
    partners = [(6-d) % 12 for d in range(12)]
    assert sorted(partners) == list(range(12))
    for d, e in enumerate(partners):
        x, y = circle[d], circle[(3-d) % 12]
        assert add(mul(x, x), mul(y, y)) == (4, 0)
        assert circle[e] == scale(-1, x)
        assert circle[(3-e) % 12] == y

    # Signed cut masses q_d have mean q. For the recorded mixture
    # q(1-q) is the mean of q_d(1-q_d) plus the variance.
    for phase in range(12):
        for gain in (F(-81, 80)**76, F(1), F(-81, 80)**75):
            # q_d is the signed mass above a cut at zero on one word pair.
            qd = [add((F(1, 2), 0), scale(gain/4, circle[(phase+d) % 12]))
                  for d in range(12)]
            qd = [a if sign(circle[(phase+d) % 12]) > 0 else
                  add((1, 0), scale(-1, a)) if sign(circle[(phase+d) % 12]) < 0 else (0, 0)
                  for d, a in enumerate(qd)]
            q = scale(F(1, 12), tuple(map(sum, zip(*qd))))
            rhs = (0, 0)
            for a in qd:
                delta = add(a, scale(-1, q))
                part = add(a, scale(-1, mul(a, a)))
                rhs = add(rhs, add(part, mul(delta, delta)))
            assert add(q, scale(-1, mul(q, q))) == scale(F(1, 12), rhs)
    print("Checked the twelve projective components and signed cut variance identity.")


def matching():
    # On the support of Alice's row one orientation agrees with Alice's
    # letter at every coordinate atom. Bob's two diagonal factors are
    # then independent of the word at each site. Multiplication gives
    # a common additive term on the support for any number of sites.
    for scene in [None, *product(range(8), repeat=2)]:
        a = [1 if scene is None else 8*int(i == scene[0]) for i in range(8)]
        b = [1 if scene is None else 8*int(i == scene[1]) for i in range(8)]
        assert len({(b[i], b[i ^ 1]) for i in range(8) if a[i]}) == 1
    for x, y in product(circle, repeat=2):
        gap = add(x, scale(-1, y))
        bx, by = (add((2, 0), t) for t in (x, y))
        assert add(bx, scale(-1, by)) == gap
        assert add(scale(F(1, 12), bx), scale(F(-1, 12), by)) == scale(F(1, 12), gap)
    print("Identical measurements with unit match reward preserve basis gaps and scale recorded gaps by 1/12.")


def independent_count():
    # Check the second moment for the separate repeated-basis example
    # in paper/pooling.tex by counting the four disjoint phase differences.
    total = first = second = 0
    for c, z in product(range(1, 8), range(6)):
        for phases in product(range(4), repeat=4):
            h = 0
            for j, p in zip(range(0, 8, 2), phases):
                e = cut(c, j+1) - cut(c, j)
                h += (3*p + 2*z*e - 2) % 6 == 0
            total += 1
            first += h
            second += h*h
    m = F(160, 181*total)
    assert m*first == F(1280, 3801) and m*second == F(2240, 3801)
    assert m*(F(first, 160)+F(second, 320**2)) == F(2567, 1216320)
    print("Repeated pair basis, exact exponential base 1 + 2567/1216320.")


if __name__ == "__main__":
    law()
    dial()
    projective()
    matching()
    independent_count()
