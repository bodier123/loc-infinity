"""Exact finite checks for the projection law and arithmetic in MATCHING.md."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import floor


def moments():
    # Work with upper triangular entries of 2P. One permutation gets
    # weight 4 for the coordinate frame and weight 6 for each of the
    # four choices of signs in the two planes of the other frame.
    mass = 0
    first, second = {}, {}
    for p in permutations(range(5)):
        a, b, c, d, e = p
        triples = [(4, {(i, i): 2 for i in (a, b, c)})]
        for r, s in product((-1, 1), repeat=2):
            projection = {(i, i): 1 for i in p}
            projection[a, a] = 2
            projection[tuple(sorted((b, c)))] = r
            projection[tuple(sorted((d, e)))] = s
            triples.append((6, projection))
        for weight, projection in triples:
            mass += weight
            for i, x in projection.items():
                first[i] = first.get(i, 0) + weight * x
                for j, y in projection.items():
                    second[i, j] = second.get((i, j), 0) + weight * x * y

    indices = [(i, i) for i in range(5)] + list(combinations(range(5), 2))
    for i in indices:
        assert F(first.get(i, 0), 2 * mass) == F(3, 5) * (i[0] == i[1])
        for j in indices:
            expected = F(12, 35) * (i[0] == i[1] and j[0] == j[1])
            if i == j:
                expected += F(3, 35) if i[0] == i[1] else F(3, 70)
            assert F(second.get((i, j), 0), 4 * mass) == expected


def threshold():
    var = F(3, 35) * (F(1, 2) - F(1, 5))
    b2 = F(27, 16)
    eps = b2 * F(3, 5) - 1
    assert var * b2**2 == (1 + eps)**2 / 14
    assert 2 * (1 + F(17, 12))**2 <= 12 and F(17, 12)**2 >= 2
    quadratic = var * b2**2 / 12
    bound = 1 + (eps / 2)**2 / (4 * quadratic)
    assert bound == F(4381, 4374)
    limit = (2 * bound**2 - 1) * 5 / (9 * b2)
    assert limit == F(385088920, 1162261467)
    assert F(331327270957, 10**12) < limit < F(331327270958, 10**12)
    assert F(21, 100) < limit < F(83, 250) < F(1, 3)
    # An explicit block length for the stated full-rank example.
    # Raise a small rational improvement to 2^16 by repeated
    # squaring with downward rounding, keeping the integers small.
    ratio = (1 + F(9, 5) * b2 * F(83, 250)) / (2 * bound**2)
    lower = ratio
    for _ in range(16):
        lower = F(floor(lower**2 * 10**6), 10**6)
    assert lower > (24 * 2**16)**2
    return limit


if __name__ == "__main__":
    moments()
    print("Projection moments verified. Necessary t <=", threshold())
