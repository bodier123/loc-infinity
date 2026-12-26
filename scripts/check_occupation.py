"""Integer checks for OCCUPATION.md in the monomial and wedge bases.

The boson basis consists of unnormalized monomials, with adjoints
specified algebraically. Matrix transpose in that basis is not adjoint.
Each map below acts on a sparse column. No numerical eigensolver is used.
"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product


def basis(d, r, s):
    for modes in combinations_with_replacement(range(d), r):
        counts = tuple(modes.count(i) for i in range(d))
        for occupied in combinations(range(d), s):
            yield counts, sum(1 << j for j in occupied)


def step(v, operation, i):
    result = {}
    for (a, b), c in v.items():
        if operation in ("B", "b"):
            if operation == "b" and not a[i]:
                continue
            if operation == "b":
                c *= a[i]
            delta = 1 if operation == "B" else -1
            a = a[:i] + (a[i] + delta,) + a[i+1:]
        else:
            assert operation in ("F", "f")
            if bool(b & (1 << i)) != (operation == "f"):
                continue
            if (b & ((1 << i) - 1)).bit_count() % 2:
                c = -c
            b ^= 1 << i
        result[a, b] = c
    return result


def apply(v, *word):
    for op, i in reversed(word):
        v = step(v, op, i)
    return v


def linear(terms):
    counts = defaultdict(int)
    for scale, v in terms:
        for key, value in v.items():
            counts[key] += scale * value
    return {k: c for k, c in counts.items() if c}


def pair(v, d, adjoint=False):
    ops = ("B", "F") if adjoint else ("b", "f")
    return linear((1, apply(v, (ops[0], i), (ops[1], i))) for i in range(d))


def score(v, d):
    return pair(pair(v, d), d, adjoint=True)


def partial_transpose(v, d):
    return linear((1, apply(v, ("B", i), ("b", j), ("F", j), ("f", i)))
                  for i, j in product(range(d), repeat=2))


def transfer(v, d, swap, use_score):
    # D_ij = b_i^* f_j. Sum D_ij X D_kl^* with (k,l)=(i,j) or (j,i).
    def term(i, j):
        k, l = (j, i) if swap else (i, j)
        middle = apply(v, ("F", l), ("b", k))
        if use_score:
            middle = score(middle, d)
        return apply(middle, ("B", i), ("f", j))

    return linear((1, term(i, j)) for i, j in product(range(d), repeat=2))


def check(d, r, s):
    assert 1 <= r and 1 <= s < d
    size = tr = 0
    for key in basis(d, r, s):
        v = {key: 1}
        k = score(v, d)
        j = partial_transpose(v, d)
        size += 1
        tr += k.get(key, 0)
        assert pair(pair(v, d), d) == {}
        assert score(k, d) == linear([(d+r-s, k)])
        assert partial_transpose(j, d) == linear([(r*s, v), (r-s, j)])
        assert transfer(v, d, False, False) == linear([(r*(d-s), v)])
        assert transfer(v, d, True, False) == linear([(r, v), (-1, k)])
        assert transfer(v, d, False, True) == linear(
            [(r*(r-1), v), ((r-1)*(d-s-1), k)])
        assert transfer(v, d, True, True) == linear(
            [(r*(r-1), v), (1-r, k)])
    assert tr*d == size*r*s
    return size


if __name__ == "__main__":
    cases = [(2, 1, 1), (3, 1, 2), (3, 2, 1), (4, 2, 2),
             (4, 2, 3), (4, 3, 2), (5, 3, 3), (6, 2, 2)]
    total = sum(check(*case) for case in cases)
    print(f"Checked the contraction, spectrum identities and four transfer "
          f"formulas on {total} basis columns.")
