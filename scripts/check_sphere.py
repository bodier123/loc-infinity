"""Exact checks for the alternative prior, using only Python integers and fractions.

Every unordered triple is checked directly. This does not require the symmetry
reduction used in Lean. Verify positive definiteness by principal determinants
rather than the divisions implicit in the Lean Schur complement.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


if not __debug__:
    raise RuntimeError("Enable assertions to run this check.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in m[1:]])
               for i, a in enumerate(m[0]))


def orbit(seed, radius, size):
    nodes = sorted(set(p for x in permutations(seed)
                       for p in product(*[(a, -a) for a in x])))
    assert len(nodes) == size
    assert all(dot(x, x) == radius**2 for x in nodes)
    assert all(sum(x[j] for x in nodes) == 0 for j in range(3))
    assert all(sum(x[j]*x[k] for x in nodes) == (j == k)*(size//3)*radius**2
               for j, k in product(range(3), repeat=2))
    diag = sum((181-183*F(z, radius)**2)/1086 for _, _, z in nodes)/size
    entries = diag/8, (1-diag)/56, (-F(1, 181)-diag)/56
    assert entries == tuple(F(x, 1448) for x in (20, 23, -3))
    print(size, "unit vectors. The three surviving entries are 20, 23, -3 divided by 1448.")
    return nodes


def certify(nodes, radius, weights, a, b, f, multipliers):
    c = a * radius**2 * sum(weights)
    d = [b*radius*sum(h*x[j] for h, x in zip(weights, nodes)) for j in range(3)]
    mat = [[f*sum(h*x[j]*x[k] for h, x in zip(weights, nodes))
            for k in range(3)] for j in range(3)]
    assert c > 0 and c*c > dot(d, d)
    # Lorentz-form residual: multiply the entire matrix by 10000,
    # then subtract k*c² times (1 - ||x||²).
    cols = [d] + mat
    lead = [c] + d
    residual = [[10000*(lead[i]*lead[j]-dot(a, b)) for j, b in enumerate(cols)]
                for i, a in enumerate(cols)]
    for k in multipliers:
        matrix = [row.copy() for row in residual]
        for i in range(4):
            matrix[i][i] += (-1 if i == 0 else 1)*k*c*c
        if all(det([row[:n] for row in matrix[:n]]) > 0 for n in range(1, 5)):
            return True
    return False


def planes(nodes, radius, *tests):
    total = 0
    for a, b, c in combinations(nodes, 3):
        weights = [abs(det([sub(b, a), sub(c, a), sub(x, a)])) for x in nodes]
        for test in tests:
            assert certify(nodes, radius, weights, *test), (a, b, c, test)
        total += 1
    assert total == comb(len(nodes), 3)
    print("Positive principal minors for all", total, "unordered triples, without orbit reduction.")


def slack(n, k, alpha, beta, first, forward, reverse):
    equal = (first if k == 0 else forward)*alpha if k % 2 == 0 else (
        -beta*reverse if k == 1 else 0)
    unequal = -(first if k == 1 else forward) if k % 2 == 1 else (
        reverse if k == 2 else 0)
    return (-1)**k - (n-k)*equal - k*unequal


# Replay the original 29-copy construction as an independent regression.
planes(orbit((23, 10, 10), 27, 24), 27,
       (13, 19, 25, (5400, 7300, 8500, 9300, 9800, 9997)))
for k in range(30):
    assert slack(29, k, F(19, 3*182), F(6, 19*182), F(99, 100), F(1, 3), F(1, 4)) >= 0

# The 30-copy construction certifies both comparisons on the new orbit.
nodes = orbit((45, 80, 156), 181, 48)
planes(nodes, 181, (21, 31, 41, (5750, 7610, 9560, 8890, 9980, 9870)), (3, -1, -5, (7960,)))
slacks = []
for n in range(31):
    first = F(122, 125) if n == 30 else F(1003, 1000)
    for k in range(n+1):
        gap = slack(n, k, F(31, 5*182), F(1, 365), first, F(67, 200), F(67, 200))
        slacks.append((gap, n, k))
assert min(slacks) == (F(29, 11375), 30, 0)
assert min(slacks)[0] > F(1,400)
print("All 496 distance budgets passed. Minimum slack, length and distance", min(slacks))

# A normalized binary measurement with effects (1 ± d.p/‖d‖)/2 and
# gap d.p on Bob's side. This pair alone also gives the full row ratio.
axis = (80, -201, 80)
vals = [abs(dot(axis, v)) for v in nodes]
q = F(sum(u**3 for u in vals), sum(vals)*181**2*dot(axis, axis))
ratio = 2*(1+q)/(1-q)
assert F(619, 100) < ratio < F(31, 5)
print("A binary affine slice forces a forward constant at least", ratio)

for n, r, base in [(6, 15, F(81, 80)), (12, F(29, 4), F(81, 80)),
                   (15, F(23, 4), F(81, 80)), (16, F(161, 30), F(81, 80)),
                   (31, F(309, 100), F(183, 181))]:
    assert 0 < 1+r-(r-1)*base**(2*n-2)
    assert 0 > 1+r-(r-1)*base**(2*n)
print("The abstract tables first turn negative at 6, 12, 15, 16 and 31.")
