"""Exact checks for the alternative prior, using only Python integers and fractions.

Every unordered triple is checked directly. This does not require the symmetry
reduction used in Lean. Verify positive definiteness by principal determinants
rather than the divisions implicit in the Lean Schur complement.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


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


nodes = sorted(set(p for x in permutations((23, 10, 10))
                   for p in product(*[(a, -a) for a in x])))
assert len(nodes) == 24
assert all(dot(x, x) == 27**2 for x in nodes)
assert all(sum(x[j] for x in nodes) == 0 for j in range(3))
assert all(sum(x[j]*x[k] for x in nodes) == (j == k)*8*27**2
           for j, k in product(range(3), repeat=2))
diag = sum((181-183*F(z, 27)**2)/1086 for _, _, z in nodes)/24
assert (diag/8, (1-diag)/56, (-F(1, 181)-diag)/56) == tuple(F(x, 1448) for x in (20, 23, -3))
print("24 unit vectors. The three surviving entries are 20, 23, -3 divided by 1448.")


def certify(weights):
    c = 13 * 729 * sum(weights)
    d = [19*27*sum(h*x[j] for h, x in zip(weights, nodes)) for j in range(3)]
    mat = [[25*sum(h*x[j]*x[k] for h, x in zip(weights, nodes))
            for k in range(3)] for j in range(3)]
    assert c > 0 and c*c > dot(d, d)
    # Lorentz-form residual: multiply the entire matrix by 10000,
    # then subtract k*c² times (1 - ||x||²).
    cols = [d] + mat
    lead = [c] + d
    residual = [[10000*(lead[i]*lead[j]-dot(a, b)) for j, b in enumerate(cols)]
                for i, a in enumerate(cols)]
    for k in (5400, 7300, 8500, 9300, 9800, 9997):
        matrix = [row.copy() for row in residual]
        for i in range(4):
            matrix[i][i] += (-1 if i == 0 else 1)*k*c*c
        if all(det([row[:n] for row in matrix[:n]]) > 0 for n in range(1, 5)):
            return True
    return False


total = 0
for a, b, c in combinations(nodes, 3):
    weights = [abs(det([sub(b, a), sub(c, a), sub(x, a)])) for x in nodes]
    assert certify(weights), (a, b, c)
    total += 1
assert total == 2024
print("Positive principal minors for all 2024 unordered triples, without orbit reduction.")

# Group the absolute contributions by number of unequal bits.
alpha, beta = F(19, 3*182), F(6, 19*182)
for k in range(30):
    u = F(99, 100) if k == 0 else F(1, 3)
    v = F(99, 100) if k == 1 else F(1, 3)
    equal = u*alpha if k % 2 == 0 else (-beta/4 if k == 1 else 0)
    unequal = -v if k % 2 == 1 else (F(1, 4) if k == 2 else 0)
    assert (29-k)*equal + k*unequal <= (-1)**k
print("All 30 distance classes pass the budget at 29 copies.")
