"""Exact supplementary checks for the six-phase proof.

The probe check convolves twelve angular bins, separately for the positive
and amplified contributions.  Elements of Q(sqrt(3)) are pairs of Fractions.
No floating-point sign decisions and no enumeration of long words.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def cut(a, j):
    return (a & j).bit_count() % 2


def gain(a, i, j):
    return F(1) if cut(a, i) == cut(a, j) else -F(81, 80)


# Each quarter phase occurs independently. Its average forces equal
# positive and negative multiplicities at each coordinate in this moment.
for i, k, j, l in product(range(8), repeat=4):
    v = F(0)
    if sorted((i, j)) == sorted((k, l)):
        v += F(160, 181 * 64 * 7) * sum(gain(a, i, k) for a in range(1, 8))
    if i == k and j == l and i != j:
        v += F(3, 1448)
    assert v == F(23 * (i == k and j == l) - 3 * (i == l and j == k), 1448)
print("All 4096 entries of the one-site representation agree exactly.")

for n in range(1, 16):
    assert (8 - 7 * F(81, 80)**(2*n) < 0) == (n >= 6)
    assert (1 - F(3, 4) * F(81, 80)**(2*n) < 0) == (n >= 12)
print("Exact scalar-table and fixed-cut thresholds agree through n=15.")


def step(squared):
    q = [F(0)] * 12
    for a, r0, r1, h in product(range(1, 8), range(4), range(4), range(6)):
        k = (3*(r1-r0) + 2*h*(cut(a, 1)-cut(a, 0))) % 12
        q[k] += gain(a, 1, 0)**squared / (7*4*4*6)
    return q


def conv(a, b):
    return [sum(a[i]*b[(j-i) % 12] for i in range(12)) for j in range(12)]


def negative(a, b):
    if a < 0:
        return b <= 0 or a*a > 3*b*b
    return b < 0 and a*a < 3*b*b


def sine(j, k):
    # |sin(pi*j/6)| raised to the odd power k.
    j %= 6
    if j == 0:
        return F(0), F(0)
    if j == 3:
        return F(1), F(0)
    if j % 2 == 1:
        return F(1, 2**k), F(0)
    return F(0), F(3**(k//2), 2**k)


p, q = step(0), step(2)
s, t = [F(1)] + [F(0)] * 11, [F(1)] + [F(0)] * 11
assert sum(p) == 1 and sum(q) == F(1623, 1600)
for n in range(1, 65):
    s, t = conv(s, p), conv(t, q)
    # Normalize by (1/8)^(3n) * (160/181)^n. Diagonal atoms have zero test.
    a, b = (2*sum(s[j]*sine(j, 1)[i] - t[j]*sine(j, 3)[i] for j in range(12))
            for i in (0, 1))
    r, v = F(1623, 1600)**n, F(3, 7)**n
    assert a == F(2,3) - F(5,12)*r - F(1,4)*v
    assert b == F(1,3) - F(1,4)*r - F(1,12)*v
    assert negative(a, b) == (n >= 27)
    if n in (2, 3, 5, 6, 12, 26, 27, 28):
        print(f"n={n:2d} normalized probe value (display only) {float(a) + 3**0.5*float(b): .12f}")
print("Twelve-bin convolution agrees exactly through n=64. First negative value at n=27.")
