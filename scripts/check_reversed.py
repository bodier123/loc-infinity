"""Exact one-copy input for REALIGNMENT.md, using Python integers only.

The two small matrices are from Faisal, arXiv:2611.34921v2, Sec. VI,
'The state of the first version'. Check the full Choi inequalities (5)
independently by splitting the integer matrices into connected components.
The basis order is input A, input B, output A, output B.
"""

from collections import defaultdict
from itertools import product

D = 8
PLUS4 = ((44, -81, 89), (-81, 150, -162), (89, -162, 190))
MINUS2 = ((17, 12, 32), (12, 18, 0), (32, 0, 114))


def choi8():
    """Eight times the Choi matrix of L tensor M."""
    result = defaultdict(int)
    for i, j, a, b in product(range(D), repeat=4):
        row = (i, j, a, b)
        for x, y, weight in ((i, a, 5), (a, i, -3)):
            result[row, (x, j, y, b)] += 8 * weight * 18
            if j == b:
                for z in range(D):
                    result[row, (x, z, y, z)] += 8 * weight * 37
    return result


def columns(x, y, t):
    """One summand of each of S T_0, S T_1, S T_2 at |x,y>."""
    return ((t, t, x, y), (t, x, t, y), (t, y, x, t))


def certificate8():
    """Return 8 Q and its partial transpose on both inputs."""
    pt = defaultdict(int)
    for x, y, t, s in product(range(D), repeat=4):
        for m, row in enumerate(columns(x, y, t)):
            for flip in (1, -1):
                u, v = (x, y) if flip == 1 else (y, x)
                for n, col in enumerate(columns(u, v, s)):
                    pt[row, col] += PLUS4[m][n] + flip * 2 * MINUS2[m][n]
    q = {(c[:2] + r[2:], r[:2] + c[2:]): w for (r, c), w in pt.items()}
    return q, pt


def rank_psd(a):
    """Fraction-free Schur complements. A zero pivot must have zero row."""
    prev = 1
    rank = 0
    for k, row in enumerate(a):
        pivot = row[k]
        assert pivot >= 0
        if not pivot:
            assert not any(row[k:])
            continue
        rank += 1
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                val = pivot * a[i][j] - row[i] * row[j]
                entry, residue = divmod(val, prev)
                assert residue == 0
                a[i][j] = a[j][i] = entry
        prev = pivot
    return rank


def check_psd(name, entries):
    edges = defaultdict(set)
    for (x, y), z in entries.items():
        assert entries.get((y, x), 0) == z
        if z:
            edges[x].add(y)
    unseen = set(product(range(D), repeat=4))
    rank = 0
    width = 0
    while unseen:
        todo = [unseen.pop()]
        for i in todo:
            fresh = edges[i] & unseen
            todo.extend(fresh)
            unseen.difference_update(fresh)
        width = max(width, len(todo))
        rank += rank_psd([[entries.get((i, j), 0) for j in todo] for i in todo])
    print(f"{name} is PSD with rank {rank} of {D**4}, largest block {width}.")


def apply_v(entries):
    """Right product with V sending |a,b> to sum_i |i,i,a,b>."""
    result = defaultdict(int)
    for (row, col), weight in entries.items():
        if col[0] == col[1]:
            result[row, col[2:]] += weight
    return {k: x for k, x in result.items() if x}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    j = choi8()
    q, pt = certificate8()
    keys = j.keys() | q.keys()
    diff = {k: j.get(k, 0) - q.get(k, 0) for k in keys}
    assert not apply_v(diff)
    image = defaultdict(int)
    for (row, col), weight in apply_v(j).items():
        if row[0] == row[1]:
            image[row[2:], col] += weight
    for a, b, c, d in product(range(D), repeat=4):
        target = 23 * ((a, b) == (c, d)) - 3 * ((a, b) == (d, c))
        assert image[(a, b), (c, d)] == 8 * 37 * target
    print("Checked (J - Q)V = 0 and V* J V = 37 (23 I - 3 F).")
    check_psd("J - Q", diff)
    check_psd("J + Q", {k: j.get(k, 0) + q.get(k, 0) for k in keys})
    check_psd("Input transpose of Q", pt)


if __name__ == "__main__":
    main()
