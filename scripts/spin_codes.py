"""Enumerate all two-qubit-per-site stabilizer bases up to spin symmetries.

Optional regeneration step. Run with numpy and python-igraph installed:
    python3 scripts/spin_codes.py --output /tmp/spin-codes.json

A site is a 4-bit symplectic vector, in the basis gamma_1,...,gamma_4.
gamma_5 is their sum.  Permuting these five generators preserves the
symplectic form.  We do NOT identify arbitrary local Clifford images.
"""
import argparse
import json
import math
import time

import numpy as np


def span(rows):
    out = [0]
    for r in rows:
        out.extend([x ^ int(r) for x in out])
    return np.array(out, dtype=np.int32)


def bracket(x, y, n):
    """Mod-2 commutator in the sitewise Clifford basis."""
    c = 0
    for i in range(n):
        a, b = (int(x) >> (4*i)) & 15, (int(y) >> (4*i)) & 15
        c ^= ((a.bit_count() * b.bit_count()) ^ (a & b).bit_count()) & 1
    return c


def independent(words):
    rows = {}
    for w in words:
        u = int(w)
        while u:
            i = u.bit_length() - 1
            if i not in rows:
                rows[i] = u
                yield int(w)
                break
            u ^= rows[i]


def edges_for(word, n):
    """Each local Pauli is a subset of at most two of the five axes."""
    edges = []
    for site in range(n):
        m = (int(word) >> (4*site)) & 15
        if m.bit_count() > 2:
            m ^= 31
        while m:
            low = m & -m
            edges.append(n + 5*site + low.bit_length()-1)
            m -= low
    return tuple(edges)


def incidence(n, neighborhoods):
    import igraph as ig
    edges = [(i, n+5*i+j) for i in range(n) for j in range(5)]
    for j, neighbors in enumerate(neighborhoods):
        edges.extend((6*n+j, v) for v in neighbors)
    colors = [0]*n + [1]*(5*n) + [2]*len(neighborhoods)
    return ig.Graph(n=len(colors), edges=edges), colors


def profile(words, adj, sizes, n):
    """Invariant spanning subset. Include the whole last weight class."""
    lengths = sizes[words]
    order = lengths.argsort()
    words = words[order]
    rows = {}
    cut = None
    for w in words:
        u = int(w)
        while u:
            i = u.bit_length() - 1
            if i not in rows:
                rows[i] = u
                break
            u ^= rows[i]
        if len(rows) == 2*n:
            cut = sizes[w]
            break
    assert cut is not None
    count = (lengths <= cut).sum()
    return [adj[w] for w in words[1:count]]  # remove zero


def canonical(components, n):
    g, color = incidence(n, components)
    perm = g.canonical_permutation(color=color)
    # igraph's canonical vertex numbering is constant on isomorphic
    # colored graphs. Retain every edge, including the site partition.
    g.vs['color'] = color
    fixed = g.permute_vertices(perm)
    return tuple(fixed.vs['color']), tuple(sorted(fixed.get_edgelist()))


def neighbors(basis, n):
    """The two other Lagrangians through each hyperplane, by transvection."""
    k = len(basis)
    b = np.array(basis, dtype=np.int32)
    duals = {}
    for i in range(4*n):
        v = 1 << i
        s = sum(bracket(v, g, n) << j for j,g in enumerate(b))
        while s:
            j = s.bit_length()-1
            if j not in duals:
                duals[j] = (s, v)
                break
            u, w = duals[j]
            s ^= u
            v ^= w
    assert len(duals) == k
    for s in range(1, 1 << k):
        j = s.bit_length()-1
        u, v = s, 0
        while u:
            a, w = duals[u.bit_length()-1]
            u ^= a
            v ^= w
        for d in (v, v ^ b[j]):
            nb = [int(g) ^ int(d) if (s >> i) & 1 else int(g)
                  for i, g in enumerate(b)]
            yield nb


def enumerate_bases(n):
    start = time.monotonic()
    adj = [edges_for(w, n) for w in range(1 << (4*n))]
    sizes = np.array([len(a) for a in adj])
    # Commuting gamma_1 and gamma_2 gamma_3 at every site.
    first = [j << (4*i) for i in range(n) for j in (1,6)]
    group = 120**n * math.factorial(n)
    total = math.prod(2**i+1 for i in range(1,2*n+1))
    reps, seen = [], set()
    count = 0

    def visit(rows):
        nonlocal count
        words = span(rows)
        a = profile(words, adj, sizes, n)
        key = canonical(a, n)
        if key in seen:
            return
        g, colors = incidence(n, a)
        stab = g.count_automorphisms(color=colors)
        assert group % stab == 0
        weight = group // stab
        seen.add(key)
        reps.append((rows, weight))
        count += weight
        assert count <= total, (n, rows, count, total)

    visit(first)
    # The graph is connected: to approach a desired Lagrangian insert
    # any missing vector and retain the hyperplane commuting with it.
    for i, (b, _) in enumerate(reps):
        if count == total:
            break
        if i % 20 == 0:
            print(f'n={n} expanded={i} found={len(reps)} size={count}/{total} '
                  f'time={time.monotonic()-start:.2f}', flush=True)
        for rows in neighbors(b, n):
            visit(rows)
    assert count == total
    print(f'n={n} orbits={len(reps)} size={count} '
          f'time={time.monotonic()-start:.2f}', flush=True)
    return reps


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True)
    parser.add_argument('--last', type=int, default=4)
    args = parser.parse_args()
    result = {}
    for n in range(1,args.last+1):
        result[n] = enumerate_bases(n)
        with open(args.output, 'w') as f:
            json.dump(result, f)
            f.write('\n')
