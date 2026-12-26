"""Check the t=1/3 certificates independently of the numerical search.

Run with Python (assertions enabled) and igraph 1.0.0. No numerical
optimization or integration. Graph routines propose permutations only.
The replay checks these permutations on the actual binary words. It
does not need an orbit count from a graph library.
"""
import argparse
import itertools as it
import json
import math
from fractions import Fraction
from pathlib import Path

import igraph


if not __debug__:
    raise RuntimeError("This checker requires Python assertions")

AXES = (1,2,4,8,15)
LETTER = {w:j for j,w in enumerate((0,)+AXES)}


def digits(word,n):
    assert 0<=word<16**n
    return tuple((word >> (4*j)) & 15 for j in range(n))


def sigma(w):
    return -1 if w.bit_count() % 2 else 1


def linear(rows):
    vs = [0]
    for v in rows:
        vs += [u^v for u in vs]
    return vs


def pivots(words):
    table = {}
    for x in words:
        r = x
        while r and r.bit_length() in table:
            r ^= table[r.bit_length()]
        if r:
            table[r.bit_length()] = r
            yield x


def rref(words):
    # Canonical Gaussian elimination over F_2.
    out = []
    for w in words:
        for x in out:
            w = min(w,w^x)
        if w:
            out = sorted([min(x,x^w) for x in out]+[w],reverse=True)
    return tuple(out)


def commutator(w,v):
    # A generator anticommutes with the other three on its own site.
    result = 1
    while w:
        j = (w&-w).bit_length()-1
        result *= sigma(v&((15 << (4*(j//4)))^(1<<j)))
        w &= w-1
    return result


def pauli(word,n):
    """Represent products as i^p X^x Z^z on the 2n physical qubits."""
    phase,x,z = 0,0,0
    for j,m in enumerate(digits(word,n)):
        p,a,b = ((0,0,0),(0,1,0),(1,1,1),(0,2,1),(1,2,3),(0,0,3))[LETTER[m]]
        phase += p
        x |= a << (2*j)
        z |= b << (2*j)
    return phase%4,x,z


def characters(words,n):
    # Multiply the individual two-qubit Paulis instead of multiplying
    # Clifford words in the five-axis convention used during the search.
    generators = list(pivots(words))
    table = {0:(0,0,0,0)}
    for j,g in enumerate(generators):
        p,x,z = pauli(g,n)
        for w,(q,y,t,mask) in list(table.items()):
            table[w^g] = ((p+q+2*(z&y).bit_count())%4,x^y,z^t,mask | (1<<j))
    terms = []
    for w in words:
        p,x,z = pauli(w,n)
        q,y,t,mask = table[w]
        assert (x,z)==(y,t) and (p-q)%2==0
        terms.append((1 if p==q else -1,mask))
    return [[c*sigma(a&mask) for c,mask in terms] for a in range(len(table))]


def at_site(m):
    m = m if m.bit_count()<=2 else m^31
    return tuple(j for j in range(5) if m&(1<<j))


SITES = [at_site(m) for m in range(16)]


def graph(words,n):
    colors = [0]*n+[1]*(5*n)+[2]*len(words)
    edges = [(i,n+5*i+j) for i in range(n) for j in range(5)]
    for j,w in enumerate(words):
        x = w
        while x:
            site = ((x&-x).bit_length()-1)//4
            m = (x>>(4*site))&15
            edges.extend((6*n+j,n+5*site+k) for k in SITES[m])
            x ^= m<<(4*site)
    g = igraph.Graph(n=len(colors),edges=edges)
    return g,colors


def action(perm,n):
    """Convert a proposed permutation to a verified site/axis action."""
    assert sorted(perm[:n])==list(range(n))
    images = []
    for site in range(n):
        u = [perm[n+5*site+j]-n-5*perm[site] for j in range(5)]
        assert sorted(u)==list(range(5))
        images.append(linear([AXES[i]<<(4*perm[site]) for i in u[:4]]))

    def change(w):
        y = 0
        for local in images:
            y |= local[w & 15]
            w >>= 4
        assert w==0
        return y
    return change


def standardized(g,colors,n):
    """Order the sites and the children of each site by a graph labeling."""
    order = g.canonical_permutation(color=colors)
    index = {node:j for j,node in enumerate(order)}
    perm = [None]*(6*n)
    for k,i in enumerate(sorted(range(n),key=index.get)):
        perm[i] = k
        for r,j in enumerate(sorted(range(n+5*i,n+5*i+5),key=index.get)):
            perm[j] = n+5*k+r
    return action(perm,n)


def automorphisms(words,n,g,colors):
    original = set(words)
    for perm in g.automorphism_group(color=colors):
        change = action(perm,n)
        assert set(map(change,words))==original
        yield change


def equivalence(indices, permutations):
    # Only use explicitly verified identifications, no orbit sizes.
    labels = list(range(indices))
    for perm in permutations:
        assert sorted(perm)==list(range(indices))
        for i,j in enumerate(perm):
            a,b = labels[i],labels[j]
            if a!=b:
                labels = [a if x==b else x for x in labels]
    return labels


def component_key(words,n):
    g,c = graph(words,n)
    change = standardized(g,c,n)
    return n,tuple(sorted(map(change,words)))


def parity_reps(axes,table,n):
    # The leading even-flip quotient leaves one sign per sphere.
    # Two parity vectors differing by a spectral character have exactly
    # the same choices of signed monomials. Keep one per class.
    covered = set()
    groups = {}
    for s in it.product([1,-1],repeat=n):
        h = tuple(math.prod(a for a,j in zip(s,w) if j) for w in axes)
        if h not in covered:
            for a in table:
                choice = tuple(x*y*z for x,y,z in zip(h,a,table[0]))
                covered.add(choice)
                groups[choice] = h
    counts = {}
    for s in it.product([1,-1],repeat=n):
        h = tuple(math.prod(a for a,j in zip(s,w) if j) for w in axes)
        counts[groups[h]] = counts.get(groups[h],0)+1
    assert len(set(counts.values()))==1
    return list(counts)


def replay_component(d):
    n,words,pairs = d['n'],d['words'],d['pairs']
    assert 1<=n<=4 and words==sorted(set(words)) and min(words)>0
    assert all(commutator(a,b)==1 for a in words for b in words)
    assert len(pairs)==n and len(words)<=35
    assert 41**2<2*29**2 and 41+17==58
    axes = [[LETTER[x] for x in digits(w,n)] for w in words]
    ctrl = characters(words,n)
    g,c = graph(words,n)
    perms = [[words.index(h(w)) for w in words] for h in automorphisms(words,n,g,c)]
    orbits = equivalence(len(words),perms)
    parity = parity_reps(axes,ctrl,n)
    bins = []
    for site in pairs:
        indices=sum(site,[])
        assert len(indices)==len(set(indices)) and set(indices)<=set(range(1,6))
        amp=[]
        for bits in it.product([-1,1],repeat=len(site)):
            row = [29]*6
            for b,(x,y) in zip(bits,site):
                row[x],row[y] = 29+b*12,29-b*12
            amp.append(row)
        bins.append(amp)
    branches = len(parity)*math.prod(map(len,bins))
    scale = 10**11
    totals = [0]*len(words)
    mass = Fraction()
    for weight,choices in d['cert']:
        assert type(weight) is int and weight>=0 and len(choices)==branches
        mass += Fraction(weight,scale)
        for choice,(sign,*amps) in zip(choices,it.product(parity,*bins)):
            assert type(choice) is int and 0<=choice<len(ctrl)
            for i,w in enumerate(axes):
                mag = math.prod(a[j] for a,j in zip(amps,w))
                totals[orbits[i]] += weight*mag*sign[i]*ctrl[choice][i]
    # Average over valid axis permutations. Correct every leftover
    # coordinate individually, at unit cost per normalized moment.
    for j in sorted(set(orbits)):
        power = n-axes[j].count(0)
        assert all(n-axes[i].count(0)==power for i,a in enumerate(orbits) if a==j)
        want = orbits.count(j)*Fraction(8,9)**power
        have = Fraction(totals[j],branches*scale*29**n)
        mass += abs(want-have)
    assert mass<=1, mass
    return mass


def check_components(basis,n,certified):
    words = sorted(w for w in linear(basis)[1:] if all(x in LETTER for x in digits(w,n)))
    base = list(pivots(words))
    masks = {v:i for i,v in enumerate(linear(base))}
    blocks = []
    for word in words:
        m,part = masks[word],[word]
        rest=[]
        for other,section in blocks:
            if m&other:
                m |= other
                part.extend(section)
            else:
                rest.append((other,section))
        blocks = rest+[(m,part)]
    assert sorted(w for m,b in blocks for w in b)==words
    assert sum(len(rref(b)) for m,b in blocks)==len(base)
    for _,section in blocks:
        active = [i for i in range(n) if any((w>>(4*i))&15 for w in section)]
        compact = [sum(((w>>(4*i))&15)<<(4*j) for j,i in enumerate(active)) for w in section]
        assert component_key(compact,len(active)) in certified

def small_spanning_set(basis,n):
    levels = [[] for _ in range(2*n+1)]
    for w in linear(basis)[1:]:
        weight = sum(len(SITES[j]) for j in digits(w,n))
        levels[weight].append(w)
    out = []
    for group in levels[1:]:
        out.extend(group)
        if len(rref(out))==2*n:
            return out
    raise AssertionError('deficient rank')


def basis_key(basis,n):
    words = small_spanning_set(basis,n)
    g,c = graph(words,n)
    change = standardized(g,c,n)
    # Equality of keys directly exhibits a permutation taking one
    # Lagrangian to the other. No uniqueness of canonical labels needed.
    return rref(map(change,basis))


def dual(basis,n):
    # Choose one binary vector for every commutation pattern.
    images = {0:0}
    for i in range(4*n):
        v = 1<<i
        a = sum((commutator(w,v)==-1)<<j for j,w in enumerate(basis))
        if a not in images:
            images.update({k^a:t^v for k,t in images.items()})
    assert set(images)==set(range(1<<(2*n)))
    return images


def representatives(basis,n):
    words = small_spanning_set(basis,n)
    g,c = graph(words,n)
    lookup = {w:i for i,w in enumerate(linear(basis))}
    actions = []
    for change in automorphisms(words,n,g,c):
        row = [lookup[change(w)] for w in basis]
        # Pull back each binary functional along the verified automorphism.
        actions.append([sum((sigma(mask&p)<0)<<j for j,p in enumerate(row))
                        for mask in range(len(lookup))])
    orbits = equivalence(len(lookup),actions)
    return set(orbits[1:])


def coverage(bases,n):
    """Check closure under both neighbors through every hyperplane."""
    keys = {basis_key(b,n) for b in bases}
    checked = 0
    for basis in bases:
        images = dual(basis,n)
        for mask in representatives(basis,n):
            assert mask>0
            j = mask.bit_length()-1
            outside = basis[j]
            hyperplane = [a^outside if (mask>>i)&1 else a
                          for i,a in enumerate(basis) if i!=j]
            v = images[mask]
            assert commutator(v,outside)==-1
            assert all(commutator(v,w)==1 for w in hyperplane)
            for z in (v,v^outside):
                assert basis_key(hyperplane+[z],n) in keys
                checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=Path(__file__).parent/'data'/'spin_stabilizers.json')
    parser.add_argument('--skip-coverage',action='store_true')
    args = parser.parse_args()
    data = json.loads(args.data.read_text())
    valid = set()
    costs = []
    for record in data['components']:
        costs.append(replay_component(record))
        valid.add(component_key(record['words'],record['n']))
    print(len(costs),'verified components. Largest rational cost',max(costs),flush=True)
    for n in range(1,5):
        bases = data['bases'][str(n)]
        assert bases
        for b in bases:
            assert len(b)==2*n==len(rref(b)) and all(0<w<16**n for w in b)
            assert all(commutator(a,c)==1 for a in b for c in b)
            check_components(b,n,valid)
        print(f'n={n} verified {len(bases)} representatives',flush=True)
        if not args.skip_coverage:
            checked = coverage(bases,n)
            print(f'n={n} closed under both neighbors ({checked} checks)',flush=True)


if __name__=='__main__':
    main()
