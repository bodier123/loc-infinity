"""Dual tests of the independent S^4 prior with unrestricted Alice scores.

numpy, scipy, python-igraph. Run after spin_codes.py (see SPIN.md).
The group calculation is exact. Sphere averages and optimization are
numerical. No grid of points replaces the prior in the analytic tests.
"""
import argparse
import itertools
import json
import math
from collections import Counter

import numpy as np
from scipy.optimize import minimize
from scipy.special import ndtri
from scipy.stats import qmc

from spin_codes import bracket, canonical, edges_for, incidence, independent, span

MU = 3/8  # expected absolute value of a coordinate of S^4


def active(basis, n):
    """Non-constant spin words in the stabilizer."""
    return [int(w) for w in span(basis)[1:]
            if all(((int(w) >> (4*i)) & 15) in (0,1,2,4,8,15)
                   for i in range(n))]


def components(words):
    """Split the binary vector matroid using fundamental circuits.

    On different components all eigenvalue choices are independent, so
    the support function is additive, even at a fixed word of labels.
    """
    basis = list(independent(words))
    indices = {w:i for i,w in enumerate(span(basis))}
    groups = [{g} for g in basis]
    for w in words:
        if w in basis:
            continue
        idx = indices[w]
        circuit = {g for j,g in enumerate(basis) if idx & (1<<j)}
        parts = [p for p in groups if not circuit.isdisjoint(p)]
        groups = [p for p in groups if circuit.isdisjoint(p)]
        groups.append({w}.union(*parts))
    return [sorted(p) for p in groups]


def pattern(words, n):
    """Remove unused registers and encode the spin axes."""
    sites = [i for i in range(n) if any((w >> (4*i)) & 15 for w in words)]
    return sorted(sum(((w >> (4*i)) & 15) << (4*j) for j,i in enumerate(sites))
                  for w in words), len(sites)


def symmetries(words, n):
    """Orbits of monomials under the spin-axis and site stabilizer."""
    g, colors = incidence(n,[edges_for(w,n) for w in words])
    orbits = np.arange(len(words))
    for perm in g.automorphism_group(color=colors):
        for i,j in enumerate(perm[6*n:]):
            hi,lo = sorted([orbits[i],orbits[j-6*n]], reverse=True)
            orbits[orbits == hi] = lo
    return np.unique(orbits, return_inverse=True)[1]


def catalog(codes):
    distinct = {}
    for k, data in codes.items():
        n = int(k)
        for pos,(rows, weight) in enumerate(data):
            assert all(not bracket(x,y,n) for x in rows for y in rows)
            assert len(set(span(rows))) == 4**n
            for group in components(active(rows,n)):
                words,m = pattern(group,n)
                key = canonical([edges_for(w,m) for w in words], m)
                if key not in distinct:
                    distinct[key] = dict(n=m,words=words,id=len(distinct),
                                         first=[n,pos], instances=[0]*5)
                distinct[key]['instances'][n] += weight
    return list(distinct.values())


def gamma_phase(w,n):
    # gamma_5 = -gamma_1 gamma_2 gamma_3 gamma_4 in spin_tilt.py.
    return (-1)**sum(((int(w) >> (4*i)) & 15) == 15 for i in range(n))


def phase_product(u,v,n):
    """Sign in multiplying two ascending gamma monomials."""
    inv = 0
    for i in range(n):
        a,b = (int(u) >> (4*i)) & 15, (int(v) >> (4*i)) & 15
        for j in range(1,4):
            if a & (1<<j):
                inv += (b & ((1<<j)-1)).bit_count()
    return (-1)**inv


def characters(words,n):
    """Joint spectrum including Clifford multiplication signs."""
    basis = list(independent(words))
    masks = {0:(0,1)}
    for i,g in enumerate(basis):
        for u,(idx,phase) in list(masks.items()):
            d = gamma_phase(g,n) * phase_product(u,g,n)
            masks[u^g] = (idx + (1<<i), phase*d)
    out = []
    for w in words:
        idx,phase = masks[w]
        out.append([phase * gamma_phase(w,n) * (-1)**((idx&j).bit_count())
                    for j in range(len(masks))])
    return np.array(out,dtype=float).T


def letters(words,n):
    return np.array([[0 if not ((w >> (4*i)) & 15) else
                      5 if ((w >> (4*i)) & 15) == 15 else
                      ((w >> (4*i)) & 15).bit_length()
                      for i in range(n)] for w in words])


def points(n, power, seed, reduced=False):
    """Scrambled Sobol for product spheres, with optional sign quotient."""
    unit = qmc.Sobol(n*(5+int(reduced)),seed=seed).random_base2(power)
    # A scrambled 30-bit coordinate can land exactly on zero.
    x = ndtri(np.maximum(unit[:,:5*n],2.**-31)).reshape(-1,n,5)
    x /= np.linalg.norm(x,axis=2,keepdims=True)
    if reduced:
        # An even number of flips on each site is a Pauli symmetry.
        x = abs(x) * np.where(unit[:,5*n:,None] < .5,1.,-1.)
    return x


def monomials(words,n,zs):
    p = np.ones((len(zs),len(words)))
    for i,axis in enumerate(letters(words,n).T):
        mask = axis != 0
        p[:,mask] *= zs[:,i,axis[mask]-1]/MU
    return p


class Code:
    """Orbit-normalized coordinates. The target per orbit is (t/MU)^order."""
    def __init__(self,item):
        words,n = item['words'],item['n']
        self.n,self.words = n,words
        self.cls = symmetries(words,n)
        self.den = np.bincount(self.cls)
        self.dim = len(self.den)
        self.s = characters(words,n)
        self.order = (letters(words,n) != 0).sum(axis=1)
        self.k = self.order[np.unique(self.cls,return_index=True)[1]]
        assert np.all(self.order == self.k[self.cls])

    def sample(self,power,seed=0,reduced=False):
        z = points(self.n, power, seed, reduced)
        self.m = monomials(self.words,self.n,z)
        return self

    def support(self,v,control=True):
        coeff = (v/self.den)[self.cls]
        z = self.m
        hyp = (z*coeff) @ self.s.T
        ids = np.argmax(hyp,axis=1)
        avg = z*self.s[ids]
        if control:
            # E|z^w|/MU^|w| is exactly one, so only estimate the loss
            # from failing to align the signs. This control variate is
            # linear in v, leaving the objective convex.
            avg += 1-np.abs(z)
        grad = np.bincount(self.cls,weights=avg.mean(axis=0))/self.den
        return grad@v,grad

    def separate(self,t,v0=None,maxiter=60):
        """Minimize support under v dot target = 1 (unrestricted signs)."""
        target = (t/MU)**self.k
        if v0 is None:
            v0 = self.den * target
        v0 = v0 / (target@v0)
        if self.dim == 1:
            return self.support(v0)[0],v0
        proj = np.eye(self.dim) - np.outer(target,target)/(target@target)
        def fun(y):
            score,grad = self.support(v0 + proj@y)
            return score,proj@grad
        ans = minimize(fun,np.zeros(self.dim),method='BFGS',jac=True,
                       options={'gtol':2e-6,'maxiter':maxiter})
        return ans.fun,v0+proj@ans.x

    def threshold(self,t0=.35,steps=6,control=True):
        t = t0
        v = None
        for i in range(steps):
            score,v = self.separate(t,v,maxiter=60 if i==0 else 25)
            v = v/np.sum(abs(v))
            score,g = self.support(v,control)
            t1 = crossing(v,self.k,score)
            if abs(t1-t) < 3e-6:
                t = t1
                break
            t = t1
        return t,v,g


def crossing(v,k,score):
    for s in sorted(np.roots(np.bincount(k,weights=v)[::-1] -
                             np.r_[np.zeros(int(max(k))),score]),key=lambda x:x.real):
        if abs(s.imag)<1e-7 and s.real>0:
            return float(MU*s.real)
    return 1.0


def scan_one(item, power=11, seed=831):
    code = Code(item)
    code.sample(power,seed,True)
    t,v,g = code.threshold()
    return dict(item, threshold=t, coef=v.tolist(), grad=g.tolist(), k=code.k.tolist(),
                order=code.order.tolist(), classes=code.cls.tolist(), outcomes=len(code.s))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('codes')
    parser.add_argument('output')
    parser.add_argument('--power',type=int,default=11)
    parser.add_argument('--seed',type=int,default=831)
    parser.add_argument('--cutoff',type=float,default=1.0)
    parser.add_argument('--initial')
    args = parser.parse_args()
    with open(args.codes) as f:
        cat = catalog(json.load(f))
    print('Distinct components',Counter(x['n'] for x in cat),flush=True)
    if args.initial:
        with open(args.initial) as f:
            old = {x['id']:x['threshold'] for x in json.load(f)}
        cat = [x for x in cat if old[x['id']] <= args.cutoff]
    results = []
    for item in cat:
        ans = scan_one(item,args.power,args.seed)
        print(f"id={item['id']} n={item['n']} terms={len(item['words'])} "
              f"orbits={1+max(ans['classes'])} outcomes={ans['outcomes']} "
              f"t={ans['threshold']:.8f}",flush=True)
        results.append(ans)
    with open(args.output,'w') as f:
        json.dump(results,f)
        f.write('\n')


if __name__ == '__main__':
    main()
