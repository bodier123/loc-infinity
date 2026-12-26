"""Continuous-sphere stabilizer certificates. Generate using scipy, verify
the finite responses with integer/rational arithmetic. See HONEST.md.
"""
import argparse
import itertools
import json
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

from spin_support import Code, catalog, letters


def signs_mod_pauli(axes, table):
    """All 2^n residual sphere parities, modulo equivalent spectra."""
    parity = np.array(list(itertools.product([1,-1],repeat=axes.shape[1])))
    characters = table*table[0]
    unique = {}
    for r in parity:
        signs = np.prod(np.where(axes!=0,r,1),axis=1)
        key = min((signs*h).astype(np.int8).tobytes() for h in characters)
        unique.setdefault(key,[]).append(signs)
    assert len(set(map(len,unique.values())))==1
    return np.array([v[0] for v in unique.values()])


def magnitudes(axes,pairs,n,base=29,diff=12):
    """Conditional means in units of MU/base. Independent fair comparisons."""
    result = []
    for site in range(n):
        bins = []
        for flips in itertools.product([-1,1],repeat=len(pairs[site])):
            amp = np.full(6,base,dtype=np.int64)
            for (i,j),s in zip(pairs[site],flips):
                amp[i]+=s*diff
                amp[j]-=s*diff
            bins.append(amp[axes[:,site]])
        result.append(np.array(bins))
    x = np.ones((1,len(axes)),dtype=np.int64)
    for y in result:
        x = (x[:,None,:]*y[None,:,:]).reshape(-1,len(axes))
    return x


def bin_values(code,pairs):
    # The zero letter has amplitude base, making the denominator uniform.
    axes = letters(code.words,code.n)
    table = code.s.astype(np.int64)
    s = signs_mod_pauli(axes,table)
    m = magnitudes(axes,pairs,code.n)
    states = (s[:,None,:]*m[None,:,:]).reshape(-1,len(axes))
    arr = np.empty((len(states),len(table),code.dim),dtype=np.int32)
    for i in range(code.dim):
        mask = np.flatnonzero(code.cls==i)
        arr[:,:,i] = states[:,mask]@table[:,mask].T
    return arr


def schemes(code, tries=4):
    yield [[] for _ in range(code.n)]
    yield [[[2,3],[4,5]] for _ in range(code.n)]
    rng = np.random.default_rng(89)
    axes = letters(code.words,code.n)
    for trial in range(tries):
        pairs = []
        for site in range(code.n):
            groups = [int(j) for j in range(1,6) if np.any(axes[:,site]==j)]
            if trial == 0:
                groups = sorted(groups,key=lambda j:-(axes[:,site]==j).sum())
            if trial>=2:
                rng.shuffle(groups)
            pairs.append([list(x) for x in zip(groups[::2],groups[1::2])])
        yield pairs


def exact_check(code,arr,strength,certificate):
    """Integer feasibility check. No numerical optimizer involved."""
    states = len(arr)
    den = 29**code.n*states
    total = F()
    numerators = [F() for _ in range(code.dim)]
    for weight,choices in certificate:
        assert isinstance(weight,int) and weight>=0
        assert len(choices)==states and min(choices)>=0 and max(choices)<arr.shape[1]
        w = F(weight,10**11)
        total += w
        g = arr[np.arange(states),choices].sum(axis=0,dtype=np.int64)
        for j,v in enumerate(g):
            numerators[j] += w*int(v)
    for j,m in enumerate(code.den):
        actual = numerators[j]/den
        wanted = (strength*F(8,3))**int(code.k[j])*int(m)
        total += abs(wanted-actual)
    return total


def attempt(code,pairs,strength):
    arr = bin_values(code,pairs)
    pts = np.r_[np.eye(code.dim),-np.eye(code.dim)]
    target = code.den*(float(strength)*8/3)**code.k
    controls = []
    for _ in range(80):
        lp = linprog(np.ones(len(pts)),A_eq=pts.T,b_eq=target,method='highs')
        if not lp.success:
            raise RuntimeError(lp.message)
        if lp.fun<=1.000000001:
            cert = [(int(round(w*10**11)),c.tolist()) for w,c in
                    zip(lp.x[2*code.dim:],controls) if w>0]
            cost = exact_check(code,arr,strength,cert)
            if cost<=1:
                return float(cost),cert
        v = lp.eqlin.marginals
        best = np.argmax((arr@v),axis=1)
        point = arr[np.arange(len(best)),best].mean(axis=0)/29**code.n
        if point@v<1+1e-8:
            return lp.fun,None
        pts = np.vstack((pts,point))
        controls.append(best)
    return lp.fun,None


def generate(item,strength):
    code = Code(item)
    best = float('inf')
    for i,pairs in enumerate(schemes(code,12)):
        cost,cert = attempt(code,pairs,strength)
        best = min(best,cost)
        if cert is not None:
            print(f"{item['id']} n={code.n} try={i} cost={cost:.10f} "
                  f"rules={len(cert)} branches={len(cert[0][1]) if cert else 0}",flush=True)
            return dict(id=item['id'],pairs=pairs,cert=cert)
    print(f"{item['id']} n={code.n} failed {best:.9f}",flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('codes')
    parser.add_argument('output')
    parser.add_argument('--strength',default='1/3')
    parser.add_argument('--verify',action='store_true')
    args = parser.parse_args()
    with open(args.codes) as f:
        cat = catalog(json.load(f))
    t = F(args.strength)
    if args.verify:
        with open(args.output) as f:
            data=json.load(f)
        assert len(cat)==len(data)
        costs=[]
        for j,(item,record) in enumerate(zip(cat,data)):
            code = Code(item)
            assert record['id']==item['id']==j
            pairs=record['pairs']
            assert len(pairs)==code.n
            for site in pairs:
                indices=sum(site,[])
                assert len(indices)==len(set(indices)) and set(indices)<=set(range(1,6))
            arr=bin_values(code,pairs)
            cost=exact_check(code,arr,t,record['cert'])
            assert cost<=1
            costs.append(cost)
        print(f'{len(costs)} exact checks, max cost {float(max(costs)):.10f}')
    else:
        data=[generate(item,t) for item in cat]
        with open(args.output,'w') as f:
            json.dump(data,f,separators=(',',':'))
            f.write('\n')
