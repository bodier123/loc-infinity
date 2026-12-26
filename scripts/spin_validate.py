"""Independent continuous-sphere checks of the three leading codes.

Uses numpy/scipy and spin_support. The codes and the fixed score
coefficients are embedded. No graph enumeration is needed here.
"""
import argparse

import numpy as np
from scipy.integrate import quad
from scipy.special import iti0k0
from scipy.stats import qmc

from spin_support import MU, characters, crossing, monomials, points


def ghz_gaps(n, power=17, seed=0):
    """Integrate out the radii and the first circle angle analytically."""
    if n == 1:
        return 2/np.pi
    if n == 2:
        return 8/np.pi**2
    x = qmc.Sobol(n-1, seed=seed).random_base2(power)
    y = np.zeros((len(x),1))
    for u in x.T:
        y = np.column_stack((y,(y+u[:,None]) % 1))
    y.sort(axis=1)
    gaps = np.diff(y,axis=1,append=1)
    return (2/np.pi)*np.sin((np.pi/2)*gaps).sum(axis=1).mean()


def pair_threshold():
    """The sign parity costs one expected minimum of five magnitudes."""
    def integrand(u):
        # P(|N N'| > u) for independent real standard normals.
        return (1 - 2/np.pi*iti0k0(u)[1])**5
    value = quad(integrand,0,12,epsabs=1e-13,epsrel=1e-13)[0]
    expected_min = value*9*np.pi/128
    return np.sqrt(MU**2 - expected_min/5), expected_min


def encode(word):
    return sum([0,1,2,4,8,15][int(a)] << (4*i) for i,a in enumerate(word))


def leading(n):
    if n == 3:
        cols = ['110 540 450', '324 234 225 335']
    elif n == 4:
        cols = ['1100 1010 0110 1001 0101 0011','1111',
                '3222 2322 2232 3332 2223 3323 3233 2333 '
                '5444 4544 4454 5554 4445 5545 5455 4555']
    else:
        raise ValueError(n)
    return [[encode(w) for w in group.split()] for group in cols]


def geometry(n):
    groups = leading(n)
    words = sum(groups,[])
    table = characters(words,n)
    assert table.shape == ((32,7) if n == 3 else (256,23))
    # At fixed signs of the first (or first two) groups, maximize over
    # the GHZ phases. The independent optimum of the last group has
    # the plain GHZ expected value. It is used as a control variate.
    p = len(words)-len(groups[-1])
    signs, ids = np.unique(table[:,:p],axis=0,return_inverse=True)
    branches = [np.where(ids==i)[0] for i in range(len(signs))]
    lengths = [len(v) for v in groups]
    lab = np.repeat(np.arange(len(groups)),lengths)
    return words, table, p, signs, branches, lab, np.array(lengths)


def frontier(n, power, seed=0):
    words, table, p, signs, branches, lab, lengths = geometry(n)
    z = points(n,power,seed)
    out = np.zeros((len(z),len(lengths),len(branches)))
    for start in range(0,len(z),2048):
        b = out[start:start+2048]
        m = monomials(words,n,z[start:start+2048])
        for j in range(len(lengths)-1):
            mask = lab[:p] == j
            b[:,j] = m[:,:p][:,mask]@signs[:,mask].T/lengths[j]
        score = (m[:,p:] @ table[:,p:].T)/lengths[-1]
        for i,rows in enumerate(branches):
            b[:,-1,i] = np.max(score[:,rows],axis=1)
        b[:,-1] -= b[:,-1].max(axis=1,keepdims=True)
    return out


def mixed(n, ghz, reps, power, seed):
    v = np.array([.011,.989] if n==3 else [.0425,-.0037,.9538])
    k = np.array([2,3] if n==3 else [2,4,4])
    tvals = []
    for r in range(reps):
        f = frontier(n,power,seed+r)
        val = np.max(np.einsum('ijk,j->ik',f,v),axis=1).mean() + v[-1]*ghz
        tvals.append(crossing(v,k,val))
    return np.array(tvals)


def report(name,vals):
    print(f'{name} mean={np.mean(vals):.9f} scramble_sd={np.std(vals,ddof=1):.9f} '
          f'range=({np.min(vals):.9f},{np.max(vals):.9f})',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--power',type=int,default=16)
    parser.add_argument('--reps',type=int,default=8)
    parser.add_argument('--seed',type=int,default=7520)
    args = parser.parse_args()
    print('Bell basis critical point and mean minimum',pair_threshold(),flush=True)
    for n in range(2,7):
        c = np.array([ghz_gaps(n,args.power,args.seed+r) for r in range(args.reps)])
        ref = 2*(np.pi/4)**n*c
        report('n='+str(n)+' GHZ',MU*ref**(1/n))
        if n in (3,4):
            vals = mixed(n,ref.mean(),args.reps,args.power,args.seed+195)
            report('n='+str(n)+' mixed',vals)
    print('GHZ upper bounds', [(n,2**(1/n)*3*np.pi/32) for n in range(2,7)])
