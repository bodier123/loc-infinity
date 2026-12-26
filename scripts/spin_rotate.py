"""Search Pauli rotations of the leading stabilizer measurements.

The starting coefficients are fixed on the old words. Optimize the
additional score coefficients and choose the logical angle giving the
largest quantum value at the reference strength. Reflect the perturbation
to reduce the sampling error in the support-function difference.
"""
import argparse
import json

import numpy as np
from scipy.optimize import minimize

from spin_logical import pauli_directions, sector_table
from spin_support import MU, crossing, letters, monomials, points
from spin_validate import leading


def anchor(n):
    if n == 2:
        return 0.3697928230495575, {w: .2 for w in [0x11,0x24,0x42,0xf8,0x8f]}
    groups = leading(n)
    if n == 3:
        t,v = .359889466,[.011,.989]
    else:
        t,v = .346238942,[.0425,-.0037,.9538]
    return t,{w:c/len(g) for g,c in zip(groups,v) for w in g}


class Rotation:
    def __init__(self, item):
        n = self.n = item['n']
        words,r,table = sector_table(item['s'],item['a'],item['b'],n)
        # The two logical answers have opposite A and B signs.
        both = np.concatenate((table, table*np.where((r==1)|(r==2),-1,1)))
        new = (r>=2)&(np.ptp(both,axis=0)!=0)
        old = (r<=1)&(np.array(words)!=0)
        self.old = [w for w,m in zip(words,old) if m]
        self.new = [w for w,m in zip(words,new) if m]
        self.s0,self.s1 = both[:,old].copy(),both[:,new].copy()
        self.t,v = anchor(n)
        assert set(v)==set(self.old)
        self.a = np.array([v[w] for w in self.old])
        self.k0 = np.count_nonzero(letters(self.old,n),axis=1)
        self.k1 = np.count_nonzero(letters(self.new,n),axis=1) if self.new else np.array([],int)
        self.b0,self.b1 = (r[old]==1),(r[new]==2)
        self.cap = ((self.t/MU)**self.k0)@(self.a*self.b0)
        self.target = self.b1*(self.t/MU)**self.k1

    def sample(self,z):
        base = (monomials(self.old,self.n,z)*self.a)@self.s0.T
        self.base = base - base.max(axis=1,keepdims=True)
        self.features = monomials(self.new,self.n,z)

    def penalty(self,x,grad=True):
        pert = (self.features*x)@self.s1.T
        if not grad:
            return np.mean(np.maximum.reduce(self.base+pert,axis=1)+
                           np.maximum.reduce(self.base-pert,axis=1))/2
        top = np.argmax(self.base+pert,axis=1)
        bot = np.argmax(self.base-pert,axis=1)
        g = (self.features*(self.s1[top]-self.s1[bot])).mean(axis=0)/2
        idx = np.arange(len(top))
        val = (self.base[idx,top]+self.base[idx,bot]).mean()/2 + x@g
        return val,g

    def fit(self,angle,iters):
        amount = np.sin(angle)*self.target
        def loss(v):
            h,g = self.penalty(v)
            return h-amount@v,g-amount
        v0 = amount*(self.cap/max(1,len(self.new)))
        opt = minimize(loss,v0,method='L-BFGS-B',jac=True,options={
            'maxiter':iters,'ftol':2e-10,'gtol':2e-5})
        v = opt.x
        theta = np.arctan2(self.target@v,self.cap)
        return v,theta,opt.fun+(1-np.cos(angle))*self.cap

    def check(self,v,theta,power,seed):
        z = points(self.n,power,seed)
        z *= np.random.default_rng(seed+7).choice([-1.,1.],size=z.shape)
        out = []
        for i in range(0,len(z),1024):
            self.sample(z[i:i+1024])
            out.append(self.penalty(v,False))
        cost = np.mean(out)
        coeff = np.r_[self.a*np.where(self.b0,np.cos(theta),1.),v*self.b1*np.sin(theta)]
        ref = self.a@((self.t/MU)**self.k0)
        return crossing(coeff,np.r_[self.k0,self.k1],ref+cost)


def run(item, angle=.55, power=11, check=14, seed=738, iters=24):
    r = Rotation(item)
    if not r.b1.any() or r.cap < 1e-8:
        return None
    z = points(item['n'],power,seed)
    z *= np.random.default_rng(seed+9).choice([-1.,1.],size=z.shape)
    r.sample(z)
    v,theta,loss = r.fit(angle,iters)
    root = r.check(v,theta,check,seed+10459)
    return dict(item,train=loss,theta=theta,threshold=root,v=v.tolist())


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('codes')
    parser.add_argument('output')
    parser.add_argument('--angle',type=float,default=.55)
    parser.add_argument('--power',type=int,default=11)
    parser.add_argument('--check',type=int,default=14)
    parser.add_argument('--iters',type=int,default=24)
    parser.add_argument('--seed',type=int,default=738)
    args = parser.parse_args()
    with open(args.codes) as f:
        code = json.load(f)
    with open(args.output,'w') as f:
        for n,j in [(2,5),(3,12),(4,112)]:
            axes = list(pauli_directions(code[str(n)][j][0],n))
            assert sum(x['orbit'] for x in axes)==16**n-4**n
            print(f'n={n} {len(axes)} directions',flush=True)
            for i,item in enumerate(axes):
                d = run(item,args.angle,args.power,args.check,args.seed+31*i,args.iters)
                if d is not None:
                    print(n,i,item['axis'],d['theta'],d['train'],d['threshold'],flush=True)
                    print(json.dumps(d),file=f,flush=True)
