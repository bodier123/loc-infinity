"""Optimize encoded two-outcome or trine POVMs jointly with their scores.

The logical operator axes A,B,C commute with a rank (2n-1) stabilizer S
and mutually anticommute. Reported roots are those of actual witnesses
for the output POVMs, estimated by numerical sphere integration.
"""
import argparse
import json

import numpy as np
from scipy.optimize import minimize

from spin_codes import bracket, canonical, edges_for, incidence, span
from spin_support import MU, letters, monomials, points, phase_product


def qubit_code(basis, n, mask):
    """Return a hyperplane S, a complementary generator A and a dual B."""
    pivot = int(mask).bit_length()-1
    a = int(basis[pivot])
    s = [int(g)^a if mask & (1<<i) else int(g)
         for i,g in enumerate(basis) if i != pivot]
    dual = {}
    for j in range(4*n):
        p = 1 << j
        d = sum(bracket(p,g,n)<<i for i,g in enumerate(basis))
        while d:
            i = d.bit_length()-1
            if i not in dual:
                dual[i] = (p,d)
                break
            v,m = dual[i]
            p ^= v
            d ^= m
    b = 0
    d = mask
    while d:
        v,m = dual[d.bit_length()-1]
        b ^= v
        d ^= m
    assert bracket(a,b,n) and all(not bracket(x,g,n) for g in s for x in (a,b))
    return s,a,b


def cosets(s,a,b,n):
    """Spin words in the four logical cosets, including the identity."""
    return [[int(x) for x in span(s)^g
             if all((int(x) >> (4*i)) & 15 in (0,1,2,4,8,15) for i in range(n))]
            for g in [0,a,b,a^b]]


def catalog(codes,n,positions=None):
    found = {}
    for j,(basis,_) in enumerate(codes[str(n)]):
        if positions is not None and j not in positions:
            continue
        for mask in range(1, 1<<len(basis)):
            s,a,b = qubit_code(basis,n,mask)
            groups = cosets(s,a,b,n)
            if sum(bool(g) for g in groups[1:]) < 2:
                continue
            # Canonicalize the stabilizer S itself, including bivectors.
            key = canonical([edges_for(w,n) for w in span(s)[1:]], n)
            if key in found:
                continue
            # Choose two visible logical axes. Additional gauges can
            # be obtained by adding elements of S to either axis.
            choices = [x for g,x in zip(groups[1:],[a,b,a^b]) if g]
            found[key] = dict(n=n,s=s,a=choices[0],b=choices[1],
                              source=j,mask=mask,words=sum(map(len,groups)))
    return list(found.values())


def pauli_directions(basis,n):
    """Every Pauli generator modulo spin symmetries preserving the basis."""
    elements = span(basis)[1:]
    g,colors = incidence(n,[edges_for(w,n) for w in elements])
    perms = g.automorphism_group(color=colors)
    # A vertex permutation maps singleton axis labels to singleton labels.
    words = np.arange(1 << (4*n),dtype=np.int32)
    maps = []
    for perm in perms:
        out = np.zeros_like(words)
        for j in range(4*n):
            site,axis = divmod(j,4)
            to,which = divmod(perm[n+5*site+axis]-n,5)
            letter = (1<<which if which<4 else 15) << (4*to)
            out ^= ((words>>j)&1)*letter
        assert set(out[elements])==set(elements)
        maps.append(out)
    seen = set(map(int,elements))
    seen.add(0)
    for x in range(1,len(words)):
        if x in seen:
            continue
        stack = [x]
        seen.add(x)
        count = 0
        while stack:
            p = stack.pop()
            count += 1
            for m in maps:
                y = int(m[p])
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        mask = sum(bracket(x,b,n)<<j for j,b in enumerate(basis))
        s,a,_ = qubit_code(basis,n,mask)
        yield dict(n=n,s=s,a=a,b=a^x,axis=x,orbit=count,mask=mask)


def hermitian(w,n):
    """Coefficient on the ordered product of the first four gammas."""
    sizes = [((int(w) >> (4*i)) & 15).bit_count() for i in range(n)]
    return (1j)**(sum(m*(m-1)//2 for m in sizes)%4)


def sector_table(s,a,b,n):
    lookup = {0:(0,1)}
    for j,g in enumerate(s):
        for word,(idx,phase) in list(lookup.items()):
            q = phase*hermitian(g,n)*phase_product(word,g,n)
            lookup[word^g] = (idx | (1<<j),q)
    words,logical,syndrome,sign = [],[],[],[]
    for r,(group,g) in enumerate(zip(cosets(s,a,b,n),[0,a,b,a^b])):
        for w in group:
            idx,q = lookup[w^g]
            h = q*hermitian(g,n)*phase_product(w^g,g,n)/hermitian(w,n)
            assert h.imag==0 and abs(h.real)==1
            words.append(w)
            logical.append(r)
            syndrome.append(idx)
            sign.append(h.real)
    # Drop repeated rows when the moments do not see all syndromes.
    rows = np.array([[(-1)**((idx&j).bit_count()) for idx in syndrome]
                     for j in range(1<<len(s))])
    return words,np.array(logical),np.unique(rows,axis=0)*np.array(sign)


def polygon(size):
    if size == 2:
        return np.array([[1.],[-1.]])
    if size == 3:
        return np.array([[1.,0],[-.5,np.sqrt(.75)],[-.5,-np.sqrt(.75)]])
    if size == 4:
        return np.array([[1.,1.,1.],[1.,-1.,-1.],[-1.,1.,-1.],[-1.,-1.,1.]])/np.sqrt(3)
    raise ValueError(size)


class Search:
    def __init__(self, item, arity, power, seed):
        self.n,self.s,self.a,self.b = [item[k] for k in ['n','s','a','b']]
        self.words,self.r,self.table = sector_table(self.s,self.a,self.b,self.n)
        self.k = (letters(self.words,self.n)!=0).sum(axis=1)
        self.common = np.ptp(self.table,axis=0)==0
        self.polygon = polygon(arity)
        self.arity = arity
        self.size = len(self.words)
        self.sample(power,seed)

    def sample(self,power,seed):
        # Randomize sphere signs separately. Products of the leading
        # bits in a small Sobol net can have an exact parity bias.
        self.z = self.draw(power,seed)
        return self

    def draw(self,power,seed):
        z = points(self.n,power,seed)
        z *= np.random.default_rng(seed+100001).choice([-1.,1.],size=z.shape)
        return monomials(self.words,self.n,z)

    def quantum(self,v,t,orientation=None):
        """Optimize the Bloch frame by the orthogonal Procrustes formula."""
        weight = (t/MU)**self.k
        if orientation is None:
            h = np.stack([(v[:,self.r==r] * weight[self.r==r]).sum(axis=1)
                          for r in (1,2,3)],axis=1)
            u,d,vh = np.linalg.svd(self.polygon.T@h,full_matrices=False)
            orientation = self.polygon@(u@vh)
        coeff = np.column_stack([np.ones(self.arity),orientation])[:,self.r]
        g = coeff*weight/self.arity
        return (v*g).sum(),g,orientation

    def support(self,v):
        """E max over sectors and logical answers, plus a subgradient."""
        scores = np.stack([(self.z*row)@self.table.T for row in v],axis=1)
        best = np.argmax(scores.reshape(len(self.z),-1),axis=1)
        ix,jx = np.divmod(best,len(self.table))
        selected = self.z*self.table[jx]
        g = np.array([selected[ix==i].sum(axis=0)
                      for i in range(self.arity)])/len(self.z)
        return (g*v).sum(),g

    def solve(self,t,v0=None,seed=0,iters=60):
        start = np.random.default_rng(seed)
        if v0 is None:
            frame = self.polygon@np.linalg.qr(start.standard_normal((3,3)))[0][:self.polygon.shape[1]]
            v0 = self.quantum(np.zeros((self.arity,self.size)),t,frame)[1]
        def center(v):
            # All score terms identical on every outcome integrate out
            # of the gap. Remove this nullspace before optimization.
            v = v.copy()
            v[:,self.common] -= v[:,self.common].mean(axis=0)
            return v
        v0 = center(v0)
        scale = np.linalg.norm(v0)
        def loss(flat):
            v = center(flat.reshape(self.arity,-1))
            q,dq,_ = self.quantum(v,t)
            h,dh = self.support(v)
            q = max(1e-8,q)
            return h/q,center((dh-(h/q)*dq)/q).ravel()
        result = minimize(loss,v0.ravel()/scale,method='L-BFGS-B',jac=True,
                          options={'maxiter':iters,'ftol':5e-11,'maxcor':15,'gtol':5e-6})
        v = center(result.x.reshape(self.arity,-1))
        v = v/np.linalg.norm(v)
        q,_,frame = self.quantum(v,t)
        return v,frame,q,result.fun

    def verify(self,v,frame,power,seed):
        rng = self.draw(power,seed)
        total = 0
        for i in range(0,len(rng),1024):
            self.z = rng[i:i+1024]
            total += len(self.z)*self.support(v)[0]
        score = total/len(rng)
        g = self.quantum(v,MU,frame)[1]
        poly = np.bincount(self.k,weights=(v*g).sum(axis=0))
        poly[0] -= score
        roots = np.roots(poly[::-1])
        return min([MU*float(x.real) for x in roots if abs(x.imag)<1e-8 and x.real>0]+[1.])


def run_one(item,arity,power,seed,iters,check):
    n = item['n']
    t = [0,.375,.36979,.35989,.34624][n]
    p = Search(item,arity,power,seed)
    v,frame,q,f = p.solve(t,seed=seed,iters=iters)
    root = p.verify(v,frame,check,seed+82919)
    assert np.isfinite(v).all() and np.isfinite(frame).all() and np.isfinite(f)
    return dict(item,arity=arity,seed=seed,train=f,threshold=root,
                v=v.tolist(),frame=frame.tolist())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('codes')
    parser.add_argument('output')
    parser.add_argument('n',type=int)
    parser.add_argument('--positions',type=int,nargs='+')
    parser.add_argument('--catalog',help='Precomputed one-logical-qubit representatives')
    parser.add_argument('--save-catalog')
    parser.add_argument('--part',type=int,default=0)
    parser.add_argument('--parts',type=int,default=1)
    parser.add_argument('--power',type=int,default=11)
    parser.add_argument('--check',type=int,default=14)
    parser.add_argument('--iters',type=int,default=60)
    parser.add_argument('--seed',type=int,default=823)
    parser.add_argument('--arity',nargs='+',type=int,default=[2,3])
    parser.add_argument('--starts',type=int,default=1)
    args=parser.parse_args()
    with open(args.codes) as f:
        codes=json.load(f)
    if args.catalog:
        with open(args.catalog) as f:
            cat=json.load(f)
    else:
        cat=catalog(codes,args.n,args.positions)
    if args.save_catalog:
        with open(args.save_catalog,'w') as f:
            json.dump(cat,f)
            f.write('\n')
    print('one-logical-qubit hyperplanes',len(cat),flush=True)
    with open(args.output,'w') as f:
        for j,item in enumerate(cat):
            if j % args.parts != args.part:
                continue
            for arity in args.arity:
                for i in range(args.starts):
                    seed = args.seed+1009*i+31*j+arity
                    result = run_one(item,arity,args.power,seed,args.iters,args.check)
                    print(f"{j} {arity} {i} {item['source']} {item['mask']} "
                          f"{result['train']:.6f} {result['threshold']:.9f}",flush=True)
                    print(json.dumps(dict(result,index=j)),file=f,flush=True)
