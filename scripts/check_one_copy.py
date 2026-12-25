"""Independent one-copy checks. The default uses rational arithmetic.
Use --all to evaluate the actual finite model on complex POVMs.
"""
from fractions import Fraction as Q
from itertools import product, combinations
import sys
if not __debug__:
    raise RuntimeError("Run without -O")
R = range(8)
def shape(a, b):
    if a == b:
        return Q(20,216), [Q(1,8)]*8, [i < 4 for i in R]
    return Q(1,216), [Q(int(i in (a,b)),2) for i in R], [i == a for i in R]

shapes = [shape(a,b) for a,b in product(R,repeat=2)]
assert sum(p for p,m,s in shapes) == 1
for p,m,s in shapes:
    assert sum(m) == 1 and sum(t for t,k in zip(m,s) if k) == Q(1,2)
for i in R:
    assert sum(p*m[i] for p,m,s in shapes) == Q(1,8)
    for j in R:
        assert sum(p*m[i]*m[j] for p,m,s in shapes) == Q(1+(i==j),72)
assert Q(1,9) - Q(20,181) == Q(1,1629)
assert (8*Q(3,23)-1)/(8-Q(3,23)) == Q(1,181)
assert Q(1,8) < Q(3,23) < Q(17037,100000) < Q(682896593,4008129845)
print("Exact prior, half weights, 8 first and 64 second mass moments, MUB gap and parameters passed.")

def verify_model():
    import numpy as np
    rng = np.random.default_rng(725)
    def isometry(m):
        z = rng.normal(size=(m,8))+1j*rng.normal(size=(m,8))
        return np.linalg.qr(z)[0]
    def povm(m,groups):
        V = isometry(m)
        return np.stack([L.conj().T@L for L in np.array_split(V,groups)])
    # First outcome agrees exactly with one hidden ray. This forces the
    # original signed row negative, exercising the nontrivial repair.
    T = np.eye(8,dtype=complex)
    T[:2,:2] = np.array([[1,1],[1,-1]])/np.sqrt(2)
    special = np.einsum('ai,aj->aij',T,T.conj())
    As = [special,povm(8,8),povm(13,13),povm(21,5),povm(8,1)]
    Bs = [povm(8,8),povm(15,15),povm(22,6)]
    B = np.concatenate(Bs)
    def cells():
        # Remove the global phase and merge duplicate shapes. Nothing
        # stochastic remains in the summation over hidden variables.
        axes = np.exp(2j*np.pi*np.arange(3)/3)
        phases = (1j)**np.array(list(product(range(4),repeat=7)))
        for a,b in [(0,0),*combinations(R,2)]:
            p,m,s = shape(a,b)
            if a==b:
                U = np.column_stack([np.ones(len(phases)),phases])
                p *= 8
            else:
                U = np.ones((4,8),complex)
                U[:,b] = (1j)**np.arange(4)
                p *= 2
            U = U*np.sqrt(np.array(m,float))
            rotor = np.where(np.array(s)[None,None,:],1,
                axes[:,None,None]*np.array([1,-1])[None,:,None])
            for j in range(0,len(U),512):
                yield float(p)/(6*len(U)), U[j:j+512,None,None,:]*rotor[None,:,:,:]
    def eval_row(Z, A):
        return np.einsum('...i,aij,...j->...a',Z.conj(),A,Z,optimize=True).real
    checks = [np.zeros((len(A),len(B))) for A in As]
    negative = 0
    worst, mass, number = 0.,0.,0
    for prob,Z in cells():
        bob = eval_row(Z,B)
        number += Z.size//8
        mass += prob*(Z.size//8)
        for A,S in zip(As,checks):
            q = (26*A.trace(axis1=1,axis2=2).real-27*eval_row(Z,A))/181
            negative += np.count_nonzero(q < -1e-10)
            u = q.mean(axis=(1,2))
            v = (q[:,:,0]-q[:,:,1])/2
            r = 3*u-np.abs(v).sum(axis=1)
            s = 1-np.abs(v).sum(axis=2)
            b = np.abs(v) + (r[:,None,:]*s[:,:,None])/s.sum(axis=1)[:,None,None]
            fixed = np.stack([b+v,b-v],axis=2)
            assert fixed.min() >= -2e-12 and np.max(np.abs(fixed.sum(axis=3)-1)) < 2e-12
            S += prob*fixed.reshape(-1,len(A)).T@bob.reshape(-1,len(B))
    assert abs(mass-1)<2e-12 and negative>0
    for A,S in zip(As,checks):
        true = (23*np.outer(A.trace(axis1=1,axis2=2),B.trace(axis1=1,axis2=2)) -
                3*np.einsum('aij,bji->ab',A,B)).real/1448
        worst = max(worst,float(np.max(np.abs(S-true))))
    assert worst < 2e-12
    print(f"{number} weighted ray records after merging duplicates, 15 pairs of POVMs, "
          f"{sum(x.size for x in checks)} joint probabilities, {negative} negative entries before repair.")
    print(f"Maximum absolute error against the analytic Born formula {worst:.3g}.")

if '--all' in sys.argv:
    verify_model()
