"""Independent checks beyond Lean. Requires Python 3.10+, NumPy and SciPy."""
from fractions import Fraction as F
from math import log, exp, floor, sqrt
from random import Random
import numpy as np
from scipy.stats import binom
from scipy.special import logsumexp
if not __debug__:
    raise RuntimeError("Run without -O")
def witness(d, r, n):
    return F(d**n, d**n+1)*(1+r**n)
def controls():
    assert F(157,181)/64+F(24,181)/512==F(20,1448)
    assert F(157,181)/64+F(24,181)*9/512==F(23,1448)
    print("Product row, diagonal and off-target weights verified.")
    for d, r, n in [(8,F(188,181),152),(2,F(182,181),1224)]:
        q=witness(d,r,n)
        assert q > 1+F(6932,10000)*(3 if d==8 else 1)*n
        print(f"d={d}, block {n}, Haar average match {float(q):.9f}, prediction upper {1+n*log(d):.9f}")
    for n in [1,8,50]:
        c=.5+(3/4)**n
        print(f"Pure Bell pair, N={n}, original 1, half-budget in [0.5,{min(1,c):.12g}]")
def adj(x):
    return x.conj().T
def matrix_controls():
    rng=np.random.default_rng(18124)
    def random(d):
        return rng.standard_normal((d,d))+1j*rng.standard_normal((d,d))
    def state(d):
        q=random(d); p=q@adj(q)
        return p/p.trace().real
    def plus(x):
        return np.maximum(0,np.linalg.eigvalsh(x)).sum()
    gaps=[]
    for d in [2,3,5,8]:
        I=np.eye(d)
        for _ in range(250):
            a=state(d)
            tau=state(d)
            u,_=np.linalg.qr(random(d))
            e=(u*rng.random(d))@adj(u)
            c=rng.random()/d*2
            l,v=np.linalg.eigh(a)
            H=v[:,l>c]@adj(v[:,l>c])
            F0=e@H@e
            assert np.linalg.eigvalsh(F0).min()>-1e-10
            assert np.linalg.eigvalsh(e-F0).min()>-1e-10
            assert np.trace(F0).real<=np.trace(H).real+1e-10
            pay=lambda A,T:np.trace(A@T).real
            gain=plus(a-c*I)-plus(a-c*I-tau)
            hi=plus(a-c*I)-pay(a-c*I-tau,F0)
            bound=2*pay(a,I-e)+pay(tau,e)
            assert -1e-10<=gain<=hi+1e-10 and hi<=bound+1e-10
            gaps.append(bound-hi)
    print("1,000 complex matrix checks passed. Smallest bound slack",format(min(gaps),".6g"))
    # Negative mean swap and singular endpoints use different conventions.
    for _ in range(30):
        rho=state(4)
        m=rho.reshape(2,2,2,2)
        ref=np.kron(np.eye(2),m.trace(axis1=0,axis2=2))
        J=np.kron(np.array([[0,1],[-1,0]]),np.eye(2))
        np.testing.assert_allclose(adj(J)@(ref-rho)@J,m.transpose(2,1,0,3).reshape(4,4),atol=1e-12)
    print("30 partial transpose identities passed.")
def qutrit():
    print("Qutrit allocation, counts are multiples of 3")
    print("N, widths, fraction of trace budget, gain over hard CDF, gain over soft baseline")
    for n in (300,3000,30000,300000,3000000):
        m=n//3
        w=floor(log(n,2)/4)
        # S_N - N chi = (k-N/3) log 2. The cost for k<=m+w is an exact
        # binomial tail for p=1/2 times an exponential. Use log space.
        k=np.arange(0,m+w+1)
        cost=exp(logsumexp(binom.logpmf(k,n,1/3)+(k-m)*log(2)))
        hard=binom.cdf(m,n,1/3)
        side=np.arange(1,min(n-m,1000)+1)
        # Remaining terms are bounded by 2^-1000 when present.
        soft=hard+sum(binom.pmf(m+side,n,1/3)*np.exp2(-side.astype(float)))
        got=binom.cdf(m+w,n,1/3)
        assert cost<1 and got>soft>=hard
        print(n,w,*(f"{x:.9f}" for x in (cost,got-hard,got-soft)))
if __name__=="__main__":
    controls()
    matrix_controls()
    qutrit()
