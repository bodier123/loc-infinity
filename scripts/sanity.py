"""Independent examples for the merged inequalities. Uses only exact rationals."""
from fractions import Fraction as F
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Direct entries, trace and swap expectation.
def W(i,j,k,l):
    return F(23*(i==k)*(j==l)-3*(i==l)*(j==k),1448)
assert sum(W(i,j,i,j) for i,j in product(range(8),repeat=2))==1
assert sum(W(i,j,j,i) for i,j in product(range(8),repeat=2))==-F(1,181)
assert F(8,9)+F(1,1629)==F(161,181)
print("Trace, swap, score and reference margin verified.")
# Clipping on signed rows with ties and with two negative entries.
tested = 0
for a,b in product([F(j,3) for j in range(-4,8)],repeat=2):
    row = (a,b,1-a-b)
    Z = sum(max(t,0) for t in row)
    clip = [max(t,0)/Z for t in row]
    assert Z>=1 and sum(clip)==1
    for h in product((-2,0,1,4),repeat=3):
        s=sum(t*x for t,x in zip(row,h))
        c=sum(t*x for t,x in zip(clip,h))
        d=[row[i]*row[j]*abs(h[i]-h[j]) for i,j in product(range(3),repeat=2)]
        assert 4*(s-c)<=sum(map(abs,d))-sum(d)
        assert sum(d)<=2*(max(h)-s)
        tested+=1
print(f"Clipping and signed threshold checks passed on {tested} lists.")
# Symmetric binary tests have exact rational Hellinger factors.
for k in (2,3,5,9,20):
    p=F(k*k,k*k+1)
    q=1-p
    a,b=F(1,k),F(k)
    r=F(2*k,k*k+1)
    assert (1-q)*a+q*b==(1-p)/a+p/b==r
    assert r*r+(p-q)**2==1 and r<=1-(p-q)**2/2
    for n in (0,1,2,3,8,15,32,63,128,256):
        def accept(x):
            return sum(comb(n,j)*x**j*(1-x)**(n-j) for j in range((n+1)//2,n+1))
        assert 1-accept(p)<=r**n
        assert accept(q)<=r**n
        assert 1-accept(p)+2*accept(q)<=3*r**n
print("50 exact repeated tests passed, including ties and the empty word.")
# Check every 3-bit hidden word against all possible answers.
h=((F(1,10),F(1,5)),(F(1,20),F(1,5)))
for word in product((0,1),repeat=3):
    for answer in product((0,1),repeat=3):
        x=[h[z][v] for z,v in zip(word,answer)]
        raw=sum(t*u*v for t,u,v in product(*[(1-s,s) for s in x]))
        assert raw==1
        win=x[0]*x[1]+x[0]*x[2]+x[1]*x[2]-2*x[0]*x[1]*x[2]
        assert win<=F(4,5)**3
print("64 joint choices obey the answer-independent majorant.")
# Transform small and large gaps, then check the common vote including ties.
cnt = 0
for j in range(1, 101):
    for k in range(1, j):
        p0,q0 = F(j,101), F(k,101)
        d = F(1,2) - (p0+q0)/8
        p,q = d + p0/4, d + q0/4
        assert F(1,4) < d < F(1,2) and d+F(1,4) < F(3,4)
        assert p+q == 1 and p-q == (p0-q0)/4
        assert F(3,8) < q < F(1,2) < p < F(5,8)
        assert 4*p*q+(p-q)**2==1
        cnt += 1
print(f"Centered {cnt} strict gaps with exact rational arithmetic.")
for b in [F(1001,1000),F(3,2),F(2),F(11,2)]:
    for n in range(10):
        for v in product((0,1), repeat=n):
            t=F(1)
            for z in v:
                t = t*b if z else t/b
            assert (t>=1)==(n<=2*sum(v))
print("All reciprocal-odds checks agree with weak majority on 4092 paths.")
