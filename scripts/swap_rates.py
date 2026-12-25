"""Exact rational comparisons for the prefix bounds. Standard library only."""
from fractions import Fraction as F
from math import comb
if not __debug__: raise SystemExit('Run with assertions enabled.')

def beta(k, l, x):
    return sum(comb(k+l-1,i) * x**i*(1-x)**(k+l-1-i) for i in range(k,k+l))

def jensen(k, u):
    x = k*u/(8*(8-k+u))
    return (u*beta(k,9-k,x) - (8+u)*beta(k+1,8-k,x))/8

def rate(d):
    t = 1/F(d)
    return F('4.9')*t*(7*t/(1+8*t))**7

# One-ray absolute pair comparison, simultaneously for 0 < t <= 1/135.
g = F('.152')
B = F(8,9)*(1+F(11,7)**2)
def b(x): return (1-g*g)*x*x + g*g*B
assert F(143,945) < g and 1-F(143,945)**2 > F('.977')
assert b(F('.92'))*b(1) < (1-g*g)**2
assert (1-F('.92'))/(2*F('.92')) < F('.044')
last=F('.044')
for hi,L,M,lo in [('.044','10.75','14.1','1e-4'),('1e-4','8.11','9.11','1e-9'),
                 ('1e-9','8.0004','8.15','1e-10'), ('1e-10','8.00016','8.11','0')]:
    hi,L,M,lo = map(F,(hi,L,M,lo))
    assert last == hi
    last=lo
    assert jensen(1,L-8)>hi and min(jensen(k,M-8) for k in range(1,8)) > hi
    threshold=1+1/g
    assert 0 < M-L < threshold < L
    cap=g*(L-threshold)**8/(8*(2*L-M)*L**6)
    print('eta <=',float(hi), 'cap at gamma=.152:',float(cap))
    if lo: assert cap <= F('.18')*lo
    assert max(abs(1+g-g*L),1+g*(1+M-8)) < (F('2.09') if lo else F('1.17'))
assert last==0
# For the tiny range eta <= 10^-10 use R1 and R2 at trace one.
w0=F('0.000020')
v=1+w0
assert (1-w0/7)**6/(2*(8*v-1)) > F(1,15)
u=F(7,143)
s=F('.001')
z=s/(3+4*s)
assert 7*s*z*z*(1-z)**5/6 > F('1e-10')/8
assert 75*g*(u+w0)**6*5001**2 < 8*(1-s)**7
assert (1+F(1,5000))**8/(1-s)**7 < F('1.009')
assert F('1.009')*u**7/135 < F('.052')*F('1e-10')
assert F('2.09')*(F('.2')+F('.052')) < 1-g**2
assert F('1.17')*F('.2') < 1-g**2
assert 4*F('1.17')*F('1.009') < F('4.9')*(1-g**2)
print('One-ray constant 4.9 passes.')
# The threshold test uses arbitrarily small positive slack in the scores.
for d,m,clones,u,v in [(135,3000,134,12,193),(160,1600,159,5,74),(365,10**6,364,3,75)]:
    c=rate(d)*m
    assert c < min(4*clones*F(u,10**6)**2,2*F(v,10**6)**2)
    gap=F(1,9*d)-F(u+v,10**6)
    assert gap > (F(1,1629) if d!=365 else F(22,100000))
    print('Disjoint:',d,m,'gap',float(gap))
# General supports. The one-site oscillations sum to at most m(1+14/d)^m V.
for d,m in [(135,11),(160,10),(10**6,10**6)]:
    c=rate(d)
    u,v={135:(F(25,10**7),F(36,10**7)),160:(F(14,10**7),F(19,10**7))}.get(
        d,(F(1030,d**4),F(1440,d**4)))
    assert c < min(4*u*u,2*v*v)
    w=m*(1+F(14,d))**m if d<10**6 else 2000000*m
    if d==10**6:
        # exp(1) < 68/25 using a geometric bound on the tail from order 5
        assert 1+1+F(1,2)+F(1,6)+F(1,24)+F(1,120)*F(6,5) < F(68,25)
        assert F(68,25)**14 < 2000000
    gain=F(1,9*d)-(u+v)*w
    print('Overlap:',d,m,'gap',float(gain))
    assert gain > (F(1,10**7) if d==10**6 else F(1,1629))
assert F('4.9')*7**7 < min(4*1030**2,2*1440**2)

assert 90*2470*2000000 < 10**12
assert F(192,10**6)**2 < F(1,27*10**6)
assert F(34,10**6)**2 > F(1,9*10**8)
print("Scale bound and conflict obstruction pass.")
