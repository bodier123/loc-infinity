"""Exact moment repair for 721 Werner pairs. Run with Python 3.10+ and assertions enabled.

The primary run is "python check_repair.py". Add --audit to repeat
on a finer grid with another precision and a differently evaluated hull.
Extends check_destructive.py and the earlier Checkpoint 15 verifier.
See the accompanying proof for the inequalities and variable names.
No floating-point operations affect acceptance.
"""
from fractions import Fraction
from math import comb, isqrt
from bisect import bisect_right
from functools import lru_cache
from types import SimpleNamespace
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
audit = '--audit' in sys.argv

def absolute_affine_check():
    # After removing z^12, n(z) = 9*217*p*q*(a+b)^2 - 1600*(q*a^2+p*b^2).
    # The degree is at most 30. Build its exact power coefficients.
    coeff = [0]*31
    def term(c,*factors):
        h={0:c}
        for f in factors:
            g={}
            for i,u in h.items():
                for j,v in f.items():
                    g[i+j]=g.get(i+j,0)+u*v
            h=g
        for i,u in h.items():
            coeff[i]+=u
    p={7:1}
    q={0:1,7:-1}
    a={8:1}
    b={0:7,1:-8,8:1}
    ab={0:7,1:-8,8:2}
    term(9*217,p,q,ab,ab)
    term(-1600,q,a,a)
    term(-1600,p,b,b)
    for i in range(63):
        z=Fraction(i,62)
        assert sum(c*z**j for j,c in enumerate(coeff))==(
            1953*z**7*(1-z**7)*(7-8*z+2*z**8)**2
            -1600*((1-z**7)*z**16+z**7*(7-8*z+z**8)**2))
    B=[sum(Fraction(comb(k,j)*coeff[j],comb(30,j)) for j in range(k+1))
       for k in range(31)]
    def certify(c,depth):
        if min(c)>=0:
            return 1
        assert depth>0
        l=[]; r=[]
        while c:
            l.append(c[0]); r.append(c[-1])
            c=[(a+b)/2 for a,b in zip(c,c[1:])]
        return certify(l,depth-1)+certify(r[::-1],depth-1)
    print("Nonnegative Bernstein intervals",certify(B,20))
    assert Fraction(7,8)**7>Fraction(392,1000)
    assert Fraction(9,16)*Fraction(392*608,10**6)>Fraction(366,1000)**2
    assert Fraction(1000,366)-Fraction(366,608)<Fraction(214,100)
    assert Fraction(3*72**2+6*63*72,8*9*10*11)<=Fraction(54,10)
    assert Fraction(7,8)**7<Fraction(1,2)
    assert Fraction(6,7)**2*Fraction(7,5)==Fraction(36,35)
    assert Fraction(36,35)*(1+Fraction(3,2*36))==1+Fraction(1,14)
    assert Fraction(7,1)**2 < 63 < 8**2
    assert Fraction(26,181)*7-Fraction(1,181)==1

Q=10**(27 if audit else 21)
def floor(n, d=1): return (n*Q)//d
def ceil(n, d=1): return -((-n*Q)//d)
def mul(a,b): return a*b//Q
def up(a,b): return -((-a*b)//Q)
def cup(a,b,c): return -((-a*b*c)//(Q*Q))
def pos(a): return max(0,a)
def sq(a): return a*a//Q
def sqh(a): return -((-a*a)//Q)
def rt(a): return isqrt(a*Q)
def rth(a): return isqrt(a*Q)+1
def root(a,k):
    if not a: return 0
    assert a>0
    target=a*Q**(k-1)
    w=1<<((target.bit_length()+k-1)//k)
    while True:
        b=((k-1)*w+target//w**(k-1))//k
        if b>=w: break
        w=b
    assert w**k<=target<(w+1)**k
    return w
def pluspow(a,k): return -( (-a**k)//(Q**(k-1)) )
def out(a): return format(a/Q,'.10g')  # printing only

b=ceil(1,7); g=ceil(27,181); g0=floor(27,181)
ll=rt(floor(9,7)); l=ll+1
s=rth(ceil(117,100)); w=rth(ceil(217,100))
k=ceil(s+w,2*Q)
D=8*w
K=Q+up(s,rth(ceil(44,10)))
Klo=floor(234,100)
L=floor(189,181); Lh=L+1; cc=ceil(8,181)
assert Lh>=ceil(189,181)
assert 7*l*g<floor(12,10)*Q
assert 14*14*5<2*23**2
assert (366*2140+366*366*1000//608)>10**6
mu=floor(366,1000)
cap=floor(214,100)
half=Q//2

class LowerHull:
    """Minimum of lines intercept + n*t with denominator Q for t."""
    def __init__(self, lines):
        if audit: self.full=lines
        cuts=[]; keep=[]
        for n,inter in lines[::-1]:  # decreasing slopes
            while keep:
                m,v=keep[-1]
                assert m>n
                cut=-((v-inter)*Q//(m-n))
                if cut>cuts[-1]: break
                keep.pop(); cuts.pop()
            if not keep: cut=-10*Q
            cuts.append(cut); keep.append((n,inter))
        self.keep=keep; self.cuts=cuts
    def low(self,t):
        assert 0<=t<=Q
        m,v=self.keep[bisect_right(self.cuts,t)-1]
        if audit: assert mul(m,t)+v==min(mul(mm,t)+vv for mm,vv in self.full)
        return mul(m,t)+v

def neg_lower(y):
    # Lower bound on r=E(p_X)_-^2 and hence n
    d=pos(ll-y)
    m=mul(floor(7*d**3,24*l*Q**2),Q-ceil(3*d,16*ll))
    # Compare first at ell=ll by monotonicity, then weaken the prefactor.
    assert 0<=m<=half
    # .366*m <= y*n*(.366+n)+m*n follows from the one-sided ratio
    a=up(mu,y)+m
    z=ceil(4*y*mu*m,Q**3)
    r1=floor(2*mu*m,(a+rth(sqh(a)+z))*Q) if m else 0
    r2=(rt(floor(100*(Q+sq(y)),217*Q))-y)//2
    n=max(0,mu-up(floor(608,1000),y),floor(m,cap),r1,r2)
    return n,m

def pos_upper(x):
    t=pos(up(7*l,g)-x)
    frac=ceil(t,8*mul(ll,g0))
    f7=pluspow(frac,7)
    # Upper bounds for second and first moments. Use the sharp corner above 7 gamma.
    u2=ceil(t*t*f7,36*Q**3)
    u1=ceil(2*9**9*t*f7,36*8**9*Q**2)
    if x>=7*g:
        u1=min(u1,ceil(t*f7,8*Q**2))
    u=min(up(D,u1),u1+up(s,rth(u2)),up(w,rth(u2)))
    u4=ceil(t**4*f7,330*Q**5)
    uw2=min(up(D,u2),u2+up(s,rth(u4)))
    cross=up(g,min(up(7*l,u),rth(up(K,uw2))))
    return u1,u2,u,cross

def cells(x,y,n,m,u2):
    """Uniform lower bounds across n and its second moment."""
    minimum=Q
    lines=[]
    costs=[]
    a=n
    while a<half:
        if a<floor(1,10**13):
            h=min(half,a+floor(1,10**13))
        else:
            h=min(half,a+min(floor(1,1250),a//40+1))
        # Upper bounds for r
        c=cap if y==6*Q//5 or h>=mu else min(cap,ceil(y*(mu+h),Q*(mu-h)))
        r=up(h,c)
        # Use covariance with X. r <= [1-2xn+sqrt(1-4n(n+x))]/2
        disc=Q-4*mul(a,a+x)
        if disc<0: break
        r=min(r,(Q-2*mul(x,a)+rth(disc)+1)//2)
        if r>=max(m,sq(a)):
            v=pos(r-sq(a))
            sd=rth(ceil(v,49*Q))
            # Optional degree-one harmonic estimate.
            if a and r and 2*sd*s>a*Q:
                z=root(min(Q,floor(16*a*a,9*r*Q)),7)
                alpha=63*sqh(Q-8*z//9)
                v1=min(v,up(alpha,sqh(h)))
                sd=min(sd,rth(ceil(v+15*v1,784*Q)))
            nw=max(a-up(s,sd),mul(floor(24,161),mul(a,root(a//56,6))))
            minimum=min(minimum,nw)
            # A lower envelope of nw - price * n, with n <= h.
            costs.append((-h,nw))
            err=rth(ceil(v,49*Q)+ceil(16*u2,15*Q))
            lines.append((a,-up(k,err)))
        a=h
    assert lines
    return minimum,LowerHull(lines),LowerHull(costs[::-1])

@lru_cache(maxsize=None)
def profile(x,y):
    n,m=neg_lower(y)
    u1,u2,u,cross=pos_upper(x)
    if y==6*Q//5: assert n==m==u==0
    nw,hull,cost=cells(x,y,n,m,ceil(u2,sq(L)))
    a=x+2*n
    sy=min(Q,rth(pos(Q+sqh(y)-sq(a))))
    q=x+n
    sy1=min(Q,rth(pos(Q+sqh(y)-m-sq(q))))
    z=ceil(k*sy1,7*q*Q)
    v=q-rth(ceil(sqh(sy1),14*Q))
    assert z<Q and v>0
    B=rth(sqh(y)+2*cup(g,s,y)+up(sqh(g),K))
    return SimpleNamespace(x=x,y=y,a=a,da=sy,q=q,z=z,v=v,nw=nw,hull=hull,cost=cost,
                           u=u,u1=ceil(u1,L),cross=cross,B=B)

def slack(P,R):
    if P.u==0: return 0
    near=P.hull.low(Q-R.z)-P.u1-cup(ceil(cc,L),P.y,R.z)
    near=mul(near,R.q if near>=0 else R.y+half)
    far=mul(L,mul(P.nw,R.v))-up(P.u,R.y)-P.cross
    return max(mul(L if near>=0 else Lh,near)-up(ceil(cc,L),P.cross),far)

def tilted(P,R,j,db,J,one,two):
    # Signed bound for the ordered contribution X,Y in the second branch.
    # db=delta*beta. one=1-e, two=1-2e.
    x,X=P.x,P.y
    if x<floor(7,10) or j>floor(23,100): return None
    # phi= (1+j)x^2+x*xi-j xi^2 ; pay for its negative part.
    loss=up(D,up(Q+2*j,X)+up(j,cap))
    p=mul(x,Q+floor(Q,j)) # threshold xi > x(1+1/j)
    t=pos(7*l-p)
    f=pluspow(ceil(t,8*ll),7)
    v2=ceil(t*t*f,36*Q**3)
    v1=ceil(2*9**9*t*f,36*8**9*Q**2)
    hi=cup(D,j,v2+up(X+p,v1))
    m=mul(Q+j,sq(x))-j
    # An explicit lower bound on w-weighted positive part
    var=sqh(X)+cup(j,X,ceil(32,10))+up(ceil(44,10),sqh(j))
    val=0
    if m>0:
        T=min(half,floor(2*sq(m),3*(sqh(m)+var)))
        val=mul(T,m)//3
    q=cup(one,db,ceil(R.y,x))
    pay=up(q,loss)
    nrm=mul(mul(two,J),R.v)
    if pay>=nrm:return None
    net=mul(nrm,P.cost.low(ceil(pay,nrm)))
    return net-up(two,up(P.u,R.y)+P.cross)-up(q,up(Q+j,sqh(X))+hi-val)

def test(P,R,delta,C,emax):
    # The bounds below are integer enclosures with denominator Q.
    x,y=P.x,R.x; X,Y=P.y,R.y
    xylo=mul(x,y)
    xyhi=up(X,Y)
    c_low=floor(8,181)
    assert 0<=delta<c_low
    dlinear=cup(up(delta,b),s,X+Y)
    dquad=up(cup(cc,b,g)+up(delta,sqh(b)),K)
    d=up(cc-delta,xyhi)+dlinear+dquad
    dm=pos(-mul(c_low-delta,xylo)+dlinear+dquad)
    assert min(P.a,R.a)>up(k,b)
    A=mul(P.a,R.a)-up(up(k,b),up(P.da,R.a)+up(R.da,P.a))
    # Normalized perpendicular product comparison
    R1=ceil(P.da,P.a); R2=ceil(R.da,R.a)
    c1=up(s,b); c2=ceil(K+ceil(D,16*Q),196*Q)
    assert 2*up(c2,R1+R2)<c1
    Af=Q-up(c1,R1+R2)-up(c2,sqh(R1-R2))
    assert Af>0
    A=max(A,mul(mul(P.a,R.a),Af))
    dmargin=mul(Q-2*emax,mul(L-delta,A)-up(P.B,R.B))-d
    if dmargin>=0: return 0,dmargin
    # Two alternatives for the negative parts, then change multiplier.
    t0=slack(P,R)+slack(R,P)
    t=t0-up(ceil(delta,L),pos(t0+up(P.u,Y)+P.cross+up(R.u,X)+R.cross))
    blo=pos(xylo-cup(g,s,X+Y)-up(sqh(g),K))
    margin0=t+mul(eps,blo)
    cor=mul(C,blo)-d
    # Lower bound C B - D_delta, using the first or second covariance bound.
    v1=up(C,g)+up(delta,b)
    v1lo=mul(C,g0)+mul(delta,floor(1,7))
    v2=up(C,sqh(g))+cup(cc,b,g)+up(delta,sqh(b))
    v2lo=mul(C,sq(g0))+mul(c_low,mul(floor(1,7),g0))+mul(delta,sq(floor(1,7)))
    base=mul(C-cc+delta,xylo if C-cc+delta>=0 else xyhi)-cup(v1,s,X+Y)
    if min(x,y)*v1lo>=2*s*v2:
        cor=max(cor,base-up(v2,K-Klo))
    # Vertex of the other quadratic
    vv=up(v2,Q+ceil(K,floor(117,100)))
    loss=ceil(sqh(pos(up(vv,s)-mul(v1lo,min(x,y)))),vv)
    cor=max(cor,base+mul(v2lo,floor(117,100))-loss)
    margin1=mul(Q-2*emax,t)+mul(emax,cor)+mul(eps,blo)
    used=False
    best=min(margin0,margin1)
    if dm>0:
        db=up(delta,b)
        j=ceil(g*cc,2*Q*delta)+ceil(1,14) if delta else Q
        for e in (0,emax):
            one,two=Q-e,Q-2*e
            raw=mul(two,t)+mul(eps+mul(e,C),blo)-up(one,dm)
            if raw<0:
                alt=cup(one,c_low-delta,xylo)+mul(eps+mul(e,C),blo)
                xy=tilted(P,R,j,db,L-delta,one,two)
                yx=tilted(R,P,j,db,L-delta,one,two)
                if xy is not None and yx is not None:
                    raw=max(raw,alt+xy+yx)
                    used=True
            best=min(best,raw)
    return (3 if used else (1 if margin0<=margin1 else 2)),best

eps=floor(51,10**12)
# Units are 1/10000 for delta and C, 1/1000000 for incoming e.
schedule=[
    (331, 256, 300),
    (331, 257, 1000),
    (330, 260, 2000),
    (330, 263, 3000),
    (330, 268, 5000),
    (330, 273, 10000),
    (330, 282, 20000),
    (330, 298, 40000),
    (330, 323, 75000),
    (325, 333, 100000),
    (320, 355, 150000),
    (320, 390, 200000),
    (300, 420, 250000),
    (290, 448, 300000),
    (270, 475, 350000),
    (270, 490, 400000),
    (265, 510, 435000),
]

def scan(delta,C,emax):
    count=[0,0,0,0]; least=Q
    def visit(x,X,y,Y,depth):
        nonlocal least
        branch,m=test(profile(x,X),profile(y,Y),delta,C,emax)
        if m>=0:
            count[branch]+=1
            least=min(least,m)
            return
        assert depth>0,(x,X,y,Y,m)
        for c,e in ((x,(x+X)//2),((x+X)//2,X)):
            for a,j in ((y,(y+Y)//2),((y+Y)//2,Y)):
                if c<=a: visit(c,e,a,j,depth-1)
    step=Q//(125 if audit else 100)
    side=6*Q//5
    assert side%step==0
    for x in range(0,side,step):
        for y in range(x,side,step):
            visit(x,x+step,y,y+step,7)
    return count,least


def run():
    absolute_affine_check()
    assert Q%10**12==0
    print("Audit",audit,"scale",Q,"initial mesh 1/",125 if audit else 100)
    print("Last column is (1-2e)/(1-e). Columns after counts are rounded for display.")
    print("delta C max_e [direct,ordinary0,ordinary1,tilted] slack sites e retained")
    e=Fraction(0)
    n=0
    levels={4:999999999,5:999999999,100:999999970,472:999690000,606:990100000,
            654:960000000,694:834000000,706:651000000,709:564000000,712:593000000,
            713:566000000,717:428000000,719:332000000,721:207000000}
    for idelta,ic,ie in schedule:
        delta=floor(idelta,10000)
        C=floor(ic,10000)
        emax=floor(ie,1000000)
        assert 2*emax<Q
        counts,slack=scan(delta,C,emax)
        assert slack>=0
        assert e<=Fraction(emax,Q)
        assert (1+Fraction(C,Q))*Fraction(emax,Q)+Fraction(eps,Q)<Fraction(1,2)
        while e<=Fraction(emax,Q):
            e=e*(1+Fraction(C,Q))+Fraction(eps,Q)
            assert 2*e<1
            n+=1
            retained=(1-2*e)/(1-e)
            if n in levels:
                assert retained>Fraction(levels[n],10**9),(n,float(retained))
        print(out(delta),out(C),out(emax),counts,out(slack),n,float(e),float(retained),flush=True)
    assert n==721 and Fraction(44226,100000)<e<Fraction(44227,100000)
    print("Verified strict lower bounds (parts per billion):",levels)
    print("Certified length",n)
if __name__=='__main__':
    run()
