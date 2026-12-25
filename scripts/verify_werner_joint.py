"""Rational checks for 'Choosing both answer tables for Werner powers'.

Use Python 3.9+ with assertions enabled. No third-party modules are needed.
The script certifies the numerical inequalities, the polynomial identity,
and the 230-step recurrence. The analytic arguments require separate review.
"""
from fractions import Fraction as F
from math import comb, factorial

a = F(27, 181)
C = 1 + F(249, 10**14)
D = 1 + F(1069, 10**15)


def beta_cdf(k, l, x):
    """Polynomial integral of the beta density with positive integer exponents."""
    return sum(comb(k+l-1, i) * x**i * (1-x)**(k+l-1-i)
               for i in range(k, k+l))


def jensen_negative(k, u):
    x = u*k / (8*(8-k+u))
    return (u*beta_cdf(k, 9-k, x) - (8+u)*beta_cdf(k+1, 8-k, x))/8


def envelope():
    small = F('1e-11')
    eps = F('5.341e-13')
    rows = [
        ('0.044', '10.75', '14.1', '0.0001'),
        ('0.0001', '8.11', '9.11', '1e-9'),
        ('1e-9', '8.0004', '8.15', '1e-11'),
        ('1e-11', '8.00004', '8.08', '0'),
    ]
    assert (1-F('.92'))/(2*F('.92')) < F('.044')
    last = F('.044')
    for row in rows:
        e, top, mass, lo = map(F, row)
        assert e == last
        last = lo
        assert jensen_negative(1, top-8) > e
        assert all(jensen_negative(k, mass-8) > e for k in range(1, 8))
        assert 0 < mass-top < F(208, 27) < top
        cap = a*(top-F(208, 27))**8 / (8*(2*top-mass)*top**6)
        assert cap <= (F('.122')*lo if lo else eps)
        print('eta upper', row[0], 'cap', float(cap))
    assert last == 0

    # If either normalized ray form has small mean, Cauchy-Schwarz suffices.
    second = F(8, 9)*(1+F(11, 7)**2)
    def signed_second(t):
        return (1-a*a)*t*t + a*a*second
    assert signed_second(F('.92')) < 1
    assert signed_second(F('.92'))*signed_second(1) < (1-a*a)**2

    # Near the positive cone normalize each ray form to mean 1.
    for top, mass, bound in [('10.75', '14.1', '2.06'),
                             ('8.00004', '8.08', '1.162')]:
        assert 1+a+a*(F(mass)-8) < F(bound)
        assert abs(1+a-a*F(top)) < F(bound)
    assert 2*F('2.06')*(F('.122') + eps/small) < 2*(1-a*a)
    lower = 1-a*a + a*a*(64-2*F('8.08')*F('.08'))/72
    assert lower > F('.9971')
    assert 4*F('1.162')*eps < (C-1)*F('.9971')
    assert 1+2*eps < D and F('.122') < 1
    print('Signed pair moment bound C =', C, 'first moment D =', D)


def exp_upper(x):
    return sum(x**k/factorial(k) for k in range(18)) + x**18/factorial(18)/(1-x/19)


def rates():
    # Positive series for ln 2, with the omitted tail bounded geometrically.
    lower = 2*sum(F(1, (2*k+1)*3**(2*k+1)) for k in range(14))
    upper = lower + 2*F(1, 29*3**29)*F(9, 8)
    assert C-1 < lower*F('3.593e-12')
    d = F(1, 181*27**7)
    cost = 4*d*(1+F(2, 181*9))
    assert (cost-cost**2/2) > upper*F('3.0517e-12')
    assert cost < lower*F('3.0518e-12')
    assert 2*(F(26,27)-F(1,8))/(1+F(2,181))>F('1.65')
    one = (exp_upper(10**9*(D-1))-1)/2
    assert one < F('.000535')
    assert 1-1268*(F('.0001')+one) > F('.194')
    assert (exp_upper(10**10*(D-1))-1)/2 < F('.005375')
    assert (exp_upper(10**11*(D-1))-1)/2 < F('.0565')
    assert 4/(1+exp_upper(10**12*(C-1)/2))**2 > F('.1999')
    assert F(725,724)**140 < F(311,256) < F(725,724)**141
    assert F(725,724)**161 < F(5,4) < F(725,724)**162
    print('Rate, examples, and both partial-transpose ceilings pass.')
    print('Product-basis cost in bits per trillion, lower bound',
          float(10**12*(cost-cost**2/2)/upper))


def add(*polys):
    return [sum((p[j] for p in polys if len(p) > j), F(0))
            for j in range(max(map(len, polys)))]

def scale(c, poly):
    return [c*v for v in poly]

def mul(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

def mon(j):
    return [F(0)]*j+[F(1)]

def linpow(a, b, n):
    return [F(comb(n,j))*a**(n-j)*b**j for j in range(n+1)]

def solve(cols, target):
    n = len(target)
    assert len(cols) == n and all(len(col) <= n for col in cols)
    matrix = [[F(col[i]) if len(col)>i else F(0) for col in cols] + [v]
              for i,v in enumerate(target)]
    for j in range(n):
        u = next(i for i in range(j,n) if matrix[i][j])
        matrix[u],matrix[j] = matrix[j],matrix[u]
        row = [v/matrix[j][j] for v in matrix[j]]
        for i in range(n):
            if i != j:
                matrix[i] = [a-matrix[i][j]*v for a,v in zip(matrix[i],row)]
        matrix[j] = row
    return [r[-1] for r in matrix]

def ghz(r):
    return add([F(1)],linpow(-1,1,r),scale(F(1,7),mon(r)))

def negative(r):
    """Expand the averaged single update in the variable t."""
    if r == 0:
        return [F(1)]
    v = F(1)
    s = [v]
    for k in range(1, r+1):
        prev = v
        v *= F(k, 8*(7*r+k))
        s.append(comb(r,k)*(v-F(k,r)*(prev-8*v)))
    return add(*(scale(x, linpow(-1,1,j)) for j,x in enumerate(s)))


def direct_moments(j, k, r):
    """Independent expansion in u=t-1. Integrate powers of the decay directly."""
    unit = linpow(1, 1, j)
    block = [F(1)]
    if k:
        block += [F(comb(k,i),8) for i in range(1,k)] + [F(1)]
    pooled = [F(1)]
    for degree in range(1, r+1):
        value = F(0)
        for active in (0, 1):
            if degree-active > r-1:
                continue
            decay_poly = linpow(1, -1, degree-active)
            if active:
                decay_poly = mul(decay_poly, [1,-9])
            integral = sum(v*F(7*r, 7*r+l) for l,v in enumerate(decay_poly))
            value += F(comb(r-1, degree-active), 8**degree)*integral
        pooled.append(value)
    return mul(mul(unit, block), pooled)


def certificate():
    n = 148
    pairs = [(0,0),(7,0),(8,0),(17,0),(19,0),(0,2),(0,3),(7,3),
             (16,3),(0,6),(0,7),(7,8),(8,8),(0,10),(7,10),(0,11),
             (2,11),(5,11),(7,11)]
    branch = [(0,0,0)] + [(j,k,19-j-k) for j,k in pairs]
    cols = [[F(1)]]
    for j,k,r in branch[1:]:
        g = scale(F(7,8),ghz(k)) if k else [F(1)]
        cols.append(mul(mon(j),mul(g,negative(r))))
    assert negative(1)==[F(119,64),-F(55,64)]
    target = linpow(F(182,181), -F(1,181), n)
    c = solve(cols, target[:20])
    assert min(c) > 0
    print('Twenty leading weights, floors times 10^9')
    print([int(10**9*x) for x in c])
    for j in range(20, n, 2):
        b = -F(64,55)*target[j+1]
        cols.extend([mon(j), mul(mon(j),negative(1))])
        branch.extend([(j,0,0),(j,0,1)])
        c.extend([target[j]-F(119,64)*b, b])
    cols.append(mon(n))
    branch.append((n,0,0))
    c.append(target[n])
    assert max(sum(row) for row in branch) == n
    assert min(c)>0 and sum(c)==1 and len(c)==n+1
    assert all(sum(q)==1 for q in cols)
    assert add(*(scale(x, col) for x,col in zip(c,cols)))==target
    m = add(*(scale(x, direct_moments(*row)) for x,row in zip(c,branch)))
    assert all(m[j]/comb(n,j)==F(-1,181)**j for j in range(n+1))
    print('148 copies. All 149 weights, coefficients and swap orders pass.')



def basis_integral(m, lo, hi, extra=0):
    """Integral of 7 (1-t)^6 t^m [t(1-t)]^extra."""
    return 7*sum(F(comb(6+extra,i)*(-1)**i, i+1+m+extra) *
                 (hi**(i+1+m+extra)-lo**(i+1+m+extra))
                 for i in range(7+extra))


def shifted(poly, t):
    return add(*(scale(c,linpow(t,1,i)) for i,c in enumerate(poly)))


def interval_poly(poly, lo, hi):
    """Nonnegative coefficients prove sign on an interval by x=(lo+hi*z)/(1+z)."""
    n = len(poly)-1
    return add(*(scale(c, mul(linpow(lo,hi,i),linpow(1,1,n-i)))
                 for i,c in enumerate(poly)))


def radial_weights():
    for odd, cuts in enumerate([['0','.049925','.202425','1'], ['0','.18','1']]):
        cuts = list(map(F,cuts))
        d = len(cuts)-1
        intervals = [[basis_integral(i,a,b,odd) for i in range(d)]
                     for a,b in zip(cuts,cuts[1:])]
        # The density multiplier in the odd case is sqrt(t(1-t)) <= 1/2.
        col = [solve(intervals,mon(i)+[F(0)]*(d-i-1)) for i in range(d)]
        for i in range(d):
            q = [v[i] for v in col]
            if odd == 0:
                assert abs(sum(q)) < 75
            for sign in (1,-1):
                diff = add(scale(F(76),mon(2)),scale(F(sign,4**odd),q))
                assert min(interval_poly(diff,F('0.4'),F(1))) >= 0
    lo=F('.4')
    def tail(k,x):
        return 76*basis_integral(k+2,x,1)
    assert lo+tail(1,lo)-lo*tail(0,lo) < F('.45')
    assert tail(0,F('.5')) < F('.19')
    print('Absolute polynomial density and both upper tails pass.')


def orthogonal():
    tau=F('.0048')
    d=F(8,189)
    b=F(208,27)
    eps=F('4e-11')
    # c > b, x <= r implies a positive part of at least d.
    assert F(7,8)**6/8 * (F('.8')+8-b) > d
    for e,top,mass,lo in [('1e-8','8.0011','8.21','0'),
                           ('1e-6','8.011','8.43','1e-8')]:
        e,top,mass,lo=map(F,[e,top,mass,lo])
        assert jensen_negative(1,top-8)>e
        assert all(jensen_negative(k,mass-8)>e for k in range(1,8))
        assert 0<mass-top<b<top
        raw=(1-tau)*75*(top-b)**8/(56*(2*top-mass)*top**6)
        assert raw <= (F('5.29e-11') if lo else F('3.99e-11')) <= eps+tau*lo
    L=F('8.11')
    r=(L-F('.8'))/(2*L-b-F('.8'))
    assert (1-tau)*d*76*basis_integral(2,r,1)<tau*F('1e-6')
    # For lambda=8+u >= 8.11, clear the two positive denominators.
    # J_1(u)+1=(7/8)^8 (8+u)^8 / (7 (7+u)^7).
    L=[F(8),F(1)]
    x=add(L,[-b])
    y=add(scale(2,L),[-b-F('.8')])
    den=scale(7,linpow(7,1,7))
    num=add(scale(F(7,8)**8,linpow(8,1,8)),scale(-1,den))
    # Tail 76*(x/y)^7*(1 - (7/4)*x/y + (7/9)*(x/y)^2).
    tail=mul(linpow(*x,7),add(mul(y,y),scale(F(-7,4),mul(x,y)),
                              scale(F(7,9),mul(x,x))))
    poly=add(scale(tau,mul(num,linpow(*y,9))),
             scale(-(1-tau)*d*76,mul(den,tail)))
    assert len(poly)==18
    assert min(shifted(poly,9))>0
    cuts=list(map(F,['.11','1','2','3','4','5','6','7','8','9']))
    for lo,hi in zip(cuts,cuts[1:]):
        assert min(interval_poly(poly,lo,hi))>0
    print('Orthogonal comparison, cap remainder and degree-17 inequality pass.')

    # Conditions for the positive and negative reserve.
    assert (b-4)*(1-2*F('.45'))>F('.19')
    # In the region x<=1/2, c>b: beta >= c. The lower bound is affine in beta.
    assert 23*F(3,4)**6>1 and F(3,4)**6*F(6,7)>d
    # In x>1/2, A>1: beta + S >= 1.4 A.
    assert 8-b<F('.30')
    assert 23*F(7,8)**6/8*F('1.4') - 22*d > F(1,7)
    assert F(7,8)**6/8*F('1.4') > d
    delta=1-(1-tau)*(1-d)
    a=F(0)
    counts={2:4192739794,3:4011131142,8:3185451603,16:2136405656,
            25:1306618030,32:866944550,64:105507542,100:7556638,
            128:882162,160:71446,200:2901,230:239}
    for n in range(1,231):
        k=500 if n<=190 else 100 if n<=210 else 22
        p=tau+(1-tau)*F(4,7)*(1-F(1,7*(k+1)))**6
        assert p>delta
        z=(p*a+eps)/(p-delta+eps)
        assert 0<=a<z<F(1,3) and 1-z>=k*(z-a)
        assert (z-a)*p==z*delta+(1-z)*eps
        if n>1:
            assert z/n > a/(n-1)
        if n in counts:
            assert 3*z*counts[n] < n <= 3*z*(counts[n]+1)
        a=z
        if n in (190,210,230):
            print('n =',n, 'negative/positive ratio bound',float(a))
    print('230 copies. All recurrences and all twelve crossing-partition counts pass.')



def limit_of_induction():
    a=F(1,15)
    factor=F(450,7)
    for k,expected in [(0,F(1)),(1,F(1,3))]:
        assert factor*(basis_integral(k+2,0,1)-2*a*basis_integral(k+1,0,1)
                       +a*a*basis_integral(k,0,1)) == expected
    mass=F(136,181)
    eps=factor*(F(26,27)-a)**2/(181*27**7)
    tau=F('.0048')
    T=F(189,181)/(1-tau)
    for L,n in [(F(16,21),1343),(T*((1-tau)*F(16,21)+tau),319)]:
        assert L>mass+eps
        r=L/(mass+eps)
        assert eps*(r**(n-1)-1) < (L-mass-eps)/3 < eps*(r**n-1)
        print('Lower bound on the induction ratio crosses 1/3 at',n)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions by running without -O.')
    envelope()
    rates()
    certificate()
    radial_weights()
    orthogonal()
    limit_of_induction()