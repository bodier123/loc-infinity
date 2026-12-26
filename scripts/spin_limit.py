"""Rational bracket for the asymptotic spin obstruction. Standard library."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("This checker requires Python assertions")


def sqrt_bounds(x):
    scale = 10**40
    z = isqrt((scale**2*x.numerator)//x.denominator)
    return F(z,scale),F(z+1,scale)


def log_bounds(y):
    u=(y-1)/(y+1)
    assert 0<=u<F(3,5)
    m=72
    # Keep intermediate rationals small using outward rounding.
    scale=10**42
    lo,hi=F(u*scale//1,scale),F(u*scale//1+1,scale)
    def series(x):
        return sum(2*x**j/j for j in range(1,2*m,2))
    a,b = series(lo), series(hi)+2*hi**(2*m+1)/((2*m+1)*(1-hi**2))
    return F(a*scale//1,scale),F(b*scale//1+1,scale)


def integrals(s):
    """Bounds on E sqrt(1+s^2 R^2) and E 1/sqrt(1+s^2 R^2)."""
    r0,r1=sqrt_bounds(1+s*s)
    a0=log_bounds(s+r0)[0]
    a1=log_bounds(s+r1)[1]
    f=3/(8*s**3)
    i=(f*(s*r0*(1+2*s*s)-a1),f*(s*r1*(1+2*s*s)-a0))
    j=(4*f*(s*r0-a1),4*f*(s*r1-a0))
    return i,j


def main():
    # The stationary-point equation has a strictly decreasing left side.
    lo,hi=F('1.349105399034'),F('1.349105399035')
    (i0,_),(j0,_)=integrals(lo)
    (_,i1),(_,j1)=integrals(hi)
    a,b=sqrt_bounds(F(2))
    assert a*j0>1>b*j1
    # The numerator in the ratio is positive and increasing.
    lower=(a*i0-1)/(3*hi)
    upper=(b*i1-1)/(3*lo)
    assert F('0.25478075482') < lower < upper < F('0.25478075484')
    print('s in',float(lo),float(hi))
    print('threshold in',float(lower),float(upper))
    assert (1+3*lo*F('0.254781'))/2>b*i1/2
    print('t = 0.254781 gives a strict exponential gap')


if __name__=='__main__':
    main()
