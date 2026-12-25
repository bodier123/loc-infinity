"""Generate transition coefficients and independently audit the revised schedule.
All the statements in the Lean build are checked without reading this script.
"""
from fractions import Fraction as F
from math import lcm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

tau = F(3,625)
delta = 1-(1-tau)*F(181,189)
fee = F(4,10**11)
schedule = [(174,5000),(200,500),(218,100),(226,40),(231,22)]
caps = {2,3,8,16,25,32,64,100,128,160,200,230,231}
a = F(0)
i = 0
for end, ell in schedule:
    p = tau+(1-tau)*F(4,7)*(1-F(1,7*(ell+1)))**6
    den = lcm(p.denominator,fee.denominator,delta.denominator)
    print(f"ell {ell} through {end}", *(int(x*den) for x in (p,fee,p-delta+fee)), den)
    while i < end:
        i += 1
        b = (p*a+fee)/(p-delta+fee)
        assert 0 <= a < b < F(1,3)
        assert 1-b >= ell*(b-a)
        assert (b-a)*p == b*delta+(1-b)*fee
        assert (i-1)*b >= i*a
        a = b
        if i in caps:
            n = (i*b.denominator-1)//(3*b.numerator)
            assert 3*n*b < i <= 3*(n+1)*b
            print(f"  cap {i:3}: {n:>14,} sites, a = {float(a):.12g}")
assert i == 231 and F('.329101') < a < F('.329102')
print("All 231 steps and 13 tabulated block sizes pass.")

# Upper envelope for every possible schedule using the fixed constants.
pmax = tau+(1-tau)*F(4,7)
mult = pmax/(pmax-delta+fee)
floor232 = fee*(mult**232-1)/(delta-fee)
assert F('.340278') < floor232 < F('.340279')
print(f"At step 232 even the limiting reserve forces at least {float(floor232):.12g}.")
