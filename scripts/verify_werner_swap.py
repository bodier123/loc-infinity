"""Check every numerical inequality used in the swap game estimates with exact fractions.

Run with Python 3 and assertions enabled. Only the standard library is needed.
The Haar integrals, the reduction to scalar inequalities, and the game argument
require separate proofs. This script verifies scalar constants only.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions to run this checker.")

t0 = Q(1, 160)
gamma = (1 + 8*t0)/7
a = (1 + t0)/(1 + 8*t0)
assert gamma == Q(3, 20) and a == Q(23, 24)


def H(z):
    """Use None for the limit at infinity."""
    w = gamma if z is None else gamma*(1-a/z)
    return w/(8*(1-w))


def R1(v):
    u = (v-1)/(8*v-1)
    return (v-1)**2 * (1-u)**6/(2*(8*v-1))


def R2(v):
    u = (v-1)/(4*v-1)
    return 7*(v-1)*u*u*(1-u)**5/6


def U(z, y):
    assert y < a < z
    return gamma*(z-a)**8/(8*(z-y)**7)


z = None
for limit in map(Q, ('2.05', '1.6', '1.5')):
    assert H(z) < R1(limit)
    z = limit
y = Q('.82')
assert H(z) < R2(a+y)
for v, w in [('1.3', '.6'), ('1.1', '.3'), ('1.01', '.1'), ('1.00001', '.05')]:
    v, w = Q(v), Q(w)
    assert U(z, y) < min(R1(v), R2(a+w))
    z, y = v, w
w0, b = Q(2, 10**6), 1 + Q(1, 6000)
assert U(z, y) < min(R1(1+w0), R2(b))
assert 2*a > b and 16*a > 8*b  # monotonicity of U(z,b-z) for z>a
assert (1-w0/7)**6/(2*(7+8*w0)) > Q(1, 15)
factor = 15*gamma/(8*(2-b)**7)
assert factor * (1-a+w0)**6 * 25001**2 < 1
print("The one-ray and spectral arithmetic passes.")

A = (1 + Q(1, 25000))**8/(2-b)**7
N0 = 59_000_000
B = N0*A/24**7
assert 2*B*t0 < 1
loss = B/(1-2*B*t0)
assert loss < Q(1, 9) - Q(160, 9*181)
assert (8+t0)/9 - Q(161, 181) == Q(7, 86880)
assert (8+t0)/9 - t0*loss - Q(161, 181) > Q(387, 10**10)
assert loss < Q("0.012886") < Q(1, 9)-Q(160, 9*181)
assert Q(161, 181)-Q(8, 9) == Q(1, 1629)
print("A =", float(A))
print("Bound on loss / t =", float(loss))
print("Margin at N0 over 161/181 >", float(((8+t0)/9-t0*loss-Q(161,181))*Q(999,1000)))
print("The conditional score-operator arithmetic passes through", N0, "pairs.")
# At most one unit of total weight and the indicated aggregate menu error.
loss_one_million = (1_000_000*A*t0/24**7)/(1-2*1_000_000*A*t0/24**7)
assert loss_one_million < Q(14, 10**7)
assert (8+t0)/9 - Q(14, 10**7) - Q(79, 10**6) > Q(161, 181)
print("The conditional menu arithmetic passes at one million sites.")
