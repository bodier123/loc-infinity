"""Exact cross-checks for the paired comparison and the earlier scalar obstruction."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def check_entries():
    # Each pair of indices determines the corresponding identity and swap entries.
    for i, f, j, h in product((0, 1), repeat=4):
        r, s = Q(8*i-f, 504), Q(8*j-h, 504)
        z, w = 23*i-3*f, 23*j-3*h
        assert 55*z - 79128*r == 8*(Q(9, 8)*i - f)
        # Symmetric and antisymmetric subspaces have ranks 36 and 28.
        haar = Q((i+f)*(j+h), 4*36) + Q((i-f)*(j-h), 4*28)
        assert haar == 63*r*s + 81*Q(f*h, 72**2)
        assert haar == z*w - 1449*(z*s+r*w) + 2099664*r*s


def check_recurrence():
    # Independently expand (1449 + x)^n modulo x^2 + 63.
    g, nxt = 55, 79128
    for n in range(121):
        even = sum(comb(n, j) * 1449**(n-j) * (-63)**(j//2)
                   for j in range(0, n+1, 2))
        odd = sum(comb(n, j) * 1449**(n-j) * (-63)**(j//2)
                  for j in range(1, n+1, 2))
        assert g == 55*even - 567*odd
        if n <= 119:
            factor = Q(g, 55 * 1448**n)
            assert Q(3, 400) < factor
            assert (factor == 1 if n == 0 else factor < 1)
        else:
            assert g < 0
        g, nxt = nxt, 2898*nxt - 2099664*g


def check_first_layers():
    # Use only the three scalar inequalities displayed in the note.
    # Start from the signed sum, charging every higher order at 6/5.
    a = [comb(104, j)*Q(-1, 161)**j for j in range(4)]
    a[0] -= Q(6, 5) * sum(comb(104, j)*Q(1, 161)**j for j in range(4, 105))
    assert a[3] < 0
    for j, c in enumerate((343, 147, 21)):
        a[j] += a[3]*Q(513*c, 261631)
    assert a[2] > 0
    for j, c in enumerate((49, 14)):
        a[j] -= a[2]*Q(c, 65)
    assert a[1] < 0
    assert a[0] + a[1]*Q(63, 55) > Q(1, 500)


def check_scalar_limit():
    # Values depend only on subset size. No physical realization is asserted.
    b = [Q(1), Q(229, 200), Q(-1), Q(24, 25)] + [Q(0)] * 102
    for j in range(1, 106):
        mix = sum(comb(j, k) * 7**(j-k) * b[k] for k in range(j+1)) / 8**j
        assert -mix <= b[j] <= (1 + Q(1, 8**j))*mix
        if j >= 3:
            assert mix / Q(7, 8)**j == (1 + Q(4, 8575)*j*(j-13)**2
                                        + Q(9, 17150)*j**2 + Q(6577, 68600)*j)
    assert sum(comb(105, j) * Q(-1, 161)**j * v
               for j, v in enumerate(b)) == Q(-11959, 23847320)
    assert 63*b[0] + 81*b[2] == -18  # fails the new physical comparison


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_entries()
    check_recurrence()
    check_first_layers()
    check_scalar_limit()
    print("Checked the Haar entries and recurrence through 120.")
    print("The scalar array at 105 fails the two-register comparison.")
