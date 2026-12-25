"""Exact checks for paper/weighted.tex. Run with assertions enabled.

The polynomial and Haar integration arguments are on paper. No output of
this script is an input to the Lean proofs. The two smaller correction
meshes and the Haar certificate have their own checkers.
"""

from fractions import Fraction as F
from math import comb

from check_schedules import literal, ROOT
from verify_werner_joint import (
    basis_integral, interval_poly, jensen_negative, orthogonal, radial_weights, solve,
)

if not __debug__:
    raise RuntimeError("Enable assertions for the weighted estimates.")


def interpolation():
    """Check which side of the inverse is used, including both odd factors."""
    for odd, cuts in enumerate((["0", ".049925", ".202425", "1"], ["0", ".18", "1"])):
        cuts = list(map(F, cuts))
        n = len(cuts)-1
        M = [[basis_integral(i, a, b, odd) for i in range(n)]
             for a, b in zip(cuts, cuts[1:])]
        columns = [solve(M, [F(j == k) for k in range(n)]) for j in range(n)]
        polys = list(zip(*columns))
        for j in range(n):
            for k in range(n):
                assert sum(M[i][j]*polys[i][k] for i in range(n)) == (j == k)
        for q in polys:
            if not odd:
                assert abs(sum(q)) < 75
            for sign in (-1, 1):
                p = [F(sign*x, 4**odd) for x in q] + [F(0)]*odd
                p[2] += 76
                assert min(interval_poly(p, F(2, 5), F(1))) >= 0


def beta_moment(k, u):
    """Direct integration of the negative part under the beta density."""
    left = u/(8-k)
    slope = left + (8+u)/k
    stop = left/slope
    integral = sum((-1)**i * comb(7-k, i) *
                   (left * stop**(k+i)/(k+i) - slope*stop**(k+i+1)/(k+i+1))
                   for i in range(8-k))
    return 7*comb(6, k-1)*integral


def spectral():
    tau = F(3, 625)
    cutoff = F(208, 27)
    for t in [".00004", ".0011", ".011", ".11", ".2", ".21", ".43", "1"]:
        for k in range(1, 8):
            assert beta_moment(k, F(t)) == jensen_negative(k, F(t))
    # Strict slack relative to the schedule's 4e-11.
    for high, top, mass, low in [("1e-8", "8.0011", "8.21", "0"),
                                  ("1e-6", "8.011", "8.43", "1e-8")]:
        high, top, mass, low = map(F, [high, top, mass, low])
        assert beta_moment(1, top-8) > high
        assert min(beta_moment(k, mass-8) for k in range(1, 8)) > high
        assert 0 < mass-top < cutoff < top
        cost = (1-tau)*75*(top-cutoff)**8/(56*(2*top-mass)*top**6)
        assert cost < F("3.995e-11")+tau*low
    assert min(beta_moment(k, F(1, 5)) for k in range(1, 8)) >= F(1, 5*21000000)
    print("Interpolation, beta moments, strict cap fee and spectral mass bound passed.")


def estimates():
    tau = F(3, 625)
    fee = F(4, 10**11)
    delta = 1-(1-tau)*F(181, 189)
    rates = [F(0)]
    for end, ell in literal(ROOT / "scripts/schedule.py", "schedule"):
        reserve = tau+(1-tau)*F(4, 7)*(1-F(1, 7*(ell+1)))**6
        while len(rates) <= end:
            rates.append((reserve*rates[-1]+fee)/(reserve-delta+fee))
    assert len(rates) == 232

    script = ROOT / "checks/haar/verify.py"
    errors = [F(0)]
    fee = F(literal(script, "FEE"), 10**13)
    for _, growth, cap, _ in literal(script, "STAGES"):
        while errors[-1] <= F(cap, 10**9):
            errors.append(errors[-1]*(1+F(growth, 10**5)) + fee)
    assert len(errors) == 1027
    return rates, errors


def groups():
    rates, e = estimates()
    haar = e[-1]/(1-e[-1])
    assert haar < F(1643, 2000)
    assert 10**9 * max(rates[1], rates[2]/2) <= F(2, 25)
    assert haar + F(4, 23) < F(249, 250)
    # Works up to ten sites per factor. A replacement has a uniform cost.
    eta = F(1, 10**9)
    assert all(a/(1-a) <= eta for a in rates[:10])
    g = (208-27*F(9, 20)*(F(41, 5)+21000001*eta))/181
    cost = F(107, 100)
    assert g > 0 and F(25, 27)+F(416, 4887)*(1+2*eta)/g < cost
    price = F(2673, 10**14)
    p = max(e[k]*cost**(2*k)/k for k in (1, 2))
    assert p == e[2]*cost**4/2 == F(1336070647585219, 5*10**25) < price
    assert 4*9_355_792_691*p < 1 <= 4*9_355_792_692*p
    # One full common block and two crossing partitions on the other sites.
    q = 2*2_836_701_603*p
    assert q + 2*p < 1
    assert haar + q/(1-q) < 1 <= haar + (q+2*p)/(1-q-2*p)
    assert 2*9000000000*price < F(241, 500) < F(1, 2)
    assert 2*2800000000*price < F(3, 20)
    assert haar+F(3, 17) < F(499, 500)
    # The components may be chosen for each pair of terms.
    assert 1460*e[725]/(1-e[725]) < 1 < 1461*e[725]/(1-e[725])
    print("Shared blocks, crossing pairs and both mixed budgets passed.")
    print("Full 1026-site common block plus 2,836,701,603 sites at the exact prices.")
    for b in range(1, 11):
        prior = (b*rates[b].denominator - 1)//(3*rates[b].numerator)
        rate = max(e[k]*cost**(b*k)/k for k in range(1, b+1))
        new = (rate.denominator-1)//(4*rate.numerator)
        assert new*4*rate < 1 <= (new+1)*4*rate
        print(f"Maximum block size {b:2}. Reserve {prior:>12,}. Neighbours {new:>12,}.")


if __name__ == "__main__":
    radial_weights()
    orthogonal()
    interpolation()
    spectral()
    groups()
