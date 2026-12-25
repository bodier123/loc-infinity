"""Run with python3 check_alignment.py. All comparisons use integers or fractions.

These are independent consistency checks for Alignment.tex. They do not
search for POVMs or establish the cited hidden-state or violation results.
"""

from fractions import Fraction as Q
from math import comb
from itertools import product

TAU = Q(1, 181)
X = Q(5, 724)


def werner(t):
    """Coefficients of I and F in dimension eight."""
    return (Q(8 + t, 504), -Q(1 + 8*t, 504))


def check_inputs():
    i0, f0 = werner(0)
    iw, fw = werner(TAU)
    assert (iw, fw) == (Q(23, 1448), -Q(3, 1448))
    assert (iw-i0, fw-f0) == (i0/1448, (f0-Q(1, 8))/1448)
    assert (63*i0/64, (63*f0+Q(1, 8))/64) == (Q(1, 64), 0)
    assert werner(-8) == (0, Q(1, 8))
    for z in (0, 1, 2, -Q(181, 8)):
        i, f = werner(-1 - 7*z*TAU)
        assert i + 8*f == (1 + 7*z*TAU)/8
        assert sum(werner(z*TAU)) == (1 - z*TAU)/72
    for j in range(1, 25):
        d = 8**j
        lam = Q(d, d+1)
        assert (d-lam*d*d)/(d*d-lam*d) == -1 + Q(1, d) + Q(1, d*d)
        assert sum(comb(j,t)*Q(1,8)**t*Q(7,8)**(j-t) for t in range(j+1)) == 1
        r = Q(1,d)
        assert (1-r-r*r)*(5+8*r)-(1-r*r)*(5+r) == r*(2-8*r-7*r*r) > 0
        assert sum(comb(j,t)*9**t for t in range(j+1)) == X**j * 1448**j


def check_tails():
    # This also checks the finite constants used by the all-size Lean proof.
    assert (1+X)**50 - 1 < Q(5,12)
    assert 50*X < Q(7,20)
    assert 2*Q(7,20)**2 < Q(1,4)
    assert (1+3*X)**50 < 3*Q(93,100)
    assert (1+3*X)**800 < 3**15
    assert Q(9,8)**15 < 6 and Q(6,5)**15 < 16
    assert Q(7,188) > Q(1,50)
    # Independent exact sums at the right endpoints of the first 12 bands.
    for m in range(1,13):
        n = 50*m
        num = sum(comb(n,j)*5**j*724**(n-j) for j in range(m,n+1))
        assert 12*num < 5*724**n
        assert Q(6,5)*Q(num,724**n) <= Q(6,5)*Q(93,100)**m


def check_steps():
    # Exact forward and reverse identities for mixtures of interaction orders.
    for n in range(2,25):
        for a in ([0]+[Q((i+1)**2, i+4) for i in range(1,n+1)],
                  [0]+[comb(n,i)*Q(7,181)**i for i in range(1,n+1)]):
            old, old_mean = 0, None
            for k in range(1,n+1):
                u = [a[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1)]
                gain = sum(u)
                mean = sum(j*t for j,t in enumerate(u))/gain
                var = sum((j-mean)**2*t for j,t in enumerate(u))/gain
                assert (gain-old)/gain == mean/k
                if old_mean is not None:
                    assert mean-old_mean == var/(k-mean)
                old, old_mean = gain, mean
        assert old == (1+7*TAU)**n - 1
        assert old_mean/n == Q(7,188)/(1-Q(181,188)**n)


def check_sectors():
    for s in range(2,7):
        for t in (Q(0), TAU, Q(2,47)):
            a, d = 1+t, 1+8*t
            assert 8+t >= s*d and s*a >= d
            c = (9*a-(s+1)*d)/(9*s*a-(s+1)*d)
            u, v = Q(s,8), Q(s*(s+1),72)
            assert 0 <= c <= 1
            assert c*(s*a*u-d*v) == a*u-d*v
    assert TAU/Q(2,47) == Q(47,362) < Q(13,100)


def check_shared_law():
    # Each pair of endpoints has the same centre marginal. The two labels
    # of each sheet are grouped to test the full affine reweighting identity.
    weights = [Q(1,5), Q(1,7), Q(1,8)]
    base = [Q(1,4)]*4
    plus = [[Q(1,2),q,Q(1,2)-q,0] for q in (Q(1,4),Q(1,3),Q(1,8))]
    minus = [[0,Q(1,2)-q,q,Q(1,2)] for q in (Q(1,4),Q(1,3),Q(1,8))]
    def prob(w):
        return [(1-2*sum(weights))*base[t] + sum(
            k*(plus[i][t]+minus[i][t]+w[i]*(plus[i][t]-minus[i][t])/2)
            for i,k in enumerate(weights)) for t in range(4)]
    p = prob([Q(0)]*3)
    for signs in product((-1,0,1), repeat=3):
        w = list(map(Q,signs))
        q = prob(w)
        assert sum(q) == 1
        assert all(a/2 <= b <= 3*a/2 for a,b in zip(p,q))
        assert min(prob([2*v for v in w])) >= 0
        expected = Q(1,2)+sum(k*w[i]*(sum(plus[i][:2])-Q(1,2))
                              for i,k in enumerate(weights))
        assert sum(q[:2]) == expected



def check_renormalization():
    # Each raw block has size d by d. Compare coefficients of identity and swap
    # separately. A positive scalar multiple alone would not prove the claim.
    for j in range(1,13):
        d = 8**j
        r = Q(1,d)
        eta = 1-r
        critical = ((1-eta)/d**2 + eta/(d*(d-1)), -eta/(d*(d-1)))
        assert critical == ((1+r)/d**2, -r/d)
        for c in (Q(0), Q(1,5), Q(9,10), Q(1)):
            i, f = (1-c)/d**2 + c*critical[0], c*critical[1]
            assert d*d*i + d*f == 1
            # rank-one effect d*p*P, trace p for all c
            assert d*i == (1+c*r)/d
            assert d*f == -c/d
            assert Q(8,9)**j * Q(1,d) == Q(1,9)**j
    # Countercheck an often-confused visibility. Substituting lambda for
    # eta in the antisymmetric mixture gives a genuinely different matrix.
    assert Q(8,9) != Q(7,8)


def check_profiles():
    a, b = Q(181,8), Q(1,200)
    p = lambda z: z**3 + Q(1,10**10)*(z**4 + z**5)
    def h(s,t,u,v):
        return p(-a) + b*(p(s-a)-p(-a)) + p(t-a)-p(-a) + p(u)-p(-a)*v
    for z in (-a, Q(-1), Q(0), Q(1), Q(13,8), Q(181)):
        assert h(z+a,0,0,0) == (1-b)*p(-a) + b*p(z)
        assert h(0,z+a,0,0) == h(0,0,z,1) == p(z)
    # The extension below -181 is tested via the partial transpose.
    for z in (Q(-3000), Q(-1448), Q(-500), Q(-181001,1000)):
        t = (max(z, Q(-1448))-181)/2
        i,f = werner(t*TAU)
        assert 0 < t/z < 1 and i >= 0 and 1 >= i+8*f == -t/1448 > Q(1,8)
        assert t/z * z == t


def check_word_statistic():
    # All ordered pairs on four reports, including every fabricated word.
    # H(x)=1/8+(x-1/2)^2 on a binary alphabet. The unbiased statistic
    # differs from H(empirical) whenever both symbols occur.
    for n in (4,5,6):
        words = list(product((0,1), repeat=n))
        def statistic(w):
            s = sum(w)
            return Q(3,8)-Q(s,n)+Q(s*(s-1),n*(n-1))
        for w in words:
            x = Q(sum(w),n)
            assert 0 < statistic(w)
            assert abs(statistic(w)-(Q(1,8)+(x-Q(1,2))**2)) <= Q(1,n)
        for x in (Q(0), Q(1,9), Q(1,2), Q(1), Q(7,6)):
            assert sum(statistic(w)*x**sum(w)*(1-x)**(n-sum(w))
                       for w in words) == Q(1,8)+(x-Q(1,2))**2
    # Two letters are insufficient for this correction despite H>0.
    assert Q(3,8)-Q(1,2) < 0


def check_all_order_obstruction():
    # Both labs report zero on every site in the coordinate basis.
    # Sum the signed entries as rationals before comparing to the closed form.
    base = Q(8 - 1, 504)
    state = Q(23 - 3, 1448)
    delta = state - base
    assert delta / base == -Q(1, 181)
    for n in (50, 73, 74, 119, 125, 126):
        terms = [comb(n, j) * delta**j * base**(n-j) for j in range(n+1)]
        assert sum(terms) == state**n > 0
        shift = sum((-1)**(j+1) * terms[j] for j in range(1, n+1))
        unit = (base**n + shift) / base**n
        doubled = (base**n + 2*shift) / base**n
        assert unit == 2 - Q(182, 181)**n
        assert (unit < Q(1, 2)) == (n >= 74)
        assert (doubled < 0) == (n >= 74)
        assert (unit < 0) == (n >= 126)


def check_all_string_replies():
    # Exhaust all local functions from two-bit questions to two-bit answers.
    # Correlation across coordinates invalidates naive multiplication.
    words = list(product((0,1),repeat=2))
    sides = list(product(words,repeat=4))
    best = 0
    for left in sides:
        for right in sides:
            wins = sum((left[i][0]^right[j][0]) == x[0]*y[0] and
                       (left[i][1]^right[j][1]) == x[1]*y[1]
                       for i,x in enumerate(words) for j,y in enumerate(words))
            best = max(best,wins)
    assert best == 10 and Q(best,16) > Q(3,4)**2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are enabled.")
    for test in (check_inputs, check_tails, check_steps, check_sectors, check_shared_law,
                 check_renormalization, check_profiles, check_word_statistic,
                 check_all_order_obstruction, check_all_string_replies):
        test()
        print("PASS", test.__name__)
