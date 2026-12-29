"""Exact controls for the level-set argument. Python 3.10+ without -O."""

from fractions import Fraction as Q
from itertools import product, combinations

from energy_split import smooth, dot, shift, energy

p, r = Q(37, 16), Q(17, 16)
a, beta = p-r, p-r+1
eta = Q(1, 10**12)
delta = Q(1, 10000)


def table():
    """Bounds for the two terms in the one-variable calculation."""
    assert Q(417, 100)**16 < 2**33
    for U in (0, 1):
        assert (Q(417, 100)*(1+a*(1-eta)*U/2) >
                Q(1005, 1000)*(2+2*r+Q(2, 1000)+2*a*U*Q(1001, 1000)))
    assert a**5 * Q(202, 100)**9 < Q(4435, 1000)**5
    assert 2*beta*Q(101, 100) >= Q(454, 100)
    assert (2+2*p)*Q(101, 100) <= Q(670, 100)
    cuts = [0, 65, 90, 110, 125, 140, 155, 200, 550, 600]
    bounds = [(0, 965), (113, 1085), (166, 1154), (209, 1194), (241, 1225),
              (272, 1250), (303, 1287), (387, 1290), (265, 746)]
    for i, (low, high) in enumerate(bounds):
        s, t = Q(cuts[i], 1000), Q(cuts[i+1], 1000)
        for z in (s, t):
            assert z**21 * (Q(454, 100)-Q(670, 100)*z)**16 >= Q(low, 1000)**16
        z = max(s, min(t, Q(41, 189)))
        assert Q(4435, 1000)**80*z**41*(1-z)**148 <= Q(high, 1000)**80
        assert 1000+low > high
    assert (p+Q(1, 2))*Q(6, 17) == Q(135, 136)
    assert 5-Q(3, 17) == Q(82, 17)
    assert Q(3, 4)+Q(6, 17)*Q(382, 100) < 2+Q(6, 17)*p
    print("Rational comparisons for all nine intervals and the final exponents.")


def budget16(u, v):
    return u**17 * (eta+u/v)**20 / v**16


def down(z):
    """Lower bound for the sixteenth root with additive error 1/10000."""
    n = (10000**16*z.numerator)//z.denominator
    from math import isqrt
    for _ in range(4):
        n = isqrt(n)
    return Q(n, 10000)


def allocations():
    count = tilts = wrong = 0
    for k in range(-18, 19):
        u, v = Q(10)**k, Q(1)
        x = u/v
        U = x/(x+eta)
        g = 2*r+2*x+2*a*U*(1+x)
        F = budget16(u, v)
        t0 = u/g
        assert 2*beta*t0 <= v
        sigma = t0/10**12
        for num in range(1, 100):
            y = Q(num, 100)
            A = F/budget16((1-y)*u, v+y*u)
            C = F/budget16(y*u, v)
            assert down(A)+down(C) >= Q(1005, 1000)*(2+g)
            # If no gain in v is credited to the high outcome.
            wrong += down(F/budget16((1-y)*u, v))+down(C) < 2+g
            assert (budget16(y*u+4*sigma, v-4*sigma) <=
                    (1+delta)**16*budget16(y*u, v))
            count += 1
        for num in range(101):
            t = t0*num/100
            assert F/budget16(u+2*t, v-2*t) >= (1-g*t/u)**16
            tilts += 1
    assert wrong
    print("Budget pairs, tangent tests, failures without gain credit:",
          count, tilts, wrong)


def levels():
    # Compute every level set on these instances up to ties.
    count = small = wrong = 0
    for n in (5, 7, 9):
        for size in (1, 2, 3):
            for W in combinations(range(n), size):
                for top in (0, 1, 5, 32):
                    f = ((top, 1, 3)+(0,)*(n-3) if top else
                         (1, 3, 4, 3, 1)+(0,)*(n-5))
                    (h,) = smooth((f,), W)
                    b = dot(h, h)
                    corr = [dot(f, shift(h, z)) for z in range(n)]
                    assert Q(sum(corr[z] for z in W), size) == b
                    for cut in set(corr):
                        if not 0 < cut <= b:
                            continue
                        S = [z for z in range(n) if corr[z] >= cut]
                        e = energy(smooth((f,), S))
                        assert e*b >= cut**2
                        small += e < b
                        wrong += e < cut
                        count += 1
    assert small and wrong
    print("Levels, energy decreases, failures with no square:", count, small, wrong)


def tails():
    count = 0
    for a0, s, gap in product(range(20, 33), range(13), (0, 1)):
        ratio = Q(1, 10**s)
        end = min(1, ratio+gap*delta/10**12)
        bound = Q(1, 10**a0)+end-(1+5*delta)*(ratio-5*delta**3/10**12)
        assert bound <= -2*delta*ratio
        count += 1
    print("Logarithmic tail margins:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    table()
    allocations()
    levels()
    tails()
