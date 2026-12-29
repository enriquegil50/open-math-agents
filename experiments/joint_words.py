"""Finite checks for the two simultaneous-shift notes, Python 3.10+.

These tests use integers and fractions. They neither simulate the
asymptotic quantile construction nor test colourings of all integers.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def mask(k, n):
    return sum(((1 << a)-1) << (i*n) for i, a in enumerate(k))


def fibre_counts(a, n, vertices):
    ks = list(product(range(n+1), repeat=a))
    hist = {}
    for k in ks:
        keep = ~mask(k, n)
        hist[k] = Counter(x & keep for x in vertices)

    def fibre(k, x):
        return hist[k][x & ~mask(k, n)]

    # For every k, check the exact weak tail inequality for every
    # attained ratio, rather than only at the asymptotic threshold.
    def tail(ratios):
        count = 0
        for r, freq in sorted(Counter(ratios).items()):
            count += freq
            assert count <= r*len(vertices)
        return count

    tails = 0
    violations = 0
    for k in ks:
        ratios = [F(fibre(k, x)*2**(a*n-sum(k)), len(vertices))
                  for x in vertices]
        tails += tail(ratios)
        for b in range(1, n-max(k)+1):
            high = tuple(y+b for y in k)
            for i in range(a):
                lo_i = tuple(y+b*(i == j) for j, y in enumerate(k))
                hi_i = tuple(y+b*(i != j) for j, y in enumerate(k))
                rs = [F(fibre(high, x)*fibre(k, x),
                        fibre(lo_i, x)*fibre(hi_i, x))
                      for x in vertices]
                tails += tail(rs)
                violations += sum(r < 1 for r in rs)
    return tails, violations


def fibres():
    rng = Random(1602026)
    count = violations = 0
    for a, n in [(2, 2), (2, 4), (3, 3), (4, 2)]:
        for i in range(1, 5):
            vertices = [x for x in range(1 << (a*n)) if rng.randrange(i+1) == 0]
            tests, bad = fibre_counts(a, n, vertices)
            count += tests
            violations += bad
    assert violations > 0
    print("Fibre ratios:", count, "below one:", violations)


def check_chunk_code():
    # The numerical lengths below use the same integer chunk rule
    # as the argument. Compare the estimate for every possible last
    # index with a direct calculation of all touched chunk lengths.
    checked = 0
    for q in (1, 3, 7, 64, 259):
        for length in (q+1, 2*q+1, 5*q, 2000, 100000):
            covered, size = 0, q
            while covered < length:
                for j in range(covered+1, min(length, covered+size)+1):
                    assert 4*size >= 4*q
                    assert 16*(covered+size) <= 16*(2*j+q)
                    checked += 1
                covered += size
                size *= 2
            assert 16*covered <= 16*(2*length+q) <= 100*length
    # Check an actual small simultaneous encoding by repetition.
    # This toy uses 1+2 bits and repeats each bit 16 times. A single
    # changed bit in a chunk moves >= one quarter of the chunk.
    a, n = 3, 3
    changed = set()
    for mask_tuple in product(range(1, 1 << n), repeat=a):
        j = sum(x.bit_length() for x in mask_tuple)
        d = sum(16*x.bit_count() for x in mask_tuple)
        assert 4*a <= d <= 16*(2*j+a)
        changed.add((j, d))
    print("Chunk indices:", checked, "joint toy weight pairs:", len(changed))


def score(t):
    return (t % 1-F(1, 2))**2


def swap(centre, step):
    v = step/2
    new = score(centre-3*v)+score(centre+3*v)
    old = score(centre-v)+score(centre+v)
    return new-old


def geometry():
    stats = Counter()
    for t, m in product((12, 16, 20, 40, 100), (1, 1000, 1000000)):
        h, r = F(1, 2**(2*t)), F(1, 2**(3*t))
        n = 10**8*(8*t+1)*2**(8*t)
        p = m*n
        k, k0 = n*r//1000, n//100
        R = m*k
        q = -((-1000*R*h)//1)
        length = R//100
        assert q < length
        assert swap(0, 2*r) <= -2*r
        assert swap(F(33, 100), 2*r) == 4*(2*r)**2
        assert swap(F(35, 100), 13*h*h) == 4*(13*h*h)**2
        for a in (1, 2, 7, 1//h):
            max_signs = 16*(2*length+a*q)
            energy_sign = 8*max_signs*r*r/p
            energy_extra = 2*m*k0*(13*h*h)**2/p
            assert energy_extra/3 > h**4
            assert energy_extra+energy_sign < 4*h**4
            loss = 8*r*q/p
            assert loss >= 7*h**4 > 2*(energy_extra+energy_sign)
            assert 12*R*r/p+2*(energy_extra+energy_sign) < h**3
            # The colour bound (1) with c=1/10. Estimate t there
            # from above without materializing (length+1)**a.
            slack = 2+(a+1).bit_length()+a*(length+1).bit_length()
            b = 10*(slack+(2*a).bit_length())
            assert 9*(length-a*b)-10*slack > 8*length
            stats["successes"] += 1
            if 2*energy_extra > 8*r/p:
                stats["single-swap bound too small"] += 1
    print("Simultaneous geometry:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    fibres()
    check_chunk_code()
    geometry()
