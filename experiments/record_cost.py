"""Finite checks for the limitation of the two record mechanisms.

All comparisons are exact. Use Python 3.10+ without optimization.
"""

from fractions import Fraction as F
from itertools import product, permutations
from math import isqrt
from random import Random


def quick_orbits():
    # Two distinct operations on one pair of each type, acted on by
    # all permutations of four positions. No independent subset of
    # the resulting orbit may contain endpoints of one of these edges.
    edges = [tuple(sorted((p, (p[1], p[0], p[3], p[2]))))
             for p in permutations(range(4))]
    assert len(set(edges)) == 12
    assert len(set(x for e in edges for x in e)) == 24

    # A bin pair offers the smaller of its two counts. Count all
    # simultaneously available pairs in both ways on a tiny instance.
    bins = 0
    for counts in product(range(4), repeat=6):
        opt = min(sum(counts[2*i+j] for i, j in enumerate(bits))
                  for bits in product(range(2), repeat=3))
        assert opt == sum(min(counts[i:i+2]) for i in range(0, 6, 2))
        bins += 1
    print("Toy orbit:", len(edges), "permutations. Bin tests:", bins)


def position_tests():
    lower = 2*F(98, 100)*F(1, 100)*F(103, 8)**2/3
    upper = 2*F(1, 100)*F(105, 8)**2
    assert lower > F(107, 100) and upper < F(345, 100)
    # e^(-1/4) > 3/4 by the tangent bound.
    assert F(105, 1000)*F(3, 4)/4 > F(19, 1000)
    tests = 0

    def score(x):
        return (x % 1-F(1, 2))**2

    def bump(x, b, h):
        return max(0, h-abs((x-b)-round(x-b)))**2/(2*h)

    def gain(x, y, f):
        return f(2*x-y)+f(2*y-x)-f(x)-f(y)

    for k in (6, 10, 15, 20):
        h, r = F(1, 2**(2*k)), F(1, 2**(3*k))
        delta = F(1, 10**7)*h**4
        err = delta/100
        assert h**4 == h*r**2
        assert 32*r**3/1000+upper*h**4 < F(7, 2)*h**4
        assert 2*err/h**2 < F(1, 10000)
        for i, j in product(range(12, 25), repeat=2):
            x, y = 2+r*i/12, 2-r*j/12
            S = x-y
            diff = gain(x, y, score)
            assert diff == -2*S+4*S*S and diff <= -2*r
            for b in (0, F(1, 4), h/2, -h/4, -r, 2*r):
                val = gain(x, y, lambda t:
                           score(t)-bump(t, 0, h)-bump(t, b, h))
                assert val <= 2*3*4*r
                tests += 1
        for c, shift in product((F(227, 100), F(248, 100)),
                                (F(103, 8), 13, F(105, 8))):
            d = shift*h*h
            x, y = c-d/2, c+d/2
            assert gain(x, y, score) == 4*d*d
            for t in (x, y, 2*x-y, 2*y-x):
                for b in (0, F(1, 4), F(1, 2), -F(1, 8)):
                    assert bump(t, b, h) == 0
                    tests += 1
    print("Swap tests:", tests, "asymptotic step coefficients:", lower, upper)


def digits():
    rng = Random(160)
    tests = 0
    # Smaller bases and depths test the suffix identity. The physical
    # asymptotic inequalities are independent of this finite example.
    for b, t, H in product((3, 7, 12, 33), (1, 2, 4, 17), (1, 100, 91**5)):
        for _ in range(10):
            base, p, per = 1 << b, 465, F(107, 3)
            A = H.bit_length()-1
            L = F(H*p*p, 2**A)/per
            delta = L/base
            ds = [rng.randrange(base) for _ in range(t)]
            raw = 79
            for d in ds:
                raw = base*raw+d
            offset = 79
            for i, d in enumerate(ds):
                j = -A-b*(t-i)
                arg = F(H*p*p*raw, 2**(-j))/per
                assert 0 <= arg-L*offset-delta*d < delta
                offset = base*offset+d
                tests += 1
    print("Integer-prefix tests:", tests)


def mass_and_frontier():
    rng = Random(1123160)
    stats = dict(marked=0, unmarked=0, mixed=0, branches=0)
    # Abbreviated toy branching trees. Denominators in the moderation
    # test are the actual numbers of children, including inactive ones.
    for depth in (1, 2, 3):
        for trial in range(120):
            D = 2**(8*depth+5)
            threshold = 2**rng.randint(5, 8*depth+4)

            def build(d, level):
                if not level or (level < depth and rng.randrange(3) == 0):
                    # full outer leaf or a terminal with an inner record
                    full = rng.randrange(8) == 0
                    return (d, d >= threshold and not full, [], full)
                m = rng.choice((4, 8, 16, 64, 128))
                if level > 1:
                    m = min(m, 8)
                children = [build(d//m, level-1) for _ in range(m)]
                count = sum(x[1] for x in children)
                if 0 < count < m:
                    stats["mixed"] += 1
                return d, count*64 >= m, children, False

            # With m>=4 use lambda=1-1/64 for the toy estimates.
            assert 4*63**64 >= 64**64

            def verify(node, denominator):
                d, marked, children, full = node
                if not marked:
                    assert d >= threshold
                    if full or children[0][0] < threshold:
                        return d
                    bad = [u for u in children if not u[1]]
                    m = len(children)
                    assert 64*len(bad) >= 63*m
                    assert len(bad)**64 >= m**63
                    return sum(verify(u, 1) for u in bad)
                assert d >= threshold
                if not children:
                    t = 1+isqrt(((100*D)**2-1)//denominator)
                    assert (100*D)**2 <= t*t*denominator
                    assert 100*t*t*denominator <= 103*(100*D)**2
                    return t*t
                good = [u for u in children if u[1]]
                m = len(children)
                weights = [verify(u, denominator*len(good)) for u in good]
                total = sum(weights)
                assert len(weights)*64 >= m
                for w in weights:
                    assert 10000*m*w >= total and m*w <= 1024*total
                    stats["branches"] += 1
                return total

            node = build(D, depth)
            w = verify(node, 1)
            if node[1]:
                stats["marked"] += 1
            else:
                stats["unmarked"] += 1
                assert w**64 >= threshold*D**63
    assert all(stats.values())
    print("Variable trees:", stats)


def annulus():
    from collections import Counter
    # Uniform rho on a small discrete cube. Sum_ux of convolution
    # counts squared equals the count obtained by pairing differences.
    pairs = bad = 0
    shifts = list(product(range(3), repeat=2))
    universe = list(product(range(3), repeat=2))
    def add(a, b):
        return a[0]+b[0], a[1]+b[1]
    def sub(a, b):
        return a[0]-b[0], a[1]-b[1]
    def ann(d):
        return 2 <= d[0]**2+d[1]**2 <= 5
    noise = Counter(sub(a, b) for a, b in product(shifts, repeat=2))
    fail = sum(k for d, k in noise.items() if not ann(d))
    for mask in range(1, 1 << len(universe)):
        points = {p for j, p in enumerate(universe) if mask >> j & 1}
        irregular = {p for p in points
                     if not any(ann(sub(p, q)) for q in points)}
        def counts(X):
            sums = Counter(add(v, t) for v in X for t in shifts)
            n = sum(k*k for k in sums.values())
            assert n == sum(noise[sub(a,b)] for a, b in product(X, repeat=2))
            assert len(sums)*n >= (len(X)*len(shifts))**2
            return n
        assert counts(irregular) <= len(irregular)*fail
        bad += counts(points) > len(points)*fail
        pairs += 1
    assert bad > 0
    assert 4*45000**2*F(3, 2) < 120000**2 and 120000 < 2**17
    total = 0
    for m in range(1, 500):
        for h in range(m//100+1):
            lo = (m-h)*39994**2
            hi = (m-h)*50006**2+h*120006**2
            assert m*30000**2 < lo <= hi < m*60000**2
            assert 10000*m*39994**2 >= hi and m*50006**2 <= 1024*lo
            total += 1
    print("Annular tests:", total, "bounds,", pairs, "sets,", bad,
          "failures if using all points.")



def balance():
    for k in range(64, 512):
        lam = F(k-1, k)
        p = 8*lam/(8*lam+1)
        q = -1/(8*lam+1)
        assert p*F(5, 8) == lam+p*(F(1, 2)-lam)
        assert q*F(5, 8)+F(1, 8) == q*(F(1, 2)-lam)
        w = (8*lam+1)/(11*lam+2)
        assert w*p*F(5, 8)+1-w == w
        assert w*q*(F(1, 2)-lam) == (lam-F(1, 2))/(11*lam+2)
    assert F(9, 13) == F(8+1, 11+2)
    assert F(1, 26) == F(1, 2)/(11+2)
    print("Exponent balances: 448 and the uniform case.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    quick_orbits()
    position_tests()
    digits()
    mass_and_frontier()
    balance()
    annulus()
