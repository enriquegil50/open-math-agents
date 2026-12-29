"""Exact checks for the translated maxima and the two-witness split.

Run with Python 3.10+ and no external dependencies. All vectors are functions
on a cyclic group, all probability *weights* sum to one, and squared norms use
uniform averages. Small examples exercise identities outside the asymptotic
range of the construction. None is used as a proof of an asymptotic bound.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def shift(f, t):
    n = len(f)
    return tuple(f[(x + t) % n] for x in range(n))


def average_over(f, X):
    n = len(f)
    return tuple(Q(sum(f[(z-x) % n] for x in X), len(X)) for z in range(n))


def dot(f, g):
    return Q(sum(x*y for x, y in zip(f, g)), len(f))


def energy(fs):
    return sum(dot(f, f) for f in fs)


def smooth(fs, X):
    return tuple(average_over(f, X) for f in fs)


def maxima_checks():
    """Compute every autocorrelation entry of a mixture of translated maxima."""
    count = strict = wrong = 0
    for n, k in [(7, 2), (9, 3), (11, 3), (13, 4)]:
        for amps in [(1,), (2, 1), (1, 3), (1, 2, 4)]:
            p = Q(len(amps), n)
            if 2*(k-1)*p >= 1:
                continue
            r = amps + (0,)*(n-len(amps))
            shifts = [shift(r, t) for t in range(n)]
            # Fix the first shift at zero using translation invariance.
            law = Counter(tuple(map(max, zip(r, *(shifts[t] for t in a))))
                          for a in product(range(n), repeat=k-1))
            mean = Q(sum(r), n)
            for x in range(n):
                base = dot(r, shift(r, x))
                val = sum(weight*dot(f, shift(f, x)) for f, weight in law.items())
                val /= k*n**(k-1)
                assert (1-2*(k-1)*p)*base <= val <= base + (k-1)*mean**2
                strict += val < base
                wrong += val > base  # Omitting the additive constant is invalid.
                count += 1
    assert strict and wrong
    print(f"Translated maxima, {count} offsets, {strict} decreases, "
          f"{wrong} failures without the constant term.")


def distribution(fs, W):
    """Enumerate the exact passing law, including the two thresholds."""
    n = len(fs[0])
    hs = smooth(fs, W)
    caps = [max(f) for f in fs]
    R = sum(x*x for x in caps)
    p = tuple(sum(dot(f, shift(h, w)) for f, h in zip(fs, hs)) for w in range(n))
    assert Q(sum(p[w] for w in W), len(W)) == energy(hs)
    law = Counter()
    tuples = []
    for f, h, M in zip(fs, hs, caps):
        cuts = sorted({0, M, *h})
        for i in range(1, M+1):
            for l, r in zip(cuts, cuts[1:]):
                masks = []
                for y in range(n):
                    mask = sum(1 << x for x in range(n) if f[y] >= i and h[(x+y) % n] >= r)
                    law[mask] += Q(r-l, n*R)
                    masks.append(mask)
                tuples.append(tuple(masks))
    assert sum(law.values()) == 1
    for m in range(1, 6):
        if m == 1:
            law_m = law.copy()
        else:
            nxt = Counter()
            for (a, q), (b, r) in product(law_m.items(), law.items()):
                nxt[a & b] += q*r
            law_m = nxt
        assert sum(law_m.values()) == 1
        for x in range(n):
            assert sum(q for a, q in law_m.items() if a >> x & 1) == (p[x]/R)**m
    return p, hs, list(set(tuples))


def fibre_checks():
    """After fixing thresholds check all double samples and every translate."""
    cases = multiple = increase = flatten = laws = 0
    for fs in [((0, 0, 1, 2, 0, 0, 0),), ((2, 0, 0, 0, 1), (0, 1, 1, 0, 0))]:
        n = len(fs[0])
        for W in combinations(range(n), 2):
            p, hs, masks = distribution(fs, W)
            laws += 5
            b = energy(hs)
            # Stress the enlarged domain. Use the whole group to count bad points.
            for a, a2, d in product(masks, masks, range(n)):
                good = {}
                for t in range(n):
                    mask = a[-t] & a2[(d-t) % n]
                    C = [w for w in W if mask >> w & 1]
                    bad = sum(1 for x in range(n) if mask >> x & 1 and p[x] < Q(4, 5)*b)
                    if C and not bad:
                        good[t] = C
                if not good:
                    continue
                X = list(good)
                t0 = max(X, key=lambda t: len(good[t]))
                V = good[t0]
                assert len(V)*len(X) >= sum(map(len, good.values()))
                mixed = Q(sum(p[(w+t-t0) % n] for t in X for w in V), len(V)*len(X))
                assert mixed >= Q(4, 5)*b
                left = smooth(smooth(fs, V), [t-t0 for t in X])
                assert mixed == sum(dot(h, f) for h, f in zip(hs, left))
                assert energy(left)*b >= mixed**2
                assert energy(left) == energy(smooth(smooth(fs, X), V))
                cases += 1
                multiple += len(X) > 1
                if energy(smooth(fs, V))**2 >= b*energy(fs):
                    increase += 1
                else:
                    flatten += 1
    assert multiple and increase and flatten
    print(f"{laws} full passing laws, {cases} fibre checks, {multiple} with multiple shifts, "
          f"{increase} high cases and {flatten} low cases.")


def wrong_domain():
    """The Z/7 control suggested by a draft reviewer."""
    fs = ((0, 0, 1, 2, 0, 0, 0),)
    W = (2, 4, 6)
    hs = smooth(fs, W)
    p = tuple(dot(fs[0], shift(hs[0], x)) for x in range(7))
    b = energy(hs)
    passing = {t: [x for x in range(7) if fs[0][-t] and hs[0][(x-t) % 7]] for t in range(7)}
    X = [t for t, Y in passing.items() if set(Y) & set(W)
         and all(p[x] >= Q(99, 100)*b for x in set(Y) & set(W))]
    assert X == [4, 5]
    V = max((set(passing[t]) & set(W) for t in X), key=len)
    assert V == set(W)
    assert energy(smooth(smooth(fs, V), X)) == Q(5, 6)*b
    assert any(p[x] < Q(99, 100)*b for t in X for x in passing[t] if x not in W)
    print("Wrong-domain control, ignoring points outside W gives 5/6 of the initial energy.")


def joint_maxima(n, k, f, h, x):
    """E[max(f)max(h)]/k with k uniform shifts, using the joint CDF.

    f,h map nonzero positions to positive integer heights. Shared shifts
    within each pair are essential. This works even when n**k is huge.
    """
    values = sorted({0, *f.values()})
    other = sorted({0, *h.values()})
    numerator = 0
    for a0, a in zip(values, values[1:]):
        A = {i for i in f if f[i] >= a}
        for b0, b in zip(other, other[1:]):
            B = {(i-x) % n for i in h if h[i] >= b}
            joint = n**k - (n-len(A))**k - (n-len(B))**k + (n-len(A | B))**k
            numerator += joint*(a-a0)*(b-b0)
    return Q(numerator, k*n**k)


def asymmetric():
    checks = strict = mismatch = 0
    for n, k in [(7, 2), (23, 3), (601, 2), (4001, 5), (50021, 21), (1000003, 308)]:
        for i in (0, 1, 3):
            f = {0: 3, 4: 2} if i == 0 else {0: 2, i: 3, 5: 4}
            for h in [{1: 1}, {3: 7, 0: 4}, {1: 5, 2: 6, 3: 7}]:
                for x in sorted({(j-t) % n for t in f for j in h} | {0, 1, 4, n-1}):
                    value = joint_maxima(n, k, f, h, x)
                    raw = Q(sum(f[t]*h.get((t+x) % n, 0) for t in f), n)
                    base = Q(sum(f.values())*sum(h.values()), n*n)
                    lower = (1-Q((k-1)*(len(f)+len(h)), n))*raw
                    assert lower <= value <= raw + (k-1)*base
                    if n == 7:
                        direct = sum(max(f.get(t, 0) for t in seq)
                                     * max(h.get((t+x) % n, 0) for t in seq)
                                     for seq in product(range(n), repeat=k))
                        assert value == Q(direct, k*n**k)
                    # Independent tuples on the two sides can destroy the peak.
                    mismatch += k*base < lower
                    strict += value < raw
                    checks += 1
    assert mismatch and strict
    print(f"Asymmetric pairs, {checks} offsets up to k=308, "
          f"{mismatch} failures with independent tuples.")


def budgets():
    """Exact numerical margins used in Sections 7 and 8."""
    d = Q(345, 100)
    z = Q(267, 1000)
    e = Q(37, 100)
    assert z + z*e < e and 1-z*d+(1-z)*e < e
    assert (d+e+Q(1, 2))*Q(3, 13) < 1
    assert 5-Q(3, 26) == Q(127, 26)
    assert Q(13, 20)**69 < Q(5, 22)**20
    # Lower bounds for r1 and r2 when clipping applies.
    assert Q(88, 100)**69 < Q(2, 3)**20
    assert Q(53, 100)**69 < Q(5, 44)**20
    # Opposite comparisons for the contraction and downward step.
    assert Q(90, 100)**69 > Q(2, 3)**20
    assert Q(3, 10) > 2/Q(670, 100)
    assert 2+Q(670, 100) < Q(88, 10)
    # Round each r down on a grid, using the integer-power test.
    def lower(k):
        lo, hi = 0, 100000
        target = 100000**69*k.denominator**20
        scale = k.numerator**20
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**69*scale <= target:
                lo = mid
            else:
                hi = mid
        return Q(lo, 100000)
    n = 0
    for j in range(4401):
        a = lower(max(Q(3, 2), Q(j, 1000)))
        b = lower(Q(8800-j, 1000))
        assert a > Q(65, 100) and a+b > Q(130, 100)
        assert Q(4, 10) < Q(13, 10)-a < Q(65, 100)
        n += 1
    print(f"Recursion, {n} budget splits and exact exponent comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    maxima_checks()
    asymmetric()
    fibre_checks()
    wrong_domain()
    budgets()
