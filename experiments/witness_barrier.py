"""Exact checks for the fixed witness obstruction and a correlated-noise control.

Run with Python 3.10+ without -O. No third-party dependencies.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

from entropy import convolution, entropy_bounds, log_bounds, pmf


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def plane(r):
    assert prime(r)
    pts = ([(1, i, j) for i in range(r) for j in range(r)]
           + [(0, 1, i) for i in range(r)] + [(0, 0, 1)])
    lines = [frozenset(i for i, p in enumerate(pts) if sum(a*b for a, b in zip(p, v)) % r == 0)
             for v in pts]
    l = r*r+r+1
    assert len(pts) == len(lines) == len(set(lines)) == l
    assert all(len(L) == r+1 for L in lines)
    assert all(sum(i in L for L in lines) == r+1 for i in range(l))
    assert all(len(L & K) == 1 for L in lines for K in lines if L != K)
    return lines


def moduli(r, l):
    q = []
    x = 10**4*l*l + 1
    while len(q) < l:
        if prime(x):
            q.append(x)
        x += 2
    assert q[-1]*r <= q[0]*(r+1)
    return q


def score(lines, q, choices, fixed):
    """Average over lines and both shifts when the noise fixes the positions in fixed."""
    selected = [lines[j] for j in choices]
    weight = [prod(u-1 for i, u in enumerate(q) if i not in L) for L in selected]
    a = Q(prod(u-1 for u in q), prod(q))
    u = 1-a
    # Conditional on two lines, nonzero coordinates are independent.
    # B is averaged uniformly, as are all positions outside fixed.
    # The product below is the probability of missing U twice divided
    # by the square of the probability of missing it once.
    rat = []
    for z in q:
        rat.append([1+(z*c-1)/(z-1)**2 for c in (Q(1, z-1), Q(0), Q(1))])
    cross = 0
    for j, L in enumerate(selected):
        for k, K in enumerate(selected[:j+1]):
            factor = prod((rat[i][(i in L)+(i in K)] for i in fixed), start=Q(1))
            cross += weight[j]*weight[k]*factor*(1 if k == j else 2)
    return 1+(a/u)**2*(cross/sum(weight)**2-1)


def plane_tests():
    pairs = identities = scores = scaled = 0
    for r in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        lines = plane(r)
        l = len(lines)
        pairs += l*(l-1)
        for power in (0, 1, 2):
            w = [(i+1)**power for i in range(l)]
            for cut in (1, r, r+1, 2*r, l):
                weights = w[:cut]+[0]*(l-cut)
                t = sum(weights)
                v = [sum(weight for L, weight in zip(lines, weights) if i in L) for i in range(l)]
                assert sum(v) == t*(r+1)
                assert sum(x*x for x in v) == t*t+r*sum(x*x for x in weights)
                assert sum((l*x-t*(r+1))**2 for x in v) == r*l*(l*sum(x*x for x in weights)-t*t)
                identities += 1
        if r > 7:
            continue
        q = moduli(r, l)
        mass = [prod(z-1 for i, z in enumerate(q) if i not in L) for L in lines]
        assert max(mass) <= 8*min(mass)
        all_lines = list(range(l))
        pencil = [i for i, L in enumerate(lines) if 0 in L]
        p0 = Q(sum(mass[i] for i in pencil), sum(mass))
        assert Q(1, 2*r) <= p0 <= Q(2, r)
        total = score(lines, q, all_lines, range(l))
        full_one = score(lines, q, all_lines, [0])
        small_one = score(lines, q, pencil, [0])
        assert score(lines, q, pencil, []) == 1
        assert min(total, small_one) >= 4
        # The one-coordinate identity also tests the nonzero case of (8).
        u = 1-Q(prod(z-1 for z in q), prod(q))
        exact = ((1-u)/u)**2*(q[0]*p0-1)**2/(q[0]-1)**3
        assert full_one-1 == exact
        assert Q(1, 5*r*r) <= (full_one-1)/(small_one-1) <= Q(5, r*r)
        assert Q(1, 4) <= (total-1)/(small_one-1) <= Q(4)
        scores += 4
        scaled += 1
    print("Ordered distinct-line pairs, weighted identities, energy values, scales:",
          pairs, identities, scores, scaled)


def collision_tests():
    checks = failures = 0
    for q in (7, 11, 13, 31, 67, 113, 127, 251):
        logq = log_bounds(Q(q))[1]
        for k in (1, 2, q//3, q//2, q-2):
            for mult in (0, 1, 2, 4, q, q*q):
                p = pmf([mult]*k+[1]*(q-k))
                # D = sum p_j log(q p_j). Test (10) with constant 4.
                lower = sum(z*log_bounds(q*z)[0] for z in p if z)
                coll = sum(z*z for z in p)
                if mult != 1:
                    assert (coll-Q(1, q))*logq < 4*lower
                else:
                    assert coll == Q(1, q)
                upper = sum(z*log_bounds(q*z)[1] for z in p if z)
                failures += coll*log_bounds(Q(q))[0] > 4*upper
                checks += 1
    assert failures
    print("Entropy-collision checks and failures without uniform term:", checks, failures)


def quadratic_tests():
    tested = gauss = zero_fails = 0
    for m in (97, 257, 521, 1213, 4099, 12289, 65537):
        assert prime(m)
        for div in (2, 3, 5):
            n = m//div
            mask = sum(1 << x for x in range(m) if x*x % m < n)
            size = mask.bit_count()
            assert (size-n)**2 <= (2+m.bit_length())**2*m
            # Rotate the bit set to compute all intersection sizes.
            for d in range(1, m):
                count = (mask & ((mask << d) | (mask >> (m-d)))).bit_count()
                assert (count*m-n*n)**2 <= (2+m.bit_length())**4*m**3
                tested += 1
            if m >= 4099:
                zero_fails += (size*m-n*n)**2 > (2+m.bit_length())**4*m**3
                assert size*m > 3*size*size//2
        for c, b in ((1, 0), (m//2, 3), (2, m-1)):
            for d in (1, 2, 3, m//2, m-1):
                # Squaring the Gauss sum leaves a nonconstant linear phase.
                vals = {(c*((z+d)**2-z*z)+b*d) % m for z in range(m)}
                assert len(vals) == m
                gauss += 1
    # Two larger diagonal-only cases. In the 1 mod 4 case, negation
    # permutes the nonzero squares, so the first half has equal mass.
    for m in (10000019, 10000121):
        assert prime(m)
        n = (m+1)//2
        size = sum(x*x % m < n for x in range(m))
        assert (size-n)**2 <= (2+m.bit_length())**2*m
        if m % 4 == 1:
            assert size == n
        else:
            assert size != n  # one root of 0, pairs elsewhere, n even
        zero_fails += (size*m-n*n)**2 > (2+m.bit_length())**4*m**3
    assert zero_fails > 0
    print("Nonzero differences, linear permutations, zero-shift bound failures:", tested, gauss, zero_fails)


def correlated_noise():
    """Tilt f(a)g(u) by the mass of a+u, then hold U common to all observations."""
    counts = 0
    for fx, gx, m in (([3, 0, 1], [1, 1, 2], 3),
                      ([4, 1, 0, 0, 1], [1, 1, 1, 0, 0], 2)):
        f, g = pmf(fx), pmf(gx)
        h = convolution(f, g)
        n = len(f)
        b = sum(x*x for x in h)
        prior = defaultdict(Q)
        post = defaultdict(Q)
        for u, gu in enumerate(g):
            if not gu:
                continue
            vec = [f[i]*h[(i+u) % n] for i in range(n)]
            w = gu*sum(vec)/b
            v = pmf(vec)
            for x in product(range(n), repeat=m):
                weight = w*prod(v[i] for i in x)
                if not weight:
                    continue
                prior[x, u] += weight
                shift = pmf([prod(v[(i+t) % n] for i in x) for t in range(n)])
                for t in range(n):
                    post[x, (u+t) % n] += weight*shift[t]
                counts += 1
        assert sum(prior.values()) == sum(post.values()) == 1
        # Equality of the tuple marginal permits comparison of conditional entropies.
        assert entropy_bounds(post.values())[1] < entropy_bounds(prior.values())[0]-Q(1, 200)
        if n == 3:
            def marginal(law):
                return [sum(z for (_, u), z in law.items() if u == i) for i in range(n)]
            assert entropy_bounds(marginal(post))[1] < entropy_bounds(marginal(prior))[0]-Q(3, 1000)
    print("Common-noise control: conditional entropy decreases in both cases. Tuples:", counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    plane_tests()
    collision_tests()
    quadratic_tests()
    correlated_noise()
