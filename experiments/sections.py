"""Finite checks for the local volume argument. Standard Python 3.10+.

This uses a lattice analogue of integration by parts. The analytic
statement and the probabilistic estimates in the note need no computer.
"""

from functools import lru_cache
from itertools import product
from random import Random


def norm2(x):
    return sum(a*a for a in x)


def step(z, j, h):
    return z[:j]+(z[j]+h,)+z[j+1:]


def project(z, j):
    return z[:j]+z[j+1:]


def distance2(x, y):
    return sum((a-b)**2 for a, b in zip(x, y, strict=True))


def check_fibres():
    # R=2, 2a=1 and b=1. A section at distance <=2R sees a finite set
    # of candidates. Selections may jump in the transverse variables.
    rng = Random(1602026)
    count = activations = transverse = negative_cases = 0
    ident = 0
    for p in (2, 3):
        ball = [z for z in product(range(-4, 5), repeat=p) if norm2(z) <= 16]
        for _ in range(24):
            points = sorted({tuple(rng.choice((0, 1, 4, 5, 9, 17, 52, 53))
                                   for _ in range(p)) for _ in range(18)})
            support = {}
            nearest = {}
            for x in points:
                for u in ball:
                    z = tuple(a+b for a, b in zip(x, u))
                    if z not in support or norm2(u) < support[z]:
                        support[z], nearest[z] = norm2(u), x

            @lru_cache(None)
            def reps(j, v):
                centres = sorted({x[j] for x in points
                                  if distance2(project(x, j), v) <= 16})
                isolated = [c for c in centres if
                            all(abs(c-d) > 40 or abs(c-d) <= 1 for d in centres)]
                sel = []
                for c in isolated:
                    if not sel or c-sel[-1] > 1:
                        sel.append(c)
                assert all(d-c > 40 for c, d in zip(sel, sel[1:]))
                return tuple(sel)

            def field(j, z):
                for c in reps(j, project(z, j)):
                    if abs(z[j]-c) <= 6:
                        return z[j]-c
                return 0

            def psi(z):
                return max(0, 16-support.get(z, 16))

            left, right, wrong = 0, 0, 0
            for z in support:
                for j in range(p):
                    b = field(j, z)
                    u = step(z, j, 1)
                    old = step(z, j, -1)
                    assert abs(b) <= abs(z[j]-nearest[z][j])+1
                    div = field(j, u)-b
                    assert div in (0, 1)
                    hit = any(abs(z[j]-c) <= 6 for c in reps(j, project(z, j)))
                    assert div == int(hit)
                    left += psi(z)*div
                    right += b*(psi(old)-psi(z))
                    if u not in support:
                        right += field(j, u)*psi(z)
                    v = step(z, (j+1) % p, 1)
                    off = field(j, v)-b
                    if v in support and off != 0:
                        transverse += 1
                    wrong += psi(z)*off
                    count += 1
                    activations += hit
            assert left == right
            negative_cases += wrong != right
            ident += 1
    assert 0 < activations < count and transverse and negative_cases
    print(f"Sections {count}, active {activations}, transverse jumps {transverse}.")
    print(f"Summation identities {ident}, failures with crossed axes {negative_cases}.")


def bands():
    # Place centres at opposite offsets in pairs. Individual projections
    # need not cancel if only one member of each pair is used.
    checks = failed = 0
    for b in (1, 2, 4, 9, 15, 20):
        rng = Random(160+b)
        for _ in range(60):
            y = tuple(rng.randint(-23, 45) for _ in range(b))
            z = tuple(rng.randint(-19, 51) for _ in range(b))
            diffs = []
            for _ in range(8):
                vector = tuple(rng.choice((-1, 1))*10 for _ in range(b))
                for sign in (-1, 1):
                    c = tuple(x+sign*d for x, d in zip(y, vector))
                    assert distance2(y, c) == 100*b
                    diffs.append(distance2(z, c)-distance2(y, c))
            k = distance2(z, y)
            assert sum(diffs) == len(diffs)*k
            assert max(diffs) >= k
            failed += sum(diffs[::2]) != len(diffs[::2])*k
            checks += 1
    assert failed
    print(f"Barycentre identities {checks}, failures on one side {failed}.")


def margins():
    # If chosen after the pair, half the cells always pass the norm bound
    # a_s = sqrt(s) for l >= 8e8 m.
    from fractions import Fraction as F
    frac = F(14000**2-8000**2, 40000**2-8000**2)
    assert frac-F(32**2, 200**2) > F(1, 64)
    assert 40000**2 > 4*15000**2*F(3, 2)
    for m in range(2, 501):
        l = 8*10**8*m
        assert 4*10**8*m <= l//2
    print("Post-selection size bounds 499. Retained block fraction at least",
          frac-F(32**2, 200**2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    check_fibres()
    bands()
    margins()
