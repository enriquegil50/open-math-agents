"""Exact checks for the two notes on the cost of the random-centre method.

The checks concern particular inequalities and finite models. They do
not estimate probabilities of coverage in the asymptotic construction.
Run with Python 3.10+ without -O.
"""

from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from random import Random


def gaps():
    checks = failed = 0
    for j in range(12, 82):
        r = F(1, 2**j)
        for k in range(2, j-7):
            tau = F(1, 2**k)
            # Linear interpolation of a squared score with a quadratic term.
            # The first endpoint sees the two first-coordinate displacements
            # x, y. All the remaining coordinates are unchanged.
            for a, x, y, d in product((F(1, 5), F(1, 2)),
                                       (F(-6, 5), F(-1, 2)),
                                       (F(1, 2), F(13, 10)), (r, 2*r)):
                g = tau+a*r
                gp = g-2*(y-x)*d
                assert tau/2 < gp < tau < g < 2*tau
                for displacement in (tau-gp, g-tau):
                    assert r/10 <= displacement <= 20*r
                assert abs(-2*x*d+d*d) <= 20*r
                checks += 1
                # A switch at one threshold need not leave other thresholds
                # unchanged if they are too closely spaced.
                failed += gp < tau-3*r < tau < g
    assert 0 < failed < checks
    print(f"Threshold checks {checks}, changes at a finer spacing {failed}.")


def add(v, w, a=1):
    return tuple(x+a*y for x, y in zip(v, w, strict=True))


def sq(v):
    return sum(x*x for x in v)


def dist(v, w):
    return sq(add(v, w, -1))


def reflected_point(x, c, cp):
    return add(x, add(cp, c, -1), (dist(x, cp)-dist(x, c))/dist(c, cp))


def reflect():
    checks = 0
    rng = Random(1601229)
    for b in (1, 2, 3, 5, 16, 31):
        for j in (20, 32, 54):
            r = F(1, 2**j)
            for _ in range(20):
                sign = [rng.choice((-1, 1)) for _ in range(b)]
                c = tuple(F(x) for x in sign)
                cp = tuple(-x for x in c)
                # Take a point with prescribed gap by shifting off the
                # bisector. A common shift of the cloud changes no distances.
                shift = tuple(F(rng.randint(-400, 400), 19) for _ in range(b))
                g = r*F(rng.randint(10, 20), 10)
                y = add(shift, c, g/(4*b))
                c, cp = add(shift, c), add(shift, cp)
                z = reflected_point(y, c, cp)
                assert reflected_point(z, cp, c) == y
                assert dist(c, cp) >= b
                assert dist(y, z)*dist(c, cp) == g*g
                assert dist(y, z) <= 4*r*r/b
                for a, w, win, lose in ((y, z, c, cp), (z, y, cp, c)):
                    x = add(a, add(a, w, -1))
                    assert dist(a, win) == dist(w, lose)
                    assert dist(a, lose)-dist(a, win) == g
                    assert dist(x, lose)-dist(x, win) == 3*g
                    assert dist(x, win) == (2*dist(a, win)-dist(w, lose)
                                            +2*dist(a, w)-g)
                    assert dist(x, win) < dist(a, win)
                    for h in (win, lose):
                        assert abs(dist(x, h)-dist(a, h)) <= 10*r
                    checks += 1
    print(f"Reflection and extrapolation checks {checks}.")


def joint_words():
    # Keep every change of a given type within 20r of its own threshold.
    # Enumerate all choices of orientation for two switches of each type.
    r = F(1, 2**16)
    thresholds = (F(1, 4), F(1, 8), F(1, 16))
    widths = (r/2, 6*r)
    cells = tuple(t for t in thresholds for _ in range(2))
    def data(bits):
        gap = [t+(-1)**v*widths[v] for t, v in zip(cells, bits)]
        return gap, tuple(tuple(g < t for g in gap) for t in thresholds)
    words = [data(bits) for bits in product(range(2), repeat=len(cells))]
    checks = 0
    for (_, a), (g, b) in combinations(words, 2):
        hit = False
        for t, m, n in zip(thresholds, a, b):
            if m == n:
                continue
            hit = True
            changed = [j for j in range(len(m)) if m[j] != n[j]]
            assert all(cells[j] == t for j in changed)
            assert all(g[j] < 2 for j in changed)
            assert sum(abs(g[j]-t)/6 for j in changed) <= 2*r
            checks += 1
        assert hit
    print(f"Checked {len(words)} joint words and {checks} changes of sets.")


def tilted_orbits():
    # Finite product of pair orbits with integer weights. Conditioning
    # on an orbit must use the two masses, not uniform orientation.
    counts = failed = 0
    for weights in product(((1, 1), (49, 51), (51, 49)), repeat=4):
        den = 1
        for u, v in weights:
            den *= u+v
        def weight(bits):
            w = 1
            for i, bit in enumerate(bits):
                w *= weights[i][bit]
            return w
        rows = list(product(range(2), repeat=len(weights)))
        marginal = {x: F(weight(x), den) for x in rows}
        assert sum(marginal.values()) == 1
        law = [F(0)]*(len(weights)+1)
        for x, y in product(rows, repeat=2):
            law[sum(a != b for a, b in zip(x, y))] += marginal[x]*marginal[y]
        independent = [F(1)]
        for a, b in weights:
            diff = F(2*a*b, (a+b)**2)
            assert F(49, 100) < diff < F(51, 100)
            independent = [(1-diff)*u+diff*v for u, v in
                           zip(independent+[0], [0]+independent)]
        assert independent == law
        if law != [F(comb(4, j), 16) for j in range(5)]:
            failed += 1
        counts += 1
    assert failed == counts-1
    print(f"Pair laws {counts}, failures with uniform weights {failed}.")


def scales():
    # Squared-length tests, in units R/sqrt(m) or 10^4 sqrt(s).
    count = 0
    for m in range(2, 1000):
        regular = m-m//100
        assert 14000**2*regular > (10000+6)**2*m
        assert 16000**2*m+40000**2*(m-regular) < (20000-6)**2*m
        assert 36*m*1000 < 200**2*m
        assert (14000-200)**2*10000 > 20000**2
        assert (16000+200)**2 < 1024*10000**2
        active = (9*m+9)//10
        assert F(36, 25)*m <= 4*F(2, 5)*active
        assert 4*F(3, 5)*active <= F(12, 5)*m
        # These checks are independent of the rounding of the selected
        # positive number of usable cells inside each active block.
        count += 1
    assert 4*15000**2*F(3, 2) < 40000**2
    print(f"Annular margins and filler counts {count}.")


def balance():
    checks = 0
    for u in (9, 17, 25):
        for j in range(501, 1001):
            lam = F(j, 1000)
            p, q = 12*lam/(12*lam+1), -u/(12*lam+1)
            assert p*F(7, 12) == lam+p*(F(1, 2)-lam)
            assert q*F(7, 12)+F(u, 12) == q*(F(1, 2)-lam)
            w = (12*lam+1)/(17*lam+2)
            assert w*p*F(7, 12)+1-w == w
            assert w*q*(F(1, 2)-lam) == u*(lam-F(1, 2))/(17*lam+2)
            checks += 1
        assert w == F(13, 19)
    for extra, cut in ((0, F(-5, 6)), (-1, F(-13, 6))):
        assert F(3, 8)-cut/4+extra == 1+cut/2
        assert F(-3, 8)-F(1, 6)/4 == F(-1, 2)+F(1, 6)/2 == F(-5, 12)
    print(f"Power balances {checks}, plus the two cell thresholds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    gaps()
    reflect()
    joint_words()
    tilted_orbits()
    scales()
    balance()
