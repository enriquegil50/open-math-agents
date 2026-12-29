"""Exact coefficient checks for notes/initial-cost.md (standard Python 3.10+).

Use rational linear combinations of characters. No evaluation of transcendental
functions is needed. Small products only test identities and illustrate limits.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def poly_sum(rows):
    out = defaultdict(F)
    for freq, val in rows:
        out[freq] += val
    return {f: a for f, a in out.items() if a}


def multiply(a, b, p):
    return poly_sum((tuple((x+y) % p for x, y in zip(v, w, strict=True)), f*g)
                    for v, f in a.items() for w, g in b.items())


def expectation(a, n):
    return a.get((0,)*n, F())


def pullback(coeff, v, p):
    return poly_sum((tuple(a*t % p for t in v), c)
                    for a, c in coeff.items())


def coordinate():
    checks = failed = 0
    for p, q in product((11, 13, 17, 103, 113, 127), (4, 10, 23, 71)):
        eps = F(1, q)
        for sign in (-1, 1):
            a = {1: F(1, 2), -1: F(1, 2),
                 2: F(sign, 2), -2: F(sign, 2)}
            b = {k: v*v for k, v in a.items()}
            assert expectation(multiply(pullback(a, (1,), p),
                                        pullback(a, (1,), p), p), 1) == 1
            g = {k: v*eps for k, v in a.items()} | {0: F(1)}
            f = {k: v*v for k, v in g.items()}
            assert f == ({k: v*eps**2 for k, v in b.items()} | {0: F(1)})
            test = multiply(pullback(g, (1,), p), pullback(f, (2,), p), p)
            drift = expectation(test, 1)-1
            assert drift == sign*eps**3/4
            if sign == -1:
                assert drift < 0
            else:
                failed += drift >= 0
            checks += 1
    print(f"One-coordinate identities {checks}, no deficit after sign reversal {failed}.")


def patterns():
    checks = triple = positive = shifts = 0
    a = {1: F(1, 2), -1: F(1, 2), 2: F(-1, 2), -2: F(-1, 2)}
    for p in (11, 13, 19, 103, 127):
        for positions in combinations(range(4), 2):
            # Variables x,d, shift 1, shift 2.
            rows = [pullback(a, (1, k, -int(k in positions),
                                -int(k not in positions)), p) for k in range(4)]
            for size in (1, 2, 3, 4):
                for which in combinations(range(4), size):
                    coeffs = {(0,)*4: F(1)}
                    for k in which:
                        coeffs = multiply(coeffs, rows[k], p)
                    terms = {key[2:]: c for key, c in coeffs.items()
                             if key[:2] == (0, 0)}
                    if size < 3:
                        assert not terms
                    elif size == 3:
                        triple += 1
                        assert expectation(terms, 2) == 0
                        positive += bool(terms)
                        # Setting both shifts equal can erase the cancellation.
                        shifts += sum(terms.values()) != 0
                    else:
                        assert abs(expectation(terms, 2)) <= 16
                    checks += 1
    assert shifts and positive
    print(f"Slot tests {checks}, vanishing triple means {triple}, "
          f"nonzero polynomials {positive}, nonzero with common shift {shifts}.")



def monochrome():
    # Coefficients in E prod (1 + epsilon u(x + ad)) by degree.
    coeff = {1: F(1, 2), -1: F(1, 2), 2: F(-1, 2), -2: F(-1, 2)}
    count = 0
    for p in (101, 103, 113, 127, 131):
        rows = [pullback(coeff, (1, a), p) for a in range(4)]
        for size in (3, 4):
            for slots in combinations(range(4), size):
                law = {(0, 0): F(1)}
                for a in slots:
                    law = multiply(law, rows[a], p)
                val = expectation(law, 2)
                if size == 4:
                    assert val == F(1, 4)
                elif slots[2]-slots[0] == 2:
                    assert val == -F(1, 4)
                else:
                    assert val == 0
                count += 1
    print(f"Monochromatic slot identities {count}.")


def norm_control():
    # g=4 on one point of a four-point space, zero elsewhere.
    # Check the centred norm comparison and detect the mistake of using
    # the uncentred q-norm when bounding the centred p-norm.
    count = bad = 0
    for L in range(8, 41):
        p = 1+F(4, L**2)
        q = 1+F(8, L**2)
        # 3/2 is ||g-1||_1. It is below both centred norms.
        # ||g||_q = 4**(1-1/q). Compare after raising to q.numerator.
        assert p < q < 2
        bad += F(3, 2)**q.numerator > 4**(q.numerator-q.denominator)
        # Tests of the pointwise convexity inequality at z = x**q.denominator
        # via (z+1)^(2-q) >= max(1,z^(2-q)), a stronger test.
        for x in (F(0), F(1,2), F(1), F(3,2), F(2)):
            z = x**q.denominator
            term = x**q.numerator-1-q*(z-1)
            assert 2*term*max(1, x**(2*q.denominator-q.numerator)) >= q*(q-1)*(z-1)**2
            count += 1
    assert bad == 33
    print(f"Convexity controls {count}, failures with uncentred norm {bad}.")


def tensor_test():
    # q=3/2 with epsilon=1/4. Use rational mean-zero perturbations
    # of L2 norm <=1. The input need not factor over coordinates.
    rng = Random(160160)
    total = strict = 0
    for dims in ((3, 5), (5, 7), (3, 5, 7)):
        points = list(product(*(range(p) for p in dims)))
        length = len(points)
        for rep in range(24):
            factors = []
            for p in dims:
                row = [0]+[-1, 1]*(p//2)
                rng.shuffle(row)
                factors.append([4+x for x in row])
            denominator = 4**len(dims)
            root = [rng.randint(0, 3) if rng.random() > .35 else 0
                    for _ in points]
            root[0] += 1
            base = [x*x for x in root]
            squares = 0
            for z in points:
                conv = 0
                for a, x in zip(points, base, strict=True):
                    value = x
                    for j, p in enumerate(dims):
                        value *= factors[j][(z[j]-a[j]) % p]
                    conv += value
                squares += conv*conv
            lhs = F(squares, length**3*denominator**2)
            rhs = F(sum(x**3 for x in root), length)
            assert lhs**3 <= rhs**4
            strict += lhs > F(sum(base), length)**2
            total += 1
    assert strict
    print(f"Rational product inequalities {total}, failures at q=1 {strict}.")


def periods():
    checks = 0
    for n, m in product((5, 7, 11, 25), (2, 4, 9, 17, 40, 100)):
        table = [[0]*n for _ in range(n)]
        for d in range(1, (m*n-1)//3+1):
            q, r = divmod(m*n-3*d, n)
            for x in range(n):
                table[x][d % n] += q+int(1 <= x <= r)
        for row in table:
            for v in row:
                assert abs(6*v-m*m) <= 12*m
                checks += 1
    print(f"Interval residue counts {checks}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    coordinate()
    patterns()
    monochrome()
    norm_control()
    tensor_test()
    periods()
