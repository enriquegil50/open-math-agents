"""Independent finite checks for the local identification construction.

Python 3.10+. No floating point arithmetic. Exponents encode very large
dimensions without allocating the arrays in the asymptotic construction.
"""

from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb


def ceil_ratio(x, y):
    return (x+y-1)//y


def power_budget(s, c):
    """Simulate both expansions. c is log2 C_0. Use the actual ceilings."""
    e = (s-1).bit_length()
    M = 2*c+3
    d = ceil_ratio(7*s+13*e, 3)
    assert 2*s+2*e <= d <= 3*s
    # Ignore the fixed factor in the root payment. Account for it in
    # the number of copies entering the first inner step.
    om, im, p = c+d-2*s, c+e, 2*s
    a = b = j = 0
    while True:
        t = 2**(j+1)-1
        A = 7*(j+1)*(e+M)+t
        B = 5*(j+1)*(e+M)+t
        assert p == 2*s-a-b
        assert om == (2*j+1)*c+d-2*s+b+j*e
        assert im == (2*j+1)*c+a+(j+1)*e
        next_a = min(ceil_ratio(102*s, 100), A)
        m = next_a-a
        n = p-m
        assert m >= 2*e and 10*n >= s
        assert next_a-2*b <= (7-3*j)*(e+M)+1
        # The displayed bounds in Section 6 are evaluated separately
        # from the copies and the direct payment in the recurrence.
        payment = 3*(im+c+s+p+e-d)-n
        stage_bound = 3*(2*j+2)*c+(3*j+6-13)*e+next_a-2*b
        geometric = 3*(2*j+2)*c+(7-3*j)*M+1
        assert payment <= stage_bound <= geometric
        assert om+c+2*e < d  # cost of indices, using the opposite side
        om += c+e
        im += c+m
        p, a = n, next_a
        if 100*a >= 102*s:
            assert om+s+p < d
            return "outer"

        next_b = min(ceil_ratio(74*s, 100), B)
        m = next_b-b
        n = p-m
        assert m >= 2*e and 10*n >= s
        assert next_b-a <= -2*(j+1)*(e+M)
        payment = 2*(om+c+s+p-d)-n
        stage_bound = 2*(2*j+3)*c+2*(j+1)*e+next_b-a
        geometric = 2*((2*j+3)*c-(j+1)*M)
        assert payment == stage_bound <= geometric
        assert im+c+2*e < d
        om += c+m
        im += c+e
        p, b = n, next_b
        if 100*b >= 70*s:
            assert im+s+p < d
            return "inner"
        j += 1


def schedule():
    a, b = Fr(7, 3), Fr(13, 3)
    assert a/(a+1) == Fr(7, 10) and b/(a+1) == Fr(13, 10)
    # Large s is needed for the terminal savings to absorb the constants.
    args = {2**j+u for j in range(24, 178) for u in (-1, 0, 1)}
    args.update(range(2**24, 2**25, 53267))
    stats = Counter(power_budget(s, c) for s in sorted(args)
                    for c in (1, 8, 24, 75))
    assert set(stats) == {"inner", "outer"}
    print(f"Schedules with constants: {sum(stats.values())}. Leaves: {dict(stats)}")


def cells():
    """Check the endpoint injection and word count by exact powers of two.

    The integer grid is in units of 1/32. The kernel 2^(-distance^2)
    corresponds to the Gaussian with a rescaled parameter. All sums here
    are finite. The test includes vertices on left and right boundaries.
    """
    Q = 32
    offsets = {0} | {sign*(Q >> j) for j in range(6) for sign in (-1, 1)}
    cuts = sorted({q*Q-c for q in range(-2, 4) for c in offsets})
    intervals = [(l, r) for l, r in zip(cuts, cuts[1:])
                 if -8 <= l and r <= Q+8]
    terms = {}
    for y in range(Q):
        costs = []
        charged = set()
        inside = 0
        for l, r in intervals:
            if l <= y < r:
                cost = 0
                inside += 1
            else:
                endpoint = l if y < l else r
                assert endpoint not in charged
                charged.add(endpoint)
                cost = (endpoint-y)**2
            costs.append(cost)
            assert all((l+c)//Q == (r-1+c)//Q for c in offsets)
        assert inside == 1
        assert sum(Fr(1, 2**k) for k in costs) <= (
            1+sum(Fr(1, 2**((y-t)**2)) for t in cuts))
        terms[y] = costs

    cases = 0
    for y in product((0, 1, 3, 10, 16, 23, 31), repeat=3):
        hist = Counter(sum(c) for c in product(*(terms[t] for t in y)))
        # Restrict to squared budget 6. Terms individually bigger than 6
        # cannot contribute to an admissible word and may be dropped.
        w = Fr(1)
        for t in y:
            w *= sum(Fr(1, 2**k) for k in terms[t] if k <= 6)
        for budget in (0, 1, 3, 6):
            assert sum(cnt for cost, cnt in hist.items() if cost <= budget) <= 2**budget*w
            cases += 1
    print(f"Interval words: {cases} Gaussian count tests.")


def barrier():
    """Toy instance of Section 7, with exact constants after rescaling.

    One block has 12 variable signs, all choices have the same score.
    The code is found by greedy deletion at relative distance 1/3.
    This checks the change of score and norm tests, independently of
    the large-dimension estimates for regularity and the band.
    """
    r = 12
    b = Fr(1, 32)
    # Choose P²/n so that r P² b²/n = 3.24, as in the paper.
    ratio = Fr(324, 100)/(r*b**2)
    code = []
    for x in range(1 << r):
        if all(3*(x ^ y).bit_count() >= r for y in code):
            code.append(x)
    assert len(code)*sum(comb(r, j) for j in range(r//3)) >= 2**r

    def sign_vector(x):
        return [b/2 if (x >> j) & 1 else -b/2 for j in range(r)]

    def score(v):
        return sum((t % 1-Fr(1, 2))**2 for t in v)

    for u, v in combinations(code, 2):
        y, z = sign_vector(u), sign_vector(v)
        x = [2*i-j for i, j in zip(y, z)]
        w = [2*j-i for i, j in zip(y, z)]
        assert 1 <= ratio*sum((i-j)**2 for i, j in zip(y, z)) < 4
        assert score(x) < score(y) == score(z) > score(w)
    print(f"Fixed-shift obstruction: {len(code)} sign vectors, "
          f"{comb(len(code), 2)} pairs, both outer scores always lower.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    schedule()
    cells()
    barrier()
