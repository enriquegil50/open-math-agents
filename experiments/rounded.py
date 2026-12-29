"""Independent finite checks for the rounded cut construction.

Python 3.10+. No floating point arithmetic. Exponents encode very large
dimensions without allocating the arrays in the asymptotic construction.
"""

from collections import Counter
from fractions import Fraction as Fr
from itertools import product


def ceil_ratio(x, y):
    return (x+y-1)//y


def power_budget(s, c):
    """Simulate both expansions. c is log2 C_0. Use the actual ceilings."""
    e = (s-1).bit_length()
    M = 2*c+3
    d = ceil_ratio(9*s+23*e, 4)
    assert 2*s+2*e <= d <= 3*s
    # Ignore the fixed factor in the root payment. Account for it in
    # the number of copies entering the first inner step.
    om, im, p = c+d-2*s, c+e, 2*s
    a = b = j = 0
    while True:
        t = ceil_ratio(3**j, 2**j)
        A = 9*(j+1)*(e+M)+t
        B = 7*(j+1)*(e+M)+t
        assert p == 2*s-a-b
        assert om == (2*j+1)*c+d-2*s+b+j*e
        assert im == (2*j+1)*c+a+(j+1)*e
        next_a = min(ceil_ratio(102*s, 100), A)
        m = next_a-a
        n = p-m
        assert m >= 2*e and 10*n >= s
        assert 3*next_a-5*b <= (27-8*j)*(e+M)+3
        # The displayed bounds in Section 6 are evaluated separately
        # from the copies and the direct payment in the recurrence.
        payment = 8*(im+c+s+p-d)+11*e-3*n
        stage_bound = 8*(2*j+2)*c+(8*j-27)*e+3*next_a-5*b
        geometric = 8*(2*j+2)*c+(27-8*j)*M+3
        assert payment <= stage_bound <= geometric
        assert om+c+2*e < d  # cost of indices, using the opposite side
        om += c+e
        im += c+m
        p, a = n, next_a
        if 100*a >= 102*s:
            assert om+s+p < d
            return "outer"

        next_b = min(ceil_ratio(80*s, 100), B)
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
        if 100*b >= 77*s:
            assert im+s+p < d
            return "inner"
        j += 1


def schedule():
    a, b = Fr(9, 4), Fr(23, 4)
    assert a/(a+1) == Fr(9, 13) and b/(a+1) == Fr(23, 13)
    # Large s is needed for the terminal savings to absorb the constants.
    args = {2**j+u for j in range(24, 178) for u in (-1, 0, 1)}
    args.update(range(2**24, 2**25, 53267))
    stats = Counter(power_budget(s, c) for s in sorted(args)
                    for c in (1, 8, 24, 75))
    assert set(stats) == {"inner", "outer"}
    print(f"Schedules with constants: {sum(stats.values())}. Leaves: {dict(stats)}")


def F(t):
    return (t % 1-Fr(1, 2))**2


def T(t, h):
    return max(0, h-abs(t-round(t)))**2/(2*h)


def G(t, h, b):
    return F(t)-T(t, h)-T(t-b, h)


def crossings():
    """Enumerate both signs and steps longer than one period.

    A negative control drops T_0. Record how often the resulting bound
    for the score difference fails.
    """
    Q = 32
    hist = Counter()
    for b0, h0 in product([0, -16, -8, 1, 2, 4], (1, 2, 3)):
        b, h = Fr(b0, Q), Fr(h0, Q)
        vals = [F(Fr(i, Q)-b) for i in range(Q)]
        scores = [G(Fr(i, Q), h, b) for i in range(Q)]
        drops = [T(Fr(i, Q), h) for i in range(Q)]
        for t, d in product(range(Q), range(-2*Q, 2*Q+1)):
            def diff(seq):
                return seq[(t-d) % Q]+seq[(t+d) % Q]-2*seq[t]

            sq = Fr(d*d, Q*Q)
            loss = 2*sq-diff(vals)
            assert loss == Fr(2, Q)*sum(max(0, abs(d)-abs(t-c*Q-b0))
                                        for c in range(-4, 5))
            left = (t-b0)//Q*Q+b0
            dist = Fr(max(left-t-d, t+d-(left+Q), 0), Q)
            assert dist <= loss/2
            assert diff(scores) >= loss-2*sq/h
            hist["differences"] += 1
            if diff(scores)+diff(drops) < loss-2*sq/h:
                hist["failed without T_0"] += 1
    assert hist["failed without T_0"] > 0
    print("Crossings:", dict(hist))


def weights():
    """Use a grid in units of 1/Q and a kernel 2^(-distance in units).

    The infinite endpoint sum is evaluated by geometric series.
    """
    Q = 16
    count = 0
    for b in (-4, 0, 1, 2, 4, 8):
        lists = {}
        for t in (0, 1, 3, 10, 15):
            u = (t-b) % Q
            w = (Fr(1, 2**u)+Fr(1, 2**(Q-u)))/(1-Fr(1, 2**Q))
            costs = []
            ends = set()
            for j in range(-2, 4):
                v = t-b-j*Q
                costs.append(max(0, -v, v-Q))
                if not 0 <= v < Q:
                    end = j if v < 0 else j+1
                    assert end not in ends
                    ends.add(end)
            assert 0 in costs
            assert sum(Fr(1, 2**d) for d in costs) <= 1+w
            lists[t] = costs, 1+w
        for word in product(lists, repeat=3):
            hist = Counter(sum(c) for c in product(*(lists[t][0] for t in word)))
            w = Fr(1)
            for t in word:
                w *= lists[t][1]
            for budget in (0, 1, 3, 6, 12):
                assert sum(n for d, n in hist.items() if d <= budget) <= 2**budget*w
                count += 1
    print(f"Exponential word counts: {count}")


def tilt():
    """Check moments under a discrete tilt proportional to 1+F+F²/2.

    The proof only needs positivity and a density bound here.
    We use the polynomial upper bound on the exponential of -T.
    """
    Q = 256
    pts = [Fr(i, Q) for i in range(Q)]
    law = [1+F(t)+F(t)**2/2 for t in pts]
    total = sum(law)
    assert Q*max(law) <= 2*total
    count = 0
    for h0, b0 in product((1, 3, 4, 8, 16, 23), (0, 1, 4, 9, 64, 128, -1, -8)):
        h, b = Fr(h0, Q), Fr(b0, Q)
        weights = [T(t, h)+T(t-b, h) for t in pts]
        assert min(weights) >= 0 and max(weights) <= h
        mean = sum(x*w for x, w in zip(weights, law))/total
        second = sum(x*x*w for x, w in zip(weights, law))/total
        assert second <= 8*h**3
        upper = sum((1-x+x*x/2)*w for x, w in zip(weights, law))
        assert upper <= total*(1-mean+4*h**3)
        count += 1
    print(f"Discrete tilted-law checks: {count}")


def obstruction():
    """Check the two-swap estimates at the extremes of their ranges.

    Only moved coordinates enter. The fractions of changed pairs
    are tested from one third to all, independently for each type.
    The code does not test the asymptotic quantile existence argument.
    """
    def change(score, a, b):
        return score(2*a-b)+score(2*b-a)-score(a)-score(b)

    count = 0
    for k in (10, 12, 14):
        h, r = Fr(1, 2**(2*k)), Fr(1, 2**(3*k))
        cuts = {Fr(sign, 2**i) for i in range(4*k+1) for sign in (-1, 1)} | {0}
        for v, d in product((r, 2*r), (41*r, 42*r)):
            a = h*Fr(13, 20)
            assert all(not a-d <= b <= a+2*d for b in cuts)
            sign = change(F, v, -v)
            filler = change(F, a, a+d)
            assert sign <= -2*r and filler == 4*d*d
            for b in cuts:
                def score(t):
                    return G(t, h, b)
                ds, df = change(score, v, -v), change(score, a, a+d)
                assert ds <= 24*r and df <= 2*(2-1/h)*d*d
                for cs, cf in product((Fr(1, 3), 1), repeat=2):
                    ps, pf = cs*r/1000, cf*h/1000
                    energy = (ps*2*(2*v)**2+pf*2*d*d)/h**4
                    assert 1 <= energy < 4
                    assert ps*sign+pf*filler < 0
                    assert ps*ds+pf*df < 0
                    assert ps*ds+pf*df <= -Fr(2, 5)*h**3
                    count += 1
    print(f"Two-swap obstruction checks: {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    schedule()
    crossings()
    weights()
    tilt()
    obstruction()
