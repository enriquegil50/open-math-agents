"""Independent exact check of the eleventh-power result. Requires NumPy.

Compute the period table by finite differences. Test every cyclotomic factor
using a Ramanujan sum. Bound reciprocals from the upper endpoint of each
block, with no central moments. Python integers are used for all large values.
"""
from functools import cache
from fractions import Fraction
from math import comb, prod
import numpy as np


Q = (87091200, -479001600, 1516838400, -3233260800, 4871180160, -5313591360,
     4218144480, -2410650000, 961278648, -251058852, 37372654, 41374135)
q = 87091200
period = 43545600
primes = [2, 3, 5, 7]
powers = [10, 5, 2, 1]
k = 18


def polynomial(n):
    return sum(c*n**(11-i) for i, c in enumerate(Q))


def mobius(m):
    if any(m % (p*p) == 0 for p in primes):
        return 0
    return (-1)**sum(m % p == 0 for p in primes)


def spectrum():
    assert prod(p**e for p, e in zip(primes, powers)) == period
    assert all((polynomial(i+period)-polynomial(i)) % q == 0 for i in range(11))
    for p in primes:
        assert any((polynomial(i+period//p)-polynomial(i)) % q for i in range(11))
    row = [polynomial(i) for i in range(12)]
    initial = []
    while row:
        initial.append(row[0] % q)
        row = [b-a for a, b in zip(row, row[1:])]
    assert q*period < 2**63
    values = np.full(period, initial[-1], dtype=np.int64)
    for start in reversed(initial[:-1]):
        values[1:] = values[:-1]
        values[0] = start
        np.cumsum(values, out=values)
        values %= q
    assert all(int(values[i]) == polynomial(i) % q for i in range(0, period, 10007))
    assert int(values.min()) == 1 and int(values.max()) == q-1
    divisors = [1]
    for p, e in zip(primes, powers):
        divisors = [v*p**i for v in divisors for i in range(e+1)]
    pending = set(divisors) - {1}
    for r in range(12):
        # Trace against primitive m-th roots. A single nonzero trace proves
        # that the corresponding cyclotomic polynomial does not divide R.
        totals = {j: int(values[r % j::j].sum()) for j in divisors}
        pending = {m for m in pending if sum(j*mobius(m//j)*totals[j]
                                           for j in divisors if m % j == 0) == 0}
        if not pending:
            break
    assert not pending, sorted(pending)
    print("Nonzero trace witnesses for", len(divisors)-1, "nontrivial orders.")


# Integral upper-endpoint geometric series. The scale (k+1)! clears
# the power-sum denominators. width can be arbitrarily large.
scale = prod(range(1, k+2))


@cache
def weights(j):
    return [comb(j+1, i) for i in range(j)]


def bounds(a, b):
    d = b-a
    sums = [scale]
    main = scale
    power = 1
    for j in range(1, k+1):
        power *= d
        value = scale*power - sum(c*v for c,v in zip(weights(j), sums))
        avg, rem = divmod(value, j+1)
        assert not rem
        sums.append(avg)
        if j < k:
            main = main*b + avg
    return scale*b**k*(a+1), (a+1)*main+sums[k], scale*b**(k+1), b*main+sums[k]


def certify_finite(n):
    a, b = (n-1)**11, n**11
    L,l,U,u = bounds(a,b)
    if L//l == U//u:
        return L//l
    # Geometrically spaced pieces keep the smallest endpoint well resolved.
    pieces = 2
    while True:
        lo = hi = Fraction(0)
        left = a
        while left < b:
            right = min(b, left+max(1,(left+1)//pieces))
            L,l,U,u = bounds(left,right)
            hi += Fraction((right-left)*l, L)
            lo += Fraction((right-left)*u, U)
            left = right
        if (b-a)//lo == (b-a)//hi:
            return (b-a)//lo
        pieces *= 2


def check_tail(first):
    rows = [[], []]
    for n in range(first, first+11*(k+1)+1):
        L,l,U,u = bounds((n-1)**11, n**11)
        rows[0].append(q*L - (polynomial(n)-1)*l)
        rows[1].append((polynomial(n)+1)*u - q*U)
    for row in rows:
        assert row[0] > 0
        while row:
            assert row[0] >= 0
            row = [b-a for a,b in zip(row, row[1:])]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    spectrum()
    first = 68000
    check_tail(first)
    corrections = {}
    for n in range(1, first):
        delta = certify_finite(n) - polynomial(n)//q
        if delta:
            corrections[n] = delta
    assert corrections == {1:1, 2:16, 3:1, 4:1, 5:1, 19:1}, corrections
    print("Confirmed order", period+11, "and first sustained index", period+11+max(corrections)+1)
