"""Exact periods and minimal recurrences for harmonic blocks between pure powers.

Python 3.11+. Periods over one million use NumPy for the spectrum. Run "python powers.py 7 8 9 10 12".
Run "python powers.py --period-only 25" to avoid a potentially huge residue table.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb, lcm


def coefficients(d):
    """Return Q (descending coefficients) and q with P_d = Q/q."""
    a = []
    for j in range(d + 1):
        rhs = Fraction((-1)**j * comb(d, j+1), d)
        a.append(rhs - sum(a[j-i] / (i+1) for i in range(1, j+1)))
    a[-1] += Fraction(1, 2)
    q = lcm(*(c.denominator for c in a))
    return [int(c * q) for c in a], q


def evaluate(Q, n):
    result = 0
    for c in Q:
        result = result*n + c
    return result


def primes_to(d):
    primes = []
    for k in range(2, d+1):
        if all(k % p for p in primes if p*p <= k):
            primes.append(k)
    return primes


def prime_powers(value, primes):
    factors = {}
    for p in primes:
        while value % p == 0:
            value //= p
            factors[p] = factors.get(p, 0) + 1
    assert value == 1
    return factors


def period_of(Q, q, primes):
    # A shift difference has degree <= d-1. Its first d values determine
    # divisibility on all integers by Newton interpolation.
    d = len(Q)-1
    initial = [evaluate(Q, n) % q for n in range(d)]
    period = q
    for p in prime_powers(q, primes):
        while period % p == 0:
            trial = period // p
            if any(evaluate(Q, n+trial) % q != initial[n] for n in range(d)):
                break
            period = trial
    return period


def spectral_support(residues, primes):
    """Surviving orders of nonconstant roots, avoiding dense polynomial gcds."""
    size = len(residues)
    divisors = [1]
    for p, count in prime_powers(size, primes).items():
        divisors = [v*p**a for v in divisors for a in range(count+1)]
    surviving, cancelled = [], []
    degree = 0
    # Fold using the nearest available multiple.
    tables = {size: residues}
    for s in sorted(divisors, reverse=True):
        if s == 1:
            continue
        if s not in tables:
            parent = min(m for m in tables if m % s == 0)
            a = tables[parent]
            tables[s] = [sum(a[i::s]) for i in range(s)]
        row = tables[s]
        phi = s
        for p in prime_powers(s, primes):
            shift = s // p
            row = [v - row[i-shift] for i, v in enumerate(row)]
            phi = phi // p * (p-1)
        if any(row):
            surviving.append(s)
            degree += phi
        else:
            cancelled.append(s)
    return degree, sorted(surviving), sorted(cancelled)


def big_spectrum(Q, q, size, primes):
    """Streaming Horner calculation, then signed 64-bit cyclic differences."""
    import numpy as np
    factors = prime_powers(size, primes)
    if max(map(abs, Q)) + size*q >= 2**63 or size*q*2**len(factors) >= 2**63:
        raise ValueError("This spectrum needs larger integers. Try --period-only.")
    a = np.empty(size, dtype=np.int64)
    chunk = 1 << 17
    for start in range(0, size, chunk):
        out = a[start:start+chunk]
        indices = np.arange(start, start+out.size, dtype=np.int64)
        out.fill(0)
        for coeff in Q:
            out *= indices
            out += coeff
            out %= q
    lo, hi = int(a.min()), int(a.max())
    degree, surviving, cancelled = 0, [], []

    def visit(row, i, phi):
        nonlocal degree
        s = row.size
        if s == 1:
            return
        distinct = list(prime_powers(s, primes))
        transformed = row.copy()
        for p in distinct:
            transformed -= np.roll(transformed, s//p)
        if transformed.any():
            surviving.append(s)
            degree += phi
        else:
            cancelled.append(s)
        del transformed
        for j in range(i, len(prime_list)):
            p = prime_list[j]
            if s % p == 0:
                folded = row.reshape(p, -1).sum(axis=0)
                visit(folded, j, phi // (p if s % (p*p) == 0 else p-1))

    prime_list = list(factors)
    phi = size
    for p in prime_list:
        phi = phi // p * (p-1)
    visit(a, 0, phi)
    return lo, hi, degree, sorted(surviving), sorted(cancelled)


@cache
def moment_scales(k):
    # The denominator of p_2i divides 3 * 5 * ... * (2i+1).
    scale = 1
    for j in range(2, k+1, 2):
        scale *= j+1
    return scale


def bound_data(c, width, k):
    """Bounds L/l <= mean <= U/u via even central moments, integers only."""
    scale = moment_scales(k)
    moments = [scale]
    for j in range(2, k+1, 2):
        v = scale * width**j - sum(comb(j+1, 2*i)*a for i,a in enumerate(moments))
        value, remainder = divmod(v, j+1)
        assert not remainder
        moments.append(value)
    gap = c*c - (width-1)**2
    bulk = 0
    for v in moments[:-1]:
        bulk = bulk*c*c + v
    return (scale * c**(k-1) * gap, 2*(gap*bulk + moments[-1]),
            scale * c**(k+1), 2*(c*c*bulk + moments[-1]))


def margins(d, Q, q, low, high, k, n):
    a, b = (n-1)**d, n**d
    L, l, U, u = bound_data(a+b+1, b-a, k)
    y = evaluate(Q, n)
    return q*L - (y-low)*l, (y+q-high)*u - q*U


def positive_differences(row):
    if row[0] <= 0:
        return False
    while row:
        if row[0] < 0:
            return False
        row = [b-a for a,b in zip(row, row[1:])]
    return True


def tail_from(d, Q, q, lo, hi, k):
    # The margins have degree at most d*(k+1). All Newton coefficients
    # nonnegative and a positive constant suffice on the entire integer ray.
    count = d*(k+1) + 1
    def works(first):
        data = (margins(d, Q, q, lo, hi, k, n) for n in range(first, first+count))
        return all(positive_differences(row) for row in zip(*data))

    left, right = 0, 1
    while not works(right):
        left, right = right, 2*right
    while right-left > 1:
        mid = (left+right)//2
        if works(mid):
            right = mid
        else:
            left = mid
    return right


def exact_floor(a, b, k):
    """Certify a finite block by adding bounds on its reciprocal subsums."""
    L, l, U, u = bound_data(a+b+1, b-a, k)
    if L//l == U//u:
        return L//l
    parts = [(a, b)]
    while True:
        small = large = Fraction(0)
        for start, end in parts:
            width = end-start
            L, l, U, u = bound_data(start+end+1, width, k)
            small += Fraction(width*u, U)
            large += Fraction(width*l, L)
        if (b-a)//large == (b-a)//small:
            return (b-a)//large
        new_parts = []
        for start, end in parts:
            if end-start == 1:
                new_parts.append((start, end))
            else:
                mid = (start+end)//2
                new_parts.extend([(start, mid), (mid, end)])
        parts = new_parts


def compute(d, period_only=False):
    if d < 2:
        raise ValueError("The exponent must be at least two")
    Q, q = coefficients(d)
    primes = primes_to(d+1)
    period = period_of(Q, q, primes)
    # Verify the forced denominator part at all integers by differences.
    forced = 1
    for p in primes:
        if d % (p-1):
            continue
        m = d
        while m % p == 0:
            m //= p
        if p == 2 and m == 1:
            continue
        exponent = m // (p-1)
        factor = p**exponent
        forced *= factor
        assert q % factor == 0 and (q//factor) % p != 0
        assert all((evaluate(Q, n)-Q[-1]) % p == 0 for n in range(d+1))
        assert Q[-1] % p
    if d % 2:
        assert period % (2**d) == 2**(d-1)
    result = dict(d=d, Q=Q, q=q, period=period, forced=forced)
    if period_only:
        return result
    if period > 1_000_000:
        lo, hi, degree, surviving, cancelled = big_spectrum(Q, q, period, primes)
    else:
        residues = [evaluate(Q, n) % q for n in range(period)]
        lo, hi = min(residues), max(residues)
        degree, surviving, cancelled = spectral_support(residues, primes)
    assert lo > 0
    if d % 2:
        assert all(2**j in surviving for j in range(1, d))
    order = d+1+degree
    k = 2*(d//2+2)
    first = tail_from(d, Q, q, lo, hi, k)
    corrections = {0: -(Q[-1]//q)}
    for n in range(1, first):
        corrections[n] = exact_floor((n-1)**d, n**d, k) - evaluate(Q, n)//q
    corrections = {n: v for n, v in corrections.items() if v}
    start = order + 1 + max(corrections, default=-1)
    result.update(order=order, start=start, cancelled=cancelled, corrections=corrections,
                  tail=first, k=k, min_residue=lo, max_residue=hi)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("powers", type=int, nargs="+")
    parser.add_argument("--period-only", action="store_true")
    args = parser.parse_args()
    for exponent in args.powers:
        print(compute(exponent, args.period_only), flush=True)
