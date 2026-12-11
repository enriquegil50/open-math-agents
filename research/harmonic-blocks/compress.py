"""Exact cyclotomic support for odd-power harmonic blocks.

Usage: python3 compress.py 3 5 7 9 11 13 15 17 19 21 25
Requires NumPy and powers.py. All decisions use integers.
"""
from functools import cache
from math import gcd, prod
import numpy as np
from powers import coefficients, evaluate, period_of, prime_powers, primes_to


def split(d):
    Q, q = coefficients(d)
    if d < 3 or d % 2 == 0:
        raise ValueError("Expected an odd exponent of at least three")
    assert Q[-1] % 2 and q % 2 == 0 and all(c % 2 == 0 for c in Q[:-1])
    F = [c//2 for c in Q]
    primes = primes_to(d+1)
    T = period_of(Q, q, primes)
    U = 1
    derivative = [(d-i)*c for i, c in enumerate(F[:-1])]
    for p, t in prime_powers(T, primes).items():
        if (q//2) % (p**(t+1)) == 0:
            continue
        if len({evaluate(F, x) % p for x in range(p)}) < p:
            continue
        if t > 1 and any(evaluate(derivative, x) % p == 0 for x in range(p)):
            continue
        U *= p**t
    V = T//U
    W = q//(2*U)
    assert gcd(U, W) == 1 and W % V == 0
    return F, U, V, W, primes


def local_word(F, V, W):
    if max(V,W) > 10_000_000:
        raise ValueError("The reduced word is too large for this implementation")
    x = np.arange(V, dtype=np.int64)
    h = np.zeros(V, dtype=np.int64)
    for c in F:
        h *= x
        h += c % W
        h %= W
    assert all(int(h[i]) == evaluate(F, i) % W for i in range(0, V, 1009))
    return h


def divisors(x, primes):
    divs = [1]
    for p, t in prime_powers(x, primes).items():
        divs = [v*p**e for v in divs for e in range(t+1)]
    return sorted(divs)


@cache
def stencil(s, prime_tuple):
    # Coefficients and shifts of the cyclic filter at order s.
    terms = [(0, 1)]
    for p in prime_tuple:
        terms += [((i + s//p) % s, -v) for i, v in terms]
    return terms


def mixed(h, b, k, bp):
    """Polynomial with signed multiplicities of h[j] in the b-filter."""
    plus, minus = [], []
    for delta, sign in stencil(b, bp):
        (plus if sign == 1 else minus).append(h[(k-delta)%b::b])
    indices = np.concatenate(plus)
    H = np.bincount(indices)
    if minus:
        other = np.bincount(np.concatenate(minus))
        n = max(H.size, other.size)
        H.resize(n)
        H[:other.size] -= other
    return H


def has_primitive(H, a, ap, degree, probes):
    if degree >= H.size:
        return True
    # A single nonzero integer suffices. Exhaust the projection before
    # returning False, even when small probes all happen to vanish.
    filter_terms = stencil(a, ap)
    for k in probes:
        if sum(v * int(H[(int(k)-s)%a::a].sum()) for s, v in filter_terms):
            return True
    folded = np.zeros(a, dtype=np.int64)
    n = H.size//a
    if n:
        folded[:] = H[:n*a].reshape(n, a).sum(axis=0)
    folded[:H.size % a] += H[n*a:]
    for p in ap:
        folded -= np.roll(folded, a//p)
    return bool(folded.any())


def compute(d, verbose=False):
    F, U, V, W, primes = split(d)
    return spectrum(d, F, U, V, W, primes, verbose)


def spectrum(d, F, U, V, W, primes, verbose=False):
    """Assume the congruence permutation conditions from split()."""
    h = local_word(F, V, W)
    A = divisors(U, primes)
    B = divisors(V, primes)
    assert 2**len(primes) * V * W < 2**63
    factors = {s: tuple(prime_powers(s, primes)) for s in set(A+B)}
    phi = {s: (s//prod(ps))*prod(p-1 for p in ps) for s, ps in factors.items()}
    cancelled = []
    max_offset = 0
    for b in B:
        pending = set(A)
        if b == 1:
            pending.remove(1)
        for k in range(b):
            if not pending:
                break
            max_offset = max(max_offset, k)
            H = mixed(h, b, k, factors[b])
            idx = np.flatnonzero(H)
            if not idx.size:
                continue
            if 1 in pending and int(H @ np.arange(H.size, dtype=np.int64)):
                pending.remove(1)
            lo, hi = int(idx[0]), int(idx[-1])
            H = H[lo:hi+1]
            probes = idx[:3] - lo
            pending = {a for a in pending if a == 1 or
                       not has_primitive(H, a, factors[a], phi[a], probes)}
        if verbose:
            print("b =", b, "missing a =", sorted(pending), flush=True)
        for a in pending:
            cancelled.append((a*b, phi[a]*phi[b]))
    order = d+U*V-sum(m for s, m in cancelled)
    return dict(d=d, U=U, V=V, W=W, period=U*V, order=order,
                divisors=len(A)*len(B), cancelled=sorted(s for s, m in cancelled),
                max_offset=max_offset)


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for arg in sys.argv[1:]:
        print(compute(int(arg)), flush=True)
