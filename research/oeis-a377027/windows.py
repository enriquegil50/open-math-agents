"""Independent finite checks for Windows.md. No third-party dependencies."""

from bisect import bisect_right
from itertools import combinations
from math import lcm
from random import Random

from check import terms


def prefix(n):
    """Check copy_gain at every one, and sample the uniform alternative."""
    a, _, _, resets = terms(n)
    ones = [i for i in range(1, n + 1) if a[i] == 1]
    direct = [0] * (n + 1)
    first = {}
    seen = [0] * (n + 1)
    events = []
    m = 0
    for u in range(1, n + 1):
        x = a[u]
        first.setdefault(x, u)
        seen[x] += 1
        k = seen[x]
        if x == 1:
            m += 1
            if m >= 2:
                direct[m] = u + 1
                assert a[u + 1] == m
        if k >= 2 and k * x > u:
            events.append((u, x))
            assert a[u + 1] == 1
    assert len(events) == resets
    # The first-use sources for indices 1..m are all different.
    first_times = set(first.values())
    assert len(first_times) == len(first)
    for i, t in enumerate(ones, 1):
        if t < n:
            assert first[i] <= t + 1
            assert a[first[i] + 1] == a[i]
            if i >= 2:
                assert direct[i] == t + 1 and direct[i] - 1 not in first_times
    checked = 0
    for c in range(2, 10):
        L = lcm(*range(1, c + 2))
        for s in (2, 3, 5, 7, 11, 13):
            v = s * L**c
            end = c * v + 2 + c
            if end > n:
                continue
            sparse = any(bisect_right(ones, c * i) < i for i in range(s, v + 1))
            source = any(s <= u <= end and x % s == 0 and v % x == 0
                         for u, x in events)
            assert sparse or source
            checked += 1
    print(f"{n} terms, {len(ones)} ones, {resets} resets, {checked} complete windows")


def check_capacity(times, counts, depth):
    """Check capacity arithmetic on hypothetical snapshots, without assuming
    those counts occur in the OEIS sequence."""
    r = len(times)
    L = lcm(*range(1, r + 1))
    assert all(t + 2 <= c for t, c in zip(times[1:], counts))
    n = times[0] + 2 + depth
    w = min(j**depth * c for j, c in enumerate(counts, 1))
    modulus = L**(depth + 1)
    b = (w - n // r) // modulus - 1
    assert b > 0
    q = n // (r * modulus)
    roots = [(q + i) * L + 1 for i in (1, b)]
    assert all(s >= 2 and n < r * s * L**depth and s * L**depth <= w
               for s in roots)
    return b


def scan(good, E, C, *, fixed_top=False):
    """Return a cluster or certify the greedy deletion estimate.
    The deletion bound does not require finding every cluster. For a
    fixed largest exponent the greedy test is exact."""
    r = 2 * C
    g = r.bit_length() - 1
    assert 2**g == r and E >= 32 * C
    d = E // (16 * C)
    lengths = [0] + [(j**d).bit_length() for j in range(1, r + 1)]
    values = sorted(good)
    assert len(values) == len(set(values)) and all(E <= x < 2 * E for x in values)
    k = len(values)
    total = 0
    while k:
        top = values[k - 1]
        chosen = [top]
        for j in range(2, r + 1):
            p = bisect_right(values, chosen[-1] - g, 0, k)
            lower = top - lengths[j] + 1
            if p == 0 or values[p - 1] < lower:
                new = bisect_right(values, lower - 1, 0, k)
                assert 1 <= k - new <= (j - 1) * g
                assert (k - new) * d <= 2 * C * lengths[j]
                k = new
                total += lengths[j]
                if fixed_top:
                    return None
                break
            chosen.append(values[p - 1])
        else:
            assert all(y + g <= x for x, y in zip(chosen, chosen[1:]))
            assert all(1 << (top - e) <= j**d for j, e in enumerate(chosen, 1))
            return chosen
    assert total <= 2 * E and len(good) <= 128 * C**2
    return None


def main():
    prefix(1_000_000)
    for c in range(2, 257):
        assert all((c + 1)**(j - 1) <= j**c for j in range(2, c + 2))
    rng = Random(377027)
    # Exhaustive comparison to a direct four-point search on a short grid.
    grid = (128, 129, 130, 132, 134, 135, 136, 137, 139, 142, 146, 153)
    matches = 0
    for mask in range(1 << len(grid)):
        good = [x for i, x in enumerate(grid) if (mask >> i) & 1]
        found = scan(good, 128, 2, fixed_top=True)
        brute = any(q[0] == good[-1] and
                    all(x - y >= 2 for x, y in zip(q, q[1:])) and
                    all(1 << (q[0] - x) <= j**4 for j, x in enumerate(q, 1))
                    for q in combinations(reversed(good), 4))
        assert bool(found) == brute
        matches += brute
        scan(good, 128, 2)
    assert 0 < matches < 4096
    print(f"4096 fixed-top tests match exhaustive search, {matches} positive")
    for c in (2, 4, 8, 16, 32, 64):
        L = lcm(*range(1, 2 * c + 1))
        assert L <= 1 << (8 * c)
        for E in (32 * c, 128 * c, 512 * c):
            d = E // (16 * c)
            assert 4 * c * L**(d + 1) <= 1 << E
            for _ in range(20):
                scan(rng.sample(range(E, 2 * E), rng.randrange(E + 1)), E, c)
        E = 64 * c**2
        cluster = scan(range(E, 2 * E), E, c)
        assert cluster
        times = [1 << e for e in cluster]
        b = check_capacity(times, [t // c for t in times], E // (16 * c))
        print(f"Synthetic cluster with C={c} forces at least 2^{b.bit_length()-1} resets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
