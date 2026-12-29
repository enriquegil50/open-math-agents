"""Exact controls for notes/fixed-moment.md. No numerical Fourier transform."""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from math import prod


def convolution(x, y):
    n = len(x)
    return [sum(x[(t-s) % n] * y[s] for s in range(n)) for t in range(n)]


def gram(weights, m):
    n = len(weights)
    support = [i for i in range(n) if weights[i]]
    matrix = [[0] * n for _ in range(n)]
    data = []
    for freq in product(support, repeat=m):
        coeff = prod(2*weights[t] for t in freq)
        counts = Counter(sum(a*s for a, s in zip(freq, signs)) % n
                         for signs in product([-1, 1], repeat=m))
        span = {sum(a*s for a, s in zip(freq, signs)) % n
                for signs in product([-1, 0, 1], repeat=m)}
        for i in counts:
            for j in counts:
                matrix[i][j] += coeff * counts[i] * counts[j]
        data.append((coeff, counts, span))
    # Multiply all Fourier coefficients by 4^m throughout.
    steps = [weights[i]+weights[-i] for i in range(n)]
    direct = [[int(i == 0) for i in range(n)]]
    for _ in range(m):
        direct.append(convolution(direct[-1], steps))
    from math import comb
    ks = [[2**m * sum(comb(m, k) * direct[k][i] * direct[m-k][j]
                         for k in range(m+1)) for j in range(n)]
          for i in range(n)]
    for i, j in product(range(n), repeat=2):
        assert matrix[(i+j) % n][(i-j) % n] == ks[i][j]
    diag = [matrix[i][i] for i in range(n)]
    den = sum(t*t for t in diag)
    assert den and diag[0] > 0
    neg = 0
    for g in range(n):
        actual = sum(coeff * sum(diag[i]*a**2 for i, a in counts.items())
                     for coeff, counts, span in data if g in span)
        cs = R(0)
        for i in range(n):
            j = (i+2*g) % n
            if diag[j]:
                cs += R(matrix[i][j]**2 * diag[i], diag[j])
            else:
                assert matrix[i][j] == 0
        lower = sum(row[g]**2 for row in ks)
        assert lower <= cs <= actual <= den
        if g == 0:
            assert lower == actual == den
        # A single term need not improve on its unweighted square.
        neg += sum(diag[i] < diag[(i+2*g) % n] and matrix[i][(i+2*g) % n] > 0
                   for i in range(n))
    return n*n, n, neg


def spike(m):
    q, j = 3**(m//2), 27**m
    sizes = {0: (q-1)*(j-1), 1: j-1, 10: q-1, 11: 1}
    def atom(z):
        den = sum(s * (z+t)**m for t, s in sizes.items())
        num = (j-1)*((z+1)**m - z**m) + (z+11)**m - (z+10)**m
        return num, den
    d, e = atom(0)
    assert d == j-1+11**m-10**m and e == j-1+11**m+(q-1)*10**m
    den = sum(s*atom(z)[1]**2 for z, s in sizes.items())
    num = sum(s*atom(z)[0]**2 for z, s in sizes.items())
    # D_H, in the same normalization as den.
    rare = q**3 * 100**m * ((j-1) + (j-1+2**m)**2)
    assert num <= den-rare
    assert R(d, e)**2 > R(99, 100)
    assert R(den-rare, den) < 2 * R(1, 2)**(m//2)
    # beta = 0. Only monomials with both first-coordinate indicators survive
    # after taking the signed Fourier coefficient in both variables.
    joint = sum(s*atom(z)[1] for z, s in sizes.items())
    mixed = (j-1)*(atom(1)[0]-atom(0)[0]) + atom(11)[0]-atom(10)[0]
    assert 0 < mixed < joint
    return R(d, e)**2, R(num, den), R(den-rare, den), R(mixed, joint)**2


if __name__ == "__main__":
    total = [0, 0, 0]
    for n in (3, 5, 7, 9, 15, 21):
        for m in (2, 4):
            for places in ((0, 1), (1,), (1, 2), (1, 2, 3), (0, 1, n//3)):
                w = [0]*n
                for v, t in enumerate(places, 1):
                    w[t % n] += v
                total = list(map(sum, zip(total, gram(w, m))))
    print("Gram entries, capture inequalities, failed single-term bounds:", *total)
    assert total[-1] > 0
    for m in range(16, 202, 2):
        direct, certificate, upper, corner = spike(m)
    assert corner > R(99, 100)
    print("Two-spike examples:", len(range(16, 202, 2)))
    print("M = 200 (rounded) | direct, certificate, capture upper bound, conditioned lower bound:",
          *(f"{float(t):.5g}" for t in (direct, certificate, upper, corner)))
