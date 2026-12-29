"""Finite tests of ingredients. Python 3 standard library only. Run without -O."""

from collections import Counter
from fractions import Fraction


def boundary_tag(x):
    """floor(log base 5/4 of x), reduced mod 20. No floating point."""
    assert x > 0
    j, a, b = 0, 5, 4
    while a <= b*x:
        a, b, j = 5*a, 4*b, j+1
    return j % 20


def digit_test():
    rejects, total = [], 0
    witness = None
    for level in range(1, 9):
        q = 6*2**level+1
        coarse = [(i % 6, 10*i//q) for i in range(q)]
        refined = [(coarse[i], boundary_tag(1+i), boundary_tag(q-i)) for i in range(q)]
        # For step s in [1,q), an ordinary affine lift is either +s or s-q.
        bad = 0
        for a in range(q):
            for s in range(1, q):
                if a+3*s < q or a+3*(s-q) >= 0:
                    continue
                P = (a, (a+s) % q, (a+2*s) % q, (a+3*s) % q)
                if len({coarse[i] for i in P}) <= 2:
                    bad += 1
                    if witness is None:
                        witness = (q, P)
                    assert len({refined[i] for i in P}) >= 3, (q, P)
        total += q*(q-1)
        rejects.append(bad)
    assert total == 3148740 and sum(rejects) == 3466
    print("Nonconstant modular progressions:", total)
    print("Nonaffine survivors without log tags:", rejects)
    print("First survivor without log tags:", witness)
    print("Nonaffine survivors after adding log tags: 0")


def chord_test(power=10):
    Q = 2**power
    # u and v are integers in units of 1/Q. The periodic score is multiplied by 4 Q^2.
    offsets = {0} | {sign * 2**j for j in range(power+1) for sign in (-1, 1)}
    def key(u):
        return tuple((u+c)//Q for c in sorted(offsets))

    def F(u):
        return (2*(u % Q)-Q)**2

    keys = [key(i) for i in range(Q)]
    safe = violations = boundary = 0
    for y in range(1, Q):
        for z in range(1, Q):
            x, w = 2*y-z, 2*z-y
            # A common integer part has been subtracted throughout.
            delta = 8*(y-z)**2
            left = F(x) == 2*F(y)-F(z)+delta
            right = F(w) == 2*F(z)-F(y)+delta
            violations += int(not (left and right))
            if 0 <= x <= Q and 0 <= w <= Q and (x in (0, Q) or w in (0, Q)):
                boundary += 1
                assert left and right
            if keys[y] != keys[z]:
                continue
            safe += 1
            assert 0 <= x <= Q and 0 <= w <= Q and left and right
    assert violations > 0 and boundary > 0
    print("Guarded inner pairs on the dyadic grid:", safe, "separately tested endpoint hits:", boundary)
    print("Pairs failing an extrapolation identity with just one floor:", violations)


def distribution(weights, repetitions):
    """Integer polynomial convolution by a small, fixed support."""
    coeff = [1]
    for _ in range(repetitions):
        next_coeff = [0]*(len(coeff)+max(weights))
        for score, count in weights.items():
            for j, a in enumerate(coeff):
                next_coeff[j+score] += a*count
        coeff = next_coeff
    return coeff


def tilt_test():
    # A finite analogue only. Offsets are 1/8, 3/8, 5/8 and 7/8.
    # After an affine rescaling of the periodic square the scores are 0 and 1.
    # Tilt by 3^score. There is no cut conditioning in this small test.
    Q, n, m = 8, 256, 2
    scores = Counter(((2*i-Q)**2-4)//32 for i in range(1, Q, 2))
    assert scores == {0: 2, 1: 2}
    cn = distribution(scores, n)
    cp = distribution(scores, n*m)
    Z = Fraction(sum(c*3**r for r, c in scores.items()), sum(scores.values()))
    den = sum(scores.values())**n
    assert sum(cn) == den and sum(cp) == den**m
    assert sum(c*3**j for j, c in enumerate(cn)) == den*Z**n
    a, width = 190, 2
    band = range(a, a+width+1)
    tilted = sum(cn[j]*3**j for j in band)/(den*Z**n)
    good = Fraction(sum(cn[j] for j in band), den)
    threshold = m*(a+5*width)
    high = Fraction(sum(cp[threshold:]), den**m)
    lower = tilted * Z**n / 3**(a+width)
    upper = Z**(m*n) / 3**threshold
    assert 0 < lower <= good and 0 < high <= upper
    assert 0 < high/good**m <= upper/lower**m == 1/(tilted**m * 3**(4*m*width)) < 1
    print("Discrete tilt, true ratio and proved upper bound (rounded for display):",
          f"{float(high/good**m):.5g}", f"{float(upper/lower**m):.5g}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    digit_test()
    chord_test()
    tilt_test()
