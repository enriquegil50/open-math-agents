"""Audit the bit-cost schedule using integer exponents, with no huge palettes."""

from collections import Counter
from fractions import Fraction


def ceil_ratio(num, den):
    return (num + den - 1) // den


def run(s, show=False):
    """s=log2 K. Every dimension is represented by its base-2 logarithm."""
    ell = (s-1).bit_length()
    d = ceil_ratio(17*s + 48*ell, 7)
    assert 2*s < d < 3*s
    if show:
        print(f"s={s}, ell={ell}, log2 D={d}")
        print("cycle  active   log2 m      log2 n      log2 O copies   log2 I copies")
    p, a, b = 2*s, 0, 0
    # The first outer split leaves D/K^2 copies of O, one copy of I.
    # Incorporate a factor 2^ell at each list level. Fixed constants are
    # deliberately excluded, as in the exponent comparison in the paper.
    mult_o, mult_i = d-p, ell
    j = 0

    def display(active, mm, nn):
        assert mm >= 2*ell and 10*nn >= s
        if show:
            print(f"{j:5d}  {active:6}  {mm:7d}  {nn:11d}  {mult_o:16d}  {mult_i:14d}")

    while True:
        prev_a, prev_b = a, b
        a = min(ceil_ratio(102*s, 100), ceil_ratio(10*ell*3**j, 2**j))
        m = a-prev_a
        n = p-m
        display("inner", m, n)
        assert n == 2*s-a-prev_b
        assert mult_o == d-2*s+b+j*ell and mult_i == prev_a+(j+1)*ell
        # Direct inner cost, including the factor 2^(18 ell / 7).
        actual = 7*(mult_i+s+p-d) - 2*n + 18*ell
        formula = (7*j-23)*ell + 2*a-5*prev_b
        assert actual <= formula < 0
        mult_i += m
        mult_o += ell
        p = n
        if 100*a >= 102*s:
            assert mult_o+s+p < d
            return "outer", j+1
        b = ceil_ratio(7*a, 10)
        m = b-prev_b
        n = p-m
        display("outer", m, n)
        assert n == 2*s-a-b
        # Direct outer cost, with no further factors of 2^ell.
        actual = 2*(mult_o+s+p-d) - n
        formula = 2*(j+1)*ell+b-a
        assert actual == formula < 0
        mult_o += m
        mult_i += ell
        p = n
        if 100*b >= 61*s:
            assert mult_i+s+p < d
            return "inner", j+1
        j += 1


def limiting_exponents():
    # Ignore all logarithmic factors. A cycle grows by a factor 3/2.
    for j in range(128):
        r = Fraction(3, 2)**j
        outer = j+1-Fraction(3, 2)*r
        inner = Fraction(-3, 7) if j == 0 else j-Fraction(23, 7)-Fraction(10, 21)*r
        assert outer < 0 and inner < 0
    a = Fraction(17, 7)
    b = Fraction(48, 7)
    print("Powers of log N and log log N:", a/(1+a), b/(1+a))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    limiting_exponents()
    print("Leaf for example:", run(2**16, True))
    cases = {2**e+offset for e in range(16, 161) for offset in (-1, 0, 1)}
    cases.update(range(2**16, 2**20, 997))
    stats = Counter(run(s)[0] for s in sorted(cases))
    assert set(stats) == {"outer", "inner"}
    print(f"Schedules checked: {sum(stats.values())}. Leaves: {dict(sorted(stats.items()))}")
