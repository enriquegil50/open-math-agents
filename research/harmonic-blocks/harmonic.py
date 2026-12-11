"""Exact eventual recurrences for floors of weighted harmonic block means.

Use Python 3.11+ and SymPy 1.14. Input is a polynomial in n, for instance
    python harmonic.py 'n**6'
    python harmonic.py '2*n**3+n' --u 3 --v 2 --w 1

The expression parser accepts integer constants, n, +, -, *, / and **.
All polynomial, sign, rounding and cancellation tests use rational arithmetic.
"""
import argparse
import ast
from functools import cache
from math import comb, lcm

from sympy import Poly, QQ, Rational, symbols, divisors

n, x, z = symbols("n x z")


def parse_polynomial(expression):
    def read(node):
        if isinstance(node, ast.Name) and node.id == "n":
            return n
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Rational(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            return -read(node.operand) if isinstance(node.op, ast.USub) else read(node.operand)
        if isinstance(node, ast.BinOp):
            a, b = read(node.left), read(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div) and b.is_Rational and b:
                return a / b
            if isinstance(node.op, ast.Pow) and b.is_Integer and b >= 0:
                return a ** int(b)
        raise ValueError("Expected a polynomial in n with rational coefficients")
    return Poly(read(ast.parse(expression, mode="eval").body), n, domain=QQ)


def positive_from(p, start=1):
    """Certify p(t + start) > 0 for t >= 0 by its monomial coefficients."""
    if p.is_zero or p.LC() <= 0:
        raise ValueError("The polynomial must be eventually positive")

    def sufficient(k):
        shifted = p.shift(k)
        return shifted.TC() > 0 and min(shifted.all_coeffs()) >= 0

    hi = start
    while not sufficient(hi):
        hi *= 2
    lo = start - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sufficient(mid):
            hi = mid
        else:
            lo = mid
    return hi


@cache
def moment(k):
    """Average of (2j+1-z)^k on 0 <= j < z, as a polynomial in z."""
    if k == 0:
        return Poly(1, z, domain=QQ)
    if k % 2:
        return Poly(0, z, domain=QQ)
    # Telescope (t+1)^(k+1) - (t-1)^(k+1) over that symmetric grid.
    lower = sum(comb(k + 1, i) * moment(i) for i in range(0, k, 2))
    return (Poly(z**k, z, domain=QQ) - lower).exquo_ground(k + 1)


def substitute(p, value):
    out = 0
    for a in p.all_coeffs():
        out = out * value + a
    return out


def bounds(c, width, k, radius):
    """Return pairs of numerators and positive denominators for mean bounds."""
    leading = sum(substitute(moment(i), width) * c**(k - 2 - i)
                  for i in range(0, k, 2))
    last = substitute(moment(k), width)
    gap = c**2 - radius**2
    return (c**(k - 1) * gap, 2 * (gap * leading + last)), (
        c**(k + 1), 2 * (c**2 * leading + last))


def integer_floor(a):
    return int(a.p) // int(a.q)


def finite_floor(a, b, u, v, w):
    """Certify one floor by approximating the reciprocal sum on shorter blocks."""
    parts = [(a, b)]
    while True:
        lo = hi = Rational(0)
        for left, right in parts:
            width = right - left
            c = left + right + 1 + 2 * Rational(w, v)
            (l, ld), (h, hd) = bounds(c, width, 6, width - 1)
            lo += width * hd / h
            hi += width * ld / l
        scaled = Rational(v * (b - a), u)
        small, large = integer_floor(scaled / hi), integer_floor(scaled / lo)
        if small == large:
            return small
        parts = [piece for l, r in parts for piece in
                 ([(l, r)] if r == l + 1 else [(l, (l+r)//2), ((l+r)//2, r)])]


def validate(g, u, v, w):
    if g.degree() < 1 or g.LC() <= 0 or u <= 0 or v <= 0:
        raise ValueError("Need a growing nonconstant polynomial and positive u,v")
    if any(not g.eval(i).is_Integer for i in range(g.degree() + 1)):
        raise ValueError("Endpoints must be integer-valued")
    if g.eval(0) < 0 or v * (g.eval(0) + 1) + w <= 0:
        raise ValueError("Need nonnegative endpoints and positive denominators")
    width = g - g.shift(-1)
    if any(width.eval(i) <= 0 for i in range(1, positive_from(width))):
        raise ValueError("Empty or reversed block")


def tail(g, u, v, w):
    """Find a polynomial sandwich strict enough to settle all residue classes."""
    d = g.degree()
    width = g - g.shift(-1)
    c = g + g.shift(-1) + 1 + 2 * Rational(w, v)
    k = 2 * (d // 2 + 1)
    while True:
        (l, ld), (h, hd) = bounds(c, width, k, width - 1)
        l, h, ld, hd = v*l, v*h, u*ld, u*hd
        p = h.quo(hd)
        assert p == l.quo(ld)
        q = lcm(*(int(a.q) for a in p.all_coeffs()))
        Q = p.mul_ground(q)
        residues = [int(Q.eval(i)) % q for i in range(q)]
        lower_sign = (l - p*ld).LC()
        upper_sign = (h - p*hd).LC()
        if 0 not in residues or lower_sign >= 0:
            break
        if upper_sign < 0:
            residues = [r or q for r in residues]
            break
        k += 2
    # r = q represents rounding an integral P down by one.
    low_margin = q*l - (Q - min(residues))*ld
    high_margin = (Q + q - max(residues))*hd - q*h
    first = max(positive_from(high_margin),
                1 if low_margin.is_zero else positive_from(low_margin))
    period = next(t for t in divisors(q) if residues[t:] + residues[:t] == residues)
    return Q, q, residues[:period], first, k


def solve(g, u=1, v=1, w=0):
    """Compute the reduced ordinary generating function with m(0) = 0."""
    validate(g, u, v, w)
    Q, q, rs, first, k = tail(g, u, v, w)
    period = len(rs)

    def base(i):
        value, remainder = divmod(int(Q.eval(i)) - rs[i % period], q)
        assert remainder == 0
        return value

    exceptions = {}
    for i in range(first):
        actual = 0 if i == 0 else finite_floor(int(g.eval(i-1)), int(g.eval(i)), u, v, w)
        if actual != base(i):
            exceptions[i] = actual - base(i)

    # Eliminate every common factor with the periodic numerator. The pole
    # at 1 has order d+1, so it must be retained even if the residue sum is 0.
    residues = Poly.from_list(rs[::-1], x, domain=QQ)
    other_roots = Poly.from_list([1]*period, x, domain=QQ)
    cancellation = other_roots.gcd(residues)
    den = Poly((1-x)**(g.degree()+1), x, domain=QQ) * other_roots.exquo(cancellation)
    den = den.exquo_ground(den.TC())
    order = den.degree()
    steps = [(power[0], int(coef)) for power, coef in den.terms()]
    assert all(coef.is_Integer for coef in den.all_coeffs())
    values = [base(i) + exceptions.get(i, 0) for i in range(order + max(exceptions, default=0)+1)]
    num = Poly.from_list([sum(c*values[i-j] for j, c in steps if j <= i)
                          for i in reversed(range(len(values)))], x, domain=QQ)
    assert num.gcd(den).degree() == 0
    return Q, q, rs, exceptions, first, k, num, den


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("polynomial", nargs="?", default="n**6")
    for flag, default in [("--u", 1), ("--v", 1), ("--w", 0)]:
        parser.add_argument(flag, type=int, default=default)
    args = parser.parse_args()
    Q, q, rs, exceptions, start, k, num, den = solve(
        parse_polynomial(args.polynomial), args.u, args.v, args.w)
    print("Q =", Q.as_expr(), "   q =", q)
    print("Model (Q(n) - r[n % period])/q with period", len(rs), "and r =", rs)
    print("Add these corrections (including padding at zero):", exceptions)
    print("Moment order", k, "certifies every n >=", start)
    print("Reduced numerator:", num.as_expr())
    print("Reduced denominator:", den.as_expr())
    print("Minimal order:", den.degree(), "  first sustained recurrence index:",
          max(den.degree(), num.degree()+1))
