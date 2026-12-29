"""Checks of the field and the parameters in notes/global-tests.md.

The heat calculation uses floating point quadrature on finite unions of
disjoint boxes. The projection and exponent tests use exact rationals.
Python 3.10+ without -O. No part of the proof relies on these checks.
"""

from fractions import Fraction as F
from itertools import product
from math import erf, exp, log, pi, prod, sqrt
from random import Random


def convolution(boxes, x, u, floor):
    # Return log of heat-smoothed indicator plus a constant inside the
    # logarithm, the squared log-gradient, and minus its Laplacian.
    h = sqrt(2*u)
    total = floor
    dh = [0.0]*len(x)
    lap = 0.0
    for box in boxes:
        pieces = []
        for (a, b), z in zip(box, x, strict=True):
            left, right = (a-z)/h, (b-z)/h
            f, g = exp(-left*left), exp(-right*right)
            pieces.append(((erf(right)-erf(left))/2, (f-g)/(sqrt(pi)*h),
                           2*(left*f-right*g)/(sqrt(pi)*h*h)))
        values = [p[0] for p in pieces]
        total += prod(values)
        for i, (_, prime, second) in enumerate(pieces):
            others = prod(values[:i])*prod(values[i+1:])
            dh[i] += others*prime
            lap += others*second
    sq = sum(v*v for v in dh)/(total*total)
    return log(total), sq, sq-lap/total


def heat():
    rng = Random(160160)
    count = fails = 0
    error = 0.0
    for d, floor in product((1, 2, 4, 8), (1e-2, 1e-5)):
        for _ in range(10):
            # Disjoint in coordinate zero.
            boxes = [((3*j-1, 3*j+1),)+tuple((-rng.random(), rng.random())
                      for _ in range(1, d)) for j in (-1, 0, 1)]
            z = tuple(rng.uniform(-1.5, 1.5) for _ in range(d))
            u, v = 1/8, 24
            a = convolution(boxes, z, u, floor)[0]
            b = convolution(boxes, z, v, floor)[0]
            # Simpson quadrature in log time, computing both integrals
            # independently from spatial derivatives.
            n = 400
            dt = log(v/u)/n
            grad, div = 0.0, 0.0
            for k in range(n+1):
                w = u*exp(k*dt)
                _, g, h = convolution(boxes, z, w, floor)
                weight = w*dt*(1 if k in (0, n) else 4 if k % 2 else 2)/3
                grad += g*weight
                div += h*weight
            err = abs(div-(2*(a-b)+grad))
            error = max(error, err)
            assert err < 1e-6
            fails += abs(div-2*(a-b)) > 1e-4
            count += 1
    assert fails
    print(f"Heat identities {count}, max absolute error {error:.3g}, "
          f"discrepancies without gradient term {fails}.")



def clipping():
    rng = Random(160121)
    cases = changed = gains = 0
    # A symmetric derivative with upper bound C I. Only its diagonal
    # blocks enter the trace after a cellwise projection. For a clipped
    # cell test P = r (I - uu^T / ||u||^2), 0 <= r <= 1.
    for b in (1, 2, 3, 5, 8):
        for _ in range(100):
            C = rng.randint(1, 40)
            p = rng.randint(1, 10)
            delta = cost = total = 0
            for j in range(p):
                w = [rng.randint(-5, 6) for i in range(b)]
                norm = sum(x*x for x in w)
                total += norm
                if norm <= 9*b:
                    continue
                changed += 1
                r = F(rng.randint(0, 30), 30)
                mat = [[rng.randint(-3, 3) for i in range(b)] for k in range(b)]
                diff = [[C*(i == k)-sum(row[i]*row[k] for row in mat)
                        for i in range(b)] for k in range(b)]
                tr = sum(diff[i][i] for i in range(b))
                rad = F(sum(diff[i][k]*w[i]*w[k]
                        for i, k in product(range(b), repeat=2)), norm)
                loss = tr-r*(tr-rad)
                gains += loss < 0
                assert loss <= C*(b-r*(b-1))
                delta += loss
                cost += C*b
            assert delta <= cost <= F(C*total, 9)
            cases += 1
    assert 0 < gains < changed
    print(f"Clipping checks {cases}, clipped blocks {changed}, "
          f"negative losses {gains}.")


def parameters():
    # log2 n = N, log2 b = B, log2 s = S. No rounding of the breakpoints.
    count = small = near = far = 0
    for N, S in product(range(120, 761, 20), (4, 6, 8, 10)):
        b0 = F(N, 6)+F(S, 2)
        zeta = F(b0-N, 2)
        cases = set(range(N+1)) | {b0, F(N, 3)}
        for B in cases:
            h = F(S+2*B-N, 4)
            r = h*F(3, 2)
            if B < b0:
                assert r-B >= zeta
                small += 1
            else:
                assert N-B+2*zeta <= 0
                assert F(B+S, 2)+zeta == 2*h+(b0-B)/2
                assert (b0-B)/2-h == F(N, 3)-B
                if B <= F(N, 3):
                    assert h-B >= zeta
                    near += 1
                else:
                    assert (b0-B)/2 <= h
                    far += 1
            count += 1
        assert F(3, 8)*(S+2*b0-N)-b0 == zeta
    assert 14000-3 > 10000 and 16000+3 < 20000
    assert (10000-100)**2*10000 > 20000**2
    assert (20000+100)**2 < 1024*10000**2
    assert F(9, 10)-F(9, 100**2) > F(1, 64)
    print(f"Scale checks {count} ({small} small, {near} near, {far} far).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    heat()
    clipping()
    parameters()
