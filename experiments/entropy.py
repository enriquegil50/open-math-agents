"""Posterior sampling on finite groups, with exact laws and rigorous log bounds.

Run without -O. Uses the standard library in Python 3.10+.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import prod

# A log in [lower/UNIT, (lower+error)/UNIT] with integer computations.
UNIT = 10**32


def log_mantissa(x):
    """Fixed-point evaluation on [1,2], rounding every term down."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    w = (z.numerator*UNIT)//z.denominator
    w2 = (w*w)//UNIT
    v = w
    lower = 0
    for j in range(40):
        lower += 2*v//(2*j+1)
        v = (v*w2)//UNIT
    # w errs by <1 unit and w2 by <2 units. Since w^2 <= 1/9
    # in real units, v errs by <4 units by induction. Each term
    # costs <=9 units, and 2 sum_{j>=40} 3^(-2j-1) < 1/UNIT.
    assert 3**81 > 3*UNIT
    return lower, lower+361


L2 = log_mantissa(Q(2))


@lru_cache(maxsize=50000)
def log_bounds(x):
    assert x > 0
    if x < 1:
        a, b = log_bounds(1/x)
        return -b, -a
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    a, b = log_mantissa(x/2**k)
    return a+k*L2[0], b+k*L2[1]


def entropy_bounds(uv):
    terms = [(x, log_bounds(1/x)) for x in uv if x]
    lo, hi = [sum(x*bound[i] for x, bound in terms)/UNIT for i in (0, 1)]
    assert lo >= 0 and hi-lo < Q(1, 10**26)
    return lo, hi


def entropy_gain(q, p):
    a, b = entropy_bounds(q)
    c, d = entropy_bounds(p)
    return a-d, b-c


def divergence_bounds(p, q):
    assert all(not x or y for x, y in zip(p, q, strict=True))
    terms = [(x, log_bounds(x/y)) for x, y in zip(p, q) if x]
    lo, hi = [sum(x*bound[i] for x, bound in terms)/UNIT for i in (0, 1)]
    assert hi >= 0 and hi-lo < Q(1, 10**26)
    return lo, hi


def pmf(counts):
    return tuple(Q(w, sum(counts)) for w in counts)


def convolution(x, y):
    n = len(x)
    assert len(y) == n
    return tuple(sum(x[i]*y[(k-i) % n] for i in range(n)) for k in range(n))


def posterior(a, V, m):
    """Return nu, joint law with A_1, and number of possible observations."""
    n = len(a)
    out = defaultdict(Q)
    posterior_law = defaultdict(Q)
    nu = [Q(0)]*n
    pair = [[Q(0)]*n for _ in range(n)]
    joint = {}
    for xs in product([i for i in range(n) if a[i]], repeat=m):
        atom = prod(a[i] for i in xs)/len(V)
        for z in V:
            y = tuple((s+z) % n for s in xs)
            out[y] += atom
            joint[y, z] = atom
    # E KL(post || uniform(V)) <= m (H(A+Z) - H(A)).
    post_cost = 0
    for (y, z), atom in joint.items():
        prob = atom/out[y]
        post_cost += atom*log_bounds(prob*len(V))[1]/UNIT
        for zp in V:
            mass = atom*joint.get((y, zp), 0)/out[y]
            if not mass:
                continue
            t = (z-zp) % n
            new = tuple((s-zp) % n for s in y)
            posterior_law[new] += mass
            nu[t] += mass
            pair[(y[0]-z) % n][t] += mass
    assert sum(posterior_law.values()) == sum(nu) == 1
    assert all(v == prod(a[i] for i in x) for x, v in posterior_law.items())
    assert all(nu[t] == nu[-t] for t in range(n))
    assert tuple(map(sum, pair)) == a
    v = pmf([int(i in V) for i in range(n)])
    # Compare with this upper bound when the exact inequality can be tight.
    rhs = m*entropy_gain(convolution(a, v), a)[0]
    assert post_cost <= rhs+Q(1, 10**25)
    return tuple(nu), pair, len(out)


def test_chains():
    cases = observations = steps = reverse = unconditioned = infinite = strict = 0
    for n in (3, 5, 7, 9):
        for a in (pmf([3, 1]+[0]*(n-2)), pmf([1, 1, 2]+[0]*(n-3)),
                  pmf([10**7, 10**7]+[1]*(n-2)), pmf(range(1, n+1))):
            for m, V in product((1, 2, 3), (list(range(n)), [0, 1, 2])):
                nu, pair, count = posterior(a, V, m)
                observations += count
                cases += 1
                fixed = pmf([int(i in V) for i in range(n)])
                # If Z' is uniform instead of a posterior draw, the joint
                # probability identity for A_1+T typically fails.
                unconditioned += convolution(a, convolution(fixed, (fixed[0],)+fixed[:0:-1])) != a
                for w0 in (pmf([1]+[0]*(n-1)), pmf([0, 1, 2]+[1]*(n-3))):
                    w, q0 = w0, convolution(a, w0)
                    dhigh = 0
                    for j in range(1, 6):
                        wn = convolution(w, nu)
                        qprev, qnext = convolution(a, w), convolution(a, wn)
                        # Build the coupled law of (A_1,W_j) independently.
                        lifted = [convolution(row, w) for row in pair]
                        assert tuple(map(sum, lifted)) == a
                        assert tuple(map(sum, zip(*lifted))) == wn
                        assert qprev == tuple(sum(lifted[i][(t-i) % n] for i in range(n))
                                              for t in range(n))
                        joint = tuple(item for row in lifted for item in row)
                        independent = tuple(x*y for x in a for y in wn)
                        mil, mih = divergence_bounds(joint, independent)
                        _, hi = divergence_bounds(qprev, qnext)
                        dhigh += hi
                        gain, gain_hi = entropy_gain(wn, w)
                        # Test with certified strict comparisons when possible.
                        # The tolerance is only for overlapping log intervals.
                        tol = Q(1, 10**24)
                        assert hi <= mil+tol and m*mih <= gain+tol
                        total, _ = entropy_gain(wn, w0)
                        assert m*dhigh <= total+tol
                        tv = sum(abs(x-y) for x, y in zip(qnext, q0))/2
                        assert 2*m*tv**2 <= j*total+tol
                        strict += m*dhigh < total
                        if all(qprev):
                            wrong = divergence_bounds(qnext, qprev)[0]
                            reverse += m*wrong > gain_hi
                        elif any(x == 0 < y for x, y in zip(qprev, qnext)):
                            infinite += 1
                        w = wn
                        steps += 1
    assert reverse and infinite and unconditioned and strict
    print("Experiments, observed tuples, chain steps, strict bounds:",
          cases, observations, steps, strict)
    print("Wrong posterior, reversed KL finite violations, infinite violations:",
          unconditioned, reverse, infinite)


def test_fibres():
    """Enumerate the two translated intersections in Section 8.1."""
    tuples = choices = vanished = successful = 0
    for n in (5, 7, 9):
        for f in (pmf([1, 2, 1]+[0]*(n-3)), pmf(range(1, n+1))):
            for W in ({0, 1}, {0, 1, n-1}, {0, 1, 2, n-1}):
                U = {0, 1, n-1}
                plus = {(x+y) % n for x in W for y in U}
                sigma = Q(len(W), n)
                h = convolution(f, pmf([int(i in W) for i in range(n)]))
                b = n*sum(x*x for x in h)
                for q in (1, 2, 3):
                    mass_a = mass_w = z = tilt_ratio = bad = 0
                    for s in product(range(n), repeat=q):
                        ma = n**q*sum(f[i]*prod(f[(i-t) % n] for t in s) for i in range(n))
                        E = {y for y in W if all((y+t) % n in W for t in s)}
                        D = {y for y in plus if all((y+t) % n in plus for t in s)}
                        assert all((x+y) % n in D for x in E for y in U)
                        mw = Q(len(E), n)/sigma**(q+1)
                        z += ma*mw
                        mass_a += ma
                        mass_w += mw
                        if E and ma:
                            tilt_ratio += ma*mw*Q(len(D), len(E))
                            successful += 1
                            # Direct mass of the event under the tilted product.
                            bad += n**q*mw*sum(
                                f[i]*prod(f[(i-t) % n] for t in s)*
                                Q(sum(n*h[(i+y) % n] < Q(103, 100) for y in E), len(E))
                                for i in range(n))
                        elif D and ma:
                            vanished += 1
                        tuples += 1
                    assert mass_a == mass_w == n**q
                    z /= n**q
                    assert z == sum(x*(n*x)**q for x in h) >= b**q
                    assert bad/n**q == sum(x*(n*x)**q for x in h if n*x < Q(103, 100))
                    assert tilt_ratio/n**q <= (n*max(f))**q*Q(len(plus), len(W))**(q+1)
                    choices += 1
    # In (Z/7)^(d+1), use D={-1,0,1}^(d+1), W={0} x {-1,0,1}^d,
    # f the uniform law with first coordinate 0. For q=1 the tilt
    # in the last d coordinates is the product of triangular laws.
    # D_+=D, the noise support is {0}. The witness energy is 7.
    sizes = [sum((x+t) % 7 in {6, 0, 1} for x in (6, 0, 1)) for t in range(7)]
    assert sum(sizes) == 9
    avg = Q(sum(x*x for x in sizes), 27)
    assert avg == Q(19, 27)
    # Expected |E|/|D| tends to zero while |D(s)|/|E(s)| stays 3.
    for d in range(1, 101):
        assert avg**d/3 < Q(1, 3)*(Q(3, 4)**d)
    assert vanished and successful and vanished+successful <= tuples
    print("Sifts, tuples, positive fibres, vanished fibres:", choices, tuples, successful, vanished)
    print("Product control: E(|E| / |D|) = (19/27)^d / 3 while |D(s)| / |E| = 3.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    test_chains()
    test_fibres()
