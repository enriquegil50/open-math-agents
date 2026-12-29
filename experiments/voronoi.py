"""Independent finite checks for the averaged Voronoi construction.

Python 3.10+. No floating point arithmetic. Exponents encode very large
dimensions without allocating the arrays in the asymptotic construction.
"""

from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product, combinations
from math import comb


def ceil_ratio(x, y):
    return (x+y-1)//y


def power_budget(s, c):
    """Simulate both expansions. c is log2 C_0. Use the actual ceilings."""
    e = (s-1).bit_length()
    M = 2*c+3
    d = ceil_ratio(13*s+46*e, 6)
    assert 2*s+2*e <= d <= 3*s
    # Ignore the fixed factor in the root payment. Account for it in
    # the number of copies entering the first inner step.
    om, im, p = c+d-2*s, c+e, 2*s
    a = b = j = 0
    while True:
        t = ceil_ratio(4**j, 3**j)
        A = 13*(j+1)*(e+M)+t
        B = 11*(j+1)*(e+M)+t
        assert p == 2*s-a-b
        assert om == (2*j+1)*c+d-2*s+b+j*e
        assert im == (2*j+1)*c+a+(j+1)*e
        next_a = min(ceil_ratio(102*s, 100), A)
        m = next_a-a
        n = p-m
        assert m >= 2*e and 10*n >= s
        assert 5*next_a-7*b <= (65-12*j)*(e+M)+5
        # The displayed bounds in Section 6 are evaluated separately
        # from the copies and the direct payment in the recurrence.
        payment = 12*(im+c+s+p-d)+15*e-5*n
        stage_bound = 12*(2*j+2)*c+(12*j-65)*e+5*next_a-7*b
        geometric = 12*(2*j+2)*c+(65-12*j)*M+5
        assert payment <= stage_bound <= geometric
        assert om+c+2*e < d  # cost of indices, using the opposite side
        om += c+e
        im += c+m
        p, a = n, next_a
        if 100*a >= 102*s:
            assert om+s+p < d
            return "outer"

        next_b = min(ceil_ratio(86*s, 100), B)
        m = next_b-b
        n = p-m
        assert m >= 2*e and 10*n >= s
        assert next_b-a <= -2*(j+1)*(e+M)
        payment = 2*(om+c+s+p-d)-n
        stage_bound = 2*(2*j+3)*c+2*(j+1)*e+next_b-a
        geometric = 2*((2*j+3)*c-(j+1)*M)
        assert payment == stage_bound <= geometric
        assert im+c+2*e < d
        om += c+m
        im += c+e
        p, b = n, next_b
        if 100*b >= 85*s:
            assert im+s+p < d
            return "inner"
        j += 1


def schedule():
    a, b = Fr(13, 6), Fr(23, 3)
    assert a/(a+1) == Fr(13, 19) and b/(a+1) == Fr(46, 19)
    # Large s is needed for the terminal savings to absorb the constants.
    args = {2**j+u for j in range(24, 178) for u in (-1, 0, 1)}
    args.update(range(2**24, 2**25, 53267))
    stats = Counter(power_budget(s, c) for s in sorted(args)
                    for c in (1, 8, 24, 75))
    assert set(stats) == {"inner", "outer"}
    print(f"Schedules with constants: {sum(stats.values())}. Leaves: {dict(stats)}")


def mask_law(n):
    return [(mask, Fr(1, (n+1)*comb(n, sum(mask)))) for mask in product((0, 1), repeat=n)]


def isolated():
    checks = failed = 0
    for n in range(1, 11):
        law = mask_law(n)
        assert sum(p for _, p in law) == 1
        for k in range(1, n+1):
            # Mark index zero and no other index among the first k.
            event = [p for bits, p in law if bits[0] and sum(bits[:k]) == 1]
            assert sum(event) == Fr(1, k*(k+1))
            failed += Fr(len(event), 2**n) < Fr(1, k*(k+1))
            checks += 1
    assert failed
    print("Mask isolations, failures with fixed 1/2 coin:", checks, failed)


# Three unit vectors in dimension two. Enumerate the faces of their
# simplex and minimize the penalty exactly on each affine span.
POINTS = ((1, 0), (0, 1), (-1, 0))
B = 2
WIDTH = Fr(1, 4)
EPS = WIDTH/(100*B)
MASKS = mask_law(len(POINTS))
SUPPORT = Counter()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(x, y, sign=1):
    return tuple(a+sign*b for a, b in zip(x, y, strict=True))


@lru_cache(maxsize=None)
def reg(a):
    # All vertices are candidates. For the edge ij write m=c_i+u(c_j-c_i).
    # In the interior, m_1=alpha_0-alpha_2 and m_2=alpha_1.
    options = [(x, 1) for x in a]

    def consider(w):
        if min(w) <= 0 or sum(w) != 1:
            return
        mean = (w[0]-w[2], w[1])
        value = dot(w, a)-EPS*(1-dot(mean, mean))
        options.append((value, sum(bool(x) for x in w)))

    for i, j in combinations(range(3), 2):
        u = Fr(1, 2)+(a[i]-a[j])/(4*EPS*(1-dot(POINTS[i], POINTS[j])))
        if 0 < u < 1:
            mean = add(tuple((1-u)*x for x in POINTS[i]), tuple(u*x for x in POINTS[j]))
            value = (1-u)*a[i]+u*a[j]-EPS*(1-dot(mean, mean))
            options.append((value, 2))
    x = (a[2]-a[0])/(4*EPS)
    y = (a[0]+a[2]-2*a[1])/(4*EPS)
    consider(((1-y+x)/2, y, (1-y-x)/2))
    best, size = min(options)
    SUPPORT[size] += 1
    assert 0 <= min(a)-best <= WIDTH
    return best


@lru_cache(maxsize=None)
def entries(v, tau, marks):
    return tuple(dot(add(v, c, -1), add(v, c, -1))-B-tau*m for c, m in zip(POINTS, marks))


def triple_checks():
    tests = raw_failed = word_changes = extrapolations = need_extra = 0
    none = (0, 0, 0)
    for unit in (Fr(1, 2**13), Fr(1, 2**11), Fr(1, 2**9)):
        for y0, y1 in product((-3, -1, 0, 1, 3), repeat=2):
            y = (unit*y0, unit*y1)
            for u, v in product((-4, -1, 0, 1, 4), repeat=2):
                if not (u or v):
                    continue
                d = (unit*u, unit*v)
                x, z = add(y, d, -1), add(y, d)
                assert dot(d, d) < Fr(1, 50)**2
                energy = 2*dot(d, d)
                ax, ay, az = (entries(p, 0, none) for p in (x, y, z))
                smooth0 = reg(ax)+reg(az)-2*reg(ay)
                raw = min(ax)+min(az)-2*min(ay)
                bound = energy-energy/EPS
                assert smooth0 >= bound
                raw_failed += raw < bound
                c = ay.index(min(ay))
                ties = ay.count(min(ay)) > 1 or az.count(min(az)) > 1
                common = c == az.index(min(az)) and not ties
                # Avoid equality at the dyadic thresholds by a common factor.
                # This still gives thresholds spaced by a factor two.
                scales = [Fr(3, 4*2**j) for j in range(1, 16)]
                gy, gz = [tuple(a-min(arr) for a in arr) for arr in (ay, az)]
                agree = common
                for tau in [0]+scales:
                    if tau and (tau in gy or tau in gz):
                        agree = False
                        continue
                    wy = {i for i in range(3) if gy[i] < tau}
                    wz = {i for i in range(3) if gz[i] < tau}
                    agree &= wy == wz
                    if tau and wy == wz and tau not in scales[::5]:
                        continue
                    loss = avg = Fr(0)
                    for marks, weight in MASKS:
                        p, q, r = (entries(a, tau, marks) for a in (x, y, z))
                        dyn = min(p)+min(r)-2*min(q)
                        smooth = reg(p)+reg(r)-2*reg(q)
                        assert smooth >= bound
                        for i in range(3):
                            if q[i] == min(q):
                                assert energy-dyn >= r[i]-min(r) >= 0
                        loss += weight*(energy-dyn)
                        avg += weight*(smooth-dyn)
                        tests += 1
                    # G = S_0 + E(S-F)
                    assert smooth0+avg >= loss-2*energy/EPS
                    if common and tau and wy != wz:
                        cost = sum(abs(gz[i]-tau) for i in wy ^ wz)/12
                        assert loss >= cost > 0
                        word_changes += 1
                if agree:
                    assert ax[c] == min(ax) and raw == energy
                    extrapolations += 1
                elif common and ax[c] != min(ax):
                    need_extra += 1
    print("Masked second differences, changing sets, extrapolations:",
          tests, word_changes, extrapolations)
    print("Active face sizes:", dict(SUPPORT))
    print("Failures without smoothing and without set words:", raw_failed, need_extra)
    assert raw_failed and word_changes and extrapolations and need_extra and set(SUPPORT) == {1, 2, 3}


def gap_tests():
    # One affine score difference between a competitor and the winner.
    # Realize these gaps with centres (-1,0) and (1,0) at -gap/4.
    eta = Fr(1, 2**20)
    thresholds = [Fr(1, 2**j) for j in range(21)]
    agree = changed = sole = no_last = 0
    for j in range(5, 21):
        for i, k in product(range(1, 64, 2), repeat=2):
            a = Fr(i, 2**(j+4))
            b = Fr(k, 2**(j+4))
            if min(a, b) <= eta:
                continue
            assert abs(a-b)/4 < Fr(1, 25)
            steps = [t for t in thresholds if (a < t) != (b < t)]
            if steps:
                changed += 1
                sole += len(steps) == 1 and b > 2*a
                no_last += b > 2*a and max(steps) < Fr(1, 2**16)
            else:
                assert a <= 2*b and b <= 2*a
                assert (2*a-b)/4 >= 0
                agree += 1
    assert min(agree, changed, sole, no_last) > 0
    print("Gap agreements, changes, single separators, need fine levels:",
          agree, changed, sole, no_last)


def auxiliary_tests():
    # Endpoints admitting one auxiliary point. Use integer score units
    # of 1/100, relative to H. The perturbation term 2*||d||^2 is tiny.
    cases = large = no_scale = 0
    for y in range(-600, 1501, 7):
        for z in range(-600, 1501, 5):
            dl = 100+max(0, y)
            dr = 100+max(0, z)
            if 100*abs(y-z) > dl+dr:
                continue
            assert 100*abs(y-z) <= 3*dl
            assert 100*abs(z-y) <= 3*dr
            x = 2*y-z
            if y > 400:
                assert min(x, z) > 200
                large += 1
            if y <= -400:
                assert x+1 <= -300
            cases += 1
            no_scale += abs(y-z) > 3
    assert min(cases, large, no_scale)
    print("Projected scores, far exclusions, failures with constant tolerance:",
          cases, large, no_scale)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    gap_tests()
    auxiliary_tests()
    isolated()
    triple_checks()
    schedule()
