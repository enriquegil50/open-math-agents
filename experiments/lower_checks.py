"""Exact finite checks for the decreasing-cap density-increment argument.

All convolutions in this test use ordinary sums. Probability vectors sum to one.
The normalization factor n for squared norms cancels from each comparison.
"""

from collections import defaultdict
from fractions import Fraction as Fr
from itertools import product, combinations
from math import isqrt, prod


def conv(a, b):
    n = len(a)
    return tuple(sum(a[i]*b[(j-i) % n] for i in range(n)) for j in range(n))


def rev(a):
    return a[:1]+a[:0:-1]


def corr(a, b):
    return conv(a, rev(b))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def indicator(n, s):
    return tuple(int(i in s) for i in range(n))


def bernoulli_test():
    """Enumerate independent thinning of two copies of the SAME set."""
    n, beta, cap = 5, Fr(4, 5), 3
    # Values of f in the normalized-average convention, not probabilities.
    f = (3, 0, 1, 1, 0)
    assert sum(f) == n and beta*max(f) <= cap
    phi = tuple(beta*v/n for v in corr(f, f))
    domain = range(4)
    full = (1 << len(domain))-1
    step = defaultdict(Fr)
    for t in range(n):
        ps = [beta*f[(x+t) % n]/cap for x in domain]
        law = {mask: prod(p if mask >> x & 1 else 1-p for x, p in enumerate(ps))
               for mask in range(full+1)}
        assert sum(law.values()) == 1
        for (u, a), (v, b) in product(law.items(), repeat=2):
            if a*b:
                step[u, v] += a*b/n
    # A shared coin would give the one-point, not two-point, diagonal.
    assert beta/cap != beta*phi[0]/cap**2
    state = {(full, full): Fr(1)}
    for q in range(1, 9):
        nxt = defaultdict(Fr)
        for ((u, v), a), ((s, t), b) in product(state.items(), step.items()):
            nxt[u & s, v & t] += a*b
        state = nxt
        assert sum(state.values()) == 1
        expected = sum(p*u.bit_count() for (u, v), p in state.items())/len(domain)
        assert expected == (beta/cap)**q
        joint = sum(p*u.bit_count()*v.bit_count()
                    for (u, v), p in state.items())/len(domain)**2
        moment = sum(phi[x-y]**q for x, y in product(domain, repeat=2))/len(domain)**2
        assert joint == (beta/cap**2)**q*moment
        for x, y in product(domain, repeat=2):
            pxy = sum(p for (u, v), p in state.items()
                      if (u >> x & 1) and (v >> y & 1))
            assert pxy == (beta*phi[x-y]/cap**2)**q
        if moment >= 1:
            for j in range(2):
                tiny = sum(p*u.bit_count()*v.bit_count()
                           for (u, v), p in state.items()
                           if (u, v)[j].bit_count()*4*cap**q < len(domain))
                assert tiny/len(domain)**2 <= joint/4
    print("Two-sided thinning: 8 exact laws, 128 joint probabilities, shared-coin control.")


def moment_test():
    """Check all translates of one difference weight and a wrong-weight control."""
    n = 5
    nu = corr(indicator(n, (0, 1, 3)), indicator(n, (0, 1, 3)))
    cases = failures = 0
    for g in product(range(-1, 2), repeat=n):
        a, b = conv(g, g), corr(g, g)
        for r in range(1, 9):
            c = dot(nu, tuple(x**r for x in b))
            assert c >= 0
            powers = tuple(x**r for x in a)
            for t in range(n):
                assert abs(dot(nu, powers[t:]+powers[:t])) <= c
                cases += 1
            if r % 2 == 0 and max(powers) > b[1]**r:
                failures += 1
    assert failures
    print(f"Moment transfer: {cases} translates and powers. Wrong-weight failures: {failures}.")


def reset_test():
    """Check the precise multiplier identity, then remove each smoothing."""
    n = 5
    sets = [indicator(n, s) for r in range(1, n+1)
            for s in combinations(range(n), r)]
    pairs = list(combinations(sets, 2))
    cases = strict = 0
    # Use non-symmetric prior smoothing to check the reflection in the formula.
    prior, x = indicator(n, [0, 2, 3]), indicator(n, [0, 1])
    xu = conv(x, x)
    psi = corr(xu, xu)
    for a in sets:
        f = conv(a, prior)
        phi = corr(f, f)
        for t in sets[1::6]:
            new = conv(f, t)
            m = max(conv(a, t))*sum(prior)
            assert max(new) <= m
            strict += max(new) < m
            kernel = conv(conv(corr(t, t), psi), phi)
            vec = {w: conv(new, w) for w in sets}
            smooth = {w: conv(xu, vec[w]) for w in sets}
            energy = {w: Fr(dot(vec[w], vec[w]), sum(w)**2) for w in sets}
            for w, v in pairs:
                raw = conv(kernel, corr(w, v))[0]
                assert raw == dot(smooth[w], smooth[v])
                cross = Fr(raw, sum(xu)**2*sum(w)*sum(v))
                best = max(energy[w], energy[v])
                assert cross <= best <= max(new)*sum(new)
                cases += 1
    assert strict
    print(f"Cap reset: {cases} pair identities. Strict contractions: {strict}.")


def late_expansion():
    """For all pairs of nonempty subsets of Z/5, test the copying inequality.

    Enumerate nonempty subsets supporting a uniform f. Take U=W2, so the
    energy b is exact, and define P_s using 0.9 b, as in the late procedure.
    Fractions with denominator at most 5 are above e^-1 precisely when
    they are >= 2/5, and above e^-2 precisely when positive.
    """
    n = 5
    sets = [tuple(s) for i in range(1, n+1)
            for s in combinations(range(n), i)]
    checks = decreases = 0
    for A, U in product(sets, repeat=2):
        f = indicator(n, A)
        phi = corr(f, f)

        def mean(S, T):
            return Fr(sum(phi[i-j] for i in S for j in T), len(S)*len(T))

        b = mean(U, U)
        m = [sum(10*phi[x-y] >= 9*b for y in U) for x in range(n)]
        for threshold in (Fr(2, 5), Fr(1, 5)):
            P = [x for x in range(n) if m[x] >= len(U)*threshold]
            if not P:
                continue
            cross, self_p = mean(P, U), mean(P, P)
            assert cross >= Fr(9, 10)*b*threshold
            assert self_p*b >= cross**2
            assert self_p >= Fr(81, 800)*threshold**2*b
            checks += 1
            decreases += self_p < b
    assert decreases
    print(f"Copying an expanded side: {checks} instances, {decreases} decreases.")


def audit_stages(paired=False, levels=False, entropy=False):
    """Exact ceilings and bounds for the cap schedules.

    L is integral. Determine the stopping index by bracketing log L
    with rational bounds for log 2, using the bit length as well.
    """
    B, c0, c1 = 2000, 1000, 10**7
    m0 = 10**16*c1
    count, possible_late, starts = 0, 0, 0
    for t in (160, 192, 256, 320, 384, 512, 640, 800, 1024, 1536, 2048):
        for L in (2**t, 2**t+1, 3*2**(t-1)-1, 2**(t+1)-1):
            lo = Fr(693*t, 1000)
            hi = Fr(694*(t+1), 1000)
            k = (2*L-1).bit_length()
            J = k
            if entropy:
                while (2**(k-J+1))**5 < L**2:
                    J -= 1
                end = 2**(k-J)
                assert end**5 < L**2 <= (2*end)**5
                hi = 2*end
            elif paired or levels:
                # Compare powers of H_* to dyadic powers. In these schedules
                # only take powers of two for a tight rational log bracket.
                if L != 2**t:
                    continue
                a = Fr(693147180559945309, 10**18)*t
                b = Fr(693147180559945310, 10**18)*t
                num, den = (6, 17) if levels else (3, 13)
                minimum = L**num*a**(4*den)
                maximum = L**num*b**(4*den)
                while (2**(k-J+1))**den < minimum:
                    J -= 1
                end = 2**(k-J)
                assert end**den < minimum <= maximum <= (2*end)**den
                hi = 2*end
            else:
                while 4*2**(k-J+1) < lo:
                    J -= 1
                end = 2**(k-J)
                assert hi <= 8*end and 4*end < lo
            cumulative = c0*L**2
            expansions, losses = 0, Fr(0)
            for j in range(J):
                lam = 2**(k-j)
                a = 1+min(j, J-j)
                q = isqrt((L**2-1)//(a**4*lam))+1
                assert (q-1)**2*a**4*lam < L**2 <= q*q*a**4*lam
                zeta = Fr(1, 10**6*a*a)
                H = 100/zeta
                v = Fr(m0*a**4*L*L, q)
                assert H <= q*zeta
                assert v >= max(80*lam*q, 30000*lam)
                early_sum = 4*c1*L*L/v
                assert (2*H+20)*early_sum/q <= zeta/2
                early_phases = B*q+1
                cumulative += 20*lam*q*early_phases
                late_sum = 4*(cumulative+1002*lam**2)/v
                assert v/2 - 5010*lam >= v/4 and late_sum <= q
                cumulative += 1002*(lam**2+lam)
                assert cumulative <= c1*L*L
                expansions += early_phases*early_sum+late_sum
                # Discard fixed constants in the comparison to L^3*lam/sqrt(cutoff).
                assert a**24*L**2*hi <= 10**36*lam**2*q**2
                losses += zeta
                count += 1
                possible_late += B*q <= lam
            assert expansions < L**12-1 and losses < Fr(4, 10**6)
            starts += 1
    tag = ("entropy" if entropy else "levels" if levels else
           "paired" if paired else "original")
    print(f"Budgets ({tag}): {count} stages for {starts} initial parameters, "
          f"{possible_late} with cap allowing the late procedure.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    bernoulli_test()
    moment_test()
    reset_test()
    late_expansion()
    audit_stages()
    audit_stages(paired=True)
    audit_stages(levels=True)
    audit_stages(entropy=True)
