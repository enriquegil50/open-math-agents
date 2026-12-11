"""Cross-check compression against the full period on small examples."""
from math import gcd, prod
from random import Random

from powers import evaluate, period_of, primes_to, spectral_support
from compress import compute, spectrum
from onset import candidates


def cross_check():
    rng = Random(1347)
    primes = primes_to(11)
    count = 0
    cancellations = 0
    for U in (4,8,16,9,27,12,24,36,25,60,72):
        radical = prod(p for p in primes if U % p == 0)
        for W in (3,5,7,9,11,15,25,35,49):
            if gcd(U,W) > 1:
                continue
            for _ in range(8):
                # Permutes every class modulo every divisor of U.
                F = [radical*rng.randrange(U*W//radical) for _ in range(4)]
                F += [1+radical*rng.randrange(U*W//radical),rng.randrange(U*W)]
                T = period_of(F,U*W,primes)
                assert T % U == 0
                V = T//U
                result = spectrum(5,F,U,V,W,primes)
                row = [evaluate(F,i) % (U*W) for i in range(T)]
                degree, _, cancelled = spectral_support(row,primes)
                assert result['cancelled'] == cancelled
                assert result['order'] == 6+degree
                cancellations += bool(cancelled)
                q = 2*U*W
                scale = rng.randrange(1,6)
                start = rng.randrange(1,15)
                test = lambda n: n*scale*(2*(evaluate(F,n)%(U*W))+1) < q
                found = {n for n in candidates(F,U,primes,q,scale,start) if test(n)}
                assert found == {n for n in range(start,q) if test(n)}
                count += 1
    print(count, "full comparisons,", cancellations, "with cancellations")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cross_check()
    for d,order in [(3,7),(5,149),(7,8643),(9,44809),(11,43545611),
                    (13,201180672013),(15,344408079),(17,1883051089920017),
                    (19,2688996956405760019),(21,14983859404800021),
                    (25,3252142342524947845349401)]:
        result = compute(d)
        assert result['order'] == order
        assert result['cancelled'] == ([10] if d == 7 else [])
    print("All tabulated orders verified.")
