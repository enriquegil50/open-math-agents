"""Integer certificates for the range and multiplicity of OEIS A377027."""
from math import isqrt


def terms(n):
    a = [0,1]
    counts = [0]*(n+1)
    resets = distinct = 0
    for t in range(1,n+1):
        x = a[t]
        counts[x] += 1
        k = counts[x]
        if k == 1:
            distinct += 1
            y = a[x]
        elif k*x <= t:
            y = k*x
        else:
            resets += 1
            y = 1
        a.append(y)
    return a,counts,distinct,resets


def cuts(n):
    ts = [0,1,2,3,5,10,16]
    while ts[-1] < n.bit_length():
        t = ts[-1]
        ts.append(min(n.bit_length(), t+(1 << (t//2))))
    return ts[:next(i for i,t in enumerate(ts) if t >= n.bit_length())+1]


def range_bound(n):
    ts = cuts(n)
    cost = sum((j-i-1)*(n >> i) for i,j in zip(ts,ts[1:]))
    bands = len(ts)-1
    return (n-(bands-1)-cost+2*bands-1)//(2*bands)


def test_prefix(n):
    a,counts,D,R = terms(n)
    assert a[1:15] == [1,1,2,1,3,2,4,1,4,8,1,5,3,6]
    assert D == sum(c > 0 for c in counts)
    assert R <= D
    ts = cuts(n)
    height = [0]*(n+1)
    spent = total = 0
    for i,j in zip(ts,ts[1:]):
        upper = n >> i
        exact = 0
        for x in range((n >> j)+1,upper+1):
            B = upper//x-1
            height[x] = len(ts)-2-ts.index(i)
            exact += B
            spent += min(B,max(counts[x]-1,0))
        assert exact <= (j-i-1)*upper
        total += exact
    assert n+height[1] <= height[a[n+1]]+(len(ts)-1)*(D+R)+spent
    assert spent <= total and D >= range_bound(n)
    print('prefix',n,'distinct',D,'resets',R,'lower bound',range_bound(n))


def primes(k):
    sieve = bytearray([1])*(k+1)
    for p in range(2,isqrt(k)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((k-p*p)//p+1)
    for p in range(2,k+1):
        if sieve[p]:
            yield p


def rankin(e,k,u,v):
    """Prove a rank > k occurs by 2**e via a rounded-up Euler product."""
    assert 0 < u < v and e%v == 0
    n = 1 << e
    scale = 1 << 64
    total = scale
    # y/scale bounds p**(-u/v) from above. The float only seeds a
    # guess. The exact integer inequality below proves every bound.
    target = scale**v
    for p in primes(k):
        y = int(scale*p**(-u/v))+1
        power = p**u
        while y**v*power < target:
            y += 1
        assert 0 < y < scale and y**v*power >= target
        total = (scale*total+scale-y-1)//(scale-y)
    upper = ((1 << (e//v*u))*total)//scale
    lower = range_bound(n)
    print('e',e,'K',k,'smooth upper',upper,'distinct lower',lower,flush=True)
    assert upper < lower


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for n in (64,1000,10000,100000,1000000):
        test_prefix(n)
    for row in [(40,300,3,5),(70,10000,7,10),(130,1000000,4,5),(150,10000000,4,5)]:
        rankin(*row)
