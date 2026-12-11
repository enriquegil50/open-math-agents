"""Sharp initial exceptions by an inverse congruence search."""
from fractions import Fraction
from math import isqrt
import numpy as np
from powers import (coefficients, evaluate, bound_data,
                    positive_differences, prime_powers)
from compress import split


def error_bound(d, Q, q, k, first, scale, symmetric=False):
    """Prove -1/(scale*n) < mean - P_d(n) < 0 for n >= first, or a symmetric bound."""
    rows = ([], [])
    for n in range(first, first + d*(k+1)+2):
        a,b = (n-1)**d,n**d
        L,l,H,h = bound_data(a+b+1, b-a, k)
        y = evaluate(Q,n)
        rows[0].append(scale*n*(q*L-y*l)+q*l)
        rows[1].append(scale*n*(y*h-q*H)+(q*h if symmetric else 0))
    return all(positive_differences(row) for row in rows)


def floor_value(d,n,k):
    a,b = (n-1)**d,n**d
    L,l,H,h = bound_data(a+b+1,b-a,k)
    if L//l == H//h:
        return L//l
    parts = 1
    while True:
        lo = hi = Fraction(0)
        x = a
        while x < b:
            y = min(b, x+max(1,(x+1)//parts))
            L,l,H,h = bound_data(x+y+1,y-x,k)
            lo += Fraction((y-x)*h,H)
            hi += Fraction((y-x)*l,L)
            x = y
        if (b-a)//lo == (b-a)//hi:
            return (b-a)//lo
        parts *= 2


def tables(F,U,primes):
    data = []
    for p,t in prime_powers(U,primes).items():
        m = p**t
        assert m*m < 2**63 and m < 2**25
        x = np.arange(m,dtype=np.int64)
        y = np.zeros_like(x)
        for c in F:
            y = (y*x+c%m)%m
        inv = np.full(m,-1,dtype=np.int64)
        inv[y] = x
        assert int(inv.min()) >= 0
        # CRT terms reduced first so the final addition does not overflow.
        w = U//m
        unit = pow(w,-1,m)
        data.append((m,(y*unit%m)*w,(inv*unit%m)*w))
    assert 2*U*len(data) < 2**63
    return data


def candidates(F,U,primes,q,scale,start):
    """Cover n*r <= floor((q-1)/scale) by direct and inverse scans."""
    data = tables(F,U,primes)
    budget = (q-1)//scale
    cut = max(start,isqrt(budget//2)+1)
    assert max(budget,cut) < 2**63
    def scan(lo,hi,side):
        for i in range(lo,hi,1<<18):
            x = np.arange(i,min(hi,i+(1<<18)),dtype=np.int64)
            y = sum(pair[side][x % pair[0]] for pair in data) % U
            yield x,y
    for ns,ys in scan(start,cut,1):
        for n in ns[2*ys+1 <= budget//ns]:
            yield int(n)
    # r = 2*y+1 with y exactly F(n) mod (q/2). Invert modulo U.
    for ys,xs in scan(0,(budget//cut+1)//2,2):
        limit = budget//(2*ys+1)
        for j in np.flatnonzero(xs <= limit):
            x = int(xs[j])
            first = x + ((cut-x+U-1)//U)*U
            yield from range(first,int(limit[j])+1,U)


def check(d,scale,start):
    Q,q = coefficients(d)
    k = d+5
    F,U,V,W,primes = split(d)
    small = 500
    assert start >= small
    assert error_bound(d,Q,q,k+10,small,1,symmetric=True)
    assert error_bound(d,Q,q,k,start,scale)
    changes = {}
    tested = 0

    def inspect(n):
        nonlocal tested
        tested += 1
        delta = floor_value(d,n,k)-evaluate(Q,n)//q
        if delta:
            changes[n] = delta

    for n in range(1,start):
        r = evaluate(Q,n) % q
        if n < small or n*min(r,q-r) < q:
            inspect(n)
    for n in candidates(F,U,primes,q,scale,start):
        if scale*n*(evaluate(Q,n)%q) < q:
            inspect(n)
    print(d,'checked',tested,'corrections',dict(sorted(changes.items())),
          'start for full spectrum',U*V+d+1+max(changes),flush=True)
    return changes


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in [(11,1100,10000),(13,1600,30000),(15,2250,30000),
                 (17,3000,100000),(19,3800,100000),(21,4800,200000)]:
        check(*args)
