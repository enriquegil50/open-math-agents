"""Degree 25 initial exceptions. Compile scan25.cpp before running.

g++ -std=c++17 -O3 -fopenmp -o scan25 scan25.cpp
OMP_NUM_THREADS=4 python3 onset25.py
"""
from pathlib import Path
import subprocess
from math import isqrt
from compress import split
from onset import coefficients, evaluate, error_bound, floor_value


def inverse(F,U):
    D = [(25-i)*c for i,c in enumerate(F[:-1])]
    rad = 2*3*7*13
    seeds = {evaluate(F,x) % rad:x for x in range(rad)}
    assert len(seeds) == rad and rad**24 % U == 0

    def lift(y):
        x = seeds[y%rad]
        for _ in range(5):
            x = (x-(evaluate(F,x)-y)*pow(evaluate(D,x),-1,U)) % U
        assert (evaluate(F,x)-y) % U == 0
        return x
    return lift


def scan(F,U):
    command = Path(__file__).resolve().with_name("scan25")
    data = ' '.join(str(c%U) for c in F)+'\n'
    return subprocess.run([str(command)], input=data, capture_output=True,
                          text=True, check=True).stdout.splitlines()


def check(scanner=scan):
    F,U,V,W,_ = split(25)
    Q,q = coefficients(25)
    assert U == 3617877162788388864 and V == W == 898909
    scale, start = 7000, 300000
    k = 34
    budget = (q-1)//scale
    cut = isqrt(budget//2)+1
    assert cut == 21554390811 and q % scale != 0
    assert error_bound(25,Q,q,46,500,1,symmetric=True)
    assert error_bound(25,Q,q,k,start,scale)
    changes = {}
    tested = set()

    def inspect(n):
        if n in tested:
            return
        tested.add(n)
        delta = floor_value(25,n,k) - evaluate(Q,n)//q
        if delta:
            changes[n] = delta

    for n in range(1,start):
        r = evaluate(Q,n) % q
        if n < 500 or n*min(r,q-r) < q:
            inspect(n)
    lift = inverse(F,U)
    entries = scanner(F,U)
    assert entries[-1] == 'complete'
    for line in entries[:-1]:
        kind, val = line.split()
        i = int(val)
        if kind == 'D':
            assert start <= i < cut
            if i*(evaluate(Q,i)%q) <= budget:
                inspect(i)
        else:
            assert kind == 'I' and 0 <= i < (budget//cut+1)//2
            x = lift(i)
            first = x + ((cut-x+U-1)//U)*U
            for n in range(first,budget//(2*i+1)+1,U):
                if n*(evaluate(Q,n)%q) <= budget:
                    inspect(n)
    print("tested",len(tested),"corrections",dict(sorted(changes.items())),
          "start for full spectrum",U*V+26+max(changes))
    return changes


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
