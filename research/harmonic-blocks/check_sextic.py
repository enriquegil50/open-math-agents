"""An independent certificate for the sixth-power case. Python standard library only."""
from math import comb
from fractions import Fraction


def Q(n):
    return 840*n**6 - 2520*n**5 + 3780*n**4 - 3360*n**3 + 1722*n**2 - 462*n + 461


def value(n):
    return Q(n)//840 + int(1 <= n <= 3)


def margins(n):
    a, b = (n-1)**6, n**6
    d, c = b-a, b+a+1
    t = c*c - (d-1)**2
    # Symmetric moments multiplied by 315. Check by the width-two difference below.
    v0, v2, v4, v6, v8 = moments(d)
    top = v0*c**6 + v2*c**4 + v4*c*c + v6
    return (840*315*c**7*t - 2*(Q(n)-41)*(t*top+v8),
            2*(Q(n)+127)*(c*c*top+v8) - 840*315*c**9)


def moments(d):
    return (315, 105*(d*d-1), 21*(d*d-1)*(3*d*d-7),
            15*(d*d-1)*(3*d**4-18*d*d+31),
            35*d**8-420*d**6+2058*d**4-4340*d*d+2667)


def check_margins():
    assert moments(1) == (315, 0, 0, 0, 0)
    # Each difference is polynomial of degree at most nine.
    for d in range(10):
        for i, term in enumerate(moments(d)):
            assert (d+2)*moments(d+2)[i] - d*term == 630*(d+1)**(2*i)
    # Each cleared margin is a polynomial of degree at most 54. Its Newton
    # coefficients at 14 prove positivity on the entire nonnegative integer ray.
    for row in zip(*(margins(n) for n in range(14, 14+55))):
        assert row[0] > 0
        while row:
            assert row[0] >= 0
            row = [b-a for a,b in zip(row, row[1:])]


def check_prefix():
    scale = 1 << 80
    for n in range(1, 14):
        a, b = (n-1)**6, n**6
        s = sum(scale//i for i in range(a+1, b+1))
        count = b-a
        if n == 1:
            assert s == scale and value(n) == 1
        else:
            assert (scale*count)//(s+count) == (scale*count)//s == value(n)


def gcd_degree(a, b):
    a, b = list(map(Fraction, a)), list(map(Fraction, b))
    while b:
        while len(a) >= len(b):
            factor = a[-1]/b[-1]
            for j in range(1, len(b)+1):
                a[-j] -= factor*b[-j]
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a)-1


def check_recurrence():
    # Q mod 840 has period 840 automatically. Test the smaller period and its divisors.
    assert all((Q(i+20)-Q(i)) % 840 == 0 for i in range(840))
    r = [Q(i)%840 for i in range(20)]
    assert min(r) == 41 and max(r) == 713
    assert all(r[j:]+r[:j] != r for j in range(1,20))
    assert all(r[i]-r[i+5]+r[i+10]-r[i+15] == 0 for i in range(5))
    # (1-x)^6 times (1-x^5+x^10-x^15) annihilates the tail.
    den = [0]*22
    for j in range(4):
        for i in range(7):
            den[i+5*j] += (-1)**(i+j)*comb(6,i)
    num = [sum(den[j]*value(i-j) for j in range(min(i,21)+1)) for i in range(25)]
    assert num[-1] == -1
    assert gcd_degree(num,den) == 0
    print("Numerator, lowest degree first:", num)
    print("Denominator, lowest degree first:", den)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_prefix()
    check_margins()
    check_recurrence()
    print("Verified: exceptions 1, 2, 3. Least period 20. Minimal order 21 from n=25.")
