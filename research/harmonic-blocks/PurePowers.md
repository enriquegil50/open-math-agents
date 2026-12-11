# Harmonic blocks between pure powers

For integers $d\ge2$ and $n\ge1$, let $a_d(n)$ be the floor of the harmonic mean of the integers from $(n-1)^d+1$ to $n^d$. Use $a_d(0)=0$ for generating functions. These are instances of the polynomial-block question from [Kimberling, A227012](https://oeis.org/A227012). The starting points are [the general recurrence discussion](https://github.com/lefttosolve2/open-math-agents/issues/184523) and [the sixth-power proof](README.md).

Three results follow.

* The polynomial part of the mean **never takes an integer value** at an integer. A prime-by-prime formula below gives explicit factors of every reduced denominator.
* For every odd $d\ge3$, the least period of the rounding correction is divisible by $2^{d-1}$ with odd quotient. The shortest eventual homogeneous recurrence with constant rational coefficients has order at least $d+2^{d-1}$.
* For $2\le d\le12$ the following table gives the exact orders and sharp starting indices. In the correction column, $j:v$ means add $v$ at index $j$ only. The polynomial formula with these corrections is valid at **every** positive index.

| Power | Least period | Minimal order | First sustained index | Corrections | Moment order | Certified tail from |
|---:|---:|---:|---:|---|---:|---:|
| 2 | 1 | 3 | 5 | 1:1 | 6 | 2 |
| 3 | 4 | 7 | 10 | 1:1, 2:1 | 6 | 3 |
| 4 | 3 | 7 | 10 | 1:1, 2:1 | 8 | 4 |
| 5 | 144 | 149 | 152 | 1:1, 2:1 | 8 | 19 |
| 6 | 20 | 21 | 25 | 1:1, 2:1, 3:1 | 10 | 9 |
| 7 | 8,640 | 8,643 | 8,647 | 1:1, 2:2, 3:1 | 10 | 173 |
| 8 | 945 | 953 | 966 | 1:1, 2:3, 12:1 | 12 | 38 |
| 9 | 44,800 | 44,809 | 44,814 | 1:1, 2:5, 4:1 | 12 | 541 |
| 10 | 9,072 | 8,515 | 8,520 | 1:1, 2:9, 3:1, 4:1 | 14 | 152 |
| 11 | 43,545,600 | 43,545,611 | 43,545,631 | 1:1, 2:16, 3:1, 4:1, 5:1, 19:1 | 14 | 67,570 |
| 12 | 1,925 | 1,937 | 1,945 | 1:1, 2:26, 3:2, 4:1, 5:1, 7:1 | 16 | 349 |

The last column reports the starting point of one uniform certificate. The finite prefix is checked separately. For example, at $d=11$ the last exception is 19 even though the uniform certificate begins at 67,570.

## The polynomial

Define the power series and its polynomial truncation by

$$F_d(t)=\frac{1-(1-t)^d}{-d\log(1-t)}=\sum_{j\ge0}f_{d,j}t^j,\qquad P_d(n)=\frac12+\sum_{j=0}^d f_{d,j} n^{d-j}.$$

The model for the table is $\lfloor P_d(n)\rfloor$. One can compute $f_{d,j}$ recursively by multiplying $F_d$ by $\sum_{i\ge0}t^i/(i+1)$, giving coefficients $(-1)^j\binom d{j+1}/d$ on the right.

To justify the approximation, put $A=(n-1)^d$, $B=n^d$, $D=B-A$ and $L=\log(B/A)$. Integrating $1/x$ on each unit interval with the trapezoidal rule gives

$$\sum_{j=A+1}^B\frac1j=L-\frac{D}{2AB}+O(D/A^3).$$

The formula is used as $n\to\infty$. Since $D/L$ lies between $A$ and $B$, taking the reciprocal and multiplying by $D$ gives $D/L+(D/L)^2/(2AB)+O(1/A)$. The second term is $1/2+O(1/n)$ and the first is $n^d F_d(1/n)$. Thus the mean equals $P_d(n)+O(1/n)$.

## A denominator theorem

Fix a prime $p$ with $p-1\mid d$. Write $d=p^e m$, $p\nmid m$, and $h=m/(p-1)$. For every integer $n$,

$$v_p(P_d(n)-1/2)=-h.$$

In fact the constant coefficient of $P_d-1/2$ has valuation $-h$ and all other coefficients have strictly larger valuation. This proves $v_p(P_d(n))=-h$ too, except possibly when $p=2$ and $m=1$. For odd $d\ge3$ take $p=2$. For even $d$ take $p=3$. This proves the claimed absence of integer values for all $d\ge2$.

### Proof

Put $C(t)=t/(-\log(1-t))$. Its inverse has coefficients $1/(j+1)$. For $j>0$, $(p-1)v_p(j+1)\le j$, with equality only at $j=p-1$. Indeed $j+1\ge p^a$ for $a=v_p(j+1)$ and $p^a\ge1+a(p-1)$, strictly for $a>1$. Expand $C$ geometrically in $1-C^{-1}$. Its coefficient of index $j$ has valuation at least $-j/(p-1)$. At $j=l(p-1)$ the unique lowest-valuation contribution uses $l$ copies of the part $p-1$, giving $(-1/p)^l$.

The factor $[1-(1-t)^m]/(mt)$ is a polynomial with $p$-integral coefficients and constant term one. Multiplying it by $C$ preserves the bound and each equality at multiples of $p-1$. This gives the assertion for the coefficients of $F_m$.

Finally set $s=p^e$, $W=1-(1-t)^s$. Then $F_d(t)=F_m(W)$. The polynomial $W$ has zero constant term, leading coefficient a unit, and every lower coefficient divisible by $p$, since $W\equiv t^s\pmod p$. For degrees at most $sm$ the terms indexed by $l<m$ have valuation strictly above $-h$. The term $l=m$ attains $-h$ only at degree $sm$. For $l>m$, each product from $W^l$ of degree at most $sm$ must use at least $l-m+1$ lower coefficients. Otherwise at least $m$ top coefficients and at least one additional positive degree would occur. Its valuation, including $f_{m,l}$, is at least

$$-l/(p-1)+(l-m+1)>-h.$$

This proves the coefficient assertion and the theorem. Since a common denominator $q$ of $P_d$ exists, every integer evaluation is at distance at least $1/q$ from the nearest integer. The $O(1/n)$ approximation now suffices to determine the floor on a tail.

## An exponential lower bound for odd exponents

Take $q$ to be the least common denominator of the coefficients and $Q=qP_d$. For odd $d\ge3$, the coefficient argument for $p=2$ gives $v_2(f_{d,j})=-j$ for all $0\le j\le d$. Thus $q=2^d b$ for odd $b$, and

$$Q(x)=c+2(2a+1)x+4H(x),\qquad H\in\mathbb Z[x].$$

Write $r_n=Q(n)\bmod q$. The difference $Q(x+s)-Q(x)$ is $2s$ times an odd integer. Consequently every period is divisible by $2^{d-1}$ and $q/2$ is a period. The least period is $T=2^{d-1}m$ with $m$ odd.

Let $1\le j\le d-1$, $r=2^{j-1}$, $e=d-1-j$. Fold the residue polynomial modulo $x^{2r}-1$ by summing coefficients in the same class. The difference between its two opposite columns at offsets $x+r$ and $x$ is congruent modulo $q$ to

$$2r\left[m2^e(2a+1)+2\sum_{i=0}^{m2^e-1}K(x+2ri)\right],\qquad K(y)=\frac{H(y+r)-H(y)}r\in\mathbb Z[y].$$

The sum is divisible by $2^e$. Induct on $e$, splitting the doubled sum into two equal halves. Corresponding arguments differ by $2rm2^e$, so the new sum differs from twice the old sum by a multiple of $2^{e+1}$. Hence the displayed difference has valuation exactly $d-1$ and cannot vanish modulo $q$. The folded polynomial is not divisible by $x^r+1=\Phi_{2^j}(x)$. Every dyadic order therefore survives. Together with the pole of order $d+1$ at 1, the minimal order is at least

$$d+1+\sum_{j=1}^{d-1}\varphi(2^j)=d+2^{d-1}.$$

[Dyadic.lean](Dyadic.lean) checks the period divisibility, upper period and opposite-column obstruction for the displayed integer-polynomial model. The series valuation argument and its generating-function consequences are proved above.

## Exact computation and reproducibility

Run these commands in the directory containing the files. The two large-spectrum runs use NumPy and should be run sequentially. The remaining Python checks use the standard library.

```sh
lean Dyadic.lean
python3 powers.py 2 3 4 5 6 7 8 9 10 12
python3 powers.py 11
python3 check_eleven.py
python3 powers.py --period-only 13 14 15 16 17 18 19 20
```

[The main algorithm](powers.py) outputs all coefficients of $Q$ in descending order, $q$, the least period, corrections and cancelled cyclotomic orders. The initial candidate period is $q$. A proposed shift $s$ works if the degree-at-most-$(d-1)$ polynomial $Q(n+s)-Q(n)$ vanishes modulo $q$ at $0,\ldots,d-1$. The Newton expansion in integral binomial coefficients proves sufficiency. Remove each possible prime factor in turn. Only primes up to $d+1$ can enter $q$ by the coefficient recursion.

For every divisor $s>1$ of $T$, reduce $R=\sum_{i=0}^{T-1}r_i x^i$ modulo $x^s-1$, multiply by $\prod_{p\mid s}(1-x^{s/p})$ over distinct primes, and reduce again. The product vanishes on exactly the imprimitive $s$th roots among the $s$th roots of unity. The output is zero precisely when $\Phi_s$ divides $R$. If $C$ is the set of cancelled orders, the reduced denominator is

$$D_*(x)=\frac{(1-x)^d(1-x^T)}{\prod_{s\in C}\Phi_s(x)}.$$

The nonempty cancellation sets are $\{2,10\}$ for $d=6$, $\{10\}$ for $d=7$, and $\{2,6,14,18,42,54,126,162,378,1134\}$ for $d=10$. The pole at 1 has order $d+1$ because the polynomial has degree $d$. The base generating function is proper. If $h$ is the last nonzero correction, multiplying the corrected series by $D_*$ gives a numerator of degree exactly $h+\deg D_*$. This proves the sharp onset.

For the floors, use the [symmetric moment bounds](General.md) at the even order $k$ in the table. The margins after clearing denominators have degree at most $d(k+1)$. The program checks all their Newton coefficients at the listed cutoff for nonnegativity and both constant coefficients for strict positivity. For the finite prefix it subdivides blocks until the reciprocal-sum bounds force a single floor.

### Independent check at degree 11

[check_eleven.py](check_eleven.py) builds the 43,545,600 residues by iterated cumulative addition of forward differences. For each of the 395 nontrivial divisors $s$ of the period it finds a nonzero trace against primitive roots using

$$\sum_i r_i\sum_{j\mid\gcd(s,i-h)}j\mu(s/j).$$

This is the sum of $R(\zeta)\zeta^{-h}$ over primitive $s$th roots by Möbius inversion. A nonzero value certifies survival. The integer arrays fit in signed 64 bits, with each cumulative sum bounded by $qT$ and the main verifier's cyclic differences bounded by $16qT$.

The independent floor calculation expands about the upper endpoint $B$. For $0\le j<D$, use the first 18 terms of $1/(B-j)$ with remainder $j^{18}/(B^{18}(B-j))$. Bounding the last denominator between $A+1$ and $B$ gives rational certificates by the same Newton argument from 68,000 onward. Before that index, geometrically subdivided blocks suffice. Both methods return exactly the corrections in the table.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
