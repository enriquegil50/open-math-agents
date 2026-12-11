# Recovering a recurrence of order 3,252,142,342,524,947,845,349,401

Take the harmonic mean of the integers from $(n-1)^d+1$ to $n^d$ and round down. For $d=25$ the shortest eventual homogeneous recurrence over the rationals has the order in the title. The argument below replaces the full residue table by a word of length **898,909**. For $d=13$ the word has length **11** and there is a short proof by hand.

This extends [the polynomial and denominator theorem](PurePowers.md). The results concern the pure-power instances of [A227012](https://oeis.org/A227012) discussed in [LeftToSolve #184523](https://github.com/lefttosolve2/open-math-agents/issues/184523). All exponents in the following table have full cyclotomic support, so the minimal denominator is $(1-x)^d(1-x^T)$ and the order is $T+d$. Full support does not hold automatically, as the cancellation at order 10 for $d=7$ illustrates.

| Power | Least period $T$ | Reduced word length $V$ | Minimal order | First sustained index |
|---:|---:|---:|---:|---:|
| 13 | 201,180,672,000 | 11 | 201,180,672,013 | 201,180,672,050 |
| 15 | 344,408,064 | 21,021 | 344,408,079 | 344,408,085 |
| 17 | 1,883,051,089,920,000 | 7,007 | 1,883,051,089,920,017 | 1,883,051,089,920,031 |
| 19 | 2,688,996,956,405,760,000 | 1,519,375 | 2,688,996,956,405,760,019 | 2,688,996,956,405,760,026 |
| 21 | 14,983,859,404,800,000 | 2,223 | 14,983,859,404,800,021 | 14,983,859,404,800,048 |
| 25 | 3,252,142,342,524,947,845,349,376 | 898,909 | 3,252,142,342,524,947,845,349,401 | 3,252,142,342,524,947,845,349,442 |

## A lower bound valid for every odd power

For odd $d\ge3$ put

$$U_0=2^{d-1}\prod_{\substack{p\text{ odd prime},\ p-1\mid d-1\\ p\nmid d}}p^{(d-1)/(p-1)}.$$

Then $U_0$ divides $T$ with coprime quotient and the minimal order is at least **$d+U_0$**. For example, when $3\nmid d$ this already gives $d+2^{d-1}3^{(d-1)/2}$. The proof uses the interaction of all these primes. Merely knowing the period does not give this lower bound.

Write the polynomial part as $P=Q/q$ in lowest common denominator. The dyadic argument in [PurePowers](PurePowers.md) gives $Q=1+2F$ with $F$ an integer polynomial, and $v_2(q)=d$. Put $N=q/2$. Thus the original rounding residue is $1+2(F(n)\bmod N)$.

For each prime power $p^t$ in $U_0$, $p^t$ is the full $p$-part of $N$, and $F$ is affine with invertible slope modulo $p$ **as a polynomial**. For 2 this is the earlier dyadic calculation. For odd $p$ use the coefficient bound proved there for $p\nmid d$,

$$v_p(f_{d,j})\ge -j/(p-1),$$

with equality at multiples of $p-1$. At $j=d-1$ this gives exactly $-t$. Every earlier index has valuation strictly higher, and at $j=d$ integrality of the valuation gives at least $-t$. This proves both assertions. In particular $F(x)-F(y)$ is $(x-y)$ times a unit at $p$ and $F$ preserves and reflects every congruence modulo a divisor of $U_0$.

## Removing the permutation factors

More generally, take any $U\mid N$ with $W=N/U$ coprime to $U$, such that $F$ permutes the residues modulo each divisor of $U$. The preceding argument permits $U=U_0$. The program can take a larger $U$ by checking bijectivity modulo $p$ and, for higher powers, that the derivative never vanishes modulo $p$. Indeed each lift from $x$ to $x+jp^i$ changes the value by $jp^iF'(x)$ modulo $p^{i+1}$ for $i\ge1$.

The sequence modulo $U$ has least period $U$. Let $V$ be the least period modulo $W$, so $V\mid W$ and $T=UV$. Set

$$h_v=F(v)\bmod W,\qquad 0\le v<V.$$

Index one period by $u=n\bmod U$, $v=n\bmod V$. Choose $c$ with $cW\equiv1\pmod U$. The Chinese remainder theorem gives the following identity for the least nonnegative residue.

$$F(n)\bmod N=h_v+W\big((cF(u)-ch_v)\bmod U\big).$$

Consider any $a\mid U$ and $b\mid V$. We want to know if a character of exact order $ab$ occurs in this array. Such characters have exact orders $a$ and $b$ on the two coordinates. Replacing $cF(u)$ by a fresh coordinate $w$ preserves **the whole subspace** of exact order $a$ in the first coordinate, even though individual characters can change. To see this, for every $s\mid U$ the functions depending only on $u\bmod s$ form an invariant subspace under this permutation. Within the space for $s=a$, the orthogonal complement of the sum of the spaces for $a/p$, $p\mid a$ prime, is exactly the order-$a$ space. Permutations preserve orthogonality.

When $a=1$, averaging over $w$ gives $h_v+W(U-1)/2$. Thus for $b>1$ test the order-$b$ part of $h$ directly. For $a>1$, sum against a primitive $a$th root $z$ raised to the power $w$. The result as a function of $v$ is

$$Wz^{ch_v}\sum_{w=0}^{U-1}wz^w=-\frac{WU}{1-z}z^{ch_v}.$$

Since $c$ is a unit modulo $a$, we can use $z^{h_v}$ with $z$ running over primitive roots. This vector is never zero. For each $a>1$ at least one $b\mid V$ therefore contributes. A rational sequence containing one character of order $ab$ contains all its conjugates and contributes $\varphi(ab)\ge\varphi(a)$ to the order. The pole at 1 contributes $d+1$. Summing gives $d+U$, proving the lower bound above.

## The degree-13 case by hand

Here $N=T=201180672000$, $U=2^{12}3^65^37^2=18289152000$ and $V=W=11$. The coefficients of $F$ are given explicitly in [Thirteen.lean](Thirteen.lean). All terms of degree at least two have coefficients divisible by 210, and the linear coefficient is 199 modulo 210. The reduced word is

$$h=(4,6,3,7,8,7,5,3,2,3,7).$$

This is nonconstant, so $a=1,b=11$ contributes. For any $a>1$, the vector $z^{h_v}$ is nonconstant because 3 and 4 both occur. As 11 is prime this gives $b=11$. It remains to check $b=1$. The sum of the entries is

$$z^2(1+3z+z^2+z^3+z^4+3z^5+z^6).$$

Dividing by $z^5$ gives $y^3+3y^2-2y-5$ at $y=z+z^{-1}$. This monic cubic has no rational root and has a real root strictly between $-4$ and $-3$. It cannot vanish at $y$, whose conjugates are all in $[-2,2]$. This proves full support, hence order **201,180,672,013**. Lean checks the polynomial expansion, the congruence equivalences, the eleven entries and the least period. The Fourier argument is given here in writing.

## Checking the larger orders

For $b\mid V$ define $H_k(X)$ by folding the monomials $X^{h_v}$ into classes $v\equiv k\pmod b$, then applying the cyclic differences with shifts $b/p$ for all primes $p\mid b$. For $a>1$, the pair $(a,b)$ survives exactly when some $H_k$ is not divisible by $\Phi_a$. Indeed these differences kill precisely the characters of smaller order in the folded coordinate. For $a=1,b>1$ use $H'_k(1)$ to test the word of exponents.

[compress.py](compress.py) removes initial zero coefficients of each nonzero $H_k$. A remaining degree below $\varphi(a)$ proves survival immediately. Otherwise it tests selected coefficients of the analogous cyclic differences modulo $X^a-1$ and falls back to the full projection whenever needed. A cancellation is recorded only after exhausting the offsets. At degree 25 this decides **116,999 nonconstant orders** using only offsets 0 and 1 in the second coordinate. Array operations are on signed 64-bit integers. With $\pi$ the number of candidate primes up to $d+1$, the code checks $2^\pi VW<2^{63}$, bounding the sums, differences and first moments. Periods and orders use Python integers.

## Sharp starting indices

For the powers above, the floor of the mean equals $\lfloor P(n)\rfloor$ plus the following finite corrections. Each pair is index followed by amount to add.

| Power | Corrections | Scale $S$ | Negative error from $n_0$ | Moment order $k$ |
|---:|---|---:|---:|---:|
| 13 | 1:1, 2:44, 3:3, 4:1, 5:1, 36:1 | 1,600 | 30,000 | 18 |
| 15 | 1:1, 2:133, 3:5, 4:1, 5:1 | 2,250 | 30,000 | 20 |
| 17 | 1:1, 2:414, 3:10, 4:2, 5:1, 6:1, 7:1, 8:1, 13:1 | 3,000 | 100,000 | 22 |
| 19 | 1:1, 2:1320, 3:18, 4:4, 5:1, 6:1 | 3,800 | 100,000 | 24 |
| 21 | 1:1, 2:4309, 3:34, 4:5, 5:2, 6:1, 8:1, 26:1 | 4,800 | 200,000 | 26 |
| 25 | 1:1, 2:48424, 3:122, 4:13, 5:4, 6:1, 7:1, 8:1, 12:1, 22:1, 40:1 | 7,000 | 300,000 | 34 |

Write $E(n)$ for the mean minus $P(n)$. The [symmetric moment bounds](General.md) prove $|E(n)|<1/n$ from 500 onward at moment order $k+10$ (46 for degree 25). They also prove $-1/(Sn)<E(n)<0$ for $n\ge n_0$ at order $k$. For each of these tests the verifier evaluates the two cleared polynomial margins of degree at most $d(k+1)+1$, using the corresponding moment order. Positive constant term and nonnegative higher forward differences at the cutoff prove strict positivity on the entire ray by Newton interpolation.

For $1\le n<n_0$, check every floor below 500 and every remaining one near enough to an integer for the bound to allow a change. The verifier uses exact rational reciprocal bounds on geometric subdivisions of the block if the first bounds leave the floor undecided.

For $n\ge n_0$, a change is possible only when

$$n(2y+1)\le B=\left\lfloor\frac{q-1}{S}\right\rfloor,\qquad y=F(n)\bmod N.$$

Put $C=\max(n_0,1+\lfloor\sqrt{B/2}\rfloor)$. The forward scan tests $n_0\le n<C$ using $F(n)\bmod U$ as a lower bound for $y$. For $n\ge C$, enumerate $y\ge0$ with $2y+1\le B/C$. The congruence $F(n)\equiv y\pmod U$ has a unique solution class. Check every lift in $[C,\lfloor B/(2y+1)\rfloor]$. Both scans recheck the full modulus before evaluating a floor. The negative-error range has no corrections in any row of the table.

At degree 25, $C=21554390811$. [scan25.cpp](scan25.cpp) uses the four prime powers of $U$ as lookup tables. For each chunk it uses the largest allowed threshold, attained at the first index. The sum of the four Chinese remainder terms is below $4U<2^{64}$. Division of the larger budget uses 128-bit unsigned integers. [onset25.py](onset25.py) recomputes surviving inverse classes by Newton lifting from the product of the four primes. Each step at least doubles the guaranteed exponent up to the required local precision, and the final congruence is checked explicitly. No floating-point estimates enter these decisions.

Finally, if $j$ is the last correction, multiplying the series by the minimal denominator gives a numerator of degree $T+d+j$, as in [the earlier proof](PurePowers.md). Thus the first sustained index is $T+d+j+1$.

## Reproduction

Use Python 3.11 or later with NumPy, Lean 4.33.1 and a C++17 compiler with unsigned 128-bit integers. OpenMP is optional. Run in this directory with assertions enabled.

```sh
lean Thirteen.lean
python3 compress.py 3 5 7 9 11 13 15 17 19 21 25
python3 test_compression.py
python3 onset.py
g++ -std=c++17 -O3 -fopenmp -o scan25 scan25.cpp
OMP_NUM_THREADS=4 python3 onset25.py
```

Only the last two commands are needed for the special degree-25 onset search. The spectrum test and [the smaller onset checks](onset.py) are independent of that compilation. [The test suite](test_compression.py) compares the compressed result and the candidate search to direct enumeration on 568 small examples, including 40 with cancellations. It also checks the reported harmonic recurrence orders. These are computational certificates accompanied by the proofs above, with Lean coverage limited to the stated degree-13 lemmas.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
