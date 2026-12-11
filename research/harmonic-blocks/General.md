# Computing the shortest recurrence for polynomial harmonic blocks

The existence of a recurrence for the polynomial-block question in [A227012](https://oeis.org/A227012) was proved in [issue 184523](https://github.com/lefttosolve2/open-math-agents/issues/184523). The issue uses definability of the gamma function to settle a rounding ambiguity. Here a formal difference argument resolves that ambiguity by a terminating rational calculation. This proof is mathematical. The Lean file covers the [sixth-power application](README.md).

## Result and input

Let $g\in\mathbb Q[n]$ have degree $d\ge1$ and be strictly increasing and integer-valued at all nonnegative integers, with $g(0)\ge0$. Fix integers $u,v>0$ and $w$ with $v(g(0)+1)+w>0$. For $n\ge1$ set

$$A=g(n-1),\quad B=g(n),\quad D=B-A,\quad b=w/v,$$

$$M(n)=\frac{v}{u}\frac{D}{\displaystyle\sum_{j=A+1}^{B}1/(j+b)},\qquad m(n)=\lfloor M(n)\rfloor.$$

Use $m(0)=0$. There is an algorithm using exact rational arithmetic that returns the reduced ordinary generating function of $m$, hence the minimal order and the exact start of its shortest eventual homogeneous constant-coefficient recurrence. A tail satisfying the hypotheses can equally be reindexed, with a prescribed finite prefix restored at the end. [harmonic.py](harmonic.py) implements the algorithm. Its explicit residue table can be expensive for large coefficient denominators.

## Rational bounds

Put $c=A+B+1+2b$, $T=c^2-(D-1)^2$, and write $p_i$ for the mean of the $i$th powers of the $D$ points $1-D,3-D,\ldots,D-1$. Odd moments vanish, $p_0=1$, and telescoping $(z+1)^{i+1}-(z-1)^{i+1}$ gives for positive even $i$

$$(i+1)p_i=D^i-\sum_{j=0,2,\ldots,i-2}\binom{i+1}{j}p_j.$$

For any even $k>d$, let $V=\sum_{i=0,2,\ldots,k-2}p_i c^{k-2-i}$. Pair opposite points and bound the geometric remainder as in the [sixth-power proof](README.md). This yields

$$L_k=\frac vu\frac{c^{k-1}T}{2(TV+p_k)}\le M(n)\le U_k=\frac vu\frac{c^{k+1}}{2(c^2V+p_k)}.$$

Since $D/c=O(n^{-1})$, the difference is $O(n^{d-k-2})$. Both bounds have the same polynomial quotient $P$ of degree $d$, and $M=P+O(n^{-1})$. Increasing $k$ computes arbitrarily many Laurent coefficients.

Take $q$ a positive common denominator of $P$ and set $Q=qP$. Then $Q(n)\bmod q$ is periodic with period dividing $q$. On nonzero residue classes the eventual floor is immediate. If some residue is zero, increase $k$ until $L_k-P$ is eventually nonnegative or $U_k-P$ is eventually negative. In the latter case represent zero residues by $q$. In both cases the eventual value is $(Q(n)-r_n)/q$, where $r_n$ is the resulting residue table.

The next section proves that the decision terminates. For an explicit cutoff bound both $L_k$ and $U_k$ against the common interval

$$[(Q-\min r)/q,\ (Q+q-\max r)/q).$$

Clear positive denominators. A polynomial with positive leading coefficient has strictly positive coefficients after a sufficiently large positive shift, by Taylor expansion. The identically zero lower margin is also admissible. This gives a computable threshold. For the finite prefix, subdivide blocks and sum bounds on reciprocal sums until the two floor certificates agree. At singleton width the bounds are exact.

## Why the sign decision terminates

The obstruction would be a mean whose formal expansion equals its polynomial part to every order. The following argument rules that out for $d\ge2$. For $d=1$ the width is a fixed integer. Width one gives the exact linear mean. For larger widths the variance $p_2$ is a positive constant, and $M=(v/u)(c/2-p_2/(2c)+O(c^{-3}))$, giving a strictly negative first correction.

### A formal primitive

For a series at infinity without constant term define

$$\mathcal B\left(\sum_{j\ge1}a_j z^{-j}\right)=\sum_{j\ge1} a_j\frac{t^{j-1}}{(j-1)!}.$$

Formal differentiation corresponds to multiplication by $-t$, and replacing $z$ by $z-1$ corresponds to multiplication by $e^t$ by the binomial theorem. Define the formal logarithmic series $H(z)=\log z+\sum_{j\ge1}h_j z^{-j}$ by

$$\mathcal B(H')=\frac{t}{e^t-1}.$$

This has constant term one and determines all coefficients uniquely. Then $H(z)-H(z-1)=1/z$, since the transforms of the derivatives agree and both differences have zero constant term. Analyticity of $t/(e^t-1)$ near zero gives $|h_j|\le C^j j!$ for some constant $C$.

Let $F(z)=H(g(z)+b)$. The formal expansion of the unscaled reciprocal sum $S(n)=\sum_{j=A+1}^B1/(j+b)$ is $F(n)-F(n-1)$. Indeed, truncating $H$ after $z^{-m}$ makes its one-step identity accurate to $O(z^{-m-2})$. The sum of the errors over $D=O(n^{d-1})$ steps is $O(n^{-dm-d-1})$, since each argument has size comparable to $n^d$. Taking $m$ arbitrarily large proves this assertion without assuming convergence of the formal primitive.

### The transform of the derivative is entire

Write $g(z)+b=a z^d U(1/z)$ with $a>0$ and $U(0)=1$. On a small fixed disk about zero the function $U$ is nonvanishing and has an analytic logarithm. In the coefficient of $z^{-j}$ of $F-d\log z-\log a$, only powers with index $i\le j/d$ occur. On that disk, $|U^{-i}|\le C_1^i$. Cauchy's coefficient bound applied to $U^{-i}$ and $\log U$, together with the bound on $h_i$, gives

$$|[z^{-j}](F-d\log z-\log a)|\le C_2^j\lfloor j/d\rfloor!.$$

For $d\ge2$ division by $(j-1)!$ dominates this bound even after multiplication by any fixed exponential and a factor $j$. Thus $G=\mathcal B(F')$ is entire.

### Excluding a rational expansion

Suppose the formal expansion of $S$ were a rational function $R$. It would be proper, starting with $d/z$, since $F(z)-F(z-1)=d/z+O(z^{-2})$. By partial fractions $E=\mathcal B(R)$ is an exponential polynomial. In fact $(z-\alpha)^{-j}$ maps to $e^{\alpha t}t^{j-1}/(j-1)!$. Differentiation gives

$$(1-e^t)G(t)=-tE(t).$$

Both sides are entire and the identity holds in their Taylor expansions. Hence $E(2\pi i m)=0$ for every positive integer $m$. This sampled sequence is a finite sum of terms $p(m)\lambda^m$ with $\lambda\ne0$. It satisfies a linear recurrence with nonzero constant coefficient, obtained by multiplying the shift factors $(\mathrm{shift}-\lambda)^{1+\deg p}$. Running the recurrence one step backward forces $E(0)=0$. But $E(0)=d$. This contradiction excludes a rational expansion.

In particular, if $M-P$ vanished to all orders, the expansion of $S$ would equal the rational function $(v/u)D/P$. Some first nonzero correction must therefore exist. Eventually the two rational bounds agree in that coefficient, proving termination of the sign test.

## Extracting the exact order

Let $s$ be the least period of $r$, $J=1+x+\cdots+x^{s-1}$, and $R(x)=\sum_{i=0}^{s-1}r_i x^i$. The polynomial part contributes a pole of order $d+1$ at $1$. The periodic part contributes at most a simple pole there. At the other $s$th roots of unity precisely the factors dividing $R$ cancel. Finite corrections are polynomials in the generating function, so the reduced denominator normalized to constant term 1 is

$$D_*(x)=(1-x)^{d+1}\frac{J(x)}{\gcd(J(x),R(x))}.$$

The uncorrected generating function is proper. If $h$ is the last index with a nonzero finite correction, the product with $D_*$ has degree at most $\deg D_*+h$. The program obtains the numerator by finite convolution. Its degree plus one, subject to having enough previous terms, gives the first sustained index. Any eventual recurrence must clear every pole, proving the order is minimal.

## Integral cubic endpoints

For $v=u=1,w=0$ and $g(n)=An^3+Bn^2+Cn+D_0$ with integral coefficients and $A>0$, expanding the bounds gives

$$P(n)=An^3+(B-3A/2)n^2+(3A/4-B+C)n+D_0+1/2-A/8+B/4-C/2.$$

As $n^2-n$ is even, $P(n)-P(0)\equiv An/4\pmod1$. The eventual residues therefore cycle through $s=4/\gcd(A,4)$ equally spaced levels. The zero-residue convention can shift the cut in this list. After a cyclic rotation the levels form an arithmetic progression in increasing or decreasing order. For $s>1$, its generating polynomial is nonzero at every nontrivial $s$th root of unity $\zeta$ because $\sum_{j=0}^{s-1}j\zeta^j=-s/(1-\zeta)$. Consequently the exact minimal order is $3+s$.

| Leading coefficient | Least period | Minimal order |
|---|---:|---:|
| Odd | 4 | 7 |
| Twice an odd integer | 2 | 5 |
| Divisible by 4 | 1 | 4 |

For example, the familiar order-seven recurrence applies to all of these cubics, but for $g(n)=4n^3$ the shortest recurrence has order four.
