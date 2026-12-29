# Why a cap trial may have to replace the witness

This note concerns a possible strengthening of the trials in
[Entropy and repeated shifts in Roth's theorem](../paper/entropy.tex).
It gives examples even in cyclic groups of odd order. They are
examples for a step about densities and energy. The set in the
example is not required to be free of progressions.

Use normalized densities on a finite cyclic group $G$. For a
nonempty set $A$, put $\mu_A=1_A/\sigma(A)$ with $\sigma$ the
uniform probability. Use normalized convolution, and put
$\tilde f(x)=f(-x)$. Write

$$
 \phi_A=\mu_A*\tilde\mu_A,\qquad
 Q_f(V)=\|f*\mu_V\|_2^2,\qquad
 R(\nu)=\log|G|-H(T)
$$

for any probability density $\nu$, where $T$ has density $\nu$
and $H$ uses point probabilities and natural logarithms. A
uniform shift in a set $S$ has $R=\log(1/\sigma(S))$.

## The claim

Take $0<a<1$ fixed. For arbitrarily large primes $r$ there are
$G,A,W$ as above with

$$
 P=\log(1/\sigma(W))\asymp r\log r,\qquad
 \lambda=\log(1/\sigma(A))\sim (r\log r)^a,
 \qquad \phi_A(w-w')\ge 4\quad (w,w'\in W).
$$

For all nonempty $V\subseteq W$, with $\delta=|V|/|W|$, and all
probability densities $\nu$ on $G$, one has

$$
 Q_{\mu_A*\nu}(V)
 \ \le\ 1+C\left(\frac{R(\nu)}{r^2\log r}+\frac1{r\delta}\right).      \tag{1}
$$

The constant is absolute for all sufficiently large $r$.
In particular retaining a fixed positive excess of the energy
over one with $V=W$ requires entropy deficit
$\Omega(r^2\log r)=\Omega(P^2/\log P)$. A deficit $O(r^2\log r)$
suffices. If the deficit is little-oh of this scale then
$\delta=O(1/r)$ is necessary. A subset of relative size
$\asymp 1/r$ and a shift uniform in a subgroup of index
$r^{O(1)}$ suffice.

Further, for any regular Bohr set $S$ of rank at most $r^3$ and
radius between $\exp(-r^3)$ and one, with the fixed regularity
constants of the linked paper,

$$
 \log\|\mu_A*\mu_S\|_\infty=O(\log r)=o(\lambda).                       \tag{2}
$$

Thus a large logarithmic gain comparable with the current cap
cannot serve as a general escape from (1) at these parameters.
For example $a=1/5$ models $\lambda\asymp P^{1/5}$ near the
cutoff in the paper. A rank of $O(P^{3/2}\sqrt{\lambda})$ and
a radius between $P^{-O(1)}$ and one give $R=o(P^2/\log P)$ by
the Bohr volume bound. Such a trial with an unchanged witness
could fail even with every pair good. This comparison concerns
an abstract trial with only the input cap, cost and energy, using
$\beta=1$ and $D=G$. It does not assert that these states can
arise from the specified initial sift and preceding trials in the
paper. In particular we impose no bounds on expansion of level
sets, which the smoothing step in that paper uses after the two
sides have already been changed.

## The coordinates

Put $l=r^2+r+1$. Use as indices the $l$ one-dimensional subspaces
of $\mathbb F_r^3$, with lines the two-dimensional subspaces.
There are $l$ lines by duality. Each contains $r+1$ points by
counting nonzero vectors. Each point lies on $r+1$ lines by
passing to the quotient. Distinct lines meet in one point.

Choose distinct primes

$$
 10^4 l^2\le q_i\le 64\cdot 10^4 l^2\quad(1\le i\le l).
$$

For completeness let $\vartheta(x)=\sum_{p\le x}\log p$ over primes.
The product of primes in $(n,2n]$ divides $\binom{2n}{n}\le4^n$.
Summing at powers of two gives $\vartheta(x)\le 2x\log4$ for
$x\ge 2$. Conversely each prime occurs in $\binom{2n}{n}$ with
exponent at most $\lfloor\log(2n)/\log p\rfloor$, by the factorial
formula. Terms beyond the first power thus contribute at most
$\sqrt{2n}\log(2n)$ to the logarithm. Using
$\binom{2n}{n}\ge 4^n/(2n+1)$ gives
$\vartheta(x)\ge x/2$ for all large $x$ by taking $n=\lfloor x/2\rfloor$.
The difference $\vartheta(64x)-\vartheta(x)$ gives more than
$l$ primes when $x=10^4l^2$ is large.

Write $G_1=\prod_i\mathbb Z/q_i\mathbb Z$. Let $U\subset G_1$
be the set with at least one zero coordinate, and let $W_1$ be
the set with zero coordinates **exactly** a line. Put
$u=\sigma_{G_1}(U)$, $s=\sum_i1/q_i$ and $q_-=\min_i q_i$,
$q_+=\max_i q_i$. Then $s-s^2/2\le u\le s\asymp 1/l$ by
inclusion-exclusion. Each line event has probability

$$
 \prod_i(1-1/q_i)\prod_{i\in L}(q_i-1)^{-1}
 =\exp(-(2\log l+O(1))(r+1)).
$$

These events are disjoint. We require that no line carry too much
probability inside $W_1$. To ensure this, take the primes within
a **single** subinterval of relative width at most $1/r$ in the
displayed range. Indeed partition the range into $O(r)$ such
subintervals. The preceding estimate gives $\gg l^2/\log l$ primes
in total, so one subinterval has at least $l$ for large $r$.
Consequently the line weights are all comparable within an absolute
factor, since $(1+2/r)^{r+1}=O(1)$. In particular

$$
 \log(1/\sigma_{G_1}(W_1))\asymp r\log r,\qquad
 \mathbb P_{W_1}(\text{zero line}=L)\asymp 1/l.                      \tag{3}
$$

For any $d\in G_1$ with $d_i=0$ at some coordinate,

$$
 \phi_U(d)\ge \frac1{q_i u^2}\ge\frac{q_-^2}{l^2 q_+}>100 .            \tag{4}
$$

For all $d$, a union bound over the two zero coordinates certifying
membership of $x$ and $x-d$ in $U$ gives

$$
 \phi_U(d)
 \le u^{-2}\left(s^2+\sum_{i:d_i=0}1/q_i\right)
 \le 1+O(1/l)+O(1)\sum_i 1_{d_i=0}.                                  \tag{5}
$$

Here $u^{-2}/q_-=O(1)$ and $(s/u)^2=1+O(1/l)$.

## The additional cyclic factor

To separate the cap size from $\log r$, take a prime
$M>\exp(r^{12})$ and put $G_2=\mathbb Z/M\mathbb Z$,
$\eta=\exp(-(r\log r)^a)$. Let $I$ be the first
$\lfloor M\eta\rfloor$ residues starting with zero, and

$$
 B=\{z\in G_2:z^2\in I\},\quad
 G=G_1\times G_2,\quad A=U\times B,\quad W=W_1\times G_2 .
$$

This $G$ is cyclic and of odd order by the Chinese remainder theorem.
Write $\epsilon=\exp(-r^{10})$. We have

$$
 \sigma_{G_2}(B)=(1+O(\epsilon))\eta,\qquad
 |\widehat{\mu_B}(\chi)|\le\epsilon\quad (\chi\ne 1),\qquad
 |\phi_B(d)-1|\le\epsilon\quad(d\ne0).                                \tag{6}
$$

Indeed the normalized Fourier coefficients of $1_I$ have absolute
sum $O(\log M)$ by the geometric series bound
$|\widehat{1_I}(j)|\le\min(1,1/(2|j|))$ for
$0<|j|\le M/2$. Every average of
$e^{2\pi i(c z^2+b z)/M}$ with $c\ne0$ has modulus $1/\sqrt M$.
Square its modulus and group pairs by their difference, so only
the zero difference survives the linear average. A nonconstant
linear phase has zero average. Expanding one interval gives
absolute error $O(\log M/\sqrt M)$ for the density and the
nontrivial coefficients of $1_B$. In the product of two intervals
the phases have polynomial $c z^2+c'(z-d)^2$.
For $d\ne0$ this is constant only when $c=c'=0$. Thus the joint
probability differs from $(|I|/M)^2$ by $O(\log^2 M/\sqrt M)$.
Normalization gives (6).

In (6) the omitted value $\phi_B(0)=1/\sigma_{G_2}(B)$ is at least
one. Since two zero lines intersect even when identical, (3),
(4) and (6) give the parameters and pairwise lower bound claimed.

## Cost of a shift for a subset of the witness

Take independent uniform $X,X'$ on $V\subset W$, and independent
$T,T'$ with density $\nu$, independent also of $X,X'$. Write
$D=X-X'+T-T'$. Then

$$
 Q_{\mu_A*\nu}(V)=\mathbb E\phi_A(D).
$$

The last coordinate of $X$ has every atom bounded by $1/(M\delta)$,
so $\mathbb P(D_{G_2}=0)\le1/(M\delta)$. Since $\phi_U\le1/u$,
(6) gives

$$
 Q_{\mu_A*\nu}(V)\le (1+\epsilon)\mathbb E\phi_U(D_{G_1})
                 +O\left(\frac l{M\delta\eta}\right).                \tag{7}
$$

For the first $l$ coordinates put $p_i=\mathbb P(X_i=0)$ and
$\kappa_i=\mathbb P(T_i=T'_i)$. A specified nonzero value of
$X_i$ has probability at most $1/((q_i-1)\delta)$, since conditional
on a line missing $i$ it is uniform among the nonzero values
under the law on $W$. Therefore

$$
 \mathbb P(D_i=0)\le p_i^2\kappa_i+\frac{2}{(q_i-1)\delta}.           \tag{8}
$$

The first term uses two zeros. For each of the other cases
condition on the shifts and the other point to specify the required
nonzero value.

Write $\pi_L$ for the probability of zero line $L$ under $X$.
Then $\pi_L\ll 1/(l\delta)$ by (3). Counting intersections of
two independent lines of this law gives, for $p_*=(r+1)/l$,

$$
 \sum_i p_i=r+1,\qquad
 \sum_i p_i^2=1+r\sum_L\pi_L^2,\qquad
 \sum_i(p_i-p_*)^2=r\left(\sum_L\pi_L^2-\frac1l\right)
       \ll \frac1{r\delta}.                                         \tag{9}
$$

To bound $\kappa_i$ put $R_i=\log q_i-H(T_i)$, so
$\sum_i R_i\le R(\nu)$ by subadditivity including the last coordinate.
For a probability vector $p$ on $q$ atoms with $q$ large,

$$
 \sum_j p_j^2\le \frac1q+\frac{C}{\log q}(\log q-H(p)).                \tag{10}
$$

Indeed $v\log v-v+1\gg(\log q)(v-1)^2/q$ on $[0,q]$.
For $0<v\le\sqrt q$ use the second derivative $1/v$ along the
segment from one, extending by continuity to zero. For
$v\ge\sqrt q$ use $v\log v-v\ge v(\log q)/4$ for large $q$.
Apply the inequality to $v=qp_j$ and sum.

By (9) and (10),

$$
 \sum_i p_i^2\kappa_i
 \le 2p_*^2 \sum_i\kappa_i+2\sum_i(p_i-p_*)^2
 \ll l^{-2}+\frac{R(\nu)}{r^2\log r}+\frac1{r\delta}.
$$

Now (5), (7) and (8) prove (1).

For the matching upper cost with $V=W$, take $T$ uniform on the
subgroup fixing every first coordinate to zero and leaving the last
free. The deficit is $\sum_i\log q_i=O(r^2\log r)$ and every
difference still satisfies (4). In fact convolution by this shift
fixes $\mu_W$ exactly since $W$ includes the full last factor.
For the smaller witness take
$V=W\cap\{x_i=0\}$ for one index, of relative size $\asymp 1/r$
by (3). Take $T$ uniform on the single-coordinate kernel $x_i=0$.
Its deficit is $\log q_i$, and (4) still applies. In both cases
the last coordinate is averaged uniformly, giving energy at least
four. Both subgroups are regular Bohr sets using the corresponding
coordinate characters at radius $1/q_+$. The nearest nontrivial
phase has distance at least $4/q_+$ from one. Both shifts average
out the last coordinate, so both reduce the logarithmic cap to
$O(\log r)$.

Minimizing over the choice of $V$ with $\delta\asymp 1/r$,
the cost $\Theta(\log r)$
is also sharp. By (8) with $p_i\le1$ and (10),
$\sum_i\mathbb P(D_i=0)\ll R(\nu)/\log r+1/r$.
Equations (5) and (7) now require $R(\nu)\gg\log r$ to retain
any fixed positive excess of the energy. By contrast restricting
only the last coordinate to a set of size $\lfloor M/r\rfloor$
leaves all the line weights unchanged. Then (9) still gives an
error $O(1/r)$, the nonzero terms of (8) sum to $O(1/r)$, and
$R(\nu)\gg r^2\log r$ remains necessary.

## Ruling out a large increment at the current cap

Take a regular Bohr set $S$ as in (2), of rank $d$. For a
sufficiently small absolute $c>0$, set $S_+=S_{1+c/d}$ and
$S_-=S_{c/d}$. By regularity and containment,

$$
 \mu_S\le 2\mu_{S_+}*\mu_{S_-}.
$$

Indeed for $x\in S$, subtracting any element of $S_-$ leaves a
point of $S_+$, whose size is at most twice that of $S$.
By the elementary Bohr volume bound of Section 2 of the linked
paper, both sets have normalized measure at least
$\exp(-O(r^6))$. Write $b(x)=\mu_B(x_{G_2})$. Cauchy and Parseval
bound the sum of absolute Fourier coefficients of the convolved
majorant without the factor two by $\exp(O(r^6))$. Using (6) gives

$$
 \|\mu_A*\mu_S\|_\infty
 \le (2/u)\|b*\mu_{S_+}*\mu_{S_-}\|_\infty
 \le (2/u)(1+\epsilon\exp(O(r^6)))=O(l).
$$

This proves (2). The obstruction applies to trials that keep the
same witness or a subset of relative size much larger than $1/r$.
It does not prohibit the witness changes used in the paper or imply
an upper bound on the true exponent in Roth's theorem.

## Where the example stops

For any threshold $b$ with
$\mathbb P_{w,w'\in W}(\phi_A(w-w')\ge b)\ge .99$ set
$p(x)=\mathbb P_{w\in W}(\phi_A(x-w)\ge b)$, using independent
uniform choices. With probability $1-O(1/r)$, two points of $W$
have exactly one matching coordinate in $G_1$. Indeed the chance
of equal lines is $O(1/l)$, and the chance of any accidental
nonzero match is $O(l/q_-)$ by a union bound.

For $d\in G_1$ we have

$$
 u^2\phi_U(d)=1-2(1-u)+\prod_i(1-(2-1_{d_i=0})/q_i).
$$

Thus only the zero pattern matters and adding a zero can only
increase this value. The last coordinate of the difference is
independently uniform on $G_2$. Hence for some $i$, the pattern
with a single zero at $i$ succeeds for at least half the possible
last coordinates. For every $x$ with $x_i=0$, restricting $w$ to
the lines through $i$ now gives $p(x)\gg1/r$.

It follows that, for some $s=O(\log r)$, the set
$P_s=\{x:p(x)\ge e^{-s}\}$ has
$\log(|P_s|/|W|)\ge P-\log q_i=P-O(\log r)$.
This contradicts the small-expansion hypothesis needed to smooth
the **unchanged** pair in Section 6 of the paper whenever
$sV_*=o(P)$ and the level $s$ is included. This happens, for
example, at the scales $P\asymp L^2$, $\lambda\asymp L^{2/5}$
and bounded stage weight, where $V_*\asymp P^{3/5}$ and
$q\asymp P^{2/5}$. The expansion alternative is essential
to interpreting (1).
