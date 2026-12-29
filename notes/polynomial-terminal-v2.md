# A polynomial terminal lemma for the Roth argument

This replaces notes/energy-gap-v1.md. Use the local notation of
paper/decreasing-caps.tex. Stop the old cap trials at the first
$j=J$ with $\lambda_J<H=L^{1/7}$, so $H/2\le\lambda_J<H$. Keep
$a_j=1+\min(j,J-j)$. All previous estimates through the trials use
only $O(\log L)$ stages with $q\gg\sqrt L/(1+\log L)^2$ and the
summability of negative powers of $a_j$. Their rank cost for an
accepted log density gain $g$ becomes $O(g L^3/\sqrt H)$.

In the terminal stage the only hypotheses needed are a regular Bohr
set $D$ of the same rank $d$ as before, radius at least
$\rho(2dL)^{-C}$, and a nonnegative function
$f=\sqrt\beta\,\mu_{A'}*\eta$ for a probability density $\eta$, with
$\|f\|_2^2\le e^H$ and $\|f*\mu_W\|_2^2\ge1.04$ for
$W\subset D$ of cost $\ell_D(W)=\log(2|D|/|W|)\le C_1L^2$.
There are no restrictions on where $f$ is supported.
All convolutions and norms on the finite group $G$ use normalized
counting measure. The identity probability density is denoted by $I$.

## States and objectives

Allow $f=(f_i)$ to be a finite list of nonnegative functions on $G$.
For any probability density $\xi$ let
$$
 Q_f(\xi)=\sum_i\|f_i*\xi\|_2^2,\qquad
 Q_f(V)=Q_f(\mu_V),\qquad R_f=\sum_i\|f_i\|_\infty^2 .
$$
Convolving any input $\xi$ with a probability density can only
decrease $Q_f(\xi)$. Initially there is just one component.

A state has $Q_f(I)\le e^{B+u}$ and $Q_f(W)\ge e^B$ for
$\varnothing\ne W\subset D$, with $\ell_D(W)\le P$.
Here $u\ge0$ is an upper bound on the logarithmic gap. The goal is
to find a regular Bohr set $T$ for which $Q_f(T)\ge e^{B-v}$.
We are allowed a loss $v>0$ in the logarithm. Initially use
$B=\log(1.04)$, $u=H$, $v=\log(1.04/1.02)$ and $P=C_1L^2$,
enlarging $C_1$ if necessary. We may freely decrease v to make
the objective stronger. All recursive updates will satisfy $u\le H$
and $P\ge C_1L^2$. The new reference domain will be either $D$
or a regular shrink by a factor in $[\kappa/(8d),\kappa/(4d)]$.
Here $d$ is the old rank and $\kappa$ is small enough that
$|D+D^- -D^-|\le2|D|$ for such a shrink $D^-$.

## Replacing the list by one with controlled suprema

Fix $0<\epsilon<1/100$ and $\Delta=\epsilon e^{B-v}$.
There exists a finite list of nonnegative functions $g$ such that
for every probability density $\xi$
$$
 Q_g(\xi)\le Q_f(\xi)+\Delta.
$$
For the use with small v we can arrange
$$
 Q_g(W)\ge(1-5\epsilon)e^B,\qquad
 \log R_g-B=O((1+u+v+\log(1/\epsilon))/\epsilon).
 \tag{1}
$$
In the regime $v=u/2$, $\epsilon=.001$ and $u$ tending to infinity
we can instead arrange
$$
 Q_g(W)\ge e^{B-o(u)},\qquad \log R_g-B\le (2.5+o(1))u .
 \tag{2}
$$

To prove this, put $a=u+\log(4/\epsilon)$ and
$w=a/\epsilon$ for (1), $w=\sqrt u$ for (2).
Partition the positive values of each $f_i$ by intervals of width
$w$ on the log scale, with a uniform random starting offset.
Make each resulting nonzero restriction a separate component $r$.
This change can only reduce $Q_f$ by nonnegativity. In expanding
$Q_f(W)$ into products of pairs of values, the total contribution
from ratios outside $[e^{-a},e^a]$ is at most
$2e^{-a}Q_f(I)\le(\epsilon/2)e^B$ by bounding each such product by
$e^{-a}$ times the larger square. In (1), each other pair remains
together with probability at least $1-\epsilon$. Fix a choice with
this expectation or better. In (2), any such pair is in bands
whose indices differ by at most $1+\lceil a/w\rceil$. For the
convolutions of those bands use $2xy\le x^2+y^2$ and sum, giving
$$
 Q_f(W)-(\epsilon/2)e^B
 \le (3+2\lceil a/w\rceil)\sum_r\|r*\mu_W\|_2^2.
$$

For each component r write $M=\|r\|_\infty$,
$p=|\operatorname{supp}r|/|G|$, $E_r=\|r\|_2^2$.
Thus $M^2 p\le e^{2w}E_r$.
Set $\sigma=\Delta e^{-(B+u)}$ and $k=\max(1,\lfloor\sigma/p\rfloor)$.
Form $k^{-1/2}\max_{1\le j\le k}r(x+t_j)$ for independent uniform
translations $t_j$. Include every possible tuple as a component,
scaling it by the square root of the tuple probability.
The new contribution to $R_g$ is at most
$M^2/k\le 2 e^{2w} E_r/\sigma$.
An upper bound for any energy comes from using the sum instead
of the maximum. Its average is
$\|r*\xi\|_2^2+(k-1)(\mathbb E r)^2\le\|r*\xi\|_2^2+\sigma E_r$.
For the lower bound retain in the maximum only those values
for which just one of the k translates is nonzero, discarding
cross terms. At any pair of input points a given translate survives
both tests, conditional on its shift, with probability at least
$1-2(k-1)p\ge1-2\sigma$ when its two values are nonzero.
Thus its expected diagonal contribution after summing and scaling
is at least $(1-2\sigma)\|r*\xi\|_2^2$. This proves both versions.

## A split with a product bound on the sizes

Put $b=Q_g(W)$, $h_i=g_i*\mu_W$ and
$p(x)=\sum_i\mathbb E_y g_i(y)h_i(y+x)$, of mean b on W.
For given $s>0$ and $0<\delta<1/10$ set
$$
 m=\lceil(P+\log(16/\delta))/s\rceil .
$$
Independently in each of m tests choose a component i with
probability $\|g_i\|_\infty^2/R_g$, an element y uniformly on G
and two independent uniform thresholds in $[0,\|g_i\|_\infty]$.
Require $g_i(y)$ and $h_i(y+x)$ respectively to meet those
thresholds. A point x passes all tests with probability
$(p(x)/R_g)^m$. Write C for the passing set in W, Z for the number
of passing points in $D+D^- -D^-$ having $p(x)<e^{-s} b$.
Then $\mathbb E |C|\ge |W|(b/R_g)^m=A$ and
$\mathbb E Z\le2|D|e^{-ms}(b/R_g)^m\le\delta A/16$.
Consequently the expectation of $|C|$ restricted to tuples with
$|C|>0$ and $Z\le\delta|C|$ is at least $A/2$.
Fix the component choices and thresholds preserving this lower bound.

For a suitable common tuple z, the shifts $t\in X\subset D^-$
for which $y(t)=z-(t,\ldots,t)$ is such a tuple satisfy
$\sum_{t\in X}|C(t)|\ge |D^-|A/2$. This follows by averaging over
uniform z. Choose $t_0$ with largest $|C(t_0)|$ and let $V=C(t_0)$.
Then
$$
 \ell_D(V)+\ell_{D^-}(X)\le P+m\log(R_g/b)+\log4 .
 \tag{3}
$$
For every $t\in X$, all points $w+t-t_0$ with $w\in V$ pass for
$y(t)$. The second test is unchanged under this translation.
The first test is automatic for $y(t)$ because $C(t)$ is nonempty.
At most $\delta |C(t)|\le\delta|V|$ translated points have
$p(w+t-t_0)<e^{-s} b$. Thus the inner product of
$g*\mu_V*\mu_{X-t_0}$ with h, summed over components, is at least
$(1-\delta)e^{-s} b$. By Cauchy and translation invariance,
$$
 Q_g(\mu_V*\mu_X)\ge (1-\delta)^2 e^{-2s} b.
 \tag{4}
$$
We will call the two sets $Y,Z'$ in either order, always keeping
the matching domain for each set.

## Two recursive outcomes

Suppose (4) gives at least $e^{B-c}$, with $c>0$.
Choose $0<z<u$. If $Q_g(Y)\ge e^{B+z}$, use a state with
function g, witness Y, lower logarithm $B+z$ and upper logarithm
$B+u+\epsilon$. Otherwise use $g*\mu_Y$ with witness $Z'$,
lower logarithm $B-c$ and upper logarithm $B+z$.
In either case give the child the objective $e^{B-v+\epsilon}$,
or any stronger one. Indeed its solution gives
$Q_f(T)\ge e^{B-v+\epsilon}-\Delta\ge e^{B-v}$
by contraction and the uniform comparison for g.
Thus the high outcome uses
$$
 (u',v')=(u-z+\epsilon,v+z-\epsilon)
$$
and the low uses
$$
 (u',v')=(z+c,v-c-\epsilon).
$$
The new cost bound only needs to cover the respective witness cost.

## Stopping and first part of the schedule

Stop whenever $u\le U_0$ for an absolute large constant.
By the local Chang lemma applied to W in its current regular domain
with $\theta^2=\min(v,1)e^{-U_0}/100$, $\tau=\min(v,1)/100$,
the additional rank is $O(P/\min(v,1))$. Outside the controlled
spectrum the weighted Fourier sum for $Q_f(W)$ costs at most
$\theta^2 Q_f(I)$. On it the smoothing factor is at least
$(1-\tau)^2$, so $Q_f(T)\ge e^{B-v}$ as required.

Otherwise make $v\le u/2$ by decreasing it if needed. If
$x=u/v>2$, use (1) with
$\epsilon=\delta=.0001\min(1,v)$, $s=.04v$, $c=.1v$.
The stated c follows from (1) and (4).
For $x\ge 100$ take $z=u x^{-1/5}$. The high outcome has
$u'\le u$, $u'/v'\le 2x^{1/5}$, the low has
$u'\le 2u x^{-1/5}$ and $u'/v'\le 2x^{4/5}$.
Before any capping of $v'$ these inequalities follow by substitution.
For $2<x<100$ instead take $z=.5u$, so $u'/v'\le .7x$.
This gives $O(1+\log\log H)$ such steps, after which we either
stop or can take $v=u/2$. Indeed for $x\ge 2^{10}$ we have
$2x^{4/5}\le x^{.9}$, and on $[100,2^{10}]$ the drop has a fixed
ratio. Before stopping or reaching equality one has
$v\ge(\log L)^{-C}$, since each step retains at least $.89v$.
In these steps we can take $P'=P\cdot x(\log L)^{C'}$ for a fixed
large $C'$ by (1),(3) and $P\ge C_1 L^2$. It follows that
$$
 P'(u')^{5.2}\max(1,u'/v')^{1.25}
 \le (\log L)^{C''} P u^{5.2} x^{1.25}.
$$
For large x the exponents of x on the left after substitution are
$1+1.25/5=1.25$ and $1-5.2/5+4(1.25)/5=.96$.
For bounded x absorb constants. All polylogarithmic factors here
including the final stopping cost multiply to at most
$\exp(O((\log\log L)^2))=L^{o(1)}$.
If stopping at a small $u'$ without first setting $v'=u'/2$,
we only need a lower bound for $u'$ by a negative power of $\log L$. Both gaps exceed $.4u$ for the bounded-x choice.
In the large-x case the high gap is at least $.6u$ and the
low gap is at least $u^{4/5} v^{1/5}$, which may instead be
as small as a negative power of $\log L$. Such a factor is also
absorbed by $L^{o(1)}$.

## The balanced steps

Here $v=u/2$. Use (2), $\epsilon=\delta=.001$,
$s=u/10.4$ and $c=.195u$, allowed by (4) for large $U_0$.
Since $\log(R_g/b)\le(2.5+o(1))u$, (3) gives a sum of costs
at most $28P$ for sufficiently large $U_0,L$. Here $u\le H$
and $P\ge C_1 L^2$ absorb the ceiling error.
Name the cheaper set Y and the other $Z'$. Put
$$
 k_1=\max(1.5,\ell(Y)/P),\qquad k_2=\max(1.5,\ell(Z')/P),
 \qquad r_i=k_i^{-1/5.2}.
$$
Thus $r_1\ge 14^{-1/5.2}>.601$ and $r_1+r_2>1.20$.
For the latter use convexity and the sum bound when both are
unclipped, and $1.5^{-1/5.2}+28^{-1/5.2}>1.20$ otherwise.
Choose $z=(1-r_1)u+\epsilon$.
The high outcome has $u'=r_1u$ and the low has
$u'=(1.195-r_1)u+\epsilon\le r_2 u$.
In the low outcome $v'=.305u-\epsilon\ge u'/2$,
and in the high outcome $v'\ge u'/2$ too.
Use $P'=k_iP$ in the corresponding branch. This makes
$P'(u')^{5.2}\le Pu^{5.2}$ throughout the balanced steps.
The gap is reduced by a factor at most $.94$ each time and
bounded below by $.2u$ in either branch. There are $O(\log L)$
steps and the stopping cost uses $v'$ bounded below here.

## Consequence

The additional terminal rank is at most
$L^{2+o(1)}H^{5.2+1.25}\ll L^3/\sqrt H$
because $H=L^{1/7}$ and $6.45+.5<7$.
The terminal Bohr set has radius at least
$\rho(2dL)^{-C\log L}$, as there are $O(\log L)$ reference
domain shrinks. Earlier trial radii also obey this estimate.
The returned $Q_f(T)\ge1.02$ gives a fixed density gain by dropping
auxiliary factors in the original density as in decreasing-caps.tex.
Cumulative rank is $O(L^{4-1/14})$ and the volume argument now gives
$\log n\ll L^{5-1/14}(\log L)^2$. In particular the proposed bound
for $\log(N/r_3(N))$ and $\log h(N)$ is
$\gg (\log N)^{14/69}/(\log\log N)^{28/69}$.
