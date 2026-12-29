# Entropy sampling and one more terminal lemma

This approach uses the notation of [paired-shifts](../paper/paired-shifts.tex).
It replaces Sections 7 and 8 outright. It proposes
$\log(N/r_3(N)),\ \log h(N)\gg (\log N)^{5/24}/(\log\log N)^{5/24}$.

## Entropy sampling

Use natural logarithms and Shannon entropy with respect to counting
measure. Let $A$ be a random variable on a finite abelian group and
$V$ a nonempty finite set. Choose a uniform independent $Z\in V$
and $m$ independent copies $A_1,\dots,A_m$. Set $Y_i=A_i+Z$ and,
given the whole tuple Y, draw $Z'$ independently from the posterior
law of $Z$ given $Y$. Put $T=Z-Z'$ and write $\nu$ for its law.
Then $A'_i=A_i+T=Y_i-Z'$ have the joint iid law of the original
tuple. The Fourier transform of $\nu$ is real in $[0,1]$ since
$\widehat\nu(\gamma)=\mathbb E|\mathbb E(\gamma(Z)\mid Y)|^2$.
Furthermore
$$
 H(T)\ge H(T\mid Y,Z')=H(Z\mid Y)\ge
 \log|V|-m(H(A+Z)-H(A)).                              \tag{1}
$$
This follows by subadditivity of the entropy of Y and independence
of the components conditional on Z.

Take any other random variable $W$ independent of those variables.
Let $W_j$ have law $\mathcal L(W)*\nu^{*j}$ and write $q_j$ for
the law of $A+W_j$ using independent summands. For each integer
$j\ge1$ run a fresh experiment and sample a fresh copy $W_{j-1}$ independent of the experiment
and couple $W_j=W_{j-1}+T$. The Markov chain
$(A_i)_{i=1}^m\to T\to W_j$ and independence of the $A_i$ give
$$
 \sum_{i=1}^m I(A_i;W_j)
 \le I((A_i)_{i=1}^m;W_j)\le I(T;W_j)=H(W_j)-H(W_{j-1}).
$$
But $A_i+W_j=A'_i+W_{j-1}$ has law $q_{j-1}$, whereas addition
under the product of the two marginals of $(A_i,W_j)$ has law $q_j$.
Thus the relative entropy $D(q_{j-1}\|q_j)$ is at most every
$I(A_i;W_j)$ by the log-sum inequality. Summing and applying
Pinsker's inequality and Cauchy gives
$$
 m\sum_{j=1}^k D(q_{j-1}\|q_j)\le H(W_k)-H(W),\qquad
 \|q_k-q_0\|_{\rm TV}\le
 \sqrt{\frac{k}{2m}(H(W_k)-H(W))}.                       \tag{2}
$$
This works for all W with the same $\nu$.

## Terminal setup

Change the earlier cap cutoff to $H_*=L^{2/5}$ in paired-shifts.
Use $\rho(2dL)^{-C}$ for the lower bound on the new radius in
the density increment proposition. The accepted trial there already
satisfies this. All other preceding estimates are unchanged apart
from the new cutoff.
Use $B_1=B^{(1)}$, $\beta=\sigma(B_1)$, $P=C_1L^2$ (local notation), and write
$\lambda=H_*$. All functions below are densities with respect to
normalized Haar measure unless otherwise specified. At the start we
have a probability density $f=\mu_{A'}*\eta$ for a probability density
$\eta$, a nonempty $W\subset D$, and
$$
 \ell_D(W)\le P,\qquad
 \beta\|f\|_\infty\le e^\lambda,\qquad
 \beta\|f*\mu_W\|_2^2\ge 1.04 .
$$
Here $D$ is the fixed Bohr set used in Section 3 and
$\ell_D(W)=\log(2|D|/|W|)$.
We may also impose that $\operatorname{supp} f$ lies in
$(B_1)_{1+\kappa/d}$. Indeed all the earlier trial measures
are supported in the corresponding $D_0\subset D_{\kappa/(40dL^{12})}$,
and we use only $O(\log L)$ of them. The containment of $D$ in
$(B_1)_{4\kappa^2/d^2}$ holds with the same factor for every further
shrink by the argument in that section. In particular
$|\operatorname{supp} f +D|\le2|B_1|$ using regularity and a small
enough $\kappa$.

### A constant number of shifts

Let $h=\beta f*\mu_W$ and $q$ a sufficiently large absolute integer.
Set $D_+=D_{1+\kappa/d}$. We have $|D_+|\le 2|D|$ by regularity.
We first construct probability densities $a,w$ supported respectively
on $\operatorname{supp} f,W$ with
$$
 \beta\|a\|_\infty\le 4 e^{(q+1)\lambda},\qquad
 H(U+R)-H(U)\ll P,\qquad
 \mathbb P_{a,w}\{h(A+U)\ge1.03\}\ge .999.              \tag{3}
$$
In this notation $A,U$ are independent with the stated densities,
and the entropy bound holds on adding any independent variable R
supported in $D_{\kappa/d}$.
Take independent shifts $s_i$ uniform on the group, for $1\le i\le q$,
and form the unnormalised functions
$$
 f_*(x)=f(x)\prod_i f(x-s_i),\qquad
 w_*(y)=\mu_W(y)\prod_i\mu_W(y+s_i).
$$
Write $M_f,M_w$ for their integrals. Each has expectation one.
The expected product is
$$
 Z_*=\mathbb E_{x,y} f(x)\mu_W(y)
                 \big(h(x+y)/\beta\big)^q\ge (1.04/\beta)^q
$$
by Jensen. Tilt by $M_fM_w$, restricting to positive product.
The integral $M_f$ is at least $Z_*/4$ except on a set of tilted
probability at most $1/4$. The normalized densities are
$a=f_*/M_f,\ w=w_*/M_w$. Their expected bad fraction is at most
$(1.03/1.04)^q$ under the tilted sampling, and
$M_f\ge Z_*/4$ gives the asserted supremum bound on $a$.

The small support of $w$ requires different accounting. Write
$E(s)=W\cap\bigcap_i(W-s_i)$ and
$D(s)=D_+\cap\bigcap_i(D_+-s_i)$. Thus $w=\mu_{E(s)}$,
$E(s)+D_{\kappa/d}\subset D(s)$, and
$M_w=\sigma(E(s))/\sigma(W)^{q+1}$. The tilted expectation of
$|D(s)|/|E(s)|$ is at most
$$
 \frac{(e^\lambda/\beta)^q}{Z_*}
 \left(\frac{\sigma(D_+)}{\sigma(W)}\right)^{q+1}
 \le e^{q\lambda+(q+1)P}.
$$
Indeed $M_f\le (e^\lambda/\beta)^q$ and
$\mathbb E_s\sigma(D(s))=\sigma(D_+)^{q+1}$ before tilting.
Markov gives shifts with this ratio at most four times its upper
bound, the required bound on $M_f$, and the asserted bad fraction.
Using the entropy bound by log support size proves (3). We have
made no doubling assumption on $D$.

### Applying (2) and controlling the spectrum

Put $k=\lceil 20(q+1)\lambda\rceil$ and take $V$ a regular shrink of
$D$ by a factor in $[\kappa/(8dk),\kappa/(4dk)]$. Take
$m=\lceil C kP\rceil$ with $C$ sufficiently large. Use (1),(2)
with $A$ as in (3) and $U$ in place of the noise variable W.
The sum of $k$ elements of $V-V$ lies in $D_{\kappa/d}$.
Consequently (2),(3) imply
$$
 \mathbb E_{a,w,\nu^{*k}} h(A+U+T_1+\cdots+T_k)\ge 1.025, \tag{4}
$$
where all summands are independent, with $T_i$ of law $\nu$.
We used total variation at most $.001$ on the event in (3).
Also $\log|V|-H(Z\mid Y)\ll m\lambda$ by (1), (3) and the
support bound $|\operatorname{supp} f+D|\le2|B_1|$.

We may apply the conclusion of the local Chang lemma from
paired-shifts to the frequencies with $\widehat\nu\ge 1/2$, relative
to $V$ with rank addition $O(m\lambda)$ and any $0<\tau\le1$.
For detail, in that proof take $l=\lceil C' m\lambda\rceil$ in
place of k. For any dissociated list of $l$ frequencies under the
same exclusion of $\operatorname{Spec}_{1/2}(V')$, apply the Riesz
product with factors $1+(1/4)\Re(c_\gamma\gamma)$.
Its mean on V is bounded by 4, uniformly for all unit phases, just
as there. The list is fixed independently of Y. Given Y choose phases to maximize the posterior real
averages. For each of these frequencies,
$\mathbb E|\mathbb E(\gamma(Z)\mid Y)|\ge\widehat\nu(\gamma)\ge1/2$.
Hence the expected logarithm of the product is at least $l/16$ by
$\log(1+t)\ge t-t^2$. Applying the entropy inequality conditionally
and averaging bounds it by
$\log4+\log|V|-H(Z\mid Y)$, a contradiction for large enough
$C'$. The entropy inequality here is Jensen for the product divided
by the posterior density relative to uniform V. The rest of the
lemma is unchanged.

Write $K(t)=\mathbb E_{a,w}h(A+U+t)$. Then
$$
 \sum_\gamma|\widehat K(\gamma)|
 \le\beta\sum_\gamma|\widehat f(\gamma)\widehat a(\gamma)|
 \le\beta\|f\|_2\|a\|_2\le2e^{(q+2)\lambda/2}.
$$
It is important that the precision of the Chang lemma not cause
an exponential radius loss. We need the following refinement instead
of comparing the values in (4) term by term.

Set $F_0(t)=\mathbb E_{\nu^{*k}}K(t+T_1+\cdots+T_k)$.
Remove the frequencies with $\widehat\nu<1/2$ to obtain $F_1$.
Then $\|F_1-F_0\|_\infty\le .001$ by the choice of k and the
last estimate. Let B be the regular Bohr set given by the modified
Chang conclusion for $\tau=10^{-6}$. For any $t\in B$, all the
frequencies of $F_1$ have $\gamma(t)=e^{2\pi i\theta_\gamma}$ with
$|\theta_\gamma|\le\tau$.

On the unit circle convolve $1_{[-2\tau,2\tau]}$ with
$(2\tau)^{-1}1_{[-\tau,\tau]}$ to obtain a function $J$ equal
to one on $[-\tau,\tau]$. The sum of absolute Fourier coefficients
of $(e^{2\pi i\theta}-1)J(\theta)$ is at most $30\tau$.
Indeed split the factor at $\theta=s+t'$ using
$e^{2\pi i(s+t')}-1=(e^{2\pi is}-1)e^{2\pi it'}+(e^{2\pi it'}-1)$.
Apply Cauchy and Parseval to each convolution, using
$(4\pi\tau+2\pi\tau)\sqrt2<30\tau$.
Substituting $\theta_\gamma$ in this Fourier series expresses
$F_1(\cdot+t)-F_1$ as a sum of translates $F_1(\cdot+jt)$
with coefficients of absolute sum at most $30\tau$.
Thus its supremum norm is at most $30\tau\|F_1\|_\infty$.

The maximum of $F_0$ is at least 1.025 by (4), and $F_0$ is
nonnegative. On the translate of B about a maximizer these estimates
give $F_0\ge1.02$. Averaging over that translate and using the
probability averages making up $F_0$ gives
$\beta\|f*\mu_B\|_\infty\ge1.02$. This gives the required density
increment for the initial set by contraction.

The additional rank is $O(m\lambda)=O(P\lambda^2)=O(L^{14/5})$,
the same order as $L^3/\sqrt{H_*}$ for the preceding cap trials.
The radius at this terminal step is at least the old radius times
$(2dL)^{-C''}$, because the number of regular shrinks is bounded,
the parameters are polynomial in $L$, and $\tau$ is constant.
Thus the iteration in Section 9 gives
$\log n\ll L^{24/5}\log L$ and in fact
$\log(N/r_3(N)),\ \log h(N)\gg(\log N/\log\log N)^{5/24}$.
The sharpened log loss here uses only the single terminal step
and a bounded number of shrinks for the Bohr set from any accepted
earlier trial.
