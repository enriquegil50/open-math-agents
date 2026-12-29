# A two-function splitting lemma and a proposed power of 9/44

Use paper/decreasing-caps.tex for the local setup and for the preceding
trials. This note replaces the entire terminal stage in that file.
Use the cutoff $H=L^{2/9}(\log L)^4$, stopping at the first
$J$ with $\lambda_J<H$ instead of the earlier logarithmic cutoff.
Here H is unrelated to the early-phase parameter in the old file.
The proof of all the preceding trials remains as there, with
$a_j=1+\min(j,J-j)$. An accepted trial gives a rank cost
$O(g L^3/\sqrt H)$ for log density gain g, since
$\lambda_j\ge2^{J-j-1}H$ and $g\ge\lambda_j/3$.

## A split for a pair of functions

Use normalized averages in a finite abelian group and probability
densities for convolution. For a nonnegative function f let
$Q_f(W)=\|f*\mu_W\|_2^2$, likewise for a probability density in
place of W. Suppose W lies in a regular Bohr set D of rank d, has
$\ell_D(W)=\log(2|D|/|W|)\le P$ and satisfies
$$
 b=Q_f(W)>0,\qquad \|f\|_2^2\le e^u b,\qquad u\ge0.
$$
Write $h=f*\mu_W$ and $p(x)=\mathbb E_y f(y)h(y+x)$, of mean b on W.

Fix $s>0$ and $0<\epsilon<1/100$. We claim that there are finite
nonnegative lists $(a_l),(b_l)$ of paired functions with
$$
 q(x)=\sum_l\mathbb E_y a_l(y)b_l(y+x),\quad
 R=\sum_l\|a_l\|_\infty\|b_l\|_\infty
$$
satisfying
$$
 q(x)\le p(x)+\epsilon e^{-s} b,\quad
 \mathbb E_{x\in W}q(x)=b_*\ge(1-2\epsilon)b,\quad
 \log(R/b_*)\le u+s+O(\log(2+u)+\log(1/\epsilon)).
 \tag{1}
$$

To see this partition f and h separately into nonempty dyadic
bands $f_i,h_j$ of values in $(M_i/2,M_i]$ and $(N_j/2,N_j]$,
where $M_i=2^i$, $N_j=2^j$. Zero values are omitted.
Write $\alpha_i,\beta_j$ for their support densities and
$A_i=M_i^2\alpha_i$, $B_j=N_j^2\beta_j$, so
$\sum A_i\le4e^u b$ and $\sum B_j\le4b$.
Keep pairs for which
$$
 (\epsilon/4)e^{-u}\le N_j/M_i\le 4/\epsilon.
$$
The discarded contributions total at most $\epsilon b$ at each x.
Indeed in one discarded range use $fh\le(\epsilon/2)e^{-u} f^2$
on the two arguments, and in the other use $fh\le(\epsilon/2)h^2$.
Each index is paired with at most $D_*=O(1+u+\log(1/\epsilon))$
others. Write $Z=\sum\sqrt{A_i B_j}$ over kept pairs, so
$0<Z\le4 D_*e^{u/2} b$ by Cauchy. Allocate
$\Delta_{ij}=\epsilon e^{-s} b\sqrt{A_i B_j}/Z$.

For a pair abbreviate $M=M_i,N=N_j,\alpha=\alpha_i,\beta=\beta_j$.
Take
$$
 k=\max\left(1,\left\lfloor
 \min\left(\frac{\epsilon}{\alpha+\beta},
 \frac{\Delta_{ij}}{MN\alpha\beta}\right)\right\rfloor\right).
$$
Choose k independent uniform shifts, the same shifts on both
functions. Take the pointwise maximum of the translates of each
function and divide each maximum by $\sqrt{k}$. Include all possible
tuples of shifts with both functions scaled by the square root of
the tuple probability. For the upper bound replace the maxima by
sums. On averaging, the diagonal gives the original pair and the
other terms give at most $(k-1)MN\alpha\beta\le\Delta_{ij}$.
For the lower bound keep each diagonal product when no other
translate is nonzero at either argument. Conditional on the chosen
shift the probability of this is at least
$1-(k-1)(\alpha+\beta)\ge1-\epsilon$. These tests retain disjoint
nonzero contributions. This gives the first two bounds of (1).

The contribution of a pair to R is at most
$$
 MN/k\le 2\left(\frac{A_i N/M+B_j M/N}{\epsilon}
                  +\frac{A_i B_j}{\Delta_{ij}}\right).
$$
Summing uses the ratio bounds and costs at most
$O(D_* e^u b/\epsilon^2+Z^2/(\epsilon e^{-s} b))$, giving (1).

### Sampling and alignment

Let $D^-$ be a regular shrink by a factor in
$[\kappa/(8d),\kappa/(4d)]$ for small enough $\kappa$, so
$|D+D^- -D^-|\le2|D|$. Take $m=\lceil(P+\log(16/\epsilon))/s\rceil$.
Independently in each test pick l with probability
$\|a_l\|_\infty\|b_l\|_\infty/R$, a uniform y and independent thresholds
uniform on the intervals from zero to the corresponding suprema.
Test that $a_l(y),b_l(y+x)$ meet their respective thresholds.
A point x passes every test with probability $(q(x)/R)^m$.
Let C be the passing set in W and let J count passing points in
$D+D^- -D^-$ where $q(x)<e^{-s} b_*$. By Jensen
$\mathbb E |C|\ge |W|(b_*/R)^m=A$ and
$\mathbb E J\le 2|D|e^{-ms}(b_*/R)^m\le\epsilon A/16$.
Retaining only tuples with $C\ne\varnothing,J\le\epsilon |C|$,
the expectation of their contribution to $|C|$ is at least $A/2$.
Fix the indices and thresholds preserving this bound.

Averaging over uniform m-tuples z yields one z such that for
the shifts $t\in X\subset D^-$ for which $y(t)=z-(t,\ldots,t)$ is
retained, $\sum_{t\in X}|C(t)|\ge|D^-|A/2$. Let $V=C(t_0)$ be
a largest such passing set. It follows that
$$
 \ell_D(V)+\ell_{D^-}(X)\le P+m\log(R/b_*)+\log4.
 \tag{2}
$$
For each $t\in X$ and $w\in V$, $w+t-t_0$ passes for $y(t)$.
The argument in the second test is unchanged and the first test
must pass since $C(t)$ is nonempty. At most $\epsilon |V|$ such w
have $q(w+t-t_0)<e^{-s} b_*$. Thus (1) gives
$$
 \mathbb E_{w\in V,t\in X} p(w+t-t_0)\ge(1-4\epsilon)e^{-s}b.
$$
The left side is the inner product of $f*\mu_V*\mu_{X-t_0}$ with
h. By Cauchy and translation invariance,
$$
 Q_f(\mu_V*\mu_X)\ge (1-4\epsilon)^2 e^{-2s} b .
 \tag{3}
$$
All further steps use f, not the auxiliary lists.

## Recursion

Initially use $f=\sqrt\beta\,\mu_{A'}*\eta$ where $\eta$ is the product
under convolution of the preceding trial measures (identity if none),
$B=\log(1.04)$, $u=H$, $v=B/2$, $P=C_1L^2$, and the terminal witness W
in D supplied by the cap trials. In a state we have
$$
 \|f\|_2^2\le e^{B+u},\qquad Q_f(W)\ge e^B,\quad
 \ell_D(W)\le P,\qquad 0<v\le B/2.
$$
The objective is to get $Q_f(T)\ge e^{B-v}$ for a single regular
Bohr set T. We can decrease v, and hence strengthen the objective.
In every state $P\ge C_1L^2$, $u\le H$. Costs of V and X are always
measured in D and $D^-$ respectively. The domain of the child equals
the domain of its witness.

Call V and X in either order $Y,Z'$. Let $c\ge2s-2\log(1-4\epsilon)$
and $0<z<u$. The two outcomes are as follows.

* If $Q_f(Y)\ge e^{B+z}$ use $f,Y$ as the next function and witness,
  with $B'=B+z$, $u'=u-z$.
* Otherwise use $f*\mu_Y,Z'$ with $B'=B-c$, $u'=z+c$, by (3).

We will keep $B'-v'\ge B-v$. A solution at the end returns to
the initial state with the whole final gain by convolution contraction.
All rank estimates concern only the final Bohr set.

### Stopping and unbalanced part

Stop if $u\le U_0$ for a large enough absolute constant $U_0$.
Apply the local Chang lemma to W with
$\theta^2=\min(v,1)e^{-U_0}/100$, $\tau=\min(v,1)/100$.
In the Parseval sum for $Q_f(W)$ the mass off the spectrum costs
at most $\theta^2 e^{B+u}$. Smoothing on the spectrum preserves a
factor $(1-\tau)^2$. Thus the output has
$Q_f(T)\ge(1-\tau)^2(1-e^{U_0}\theta^2)e^B\ge e^{B-v}$
at rank cost $O(P/\min(1,v))$.

While $x=u/v>1$ and not stopped, use
$\epsilon=10^{-4}\min(1,v)$, $s=.04v$, $c=.1v$.
Set $v'=v+z/2$ in the high outcome and $v'=v-c$ in the low one.
The constraints on v and the objective are preserved.
For $x\ge1000$ choose $z=u x^{-.27}$.
In the high outcome, $v'\ge vx^{.73}/2$, $x'=u'/v'\le2x^{.27}$.
In the low one $u'\le2u x^{-.27}$, $x'\le 3x^{.73}$.
These bounds give $O(1+\log\log H)$ steps down to $x<1000$:
for very large x they give $x'\le x^{.9}$, and for remaining x
at least 1000 the ratio is bounded strictly below one.
For $1<x<1000$ choose $z=u/2$, so $x'\le(2/3)x$.
The unbalanced part stops or reaches $x\le1$ in $O(1+\log\log H)$
steps and $v\ge(\log L)^{-C}$ during it, including at the exit.

By (1),(2) we can take $P'=P x(\log L)^{C'}$ for a fixed large
constant $C'$. For either outcome
$$
 \frac{P'}{v'}(u')^{3.5}\max(1,x')^{.4}\le
 (\log L)^{C''} \frac{P}{v}u^{3.5} x^{.4}.
$$
For large x the exponents on the left after substitution are
$1-.73+.27(.4)=.378$ and $1-.27(3.5)+.73(.4)=.347$.
Bounded x costs a constant. Consequently at exit, denoting
the unbalanced exit data by $P_*,u_*,v_*$, we have
$$
 P_* \max(1,u_*)^{3.5}\le
 v_* L^{2+o(1)} H^{3.9}.
 \tag{4}
$$
The inverse of $u_*$ is at most polylogarithmic if the exit is
by stopping. Indeed in a large-x step the high gap is $\ge.8u$
and the low gap $\ge u^{.73} v^{.27}$. Otherwise the gap is at
least half the preceding one. Any fixed powers of log L per step
cost $\exp(O((\log\log L)^2))=L^{o(1)}$ in total.

### Balanced part

On reaching $x\le1$ set $v=u$ if not stopped. In the following
steps maintain $v=u$ and use $\epsilon=.001$, $s=u/6.75$, $c=.30u$.
All are admissible for sufficiently large $U_0$.
Now (1),(2) give a sum of costs at most $9P$, since
$\log(R/b_*)\le u+s+O(\log u)$, $1+6.75+1=8.75$,
$P\ge C_1 L^2$ and $u\le H$. Name the cheaper set Y and the other
one $Z'$. Put
$$
 k_1=\max(1.5,\ell(Y)/P),\qquad
 k_2=\max(1.5,\ell(Z')/P),\qquad r_i=k_i^{-1/3.5}.
$$
Then $r_1\ge 4.5^{-1/3.5}>.65$ and $r_1+r_2>1.30$.
For the latter use convexity when neither ratio is clipped and
$1.5^{-1/3.5}+9^{-1/3.5}>1.30$ otherwise.
Choose $z=(1-r_1)u$. The high gap is $r_1u$ and the low gap
$(1.30-r_1)u\le r_2 u$. In the low case $u'<.65u$ so $v'=u'$
preserves the objective and $v'\le B'/2$ since $B\ge2u$.
The same is true in the high case. Use $P'=k_iP$ in the
respective branch, so $P'(u')^{3.5}\le P u^{3.5}$. The gap is
multiplied by a factor between .4 and .90 each time. This gives
$O(\log L)$ steps and v bounded below when stopping here.

## Consequence for Roth

The final log energy $B-v$ is at least the initial $\log(1.04)/2$
and at least $v_*$ by the exit constraints and monotonicity.
The resulting log density gain g relative to the old Bohr density
is therefore $\gg\max(1,v_*)$ since $\alpha'\ge(1-10^{-4})\alpha$.
By (4) and the stopping estimates the additional rank is at most
$$
 g L^{2+o(1)} H^{3.9}\ll g L^3/\sqrt H
$$
since $4.4(2/9)<1$. The Bohr domain changes at most $O(\log L)$
times by regular shrinks, and $P$ and $1/v$ stay polynomial in
$d,L$, so the returned radius is at least $\rho(2dL)^{-C\log L}$.
Cumulative rank is $O(L^4/\sqrt H)$ and the volume argument of
decreasing-caps.tex gives
$\log n\ll L^5(\log L)^2/\sqrt H=L^{44/9}$.
This proposes
$\log (N/r_3(N)),\ \log h(N)\gg(\log N)^{9/44}$.
