# Replacing the terminal stage in decreasing-caps.tex

Use the notation of the local proof there. The proposed new lower bound on
$\log(N/r_3(N))$ and on $\log h(N)$ is
$(\log N)^{1/5}\exp(c\sqrt{\log\log N})$, up to an absolute constant.

Let $L=\max\{L_*,\log(2/\alpha_0)\}$, $H=\exp(.01\sqrt{\log L})$.
In the previous stages stop instead at the first $J$ with $\lambda_J<H$,
so $\lambda_J\ge H/2$. All numerical inequalities for producing the trial
sets up to that stage are retained with $a_j=1+\min(j,J-j)$. An accepted
earlier trial of rank cost $O(a_j^{14} L^3\sqrt{\lambda_j})$ for gain
$g\ge\lambda_j/3$ now costs $O(g L^3/\sqrt H)$.

For the following argument ensure also that the trial functions stay local.
Keep $\kappa$ in the choice of $B^{(1)}$ and $B^{(2)}$ and shrink the factor
from $E$ to $D$ by a further $L^{10}$, keeping regularity. Thus
$D\subset(B^{(1)})_{4\kappa^2/(d^2 L^{10})}$. All radii are still at least
$\rho(2dL)^{-C}$ at their respective uses. The majorant by translates of
$\nu$ for $\mu_E$, and the claims on the support of $\nu$, still hold.
Every trial $T$ in the previous stages is a subset of $D_0\subset D$.
As we start with $\mu_{A'}$, applying a total of $O(\log L)$ convolutions
by densities supported on $D$ keeps all functions inside
$(B^{(1)})_{1+\kappa/d}$. Adding another copy of $D$ to this support
still leaves at most $2\beta n$ points by regularity, with $n=|G|$.
Also the set $D^-=D_{\kappa/(4d)}$ satisfies $|D+ D^- - D^-|\le2|D|$.

## An elementary step

At entry $W\subset D$ is nonempty, of cost $\ell=\log(2|D|/|W|)$.
Write $f$ for the current density, $\beta\|f\|_\infty\le e^H$,
$b=M_f(W,W)\ge1$ and $h=f*\mu_W$. For $w\in G$ put
$p(w)=\beta\,\mathbb E_{y\sim f} h(w+y)$. Then $p\le e^H$
and $\mathbb E_{w\in W}p(w)=b$. Fix $0<\epsilon<1/100$ and let
$m=\lceil 10(\ell+\log(1/\epsilon))/\epsilon\rceil$.

Independently sample $m$ elements $y_i$ with density $f$ and $m$
uniform variables $u_i\in[0,1]$. Say that $w$ passes if
$\beta h(w+y_i)\ge e^H u_i$ for all $i$. The passing set $C$ in $W$
has expected size at least $|W|(be^{-H})^m$ by Jensen. In
$D+D^- -D^-$ let $Z$ count the passing points where $p(w)<(1-\epsilon)b$.
Then $\mathbb E Z\le2|D|(be^{-H})^m (1-\epsilon)^m
\le(\epsilon/4)|W|(be^{-H})^m$.
Consequently the event
$$
 |C|\ge\tfrac14|W|(be^{-H})^m,\qquad Z\le\epsilon|C|
$$
has probability at least $(be^{-H})^m/2$. Indeed its complement
accounts for at most half the above lower bound on $\mathbb E|C|$.
Fix the $u_i$ preserving this probability. By the supremum bound,
there are at least $(be^{-H})^m(\beta n e^{-H})^m/2$ good tuples
in the support of $f$. Add the same $t\in D^-$ to every coordinate.
All sums lie in a product of size at most $(2\beta n)^m$.
Some tuple $z$ thus has a set $X\subset D^-$ of shifts with
$y_i(t)=z_i-t$ a good tuple, where $|X|/|D^-|\ge e^{-4mH}$.

Take $t_0\in X$ for which $C$ has greatest size and set $V=C(t_0)$.
For every $t\in X$, all $w+t-t_0$ with $w\in V$ pass for the tuple
$y(t)$ and are in the larger domain. At most $\epsilon|C(t)|\le
\epsilon|V|$ are bad there. Hence
$$
 \beta\langle f*\mu_V*\mu_{X-t_0},h\rangle
   = \mathbb E_{w\in V,t\in X}p(w+t-t_0)
   \ge (1-\epsilon)^2 b.
$$
Since $\beta\|h\|_2^2=b$, Cauchy and translation invariance give
$$
 M_{f*\mu_V}(X,X)\ \ge\ (1-\epsilon)^4 b.
$$
Both $V,X\subset D$. If $X$ is passed to the next step its cost
relative to $D^-$ need not be its cost relative to $D$. To keep a
single reference domain in the iteration use the modification below.

## Same-domain modification (part of the argument)

Instead of $D^-$, at step $j$ use $D_{j+1}^*$ a regular shrink of
$D_j^*$ by a factor in $[\kappa/(8d),\kappa/(4d)]$, starting with
$D_0^*=D$. If $V$ is passed keep the old domain, if $X$ is passed
use the shrink as the new domain. Costs are always relative to the
current domain. In the first case $V$ has cost $\le\ell+mH+\log4$
and in the second $X$ has cost $\le4mH+\log2$.
The number of such shrinks is $O(\log H)$ so the lower radius in
the terminal branch becomes $\rho(2dL)^{-C\log(2H)}$.
This additional factor in the logarithmic radius cost is allowed
in the final estimate. Earlier trials retain their old radii.

## Halving the logarithmic gap

Start with $b\ge1.04$, $\ell=O(L^2)$ as in the previous paper.
Let $F=\log(\beta\|f\|_2^2)$ and $B=\log b$. Set
$R=\lceil\log_2(4H)\rceil$, $\epsilon=10^{-5}/R$.
If $F-B\le1$ stop. Otherwise form $V,X$ as above. If
$\log M_f(V,V)\ge (B+F)/2$ continue with $f,V$.
If smaller, continue with $f*\mu_V,X$. In either case the
new gap is at most $(F-B)/2+5\epsilon$ and $B$ decreases by at
most $5\epsilon$. The supremum bound is preserved. Within $R$
steps the gap is at most one and $b\ge1.03$ throughout. This
uses at most $R$ additional convolutions by densities on subsets
of $D$, as required by the support bound. The final cost is at most
$$
 C L^2 (C H R (1+\log R))^R\le L^{5/2}
$$
for $L$ sufficiently large.

At this point apply the local Chang lemma from decreasing-caps.tex
to the witness in its current regular domain with $\theta=1/100$
and $\tau=10^{-4}$. The energy off the spectrum costs at most
$10^{-4}e b$ by the gap. After smoothing, the energy is thus at least
$(1-\tau)^2(1-10^{-4}e)b$ and we obtain a fixed log density increment
by discarding auxiliary convolutions as in that manuscript. The rank
cost $O(L^{5/2})$ is admissible.

This gives total rank $O(L^4/\sqrt H)$ and logarithm of inverse
radius $O(L\log L \log(2H))$ when iterating in the original group.
By the small-set alternative and the volume estimate,
$\log n\ll L^5 \log L \log(2H)/\sqrt H$, hence the claimed improvement
after inversion.
