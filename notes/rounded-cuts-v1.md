# An alternative inner step using rounded cuts

Keep Sections 1–4 of paper/torus-centres.tex with the following
changes. Replace the inner local cost in Lemma 3 by
$O(Kps^3/n^{3/8})$. The new exponent in the main estimate is
$9/13$ with a power of $\log\log N$. All logarithms are natural
unless a base is specified. We use $p=mn$ and $s,K$ and the same
two spreading systems as in that manuscript. The scale of the
inner step satisfies $\|g\|^2\le16p$, with at least $m/64$ moderate
blocks of squared norm between $10^{-4}n$ and $4096n$.
The inner records are active. We want an outer point x to be
dangerous for the common family whenever $x,y=x+g,z=x+2g,w=x+3g$
is a scaled progression and the two inner records agree.

Use $P^2=n/(10^8s)$, $\delta=10^{-7}/P^2=10s/n$,
$h=P^{-1/2}$ and $\eta=2^{-10s}$. Write
$F(t)=(\{t\}-1/2)^2$, $\mathcal C=\{0\}\cup\{\pm2^{-l}:0\le l\le10s\}$,
and for $b\in\mathcal C$ set
$$
 F_b(t)=F(t-b),\quad
 T_b(t)=\frac{(h-\operatorname{dist}(t-b,\mathbb Z))_+^2}{2h},
 \quad G_b=F-T_0-T_b.
$$
We will only use large s, so $h<1/10$ and $h^4=1/P^2$.
A random family is one uniform shift $\sigma$ on the $p$-torus as
before, and the argument of every score on coordinate i of a
point v is $u_i(v)=v_i/P+\sigma_i$.

## Scores and loss at a crossing

For a function A use $D_d A(t)=A(t-d)-2A(t)+A(t+d)$.
The function $F_b(t)-t^2$ is a concave piecewise affine function
whose slope jumps by $-2$ at each $b+\mathbb Z$. Hence
$$
 L_b(t,d)=2d^2-D_d F_b(t)
    =2\sum_{c\in b+\mathbb Z} (|d|-|t-c|)_+.
$$
The function $F_b-T_b$ has continuous derivative everywhere and
second derivative at least $2-1/h$ on each smooth piece. Thus
$D_d(F_b-T_b)\ge(2-1/h)d^2$ by convexity after subtracting the
quadratic. Writing $G_b=(F-T_0)+(F_b-T_b)-F_b$ gives
$$
 D_d G_b(t)\ge L_b(t,d)-2d^2/h.                 \tag{1}
$$
With $t=u_i(y),d=g_i/P$, if the floors of $u_i(y)-b,u_i(z)-b$
differ, at least one cut lies between t and t+d (including endpoints).
Then $L_b(t,d)\ge2\operatorname{dist}(u_i(z)-b,\mathbb Z)$.

## The family law

Use the auxiliary one-coordinate density $e^F/Z$ of the earlier
paper. Write $\tau_b=\mathbb E_{\rm aux}(T_0+T_b)$.
We have $0\le T_0+T_b\le h$ and it is supported on measure at most
$4h$ of a period. As the auxiliary density is bounded by two,
$\mathbb E_{\rm aux}(T_0+T_b)^2\le8h^3$. Thus
$$
 \log\int_0^1 e^{G_b(t)}\,dt\le\log Z-\tau_b+4h^3.       \tag{2}
$$
This follows by $e^{-t}\le1-t+t^2/2$ for $t\ge0$.

Fix constants $A=10^7$ and $r=h^{3/2}$. Say a block is regular if
each coordinate is at distance greater than $\eta$ from the
integers, and for every cut b the following two conditions hold.

* At most $100 n r$ coordinates are within distance r of $b+\mathbb Z$.
* The mean of $T_0+T_b$ differs from $\tau_b$ by at most $h^3$.

Under independent auxiliary coordinates the first of the two conditions
fails for a given b with probability $O(1/(nr))$ by the variance
of a count whose mean is at most $4nr$. The second failure probability
is at most $8/(nh^3)$. Since $n\ge K^{1/10}$, $n\le K^3$ and there
are $O(s)$ cuts, the total failure probability including the $4n\eta$
term is at most $1/4$ for large s.

As in Section 5 of torus-centres.tex, one band $[a,a+\delta]$ of
mean F score has auxiliary probability at least $\delta/4$ jointly
with regularity. Goodness means all blocks regular with mean F
in this band. Hence for uniform shifts the probability G of goodness is at
least $(\delta/4)^m Z^p e^{-p(a+\delta)}$. A good block has all its
mean $G_b$ scores within $2h^3$ of $a-\tau_b$ because $\delta\le h^3$.

Declare a block deep if its mean F is at least $a+2\delta$, or for
some b its mean $G_b$ is at least $a-\tau_b+20 h^3$. A point is
dangerous if at least $m/64$ blocks are deep and either the global
mean F is at least $a+5\delta$ or some global mean $G_b$ is at least
$a-\tau_b+20 h^3$. Goodness excludes depth. The bound for the
first alternative follows as in the earlier paper. By (2) and
Markov the second for fixed b has probability at most
$Z^p e^{-p(a+16h^3)}$. Consequently the total probability B obeys
$$
 B/G\le(4/\delta)^m\left(e^{-4p\delta}
   +|\mathcal C|e^{-p(16h^3-\delta)}\right)\le e^{-m}.
$$
This uses $n\delta=10s$ and $\log(4/\delta)\le3s$.
The same sampling and local identification of the first good shift
as in Sections 3 and 5 of the torus paper costs $O(s+p/P)$ per
system and scale. The mean F threshold and Lipschitz bound in
that argument are unchanged. Equality of inner records forces a common
shift at the scale in use.

## Local and global words

For each b form the word of floors $\lfloor u_i(v)-b\rfloor$
modulo $K^5$. Use the selected shift. For the entire word of
length p store a colour separating Hamming distances from 1 to
$\lfloor A p r\rfloor$. For each of its length n blocks also
store a colour separating distances from 1 to $\lfloor A n r\rfloor$.
A greedy colouring of the word graph on length l costs
$O(s l r)$ bits since the closed neighbourhood has size at most
$\sum_{j\le A l r}\binom lj K^{5j}\le \exp(O(sl r))$
and $A$ is fixed, $l\in\{n,p\}\le K^3$. The cost over all cuts is
$O(ps^2 r)=O(ps^3/n^{3/8})$, also absorbing shift identification.
For the pair y,z at the relevant scale,
$|g_i|/P\le4\sqrt p/P$ so the residue comparison detects any
difference of actual floors.

Take a moderate block, or take the entire set of coordinates,
and call its length l. In either case
$\sum d_i^2\le4096 l h^4$ with $d_i=g_i/P$.
If there is any cut b where the floors differ anywhere in this
set, equality of records implies that they differ in more than
$A l r$ coordinates for that same b. By regularity at z at least
$(A-100) l r$ of these have distance greater than r to its cuts.
By (1) the mean $D_{d_i}G_b(u_i(y))$ is at least
$$
 2(A-100)r^2-8192 h^3 \ge 100 h^3 .
$$
As the good means at y,z for $G_b$ are within $2h^3$ of
$a-\tau_b$, the mean at x is at least $a-\tau_b+20h^3$.
In particular a changed word on a moderate block makes that
block deep at x, and a changed word anywhere gives the global
condition at x.

If no word changes on a moderate block, the integer and dyadic
cuts together with the $\eta$ separation give the no-wrap
extrapolation of the original proof. Thus the mean F at x is at
least $a-\delta+2\cdot 10^{-4}/P^2\ge a+2\delta$.
Every moderate block is therefore deep either way. If no word
changes globally the same no-wrap calculation on all coordinates
gives a mean F of at least $a-\delta+(2000/64)\delta>a+5\delta$.
Consequently x is dangerous in all cases. The short hitting list
of Section 3 now gives the same recursion with the new cost.

## Schedule

Use $L=2^\ell$ as in torus-centres.tex and
$D=2^{\lceil(9s+40\ell)/4\rceil}$, i.e.
$D\asymp K^{9/4}L^{10}$. First do the same root outer step with
child dimension $K^2$. For the subsequent cycles take
$\Lambda=\ell+M$, with M a large enough absolute constant, and
$Q_j=\lceil(3/2)^j\Lambda\rceil$. With $a_{-1}=b_{-1}=0$ put
$$
 A_j=12(j+1)\Lambda+Q_j,\quad B_j=10(j+1)\Lambda+Q_j,
 \qquad
 a_j=\min(\lceil1.02s\rceil,A_j),\quad
 b_j=\min(\lceil.80s\rceil,B_j).
$$
Use inner split exponent $a_j-a_{j-1}$, stopping with full outer
data if $a_j\ge1.02s$, and otherwise outer split exponent
$b_j-b_{j-1}$, stopping with full inner data if $b_j\ge.77s$.
There are $O(\log s)$ cycles. All splits are at least $2\ell$
for large s. Indeed a previous b is below $.77s$ and a previous
a differs from it by $O((\log s)^2)$. The truncated b has at
least $.03s$ room, and a has at least $.25s-o(s)$ room.
The dimension is always $\ge K^{.1}$ since $a+b\le1.82s+2$.

The multiplicity calculation in Section 6 is unchanged. For the
local cost of an inner step the ratio to D is at most
$$
 C_0^{2j+2} L^{j+4-10}2^{(3a_j-5b_{j-1})/8},
$$
since $K^3(K^2)^{-3/8}=K^{9/4}$. At $j=0$ the linear combination
of exponents is at most $39\Lambda$, and for $j\ge1$ it is at
most $(36-14j)\Lambda+3$, using $Q_j\le1.5Q_{j-1}+1$.
These terms sum to $O(1)$. For outer steps the ratio is
$C_0^{2j+3} L^{j+1} 2^{(b_j-a_j)/2}$ and $b_j-a_j\le-2(j+1)\Lambda$.
Choose M large enough to sum this series. The cost of list indices
is $o(D)$ as before since
$K^{o(1)}((D/K^2)2^{.80s+1}+2^{1.02s+1})=o(D)$.
The two possible leaf ratios are bounded by $K^{o(1)}$ times
$2^{s-a_j}$ and $2^{.75s-b_j}$, respectively. They are $o(1)$.
Thus the total is $O(D)$. With $q=1+6\cdot 2^K$,
$\log N_s\asymp K^{13/4} L^{10}$, giving
$$
 \log h(N)\ll (\log N)^{9/13}(\log\log N)^{40/13}.
$$
Interpolation between consecutive s works as in Section 6.
