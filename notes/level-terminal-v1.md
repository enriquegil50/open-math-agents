# Using the level sets before splitting an energy witness

This draft uses the notation of [Splitting energy witnesses in Roth's
theorem](../paper/paired-shifts.tex). Replace its cutoff by
$$
 H_*=L^{6/17}(\log L)^4.
$$
The parts preceding Section 7 are unchanged up to the resulting
powers. In particular at the start of the terminal procedure there is
a nonnegative function $f=\sqrt\beta\,\mu_{A'}*\eta_0$, where
$\eta_0$ is a probability density, with
$$
 \|f\|_2^2\le e^{H_*},\qquad Q_f(W)=\|f*\mu_W\|_2^2\ge 1.04,
 \qquad W\subset D_{1-\kappa/d},\quad \ell_D(W)\le C_1L^2 .
$$
Here and below $\ell_D(W)=\log(2|D|/|W|)$ on any current regular Bohr
domain $D$. A singleton point mass with the group normalization is
allowed for $\eta_0$. We use the old Section 7, in particular its
approximation by translated maxima, and give a new terminal procedure.

## The budget

Use $p=37/16$, $r=17/16$, $a=p-r=5/4$, $b_0=a+1=9/4$,
$\eta=10^{-12}$. The state is
$$
 \|f\|_2^2\le e^{B+u},\quad Q_f(W)=b\ge e^B,\quad
 W\subset D,\quad \ell_D(W)\le P,\quad u,v>0 .
$$
Start with $P=C_1L^2$, $B=\log(1.04)$, $v=B/2$ and $u=H_*$.
Maintain $B+u\le H_*+\log(1.04)$ and never decrease $B-v$ except
for the small top-ups of $v$ specified below. We seek a regular
Bohr set $T$ giving $Q_f(T)\ge e^{B-v}$ at the last state. Each
function in the procedure is the initial one convolved with
probability densities. The same lower bound for $Q_f(T)$ at the
initial function follows by contraction.

Write
$$
 x=u/v,\qquad U=\frac{x}{x+\eta},\qquad
 F(u,v)=\frac{u^r}{v}(\eta+x)^a,\qquad
 g=2r+2x+2aU(1+x).
$$
Our budget is $P F(u,v)$. The cost of lowering $B$ by $2t$ while
fixing $B-v,B+u$ is controlled by
$$
 R(t)=\frac{F(u,v)}{F(u+2t,v-2t)}
       \ \ge\ 1-\frac{gt}{u}\qquad (0\le 2t<v).          \tag{1}
$$
In fact $R(0)=1$, $R'(0)=-g/u$ and the function is convex. Up to
a constant it is the product of $(u+2t)^{-r}$,
$(v-2t)^{a+1}$ and $(u+\eta v+2(1-\eta)t)^{-a}$, each positive,
decreasing and convex. Notice also $g\asymp 1+x$ and $g\ge2x+2r$.

A cut $y\in(0,1)$ at log energy $B+yu$ gives two possible ratios
of old to new weights, before accounting for small errors,
$$
 A(y)=\frac{F(u,v)}{F((1-y)u,v+yu)}
 =\frac{(1+xy)^{b_0}}{(1-y)^r(1-(1-\eta)Uy)^a},\qquad
 C(y)=\frac{F(u,v)}{F(yu,v)}
 =\frac{1}{y^r(1-(1-y)U)^a}.
$$
The elementary estimate we need is
$$
 A(y)+C(y)\ge 1.005(2+g).                               \tag{2}
$$

### Verification of (2)

If $x<.001$, put $w=(1-\eta)U$. By convexity of
$z^{-r}(1-w+wz)^{-a}$ on $0<z<1$ (a product of positive decreasing
convex functions), the sum is at least
$$
 2^{1+r}(1-w/2)^{-a}\ge 2^{1+r}(1+aw/2).
$$
Here $2^{1+r}>4.17$. This affine lower bound in U exceeds
$1.005(2+2r+.002+2aU(1+.001))$ at $U=0,1$.

For $x\ge.001$, if $xy<10^{-6}$ we have
$C\ge (x/(10^{-6}+\eta))^p$ by $y\le(yx+\eta)/(x+\eta)$.
This suffices since $2+g\le 2+2p+2b_0x$. If $y\ge.6$, monotonicity
gives $A(y)\ge .999(1+.6x)^{b_0}/(.4)^p$, using
$1-(1-\eta)U\le 2\cdot10^{-9}$. The tangent bound
$(1+.6x)^{b_0}\ge1+.6b_0x$ now suffices.

In the rest, $xy\ge10^{-6}$ and $0<y\le .6$. We have
$1-(1-\eta)Uy\le (1-y)(1+10^{-8})$ and
$1-(1-y)U\le y(1+10^{-6})$. Thus it suffices to show
$$
 \frac{(1+xy)^{b_0}}{(1-y)^p}+y^{-p}
 \ge \lambda(2+2p+2b_0x),\qquad \lambda=1.01.            \tag{3}
$$
Set $t=1+xy$ and minimize over all $t\ge0$. The minimum of
$t^{b_0}(1-y)^{-p}-2\lambda b_0t/y$ equals
$-a(2\lambda/y)^{b_0/a}(1-y)^{p/a}$. After multiplication by
$y^p$, the desired nonnegative difference is therefore bounded below by
$$
 1+y^{21/16}(4.54-6.70y)-4.435\,y^{41/80}(1-y)^{37/20}.
$$
Both nonconstant terms without signs are unimodal on $[0,.6]$.
For the positive one take the smaller endpoint value. For the other
one use the maximum at $41/189$ if in the interval, and otherwise
the larger endpoint value. Here are lower bounds for the first and
upper bounds for the second in thousandths. Each comparison can
be made by taking integer powers.

| left | right | lower | upper |
| ---: | ---: | ---: | ---: |
| 0 | .065 | 0 | 965 |
| .065 | .090 | 113 | 1085 |
| .090 | .110 | 166 | 1154 |
| .110 | .125 | 209 | 1194 |
| .125 | .140 | 241 | 1225 |
| .140 | .155 | 272 | 1250 |
| .155 | .200 | 303 | 1287 |
| .200 | .550 | 387 | 1290 |
| .550 | .600 | 265 | 746 |

This proves (3) and (2).

## A level-set alternative to the splitting lemma

In a nonterminal state assume
$$
 u>(\log\log L)^2,\quad v\ge (\log L)^{-2},\quad P>L^{3/4}.
$$
Set
$$
 t_0=u/g,\quad \sigma=10^{-12}t_0,\quad
 \delta=10^{-4},\quad e_0=\delta^3\min(1,\sigma),\quad
 \xi=10^{-20}.
$$
Thus $t_0\asymp\min(u,v)$ and $2t_0\le v/b_0$ since
$U(1+x)\ge x$. Write $h=f*\mu_W$ and $p_*(z)=\mathbb E_y f(y)h(y+z)$,
of mean $b$ on $W$. Maintain an index $i$ with
$W\subset D_{1-\kappa/d+i\kappa/(dL^2)}$, starting with $i=0$
when a fresh reference domain is chosen. We can arrange this initially
by running the earlier domain sequence $H_i$ in the old proof with
$2\kappa$ instead of $\kappa$ in its definition and stopping before
half of that sequence is used. All those estimates allow this by
taking $\kappa$ smaller. Take a regular $D'$ shrinking the current
$D$ by a factor in $[\kappa/(8dL^2),\kappa/(4dL^2)]$. Here d is its
rank. In alignment use $D^-=D'_{1-\kappa/d}$ of size at least
$.99|D'|$ by regularity. At each step staying in $D$, including
a level move, increment $i$. There will be only $O(\log L)$ steps.
Then $W+D^--D^-$ lies in
$D^+=D_{1-\kappa/d+(i+1)\kappa/(dL^2)}\subset D$.
For a move into $D'$ the new witness lies in $D^-$ and we reset $i=0$.

For $\sigma\le t\le t_0$ put
$S_t=\{z\in D^+:p_*(z)\ge b e^{-t}\}$. If one nonempty $S_t$
satisfies
$$
 \ell_D(S_t)\le (1-\xi)P R(t),                     \tag{4}
$$
use $W'=S_t$ with the unchanged reference domain $D$. Cauchy with $h$ gives
$Q_f(W')\ge b e^{-2t}$. The new parameters
$B'=B-2t,u'=u+2t,v'=v-2t$ and $P'=\ell_D(W')$ preserve
the target while multiplying the budget by at most $1-\xi$.

### Fewer samples when there is no such level

Suppose now that (4) never holds. Use the paired functions from
Section 7 of the old proof with $s=t_0,\epsilon=e_0$. Denote their
correlation by $q$ and their sum of products of suprema by $R_*$, so
$$
 q\le p_*+e_0 b e^{-t_0},\quad
 b_*=\mathbb E_W q\ge(1-2e_0)b,\qquad
 \log(R_*/b_*)\le u+t_0+O(\log(2+u)+\log(1/e_0)).
$$
The last error is $o(u)$ uniformly by the nonterminal thresholds.
Use
$$
 m=\lceil(1+5\delta)P/t_0\rceil
$$
independent tests as in that proof. A point $z$ passes them all
with probability $(q(z)/R_*)^m$. Write $C_*$ for the passing set in
$W$ and $J_*$ for the number of passing points in $D^+$ where
$p_*<b e^{-\sigma}$. We claim
$$
 \mathbb E J_*\le(e_0/16)|W|(b_*/R_*)^m
 \le (e_0/16)\mathbb E|C_*|.                           \tag{5}
$$
The last inequality is Jensen. For the first take the grid of
intervals $[t,t']$ from $\sigma$ to $t_0$ with mesh at most
$\delta\sigma$, using $O(10^{12}/\delta)$ intervals.
For $b e^{-t'}\le p_*< b e^{-t}$ we have
$q/b_*\le \exp(-t+5e_0)$ and the number of points is at most
$2|D|\exp(-(1-\xi)P R(t'))$. Divide the corresponding expectation by
$|W|(b_*/R_*)^m$. By (1) and $P\ge\ell_D(W)$ the log ratio is at most
$$
 \xi P+Pt'/t_0-m(t-5e_0)\le -2\delta (t/t_0)P.
$$
This uses $e_0\le \delta^3\sigma$ and $\xi\le \delta\sigma/(100t_0)$.
For $p_*<b e^{-t_0}$ the same upper bound with $t=t_0$ follows
using at most $|D|$ points. Since $P>L^{3/4}$, summing proves (5).

Retain samples with $C_*\ne\varnothing$ and $J_*\le e_0|C_*|$.
The same alignment as in Section 7 now gives $V\subset W$ and
$X\subset D^-$ with
$$
 Q_f(\mu_V*\mu_X)\ge e^{-4\sigma} b,\qquad
 P_1+P_2\le(1+.001)(2+g)P,                            \tag{6}
$$
where $P_1=\ell_D(V)$ and $P_2=\ell_{D'}(X)$.
Indeed fix indices and thresholds retaining expected size at least
$|W|(b_*/R_*)^m/2$. Average the vector of sample locations over
common translates by $t\in D^-$. For one vector of locations the
sample locations are $z-(t,\ldots,t)$ for a fixed z. The
sum of the retained sizes for $t\in X$ is at least
$|D^-||W|(b_*/R_*)^m/2$. Choose the largest passing set as
$V=C_*(t_*)$. Then $V+t-t_*$ passes for every $t\in X$ and lies in
$D^+$. Indeed $C_*(t)\ne\varnothing$ certifies the first test and the
second arguments are unchanged. At most $e_0|C_*(t)|\le e_0|V|$ points
are bad by the count on all of $D^+$. At least $1-e_0$ of its points have
$p_*\ge e^{-\sigma} b$. Apply Cauchy to $f*\mu_V*\mu_{X-t_*}$ and $h$. Translation does not
change the norm. This gives the first
bound of (6), since $(1-e_0)^2e^{-2\sigma}\ge e^{-4\sigma}$.
For the second use
$$
 P_1+P_2\le P+O(1)+m(u+t_0+o(u))
 \le [1+(1+5\delta)(g+1)+o(1)(g+1)]P .
$$
Here $u=O(H_*)=o(P)$ and $|D^-|\ge .99|D'|$.

### Using the sum of costs

Take $y$ in the interval
$[10^{-4}/(1+x),1-10^{-4}]$ such that
$$
 A(y)\ge 1.002 P_1/P,\qquad C(y)\ge 1.002 P_2/P.
$$
At the left endpoint $C\ge 10^{4r}(1+x)^r$ and at the right
endpoint $A\ge10^{4r}(1+.9999x)^{b_0}$, larger than required.
The choice follows from continuity, (2), and
$1.002\cdot1.001<1.005$.

If $Q_f(V)\ge e^{B+yu}$, keep $f$ and use $V$ in $D$ with
$P_1$ and data $B+yu,(1-y)u,v+yu$. Otherwise use
$f*\mu_V$ and $X$ in $D'$ with $P_2$ and data
$B-4\sigma,yu+4\sigma,v-4\sigma$. These assertions follow from
(6) and the failed energy threshold. Both choices preserve the
target, and the sum of B and u never increases.
In the second case the weight is at most $1.0001F(yu,v)$ because
$$
 \frac{4\sigma}{yu}\le\frac{4\cdot10^{-8}(1+x)}{g},
 \qquad 4\sigma/v\le 4\cdot10^{-12}x/g.
$$
This proves that the budget is reduced by a factor at most
$1-\xi$ also when no level is used.

## Stopping and accounting

After every move replace $v$ by $\max(v,(\log L)^{-2})$.
This only decreases the budget, and each replacement lowers the
target by at most $(\log L)^{-2}$. While $B-v\ge .01$ the
parameters $u,v$ are at most $H_*+1$. The initial budget is
$O(L^2 H_*^p)$. In a nonterminal state the budget exceeds
$\eta^a L^{3/4}/(H_*+1)$ for large $L$, by $u>1$.
Consequently within $O(\log L)$ moves one must reach
$P\le L^{3/4}$ or $u\le (\log\log L)^2$.
This argument applies up to any first failure of $B-v\ge .01$
or exhaustion of the domains, and excludes both since the
cumulative top-ups are $o(1)$ and $i\le O(\log L)<L^2$.

Upon stopping, $u\ge(\log L)^{-3}$ for large $L$. A level step
increases $u$. In a split the new $u$ is at least
$10^{-4}u/(1+x)\gg\min(u,v)$ by the allowed range of $y$.
All the quantities needed for domain changes stay polynomially
bounded, including P by the budget bound.

If $u\le(\log\log L)^2$, apply local Chang to $W$ at
$\theta^2=\min(v,1)e^{-u}/100$, $\tau=\min(v,1)/100$ as in
the stopping rule in the old Section 8. This yields
$$
 Q_f(T)\ge e^{B-\min(v,1)},\qquad
 \text{added rank}\ \ll P e^u/\min(v,1).
$$
The final displayed exponent is at least $.01$ and
$\gg \max(1,v)$, using $B\ge v+.01$. The rank is
$$
 \ll \max(1,v)L^{2+o(1)}H_*^p
$$
since $F(u,v)\ge u^r\eta^a/v$ and $u^{-1},v^{-1}$ are
at most polylogarithmic.

If $P\le L^{3/4}$, we can instead use the old Section 8 as
a fallback. Take $P_0=L^{3/4}$, $u$ as given, and replace $v$
by $\min(v,.004)$, so $0<v\le B/2$ and $B-v\ge .01$.
The unbalanced part and the balanced part there yield rank
per unit of actual log density gain
$$
 \ll L^{3/4+o(1)}(H_*+1)^{3.82}.
$$
For clarity on the change of parameters, the only need for the
lower bound $P_0\ge C_1L^2$ in those two arguments is to absorb
the rounding of the number of samples and to ensure
$P_0\ge20u$ in the balanced part. Here $P_0\ge L^{3/4}\gg H_*+1$
throughout. The gap ceiling becomes $H_*+1$. The fallback budgets
only increase and the gaps only decrease. The unbalanced part starts at a value of $v$ bounded
below by $(\log L)^{-2}$. Thus the bound labelled 'unbalanced'
in that section still multiplies the initial quantity by $L^{o(1)}$
in total. The initial quantity there is at most
$L^{3/4+o(1)}(H_*+1)^{3.82}$. In the exit estimate this replaces
$L^{2+o(1)}H_*^{3.82}$. The comparison with the actual gain works
since the final $B-v$ is at least $.01$ and at least the allowed
loss at the end of the unbalanced part. One can use the fallback
only when $u>(\log\log L)^2$, if preferred.

As in that argument, the final energy estimate transfers by
contraction to $\beta\|\mu_{A'}*\mu_T\|_\infty$, and
$\alpha'\ge(1-10^{-4})\alpha$. The actual log gain is bounded
below by an absolute positive constant. The additional rank per
unit of gain in either stopping case is
$$
 \ll L^{2+o(1)}H_*^{37/16}\ll L^3/\sqrt{H_*},
 \qquad
 (37/16+1/2)(6/17)=135/136<1 .
$$
There are only $O(\log L)$ changes of domain, with each radius
multiplied by at least $(2dL)^{-C}$, including the final Chang
step. The old iteration gives
$\log n\ll L^5(\log L)^2/\sqrt{H_*}=L^{82/17}$.
This proposes
$$
 \log(N/r_3(N)),\ \log h(N)\gg(\log N)^{17/82}.
$$
