# Fixed-length version of the shifted current calculation

This is an auxiliary calculation for the spectral approach in the research log.
Here the group is a finite abelian group of **odd order**. Write characters
additively in the frequency variable. Logarithms are natural. Integrals are averages and use
the usual normalized Fourier coefficients. Let
$F(x)=\sum_\xi w_\xi\cos(2\pi\xi(x))$ with $w_\xi\ge0$ not all zero,
using $\xi(x)\in\mathbb R/\mathbb Z$. Fix an even $M\ge2$.
There is one distribution on $M$ frequencies $\Lambda$ such that
simultaneously for all $\gamma$
$$
 \Pr[\gamma\in\operatorname{Span}_\pm(\Lambda)]
 \ge \frac{\mathbb E_x\left|\mathbb E_y (F(x)+F(y))^M
                           e^{-2\pi i\gamma(y)}\right|^2}
          {\mathbb E_x\left|\mathbb E_y (F(x)+F(y))^M\right|^2}.
 \tag{1}
$$
The span uses coefficients in $\{-1,0,1\}$, allowing repetitions in
the list.

## Proof of (1)

Expand $(F(u+v)+F(u-v))^M$ as the sum over ordered $M$-tuples $m$
of frequencies with weights $c_m=\prod_{j=1}^M(2w_{m_j})$ of
$$
 \prod_{j=1}^M\cos(2\pi m_j(u))\cos(2\pi m_j(v)).
$$
Let $a_m(\beta)$ be the probability that a sum of the tuple with
independent uniform signs equals $\beta$. The Fourier coefficient
at $(i,j)$ is $B_{ij}=\sum_m c_m a_m(i)a_m(j)$. It is a nonnegative
Gram matrix. Set $T_i=B_{ii}$. Draw $\beta$ with weights $T_\beta^2$
and then $m$ with conditional weights $c_m a_m(\beta)^2/T_\beta$.
The denominator $\sum_i T_i^2$ is positive since the constant
Fourier coefficient is positive.

If $a_m(\beta)$ and $a_m(\beta+2\gamma)$ are both positive, subtract
the two representations and divide by two in the group. Cauchy applied
on the common support gives the bound
$$
 \Pr[\gamma\in\operatorname{Span}_\pm(m)]\sum_i T_i^2
 \ge\sum_\beta B_{\beta,\beta+2\gamma}^2
                  T_\beta/T_{\beta+2\gamma}
 \ge \sum_\beta B_{\beta,\beta+2\gamma}^2.
$$
Omit zero denominators whose Gram entries vanish. The last inequality
pairs $\beta$ with $-\beta-2\gamma$ and uses the arithmetic-geometric
mean, with equality of the paired Gram entries by symmetry.

The invertible change $x=u+v,\ y=u-v$ sends frequency
$(\beta,\beta+2\gamma)$ to $(\beta+\gamma,-\gamma)$ and $(\beta,\beta)$
to $(\beta,0)$. Parseval in $x$ gives (1).

## A failure of a crude moment argument

One might hope that the ratio in (1) is always comparable to the
corresponding ratio for $F(y)^M$ alone, even at lengths above the
logarithm of the inverse density of a large level set. This comparison
fails. Take cyclic groups of orders $Q=3^{M/2}$ and $J=27^M$, and on
their product put
$$
 F(a,b)=1_{a=0}+10\cdot1_{b=0}.
$$
This has nonnegative Fourier coefficients. Use any nontrivial character
$\gamma$ from the first factor. The coefficient of $F^M$ at this
character divided by its mean is
$$
 \frac{J-1+11^M-10^M}{J-1+11^M+(Q-1)10^M}\longrightarrow1.
$$
For $z=F(x)$ the inner numerator coefficient in (1) equals
$$
 ((J-1)((z+1)^M-z^M)+(z+11)^M-(z+10)^M)/(QJ).
$$
For $z=10$ or $11$, the inner denominator mean is at least $z^M$,
and the absolute ratio is at most
$$
 \frac{(11/10)^M}{Q}+\frac{(21/10)^M}{QJ}=o(1).
$$
The contribution of these two types to the outer denominator is at
least $10^{2M}/J=(100/27)^M$. For $z=0$ or $1$ the absolute
numerator coefficient is at most
$2^M/Q+12^M/(QJ)$, whose square is negligible compared to
$(100/27)^M$. Thus the right side of (1) tends to zero exponentially.

Here $\{F\ge1\}$ has density $1/Q+1/J-1/(QJ)$ and the logarithm of
its reciprocal equals $(\log3)M/2+o(1)<M$.

### What happens to the actual law

The adversarial review suggested the following refinements. Let
$H=10\cdot1_{b=0}$ and write $D_F=\sum_i T_i^2$ and
$D_H=\sum_i (T_i^H)^2$ for the analogous quantity using just that
summand. Label frequencies by the originating summand. In particular
zero occurs twice. All Gram entries increase weakly when passing from
$H$ to $F$. Thus the probability of drawing entirely from $H$ is
$$
 \sum_i T_i T_i^H/D_F\ \ge\ D_H/D_F.
$$
This event precludes all nonzero first-factor characters.

We have $D_H\ge100^M/J$. For $z=10$ the inner mean in the denominator
of (1) is $10^M(1+O(1.1^M/Q+2.1^M/J))$. The case $z=11$ contributes
a relative $O(1.21^M/Q)$ to $D_F$ compared with $100^M/J$, using
the same estimate with 11 in place of 10. For $z=0,1$ the mean is
bounded by $1+2^M/Q+12^M/J$, so their relative contribution is
$O((36/100)^M)$. This gives
$$
 D_F=(100/27)^M(1+O(0.70^M)).
$$
The capture probability of the specified law itself therefore tends
to zero exponentially.

One can instead fix $\beta=0$ in the second sampling step. Writing
$K(x,y)=(F(x)+F(y))^M$, Cauchy gives a capture probability at least
$$
 \frac{B_{0,2\gamma}^2}{T_0T_{2\gamma}}
 \ \ge\ \frac{|\widehat K(\gamma,-\gamma)|^2}{\widehat K(0,0)^2}
$$
when the denominators are nonzero. This uses $K\ge0$. If both first
coordinates are zero and both second coordinates nonzero, the
contribution to the mean of $K$ is $(1-1/J)^2 2^M/Q^2$ and the phase is 1.
The complement contributes at most
$O(1/Q+12^M/J+22^M/J^2)=o(2^M/Q^2)$ to the mean. This choice of
$\beta$ succeeds on the example. Neither calculation rules out
a general theorem about short spans.

### Limit on changing the conditioning index alone

In a variant suggested in the same review, for any fixed integer
$C\ge1$ put
$$
 Q=7^{M/2},\qquad h=3^{C+3},\qquad J=(3h)^M,\qquad
 F(a,b)=1_{a=0}+h1_{b=0}.
$$
Again $\log Q<M$ and the normalized coefficient of $F^M$ tends to 1
at every nonzero first-factor character, since $\sqrt7/3<1$.
Allow any nonzero polynomial $P$ of degree at most $CM$ with
nonnegative coefficients in place of the $M$-th power. The expansion
for $P(F(u+v)+F(u-v))$ gives the same Gram interpretation with
variable tuple length. For any distribution on conditioning indices
$\beta$ with $T_\beta>0$, consider the **Cauchy lower bound**
$$
 \mathbb E_\beta
 \frac{B_{\beta,\beta+2\gamma}^2}{T_\beta T_{\beta+2\gamma}},
 \tag{2}
$$
using zero for a zero denominator. Choose this distribution independently
of the target. Averaged uniformly over nonzero
$\gamma=(t,0)$ this is exponentially small in $M$, uniformly in both
the polynomial and the distribution. This assertion concerns the
bound (2) alone.

Write $\beta=(r,s)$ and exclude $t=-r$ at cost at
most $1/(Q-1)$ by Gram positivity. Let $U_{R,S}$ be the Fourier
coefficient of $(F(x)+F(y))^k$ at a pair of characters with supports
$R,S\subset\{A,H\}$ on the two cyclic factors. Its value depends only
on those supports, and decreases weakly on enlarging either one.
Indeed expand in the four coordinate indicators. A monomial's Fourier
coefficient equals its mean if it includes all indicated coordinates
and is zero otherwise. For $k=0,1$ all mixed coefficients vanish.

For $2\le k\le CM$ put $L=(h+1)^k-h^k-1\ge h^{k-1}$.
When $s=0$ the two diagonal elements are at least
$U_{A,\varnothing}\ge\max(1/Q,L/(QJ))$. The off-diagonal element is
$U_{A,A}$ since the transformed frequencies are $(r+t,0),(-t,0)$.
It is at most
$$
 Q^{-2}\left(2^k+2(h+2)^k/J+(2h+2)^k/J^2\right).
$$
This follows by restricting to points where the two first-factor
coordinates vanish and dropping the requirement on which monomials
occur. If $s\ne0$, both diagonals are at least
$U_{AH,\varnothing}\ge L/(QJ)$. The off-diagonal is $U_{AH,A}$,
bounded by
$$
 (Q^2J)^{-1}\left((h+2)^k+(2h+2)^k/J\right).
$$

For the term $2^k/Q^2$ use $1/Q$ up to $k=4M/3$ and $L/(QJ)$
above it. The ratios are bounded by
$(2^{4/3}/\sqrt7)^M$ or $h[3h(2/h)^{4/3}/\sqrt7]^M$, respectively.
For the remaining terms use $L/(QJ)$, giving at most a fixed
multiple (depending only on C) of
$$
 \left(\frac{(1+2/h)^C}{\sqrt7}\right)^M+
 \left(\frac{(2+2/h)^C}{3h\sqrt7}\right)^M.
$$
Every base is less than one. In particular $h\ge81$,
$2C/h\le2/81$, and $(2+2/h)^C\le3^C$.
The off-diagonal is thus exponentially small compared to each
diagonal. These comparisons persist under positive linear combinations
with the same constants. Averaging proves the assertion.

[Exact controls](../experiments/fixed_moment.py) cover (1), the
first two-spike example, the bound for the actual law and the effect
of conditioning at zero. The variable-polynomial argument is analytic.
