# Averaging the perturbations in the inner record

This draft replaces the local inner construction in
[the first Voronoi draft](voronoi-inner-v1.md). Retain the setting
and first rescaling of that draft and Section 3 (spreading, families,
lists and children) of [Rounding the cuts](../paper/rounded-cuts.tex).
In particular $K=2^s,\ p=mn\le K^3$, with $n\ge K^{1/10}$ a power of
two, and the checking step $d=z-y$ has squared length $O(ms)$ globally
and between $10^4s$ and $4096\cdot 10^8s$ on each moderate block.
The claimed local cost at an inner node, over all systems and scales,
is now $O(Km n^{7/12}s^{5/4})$. This would give

$$
 \log h(N)\ll (\log N)^{13/19}(\log\log N)^{46/19}.
$$

## Cloud law

Split each block into $t=n/b$ cells of dimension $b$, a power of
two within a factor two of $n^{1/6}s^{1/2}$. Put

$$
 h=(s b/t)^{1/4},\quad r=h^{3/2},\quad \eta=2^{-20s},
 \quad H=2\log(Cs)
$$

for a sufficiently large absolute $C$. Thus $t h^3=s b/h$ and

$$
 s t r\asymp s\sqrt{bn}\asymp n^{7/12}s^{5/4}.
$$

The symbol $h$ without argument is only a smoothing width.
In each cell take a cloud of centres with intensity the reciprocal
of the volume of a radius $\sqrt b$ ball, independently across cells.
That is, in a large cube take a Poisson number of points of mean
intensity times its volume, then draw that many points independently
and uniformly. The cube contains the balls of radius
$\sqrt{2b+H+20}$ around all inputs. These clouds constitute a family.
Use the entries $A_i(v)=\|v-c_i\|^2-b$ and set

$$
 F(v)=\min(H,\min_i A_i(v)),\qquad Z=\mathbb E e^F.
$$

Use $\min\varnothing=+\infty$ in this definition. Write the tilted law of the cell with weight $e^F/Z$ using a
subscript $*$. On $[-b,b+H+10]$ the expected count of entries
at most $u$ is $J(u)=(1+u/b)^{b/2}$. Disjoint ranges give independent
Poisson counts. Indeed conditioning on the total count gives the
multinomial law, and summing cancels its factorials against the
Poisson weights. Conditional on the counts, the locations in each
range are independent samples from the restricted normalized intensity.

The minimum before clipping, on $u<H$, has density $J'(u)e^{-J(u)}$.
Conditional on its value $u$, the remaining entries above it still
have independent Poisson counts with the same intensities. This follows
by designating one sample as the minimum in the density calculation.
The choice of this sample changes the coefficient $1/j!$ into
$1/(j-1)!$ at total size $j$, and requiring the others above $u$
gives the void factor $e^{-J(u)}$.

For $-b\le u\le H+5$ we have $J(u),J'(u)\ll e^{u/2}$ by
$1+x\le e^x$ (use the exponent $b/2-1$ for the derivative).
Also $J(u)\gg e^{u/2}$ for $0\le u\le H+5$, since $H^2/b=o(1)$.
Thus $Z\ge\mathbb P(F\ge0)=e^{-1}$ and all fixed positive
exponential moments of $F$ are bounded, also after tilting, by
the superexponential upper tail.

When $F\le H-2$, let $c$ denote its winning index, using a fixed
tie rule. Write $g_i=A_i-F$ and $N=\#\{i:g_i\le2\}$. For any fixed
integer $k\ge0$ and interval $I\subset[0,2]$,

$$
 \mathbb E_*\left[1_{F\le H-2} N^k
     \sum_{i\ne c} 1_{g_i\in I}\right]\ll_k |I|.                      \tag{1}
$$

To see this condition on $F=u$. The other count in $[0,2]$
is Poisson of mean at most $C' e^{u/2}$. The count singled out
in $I$ has intensity at most $C'e^{u/2}|I|$. Selecting one of its
entries leaves again the Poisson law and adds one to the count
inside the moment, by the same factorial calculation. Its $k$th
moment, including the two designated entries, is $O_k(1+e^{ku/2})$
by expanding into falling factorials. Integrate with the moment
bounds just proved.

## Scores with smoothed gradients

Use tests indexed by $\tau=0$ and by the dyadic numbers $2^{-j}$
for $0\le j\le20s$. In a test draw $\xi$ uniformly in $[0,1]$.
Given $\xi$, mark each centre independently with probability $\xi$.
Subtract $\tau$ from the marked entries to get $A_i^\omega$,
where $\omega$ records these choices at the given test. For a fixed
cloud and cell, subsequent averages over $\omega$ use this same
mask for every argument. No masks need to be recorded or sampled
in the family.

At points with $F\le H-2$, define $F^\omega=\min_i A_i^\omega$.
Let $J_v$ consist of indices with $A_i(v)\le H+2$.
For probability vectors $\alpha$ supported on $J_v$ set

$$
 \bar c_\alpha=\sum_i\alpha_i c_i,\qquad
 V(\alpha)=\sum_i\alpha_i\|c_i-\bar c_\alpha\|^2,\qquad
 S^\omega(v)=\min_\alpha\Big(\sum_i\alpha_i A_i^\omega(v)
                 -\epsilon V(\alpha)\Big),\qquad
 \epsilon=\frac{h}{100b}.
$$

Write $T^\omega=F^\omega-S^\omega$ and
$T_\tau=\mathbb E_\omega T^\omega$. At other points set all corrections
to zero. Every centre in $J_v$ lies within $2\sqrt b$ of $v$.
Consequently $0\le T^\omega\le h$. Further, a minimizing vector
can put weight only on entries within $h$ of $F^\omega$. Otherwise
move a small amount of weight from such an entry to a winner. The
directional derivative of the variance is the difference of the
two squared distances to $\bar c_\alpha$, of magnitude at most
$16b$. Thus the objective decreases. This proof works also if the
list is enlarged with centres still within $2\sqrt b$ of $v$.

If the correction is positive, two modified entries are within $h$
of the minimum. Both are among the $N$ centres with $g_i\le2$.
The probability that some pair there has original difference
within $h$ of a specified value in $[-1,1]$ is $O(h)$ jointly with
$F\le H-2$. Pairs including $c$ are covered by (1). For two other
entries use the ordered-pair intensity after conditioning on $F=u$,
bounded by $O(e^u)$ on the square of side two, and integrate. Apply
this to $0,\tau,-\tau$. Thus for

$$
 G_\tau=F-T_0-T_\tau,\qquad a_\tau=\mathbb E_*(T_0+T_\tau)
$$

we have

$$
 \mathbb E_*(T_0+T_\tau)^2\ll h^3,\qquad
 \log\mathbb E e^{G_\tau}\le\log Z-a_\tau+C_1 h^3 .                    \tag{2}
$$

The second estimate uses $e^{-x}\le1-x+x^2/2$ for $x\ge0$.
All the statistics here use bounded radii within the prescribed
cube, and their laws do not depend on the input.

## Good and dangerous points

For a cell with $F\le H-2$ define

$$
 W_\tau=\sum_{i\ne c,\ g_i\le2}
          \exp\left(-\frac{|g_i-\tau|}{N(N+1)r}\right),
$$

and set it to zero elsewhere. We have $\mathbb E_* W_\tau\ll r$
and $\mathbb E_* W_\tau^2\ll r$. In fact $W_\tau^2\le N W_\tau$,
and each exponential is
$O(N^4(1+|g_i-\tau|/r)^{-2})$. Use (1) with $k=5$ and integrate
this last kernel, whose integral is $O(r)$.

Require in each good cell that $F\le H-4$, that all gaps
$g_i$ for $i\ne c$ exceed $\eta$ and avoid the finitely many
dyadic thresholds (only exact equality is excluded there), and
that for each integer $0\le k\le b$ the number of real centres with
$A_i\le H+k+4$ be at most $s^3 e^k$. Each condition fails with
tilted probability $o(K^{-4})$ for large $C$ in $H$. For the
first use $\mathbb P(F>H-4)=e^{-J(H-4)}$ and the tilt at most
$e^{H+1}$. For the gaps use (1) and continuity. For the counts,
the Poisson mean is at most $C' s e^{k/2}$, so a union bound and
the usual factorial moment estimate $\mathbb P(X\ge l)\le
(e\mathbb E X/l)^l$ for a Poisson count apply.

In each block require also that for all $\tau$

$$
 \sum W_\tau\le C_2 t r,\qquad
 \left|\sum(T_0+T_\tau)-t a_\tau\right|\le t h^3 .
$$

Together with the cell requirements these still have tilted
probability at least $1/2$, for large absolute $C_2$. Indeed
Chebyshev over independent cells gives failure rates
$O((tr)^{-1})$ and $O((th^3)^{-1})$ per test. Both denominators
dominate $s$, and there are $O(s)$ tests. Finally require the
block sum of $F$ to lie in $[a,a+1]$ for a common $a$. The range
of that sum has length at most $2n$, so we can fix a band for
which all requirements hold with tilted probability at least
$1/(8n)$. A point is good when all blocks are good. Thus

$$
 G\ge (8n)^{-m} Z^{mt} \exp(-m(a+1)).                                 \tag{3}
$$

Depth means either that the $F$ sum is at least $a+20s$ or that
the $G_\tau$ sum for some test is at least
$a-t a_\tau+C_3 t h^3$, with $C_3>C_1+2$.
Goodness excludes depth. Danger means depth on at least $m/64$
blocks and passage of one of these tests globally, i.e. for the
sum across all cells divided by $m$. By (2), (3) and exponential
Markov, the ratio of danger to goodness is at most

$$
 (8n)^m\left(e^{m(1-20s)}
       +O(s)e^{m(1-(C_3-C_1)t h^3)}\right)\le e^{-m}.
$$

## Family and auxiliary point identification

Proceed as in the first Voronoi draft, Section
"A common family and a common auxiliary point", with these changes.
The family list uses threshold $ma-10^6 m\sqrt{ns}$ as before.
The sum of $F$ is now $2\sqrt{t m(b+H)}$-Lipschitz by truncation,
which still suffices since the step length is at most
$4\cdot10^4\sqrt{ms}$ and $H=o(b)$. In the list estimate replace
$4n$ by $8n$.

In the auxiliary comparison use $A_i-H$ in place of $A_i$ in
condition (4) of that draft. Increase the auxiliary radius to

$$
 R_0=c_0\sqrt{mn/(bs)}
$$

for a sufficiently small absolute $c_0>0$. Specifically the
tail bound for a unit projection at threshold $D$ is
$C'\sqrt p\exp(-c b s D^2/c_0^2)$. Requiring every coordinate
of the displacement to have magnitude at most $.01/\sqrt b$ has
failure probability $o(1)$ over $p\le K^3$ coordinates. For
$A_i-H\le b$ the norm of $v-c_i$ in the cell is at most $\sqrt{3b}$.
Use $k=\lfloor(A_i-H)_+\rfloor$ and require its scalar product
with the displacement to be at most $.004(1+k)$ in magnitude.
The union bound costs at most

$$
 C' p^{3/2}\sum_{k\ge0} s^3 e^k\exp(-c' s(1+k)^2/c_0^2)=o(1).
$$

For $A_i-H>b$ the cell norm bound alone suffices by the same
quadratic expansion. The auxiliary list therefore works as before
with enlarged radius $R_0+10^6\sqrt{ms}$ and record cost
$O(m\sqrt{bn}\,s)$.

At the checking scale equal inner records now give, in each cell,
$\|z-y\|\le .02$ and
$|A_i(z)-A_i(y)|\le .03(1+(A_i(y)-H)_+)$ for all centres.
They give the same with $y,z$ reversed. Since
$A_i(x)=2A_i(y)-A_i(z)+2\|z-y\|^2$, every cell with good $y,z$
has $F(x)\le H-3$. Every centre in any of $J_x,J_y,J_z$ is in
the ball $A_i(y)\le H+4$, hence within $2\sqrt b$ of each point.
For instance if $A_i(y)>H+4$ its drop to either $x$ or $z$ is
at most $.03(1+A_i(y)-H)$, leaving $A_i>H+2$ at both. Thus use
the union of the three lists for all smoothed minima. By the
support property this does not change them since omitted centres
at a given point have score greater than $H+2$ there.

## A curvature estimate independent of the number of centres

In each cell write $D_d B(y)=B(y-d)-2B(y)+B(y+d)$ with $d=z-y$.
Set

$$
 L_\omega=2\|d\|^2-D_d F^\omega(y).
$$

For **any** winning index $i$ at $y$ in this test,

$$
 L_\omega\ge A_i^\omega(z)-F^\omega(z)\ge0.                           \tag{4}
$$

This follows by bounding $F^\omega(x)$ above by $A_i^\omega(x)$.
Put $L_\tau=\mathbb E_\omega L_\omega$.
Let $\alpha$ minimize the objective of $S^\omega(y)$ on the
common list. At other weights $\beta$ the objective at $y$ is
at least $S^\omega(y)+\epsilon\|\bar c_\beta-\bar c_\alpha\|^2$.
Indeed $-V(\beta)=\|\bar c_\beta\|^2-\sum_i\beta_i\|c_i\|^2$,
and the first derivative toward $\beta$ is nonnegative. At
$y\pm d$ one adds

$$
 \pm 2\langle y-\bar c_\beta,d\rangle+\|d\|^2 .
$$

Completing a square with the penalty gives

$$
 D_d S^\omega(y)\ge 2\|d\|^2-2\|d\|^2/\epsilon .
$$

As $G_\tau=S^0+\mathbb E_\omega(S^\omega-F^\omega)$
where $S^0$ denotes the unmodified smoothing, it follows that

$$
 D_d G_\tau(y)\ \ge\ L_\tau-C_4(b/h)\|d\|^2.                          \tag{5}
$$

## Encoding the near competitors

Within each block and also globally use the identification
device of Section 5 of the earlier paper. Use one word for
the winning indices $c$ of the unmodified scores. For each
positive threshold use the word of **sets** of indices

$$
 U_\tau(v)=\{i:g_i(v)<\tau\}.
$$

For a list on $l$ cells ($l=t$ or $mt$), take all words of the
following kind where the sum of cell prices is at most
$C_5 l h^3$, with $C_5$ a sufficiently large absolute constant.

* For the unmodified word, a candidate $i$ must have $g_i\le 2$
  at that cell of the input, with price $g_i$.
* For a positive threshold, a candidate is any subset $U'$ of
  $\{i:g_i\le2\}$ containing $c$, with price
  $\sum_{i\in U'\triangle U_\tau}|g_i-\tau|/(N(N+1))$.

The specified word belongs to its list. In both cases each list
has size at most

$$
 \exp(C_5 l h^3/r)\prod_{\text{cells}}(1+W_0)
 \quad\text{or}\quad
 \exp(C_5 l h^3/r)\exp\Big(\sum_{\text{cells}} W_\tau\Big),
$$

respectively. Weight each word by the exponential of minus the
total price divided by $r$. In the second case the weight sum
is a product over possible single changes and we use $1+x\le e^x$.
This gives log sizes $O(lr)$ by the good-block bounds, hence
$O(smtr)$ total bits for this system and scale.

Consider a moderate block, or the whole vector. For these $l$
cells suppose the unmodified words at $y,z$ differ. The winner
at $y$ in each cell is eligible at $z$. In fact if $g_i(y)\le1$
then $A_i(y)\le H-3$ and $g_i(z)\le1+.06<2$ by the auxiliary
comparison at the winners and at $i$. The word at $y$ cannot
belong to the list at $z$ by the matching records. Thus (4)
gives $\sum L_0>C_5 l h^3$.

Otherwise the unmodified winners agree everywhere in the group
of cells considered. Suppose the sets for some $\tau>0$ differ.
In a single cell let $\mathcal N=\{i:g_i(z)\le2\}$ and
$N_z=|\mathcal N|$. Both sets $U_\tau(y),U_\tau(z)$ are contained
in $\mathcal N$ by the preceding comparison and contain the common
winner. For each index $i$ in their symmetric difference, the event
that it is marked and all other indices in $\mathcal N$ are
unmarked has probability

$$
 \int_0^1 \xi(1-\xi)^{N_z-1}d\xi=\frac1{N_z(N_z+1)} .
$$

On this event the two modified winners are $i$ and $c$ in some
order. Marked indices outside $\mathcal N$ cannot win at either
point since their gaps exceed the threshold. Ties at the threshold
are excluded by goodness. Thus the right side of (4) is
$|g_i(z)-\tau|$. These events are disjoint in $i$, and (4)
always gives nonnegativity. Consequently $L_\tau$ bounds the full
price of $U_\tau(y)$ at $z$ from above. Again the word of $y$
must be outside the list at $z$, so $\sum L_\tau>C_5 l h^3$.

In both cases (5) gives summed second difference for $G_\tau$ at least

$$
 C_5 l h^3-O((b/h)sl/t)= (C_5-O(1))l h^3.
$$

Both input sums lie within $2l h^3$ of $l(a/t-a_\tau)$, so for
large $C_5$ the required high score holds at $x$.

If all words agree, consider the winning index $c$ in a cell.
If another centre $i$ beats it strictly at $x$, affinity of
$A_i-A_c$ implies $g_i(z)>2g_i(y)$. Since $A_c(x)\le H-4+.03+.0008<H-3$, this centre lies in $J_x$,
hence $A_i(y)\le H+4$, and we get
$|g_i(y)-g_i(z)|\le .03\cdot5+.03<1$.
Thus $\eta<g_i(y)<1$. Taking a dyadic threshold
$g_i(y)<\tau\le \min(1,2g_i(y))$ contradicts equality of the sets.
Therefore $c$ wins at $x$, allowing ties. Then
$F(x)=2F(y)-F(z)+2\|d\|^2$. As before the block sum or the
global sum divided by $m$ exceeds $a+20s$.

This proves both the required global test and depth on every
moderate block. Section 3 of the earlier paper gives the separation
claim at this node. Use both systems and $O(K)$ scales, with just
one choice of children per system. Since $s t r$ and $s\sqrt{bn}$
are both comparable to $s^{5/4} n^{7/12}$ this gives the claimed cost.

## Final count

Use the schedule of the first Voronoi draft with

$$
 D=2^{\lceil 13s/6+(23/3)\ell\rceil},
 \quad \ell=\lceil\log_2 s\rceil,\quad L=2^\ell.
$$

Replace $40-60$ in the cost for the inner split by $5/4-23/3$.
Then $1+5/4-23/3+65/12=0$ and the coefficient of $j$ in
the exponent of $L$ after substitution is also zero.
The factors $C_0^{2j+2} 2^{(65/12-j)M+5/12}$ remain summable
by the choice of $M$. The outer split estimate and both leaf
bounds still hold. Now
$D\asymp (KD)^{13/19}L^{46/19}$, as claimed.
