# An inner record from distances to random centres

Use the notation of [Rounding the cuts](../paper/rounded-cuts.tex).
This draft replaces Section 5, and gives a new schedule at the end.
The new claim for every sufficiently large $N$ is

$$
 \log h(N)\ll (\log N)^{13/19}(\log\log N)^{360/19}.
$$

Retain Sections 2–4, including $K=2^s$, $p=mn\le K^3$,
$n\ge K^{1/10}$, $m\ge s^2$, and the two spreading systems.
Use only powers of two for dimensions as in the schedule. The local
inner cost in the inner row of Lemma 3 (the two reductions) becomes

$$
 O(K m n^{7/12}s^{40})
$$

with the same child and opposite costs as before. The earlier
limitation for the periodic quadratic is tied to a different
definition of danger.

## Parameters and a random family

At each system and scale of an inner step multiply the scaled
vectors by the additional factor $(10^8s/n)^{1/2}$. Below $x,y,z,w$
are these rescaled points and $d=z-y$. At the checking scale,

$$
 \|d\|^2\le 16\cdot 10^8 ms,\qquad
 10^4 s\le\|d_j\|^2\le 4096\cdot 10^8 s
$$

for each moderate block $j$, of which there are at least $m/64$.
Here and below the whole-vector estimates refer to the system
chosen for the nonzero integer step.

Divide each block of $n$ coordinates into $t=n/b$ cells of
dimension $b=2^{\lfloor(\log_2 n)/6\rfloor}$. Put

$$
 h=(b/t)^{1/4},\qquad r=h^{3/2},\qquad \eta=2^{-20s}.
$$

Thus $t h^3=b/h\asymp n^{1/3}$, $tr\asymp n^{7/12}$ and
$\sqrt{bn}\asymp n^{7/12}$, up to absolute factors. All fixed
powers of $s$ are negligible compared to a positive power of $n$.

In each cell take an independent cloud of centres. Use a large
cube containing all the balls of radius $\sqrt{2b+20}$ around
all input points in that cell. If the relative volume of a
radius $\sqrt b$ ball is $\rho$, choose $\lceil s^2/\rho\rceil$
independent uniform centres. At an argument $v$ in this cell let

$$
 A_i(v)=\|v-c_i\|^2-b,\qquad A_*(v)=0,\qquad F(v)=\min_i A_i(v)
$$

where the star is an additional constant option indexed along
with the real centres. For each of $\lceil s^7\rceil$ masks mark
each real centre independently with probability $s^{-4}$. Marks
are independent across centres, masks and cells, and independent
of the positions of all centres. For each mask and each
$\tau=2^{-k}$, $0\le k\le20s$, let $\theta$ denote the test which
subtracts $\tau$ from the marked entries of $A$ in every cell.
Write $A_i^\theta,F^\theta$ for the modified entries and minimum.
Include the unmodified test $0$. The cloud and all masks constitute
one random family.

For each test define a smooth approximation and a nonnegative
correction by

$$
 S^\theta(v)=\min_{\alpha_i\ge0,\ \sum_i\alpha_i=1}
 \left(\sum_i\alpha_i A_i^\theta(v)
       +\frac h2\sum_i\alpha_i^2-\frac h2\right),
 \qquad T^\theta=F^\theta-S^\theta .
$$

Then $0\le T^\theta\le h/2$ and only entries within $h$ of the
minimum can have positive weight. To see the latter, shift a small
amount of weight from a larger entry to a minimizer. The derivative
of the penalty along this move is at most $h$. In particular the
correction vanishes for a gap larger than $h$ between the least two
entries. Put

$$
 G^\theta=F-T^0-T^\theta=S^0+S^\theta-F^\theta .
$$

The minima and smoothed scores $F^\theta,S^\theta,T^\theta,G^\theta$
depend only on the marked cloud within distance
$\sqrt{b+3}$, since the star is always available. The tests of regularity below also use centres out to radius
$\sqrt{2b+4}$. The joint laws of these scores and tests are
independent of the input by the choice of cube. Take the same size cube for
all cells, large enough for all.

## Probability estimates at one point

For fixed $v$ the expected count of real centres with $A_i(v)\le u$
is between $s^2(1+u/b)^{b/2}$ and
$(s^2+1)(1+u/b)^{b/2}$ for $-b\le u\le b+10$.
In particular its density as a function of $u$ on $[-b,4]$
is at most $C s^2$. The expected counting measure of ordered
pairs of distinct real centres on this square has density at
most $C s^4$ by independence.

Use the tilted law of the cell with weight $e^F/Z$ where
$Z=\mathbb E e^F$. Since the expected count below $-8\log s$ is
$O(1/s^2)$, $Z\ge s^{-8}/2$. Write $\mathbb E_*$ for tilted
expectation. For each $\theta$ put
$u_\theta=\mathbb E_*(T^0+T^\theta)$.
A positive correction requires a near tie within $h$ involving
real centres of unmodified score at most two, possibly with the
star. Counting such pairs by integrating the preceding densities,
also conditioning on the marks, gives

$$
 \mathbb E_*(T^0+T^\theta)^2\ll s^{12}h^3,\quad
 \log\mathbb E e^{G^\theta}\le\log Z-u_\theta+C s^{12}h^3 .            \tag{1}
$$

The second estimate uses $e^{-x}\le1-x+x^2/2$ for $x\ge0$.
Choose a minimizer $I^\theta$ at each point, breaking ties by index.
Also write

$$
 W^\theta=\sum_{i\ne I^\theta,\ i\ \mathrm{real},\ A_i\le 2}
          \exp(-(A_i^\theta-F^\theta)/r).
$$

We have $\mathbb E_* W^\theta\ll s^{12}r$.
Indeed bound a summand by counting its ordered pair with the
winner, dropping the winning condition but retaining
$A_{I^\theta}^\theta\le A_i^\theta$ and $A_{I^\theta}\le 1$
for real winners. Integrate first over the larger modified score,
with exponential integral at most $r$. To avoid a factor $b$ from
the length of the other integration, use the **total** expected
number with $A\le 2$, which is $O(s^2)$, for the other centre.
The same argument applies to the near tie estimate above.
The star case uses only one density.

Call a cell regular at $v$ when all of the following hold.

* $F(v)\le-4$ and the two least unmodified entries differ by more
  than $\eta$.
* For every integer $0\le j\le b$, the number of real centres with
  $A_i\le j+4$ is at most $s^4 e^j$.
* Each individual real centre with $A_i\le 2$ is the only one
  marked among all those with $A_i\le 2$ for at least one mask.

The failure probability under the tilted law is $o(K^{-4})$.
For the first part the empty ball has probability $\le e^{-c s^2}$
before tilting and the gap fails with probability $O(s^{12}\eta)$
after tilting by the same pair integral. For the counts the mean
is $O(s^2 e^{j/2})$, giving tails at most $e^{-c s^4}$ before
tilting by the binomial bound, summed over at most $K^3+1$ values.
When the count at zero passes, a given centre is isolated with
probability $\gg s^{-4}$ in each mask. The probability of any
failure is $O(s^4 e^{-c s^3})$.

All cells of a good block must be regular. In addition require
for every $\theta$ that

$$
 \sum W^\theta\le s^{30}tr,\qquad
 \left|\sum(T^0+T^\theta)-t u_\theta\right|\le s^{20} t h^3.          \tag{2}
$$

The sums here are over the block. Under the product tilted law
all these conditions together have probability at least $1/2$.
Use Markov for the first bound of (2), and independence, (1) and
Chebyshev for the second, with failure probability
$O(s^{-28}/(t h^3))$ for each test in the second bound. There are
$O(s^8)$ tests.

Finally require the block sum of $F$ to lie in $[a,a+1]$ for a
common $a$. This sum is in $[-n,0]$, so we can fix a band for
which all requirements hold with tilted probability at least
$1/(4n)$. A point is good when all blocks are good. The original
probability $G$ of this event satisfies

$$
 G\ge (4n)^{-m} Z^{mt} \exp(-m(a+1)).                                 \tag{3}
$$

A block is deep if either

* its $F$ sum is at least $a+20s$, or
* some $G^\theta$ sum is at least $a-t u_\theta+s^{24}t h^3$.

Goodness excludes depth. Danger means that at least $m/64$ blocks
are deep and that one of these two tests also holds globally, using
the same inequalities with the sums divided by $m$. Let $B$ be the
danger probability. For the global $F$ test Markov and (3) give a
ratio to $G$ at most $(4n)^m e^{m(1-20s)}$. For each global
$G^\theta$ test the ratio is at most

$$
 (4n)^m\exp(m[1-t h^3(s^{24}-C s^{12})]).
$$

Using $n\le K^3$ and summing gives $B/G\le e^{-m}$.

## A common family and a common auxiliary point

Use Section 3 of the earlier paper to sample
$J=\lceil K^8/G\rceil$ families and choose the first good one.
We repeatedly use its Section 5 identification device. At each of
the fewer than $\exp(K^5)$ inputs a specified object in a list of
length at most $R$ can be isolated in that list by a record of
$O(s+\log R)$ bits. Take $K^8$ independent random maps to
$[2\lceil R\rceil]$ and record one successful index and the value.
Equal records imply identical specified objects whenever one
specified object lies in the list of the other input.

The selected family is identified using the list of sampled
families with total $F$ at least $ma-10^6 m\sqrt{ns}$.
Indeed the minimum of the truncated quadratics in a cell is
$2\sqrt b$-Lipschitz. Thus the sum is $2\sqrt{mn}$-Lipschitz,
giving the required inclusion at the checking scale. By (3)
and Markov the expected list length is at most

$$
 2K^8 (4n)^m \exp(m+10^6 m\sqrt{ns}).
$$

The count is binomial. The probability of exceeding
$\lceil\exp(10^7 m\sqrt{ns})\rceil$ is small enough for a union
bound over all inputs, systems and scales, by the binomial tail
bound and $n\ge K^{1/10}$. Impose this when fixing the families.
The family identification costs $O(m\sqrt{ns})$ bits.

We will also ensure that if $y,z$ have equal records, the
individual scores $A_i(y),A_i(z)$ do not differ too much. We do
this for all centres simultaneously without listing them. For
each point $v$ and its selected family, call a vector $u$ acceptable
if for every cell $j$ and real centre in that cell

$$
 \|u_j-v_j\|\le .01,\qquad
 |A_i(u_j)-A_i(v_j)|\le .01(1+(A_i(v_j))_+).                           \tag{4}
$$

Here cell indices $j$ range over the $mt$ cells. At least half the
ball of radius

$$
 R_0=\sqrt{mn}/(s\sqrt b)
$$

around $v$ is acceptable for large $s$. We give the details.
For a uniform displacement $e$ in this ball in dimension $p=mn$,
the probability that a fixed unit projection exceeds $D$ in
absolute value is at most $C\sqrt p\exp(-c p D^2/R_0^2)$
by slicing the ball (zero when $D>R_0$). This follows by
integrating the cross section, using the interval
$[-R_0/\sqrt p,R_0/\sqrt p]$ for a lower bound on the denominator.
Requiring all coordinates to have magnitude at most $.01/\sqrt b$
gives the cell norm bound outside probability $O(p^{3/2}e^{-c' s^2})$.

For $A_i(v_j)\le b$, put $k=\lfloor (A_i(v_j))_+\rfloor$.
The norm of the vector $v_j-c_i$ is at most $\sqrt{2b}$.
Require its scalar product with $e_j$ to have absolute value at
most $.004(1+k)$. Failure probability per centre is at most
$C\sqrt p\exp(-c' s^2(1+k)^2)$. There are at most $s^4 e^k$
centres to test in this range of $k$ per cell by regularity.
Summing gives $o(1)$ over all cells and levels. Expanding the
square now proves (4) for these centres. At $A_i(v_j)>b$
the cell norm bound alone suffices since
$.02\sqrt{b+A_i(v_j)}+.0001\le.01(1+A_i(v_j))$ for large $b$.

Sample independent auxiliary points in a cube containing all
balls about inputs of radius $R_0+10^6\sqrt{ms}$ in dimension $p$.
If $\omega$ is the relative volume of the $R_0$ ball, take
$\lceil 2K^8/\omega\rceil$ samples. Each input has an acceptable
point within $R_0$ except with probability at most $e^{-K^8}$.
The expected count within the enlarged ball is at most

$$
 3K^8(1+10^6\sqrt{ms}/R_0)^p
 \le \exp(O(m\sqrt{bn}\,s^{3/2})).
$$

As with family identification, we can ensure list lengths at most
the last bound with a larger absolute constant, simultaneously
for all inputs. Choose for each input the first acceptable point
in its smaller ball and identify it in the enlarged list.
This costs $O(m\sqrt{bn}\,s^{3/2})$ bits. Equal records at the
checking scale give a common auxiliary point satisfying (4) at
both $y$ and $z$. This point is only a comparison device. It is
not required to be an input or good for the family.

For the rest of the proof fix a common family and auxiliary point
as just obtained. In any cell suppress the cell subscript.
We have $\|d\|=\|z-y\|\le .02$ in this cell.
For each real centre, writing $Y=A_i(y)$ and $Z'=A_i(z)$,
the two inequalities (4) imply

$$
 |Z'-Y|\le .03(1+Y_+).
$$

Indeed $Z'_+\le Y_++|Z'-Y|$. Also
$A_i(x)=2Y-Z'+2\|d\|^2$. Thus centres with $Y>2$ have score
greater than one at $x$ and $z$. A centre attaining $F(y)$
has score below $-3$ at all three points, since $F(y)\le -4$.
Consequently every test winner and every positive weight in
every smooth minimum at $x,y,z$ belongs to the **same list**
of at most $s^4$ real centres with $Y\le 2$. By symmetry any
winner at $y$ has unmodified score at most two at $z$.

## Second differences and words of winning indices

Write $D_d H(y)=H(y-d)-2H(y)+H(y+d)$ in a cell. For every test,

$$
 L^\theta(y,d)=2\|d\|^2-D_d F^\theta(y)
 \ \ge A^\theta_{I^\theta(y)}(z)-F^\theta(z)\ge 0.                    \tag{5}
$$

Use the quadratic for the winner at $y$ to upper bound
$F^\theta(x)$. For the smoothed function we have

$$
 D_d S^\theta(y)\ge -C s^4 b\,\|d\|^2/h .                            \tag{6}
$$

Indeed restrict to the common list and take the optimal weights
$\alpha$ at $y$. At any other feasible weights $\beta$ the
objective at $y$ is at least the minimum plus
$h\|\beta-\alpha\|^2/2$, by expanding the square and using the
one-sided derivative at the minimizer. At $y\pm d$ the linear
change of the entries is $\pm l$ with
$l_i=2\langle y-c_i,d\rangle$, and the quadratic part is nonnegative.
The new minimum is therefore at least
$S^\theta(y)\pm\langle\alpha,l\rangle-\|l\|^2/(2h)$
by completing the square. Since $\|l\|^2\le4s^4(b+2)\|d\|^2$,
we obtain (6). From $G^\theta=S^0+S^\theta-F^\theta$ it follows that

$$
 D_d G^\theta(y)\ge L^\theta(y,d)-C s^4 b\,\|d\|^2/h .                \tag{7}
$$

For each test record the word of winning indices at the input,
both in each block and globally, using the identification device.
For $l$ cells (either $t$ or $mt$), the list at a point $v$ consists
of all choices of a real centre $i_j$ with $A_{i_j}(v_j)\le2$
in each of the cells, satisfying

$$
 \sum_j(A_{i_j}^\theta(v_j)-F^\theta(v_j))\le s^{27}l h^3 .
$$

The chosen word belongs. To bound the list give each word the
weight $\exp(-\sum_j(A_{i_j}^\theta-F^\theta)/r)$.
By (2) the list length is at most

$$
 \exp(s^{27}l h^3/r)\prod_j(1+W^\theta(v_j))
 \le\exp(2s^{30}l r).
$$

There are $O(s^8)$ tests, giving cost $O(s^{38}mtr)$ per system
and scale. This also pays for the other identifications.

Consider a moderate block, or the whole vector. If any two
corresponding words at $y,z$ differ on this group of $l$ cells,
the word of $y$ is outside the list at $z$. Every entry is eligible
by (4) and the score comparison following it. Thus the sum of
$L^\theta$ exceeds $s^{27}l h^3$ by (5). By (7) the summed second
difference of $G^\theta$ is at least

$$
 s^{27}l h^3-O(s^5 b l/(ht))\ge \tfrac12s^{27}l h^3
$$

using the upper bound on the energy of the step and $b/h=th^3$.
Since both input sums are within $2s^{20}l h^3$ of
$l(a/t-u_\theta)$ by (2), this proves the required high score at $x$.

If the words all agree, the unmodified winners are the same in
each cell at $y$ and $z$. In one cell let $c$ be this index.
For any other real centre $i$ with $A_i(y)\le 2$ let
$g_i=A_i-A_c$. The affine function $g_i$ satisfies
$g_i(y)>\eta$. We claim $g_i(z)\le2g_i(y)$. If this fails then
$g_i(y)<1$ by the score comparison following (4), since
$|A_i(z)-A_i(y)|\le.09$ and $|A_c(z)-A_c(y)|\le.03$.
Choose a dyadic $\tau$ with $g_i(y)<\tau\le2g_i(y)$ and
$\tau\le 1$. Take the mask isolating $i$ on the list at $y$.
The resulting winner is $i$ at $y$ and $c$ at $z$ because every
real centre outside this list has unmodified score greater than
one at both points. This contradicts agreement. Hence
$g_i(x)=2g_i(y)-g_i(z)\ge0$. The star and all other real
centres are also excluded at $x$ by (4). In particular $c$ attains
the minimum at $x$, so in every such cell

$$
 F(x)=2F(y)-F(z)+2\|d\|^2.
$$

On a moderate block this gives sum at least $a-1+2\cdot10^4s$.
Globally the lower bound divided by $m$ is at least
$a-1+2\cdot10^4s/64$. This proves the other high score.

We may apply this dichotomy separately to each moderate block
and then to the whole vector. It makes $x$ dangerous. The list
argument in Section 3 of the earlier paper now applies, and over
the two systems and $O(K)$ scales we obtain the claimed local
cost, with room in the exponent of $s$.

## Schedule

Use $\ell=\lceil\log_2 s\rceil,\ L=2^\ell$ and

$$
 D=2^{\lceil 13s/6+60\ell\rceil},\qquad q=6\cdot 2^K+1,
 \qquad N_s=q^D.
$$

Start with the same outer step down to dimension $K^2$.
Use Section 6 of the earlier paper with these changes.
Set $\Lambda=\ell+M$, $M>2\log_2 C_0+2$ a fixed integer,
$Q_j=\lceil(4/3)^j\rceil$ and $a_{-1}=b_{-1}=0$. Put

$$
 A_j=13(j+1)\Lambda+Q_j,\quad a_j=\min(\lceil1.02s\rceil,A_j),
 \qquad
 B_j=11(j+1)\Lambda+Q_j,\quad b_j=\min(\lceil.86s\rceil,B_j).
$$

At cycle $j$ perform the inner split with exponent $a_j-a_{j-1}$.
If $a_j\ge1.02s$ put the full vector in the outer child record
and leave the inner one empty. Otherwise perform the outer split
with exponent $b_j-b_{j-1}$, stopping with the full vector in the
inner child record when $b_j\ge.85s$. The split counts are powers
of two with the stated exponents.

There are $O(\log s)$ cycles. All splits have exponent at least
$2\ell$ for large $s$. In a reached cycle $b_{j-1}<.85s$ is
untruncated and $a_{j-1}\le b_{j-1}+O((\log s)^2)$, covering both
truncations. All child dimensions are at least
$K^2 2^{-1.88s-2}\ge K^{1/10}$. The check of coordinate growth
and the multiplicities in Section 6 apply unchanged. After
multiplying by these multiplicities and dividing by $D$ the
local costs in cycle $j$ are bounded by

$$
 C_0^{2j+2} L^{j+1+40-60} 2^{(5a_j-7b_{j-1})/12},\qquad
 C_0^{2j+3} L^{j+1} 2^{(b_j-a_j)/2}.
$$

Now $5a_j-7b_{j-1}\le(65-12j)\Lambda+5$, since
$5Q_j-7Q_{j-1}\le5$ for $j\ge1$. When an outer split occurs,
$b_j-a_j\le -2(j+1)\Lambda$. Both costs sum to $O(1)$ in the
normalized units by the choice of $M$. List indices use at most
$K^{o(1)}((D/K^2)2^{.86s+1}+2^{1.02s+1})=o(D)$ bits in total.
The normalized costs for the two leaf types are at most
$K^{o(1)}2^{s-a_j}$ and $K^{o(1)}2^{5s/6-b_j}$, respectively.
The root local cost is $O(D)$. This gives $\log h(N_s)=O(D)$
and the claimed exponent since
$D\asymp(KD)^{13/19}L^{360/19}$ and consecutive $\log N_s$
are within a bounded factor.
