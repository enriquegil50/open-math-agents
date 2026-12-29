# Using only the global tests for random centres

This note concerns a class of constructions for [Erdős problem 160](https://www.erdosproblems.com/160). The construction in [Random centres in four-term progression colourings](../paper/random-centres.pdf), abbreviated RC, uses the same inner label to identify a family, an auxiliary point and several words of nearest or competing centres. It then deduces the passage of a global threshold and of several block thresholds at an extrapolation. Here we retain **only the global threshold implication**, and only for pairs already selecting the same family. We prove that, with typical tables, the resulting class of constructions still has a barrier at power $13/19$. This does not give a lower bound for arbitrary colourings.

The main new ingredient is an estimate on sections in which one cell per block may vary freely. Concentration of a Gaussian difference gives a deficit of volume in dimension $mb$. A vector field obtained by integrating the heat equation converts that deficit into growth under much smaller enlargements. We need a bound on the size of the field **in every individual cell**. We obtain it by clipping the components, using the one-sided Hessian bound for the logarithmic potential.

## Assumptions and conclusion

Use the notation of [the cloud cost note](cloud-cost.md) and [the note on active distances](cloud-annulus.md). Take their outer assumptions, with the option of the weaker outer requirements in [this note](annulus.md). At each first inner node of dimension $p=mn$ we have $K=2^s,\ p\le K^3,\ m\ge s^2,\ n\ge K^{1/10}$. Set
$$
 b_0=n^{1/6}s^{1/2},\qquad \zeta=\sqrt{b_0/n}=n^{-5/12}s^{1/4}.
$$
The raw input $u$ is scaled to $\chi 2^j u$ as in the cloud cost note, where $\chi=H_0p^2\sqrt{10^8s/n}$ and $H_0$ is the inherited dilation. At every integer scale $|j|\le 10K$ the point chooses a size $b\mid n$ and a family at that size and scale. The choices can depend on the input. For each node and $(j,b)$ fix beforehand one partition into cells within each block and one dictionary of $J$ families with a common band parameter $a$. Write
$$
 t=n/b,\quad l=mt,\quad h=(s b/t)^{1/4},\quad r=h^{3/2},\quad H=2\log(Cs)
$$
with fixed large $C$. Use the RC Poisson clouds, $F(v)=\min(H,\min_i(\|v-c_i\|^2-b))$, $Z=\mathbb E e^F$, and the corrections $T_\tau$ of RC Section 5 with the same tests including $\tau=0$. Thus $T_\tau=0$ at $F>H-2$. For $b\ge b_0$, where $H=o(b)$, we have $0\le T_\tau\le .04h$, since the variance of centres within $2\sqrt b$ of the input is at most $4b$. We allow $h$ large, without asserting feasibility of RC at every $b$.

With $a_\tau$ as in RC, require of a selected family in each cell $F\le H-4$, and in every block
$$
 a\le\sum F\le a+1,\qquad
 \left|\sum(T_0+T_\tau)-t a_\tau\right|\le t h^3 .
$$
For each dictionary require
$$
 J\le 2K^8(8n)^m e^{m(a+1)}Z^{-l}.
$$
Ignore empty dictionaries and those with $a>tH$, which cannot be selected. For all remaining dictionaries the band automatically satisfies $a\ge-3st$. Indeed $J\ge1$ and $Z\ge e^{-1}$ imply
$$
 a\ge t\log Z-1-\log(8n)-(8\log K+\log 2)/m
 \ge -t-1-\log(8n)-O(1/s)>-3st
$$
for large $s$, since $n\le 2^{3s}$.

Consider only pairs of points $y,z$ of equal label, of the same raw coordinates modulo 6 and squared norm, using the same $b$ and same family at scale $j$. For $d=z-y$ in the scaled coordinates, test them only if
$$
 10^4\le\|d\|/\sqrt{ms}<2\cdot10^4,\qquad
 10^{-4}\le m\|d_{[i]}\|^2/\|d\|^2\le1024
 \quad\text{in at least }m/64\text{ blocks }i.                  \tag{1}
$$
The extrapolations can also be required to belong to the node domain. Require that at least one of $2y-z,2z-y$ meet at least one of
$$
 \sum F\ge m(a+20s),\qquad
 \sum(F-T_0-T_\tau)\ge m(a-t a_\tau)+ C_3 l h^3
 \quad(C_3>2).                                                \tag{2}
$$
All sums here are over the whole vector. We assume typicality of the tables as specified below. No independence across scales or between dictionaries is needed, only the stated RC laws within a family.

**Theorem.** Under these assumptions, the number of colours $F_*$ actually used on the full digit box satisfies
$$
 \log F_*\gg (KD)^{(12\lambda+1)/(17\lambda+2)}
                s^{(\lambda-1/2)/(17\lambda+2)},\qquad
 \lambda=1-\frac{\log(64/63)}{2\log s}.
$$
For the uniform schedules of the cloud cost note take $\lambda=1$. The main power is $13/19$ in either case, in the sense that $\log F_*\ge(\log N)^{13/19-o(1)}$ for $N=q^D,\ q=1+6\cdot2^K$.

## Reduction to one digit

Take a cube of side $6Q$ in the middle half of the box and fix coordinatewise residues as in [the active distance argument](cloud-annulus.md), with
$B=80s,\ L=\lfloor K/(2B)\rfloor,\ Q=2^{BL}$. Refine the inner label by the norm and the full sequence of size choices. Work at a fixed prefix of the $L$ base-$2^B$ digits. Choose a scale so that, in scaled coordinates, the next digit has mesh $\Delta\in[K^{-40},2K^{-40})$ on each axis. These are the scales of the active distance argument with the factor 6 in the spacing. The prefix gives a fixed offset. The next digit corresponds to a cube of side $\Delta$ in each coordinate inside a cube $P$ of side $X=K^{80}\Delta$. Completions change each coordinate by at most $\Delta$ from any location in its digit cube. We use closures of the small cubes for volume estimates. All extrapolations used below stay in the node domain by the middle-half restriction and $6Q=o(q)$.

We will prove that at each prefix the uniform probability of a next digit admitting any completion with a given refined label is at most
$$
                 \exp(-c p\zeta).                           \tag{3}
$$
For $b<b_0$ repeat the reflection-pair argument in the active distance note. Its one-digit bound is $\exp(-\Omega(lr\gamma))$, where $\gamma=1$ for $b\ge4$ and $s^{-2}$ otherwise. This extends up to $b_0$. Indeed $h=o(1)$ and $r\sqrt b=o(1)$ uniformly, the length-pair perturbations satisfy $(b+H)s/(t\gamma)=o(1)$, $tr^2\gamma/s=b\gamma/h\to\infty$ and $tr\gamma\to\infty$. The remaining estimates there have the same uniform bounds, including the $O(s)$ adjustment to each block's log probability. Now $lr\gamma/p=n^{-3/8}s^{3/8}b^{-1/4}\gamma\gg\zeta$, using $n^{1/24}\gg s^2$ for $b<4$. This proves (3) at the small sizes. Use the same typicality tests at all these sizes.

## Large cells and exceptional digits

Assume $b\ge b_0$. Fix the family at our scale. Use the spatial weight
$$
                    W(v)=Z^{-l}\exp\left(\sum F(v)\right)
$$
on the digit cube $P$, which factors over the cells. Denote by $P^+$ the cube enlarged in each direction by $10\sqrt s$. Require that the volume averages of the individual weights $e^F/Z$ over the corresponding cell cubes of $P$ and $P^+$ differ from 1 by at most $K^{-10}$. In particular
$$
              \int_{P^+} W\le(1+o(1))|P|.
$$
Here $l\le p\le K^3$ and $X\ge K^{40}$.

For $h<1/2$ and $b\le n^{1/3}$ impose this additional typicality condition. For each $\tau$, consider the event in a cell
* $F\le H-3$ and some two distinct centres within gap 2 of the winner have signed score difference within $2h$ of $0,\tau$ or $-\tau$.

Require the volume average over that cell cube of $P$ of $e^F/Z$ times this indicator to be at most $C_6 h$. To check the condition, the joint probability under the tilted cloud law is $O(h)$ by conditioning on the winning score $u$. For pairs including the winner the intensity bound is $O(e^{u/2}h)$, and for pairs of other points the product intensity gives $O(e^u h)$. The required moments are bounded as in RC. All of these spatial typicality conditions hold simultaneously with probability tending to one by the parity-class proof in the active distance note. For $P^+$ use the same subdivision into $K^{35}$ intervals per axis, and only the clipped scores, which use bounded radii. One can take the original clouds on cubes large enough for these neighbourhoods. Alternatively require an error at most $K^{-10}/2$ over each cell cube of $P$. The extra region can be bounded using $e^F/Z\le e^{H+1}$ separately in each cell cube, since its added relative volume is $O(b\sqrt s/X)$. The number of tests is still $\exp(O(K^5))$ and $K^{-10}=o(h)$.

Under the normalized spatial weight on $P$, the cell events for a fixed test are independent. By the exponential tail for a sum of independent indicators and a union bound over the $O(s)$ tests, outside a set of weighted volume at most $|P|\exp(-\Omega(lh))$, each test has at most $C_7 lh$ such cells. The constant $C_7$ is sufficiently large in terms of $C_6$. We have
$$
 lh/p=s^{1/4}n^{-1/4} b^{-1/2}\ge\zeta
 \quad\text{when } b\le n^{1/3}.
$$
In a completion $y$ with the required goodness, if $T_0(y)+T_\tau(y)>0$ in a cell then the above pair event holds at **every** point of its digit cube. In fact a positive correction needs two entries within $h$ of the modified minimum, by the support estimate of RC. Both have original gap at most $1+h$ and their difference is within $h$ of one of the indicated three values. The perturbation of relevant scores from rounding is $O((b+H)\Delta)=o(h)$.

Keep one completion for each next digit admissible for this label and family. In the case where the additional typicality condition is used, discard completions having more than $C_7 lh$ cells with $T_0+T_\tau>0$ for any $\tau$. The weighted volume of the discarded digit cubes is bounded as above. Elsewhere no such discard is needed. Write $A$ for the resulting finite set of scaled completions. We may assume it is nonempty.


## A single column cannot carry the step

Index the cells by $(i,k)$ with $1\le i\le m$ denoting a block and $1\le k\le t$ denoting a column. Use $v^{(k)}$ for the column, and
$$
 \|v\|_{\max}=\max_{i,k}\|v_{ik}\|,\qquad
 \rho=c_0\sqrt s\,\zeta
$$
for a sufficiently small fixed $c_0>0$. The norm on an empty complement is zero. Say that column $k$ is usable at $y\in A$ if
$$
                   \sum_i F(y_{ik})\ge-8ms .
$$
At least half the columns are usable at every $y$, since $F\le H=o(s)$ and $\sum F\ge ma\ge-3mst$.

**Claim.** If the same column $k$ is usable at $y,z\in A$ and all cell displacements outside $k$ have length at most $4\rho$, then (1) fails.

To see this consider $x=2y-z$. Outside $k$, use a winner at $y$ and the identity for its squared distance to give
$$
 F(x_{ij})\le 2F(y_{ij})-F(z_{ij})+2\|z_{ij}-y_{ij}\|^2 .
$$
In $k$ the total excess over $2F(y)-F(z)$ is at most $2mH+16ms$, using clipping and usability. Therefore
$$
 \sum F(x)\le ma+2m+32l\rho^2+2mH+16ms
                   \le ma+18ms
$$
since $t\zeta^2=b_0/b\le1$. This excludes the first test at $x$.

Write $T=T_0+T_\tau$ for a fixed test. We show
$$
                  \sum(T(y)-T(x))\le .6 l h^3.               \tag{4}
$$
For $h\ge1/2$ this follows from $0\le T\le.08h$. Otherwise column $k$ costs at most $.08 m h=o(lh^3)$ as $t h^2=\sqrt{sn}$. In each remaining cell the change of $T$ in absolute value is $O(\sqrt b\,\rho)$. In detail,
$$
             \sqrt b\,\rho=c_0 h^2\sqrt{b_0/b}.
$$
Thus the movements change all relevant scores by less than $.1$ for small $c_0$, and $F(x)\le H-2$ in these cells. On the union of the two lists up to score $H+2$ at $y,x$ all centres are within $2\sqrt b$ of both points. This union leaves the smoothed minima unchanged by the RC support estimate, since a centre omitted at one point has score above $H+2$ there. Using the same marks, every objective at fixed weights changes by $O(\sqrt b\,\rho)$, giving the assertion by minimization and averaging.

A positive decrease of $T$ needs $T(y)>0$. For $b\le n^{1/3}$ there are at most $C_7 lh$ such cells. Hence their total contribution is $O(c_0 l h^3)$. For $b>n^{1/3}$ even the sum over all $l$ cells is $O(c_0 l h^3)$ since $\sqrt{b_0/b}/h=n^{1/3}/b$. This proves (4).
We now have
$$
 \sum(F-T)(x)
 \le m(a-t a_\tau)+18ms+1.6l h^3 .
$$
As $t h^3/s=b/h=n^{1/4}\sqrt b/s^{1/4}\to\infty$, all the tests fail at $x$. Interchanging $y,z$ proves the same at the other extrapolation. This proves the claim.

## A field in one section

Fix $k$ and freeze the coordinates outside this column at $v$. Form the finite set in dimension $d_0=mb$
$$
 C_k(v)=\{y^{(k)}: y\in A,\ k\text{ usable at }y,\
                      \|y^{(-k)}-v\|_{\max}\le 2\rho\},
$$
where $(-k)$ indicates the complement. Set $R=\sqrt{ms}$ and let $U$ be the closed Euclidean $R$-neighbourhood of $C_k(v)$ inside the column. For $u>0$ let $f_u$ be its indicator convolved with a normal of covariance $uI_{d_0}$.

**Upper bound at a large variance.** Take $u_1=15000^2 R^2/(2d_0)$. At every $z$ in the column,
$$
                          f_{u_1}(z)\le e^{-c_1 d_0}         \tag{5}
$$
for an absolute $c_1>0$. Indeed, take two independent normals with this covariance and mean $z$. Their difference has independent coordinates of variance $15000^2 R^2/d_0$. With probability at least $1-e^{-\Omega(d_0)}$, its norm lies in $[14000R,16000R]$ and at least $.9m$ blocks have column lengths in $[10000\sqrt{s},20000\sqrt{s}]$. For the norm this follows from the chi-square exponential tails. For the blocks each fails with probability $e^{-\Omega(b)}$, so independence and a union bound over subsets prove the assertion as $b\to\infty$.

If both samples belong to $U$, approximate each by a corresponding column centre within $R$ and lift them to points $y,z'$ of $A$ as in the definition of $C_k(v)$. The displacement outside the column has norm at most $4\rho\sqrt l\le4c_0R$. Thus the full difference differs from the original Gaussian difference padded by zeros by at most $3R$. This changes the block lengths by at most $100\sqrt s$ except in at most $.0009m$ blocks. On the stated high probability event (1) follows, contradicting the single-column claim. Independence gives $f_{u_1}(z)^2\le e^{-\Omega(d_0)}$, proving (5) after adjusting $c_1$.

**Integrating the heat equation.** Fix $u_0=R^2/(100d_0)$ and $a_0=e^{-c_1 d_0}$. Define a vector field on the column by
$$
       B(z)=-\int_{u_0}^{u_1}\nabla \log(f_u(z)+a_0)\,du.
$$
This is smooth, also when the set of centres is empty. Since $\partial_u f_u=\Delta f_u/2$ with $\Delta$ here denoting the Laplacian, we have
$$
 \operatorname{div}B(z)
 =2\log\frac{f_{u_0}(z)+a_0}{f_{u_1}(z)+a_0}
       +\int_{u_0}^{u_1}|\nabla\log(f_u(z)+a_0)|^2\,du .
$$
This is at least $-2\log 2$ everywhere by (5). For $z$ within $R/2$ of any centre, $f_{u_0}(z)\ge .9$ by Markov on the squared length. There the divergence is at least $c_1 d_0$ for large $s$.

We record two uniform derivative estimates,
$$
                  \|B\|\le C_8 R,\qquad DB\preceq C_9 I .
$$
At variance $u$, weight a standard normal vector $g$ by the function $1_U(z+\sqrt u\,g)+a_0$ and normalize. Denote the resulting law by $\pi$. Differentiating the convolution density, the gradient of its log is $\mathbb E_\pi g/\sqrt u$ and the Hessian is $(\operatorname{Cov}_\pi(g)-I)/u$. The mean has norm at most $C\sqrt{d_0}$ since the density relative to the standard normal is at most $2/a_0$. Indeed project onto the direction of the mean and use Jensen for the exponential at parameter $\sqrt{d_0}$. Integration yields the bounds with $C_9=\log(u_1/u_0)$.

**Cellwise clipping.** In each of the $m$ cells replace the corresponding component of $B$ by its radial projection to a ball of radius $M\sqrt s$, with $M$ an absolute constant. Denote the resulting field by $B'$. Each clipping map has derivative between zero and the identity as quadratic forms, with derivative the identity inside its ball. One can first use smooth maps by taking the radial length function equal to the identity up to $M\sqrt s/2$, increasing with derivative between zero and one and constant at a value at most $M\sqrt s$ from $M\sqrt s$ onward. We use this smooth version. At most $4 C_8^2 m/M^2$ cells have changed derivative. For the block diagonal derivative $P$ of the clipping map the loss of divergence is
$$
        \operatorname{tr}((I-P)DB)
        \le C_9\operatorname{tr}(I-P)
        \le 4 C_9 C_8^2 d_0/M^2 .
$$
Here no lower Hessian bound is needed. Fix $M$ so large that this is at most $c_1d_0/16$. The loss estimate holds pointwise on every section.


## Small enlargements and counting

Let $E_u$ be the $u$-neighbourhood of $A$ in $\|\cdot\|_{\max}$. Assemble the fields $B'$ in the $t$ columns to give a field $V$, using each argument's complementary coordinates as the frozen coordinates in the definition of its section. The lists specifying the fields are measurable, taking finitely many values. We use only the derivatives of a component in its own column.

For a point of $E_{2\rho}$ choose a point $y$ of $A$ within $2\rho$ in this norm. For every column usable at $y$, its centre belongs to the corresponding section and is within distance $2\rho\sqrt m\le R/2$ in that column. This applies to at least half the columns. For the other columns use the lower bound $-2\log 2$ before clipping. With the divergence loss just proved,
$$
            \sum_k\operatorname{div}_k V^{(k)}\ge c_1p/3
                   \quad\text{on }E_{2\rho}.
$$
The piecewise smooth weight $W$ has log gradient of norm at most $2\sqrt{b+H}$ in each cell almost everywhere, by the Lipschitz bound in RC. Since $b\ge b_0\gg s$, we get
$$
 |V\cdot\nabla\log W|\le 2 l M\sqrt{s(b+H)}=o(p).
$$

For $\rho\le u<u+\delta\le2\rho$ use a Lipschitz test function equal to 1 on $E_u$, zero outside $E_{u+\delta}$ and linear in the distance to $A$ between those values. Its gradient has dual norm, the sum of the Euclidean cell lengths, at most $1/\delta$ almost everywhere, and is zero off the transition up to null sets. In particular its scalar product with $V$ has magnitude at most $M\sqrt s/\delta$ there. Integrating by parts on each section with weight $W$, as in [the section lemma](section-growth.md), yields for $\mu(E)=\int_E W$
$$
           (c_1p/4)\mu(E_u)\le
              M\sqrt s\,\frac{\mu(E_{u+\delta})-\mu(E_u)}{\delta}.
$$
Only differentiation within a column is used, so changes of section lists give no boundary terms. Equal subdivisions of $[\rho,2\rho]$ and passage to the limit now give
$$
                  \mu(E_{2\rho})\ge e^{c_2 p\zeta}\mu(E_\rho).
$$

The enlarged set lies in $P^+$, whereas $E_\rho$ contains the entire digit cubes corresponding to $A$ since $\sqrt b\,\Delta=o(\rho)$. Including also the discarded cubes, the total weighted volume of eligible digit cubes for this family is at most $|P|\exp(-\Omega(p\zeta))$. At every point of each of these cubes $\sum F\ge ma-o(1)$ by the Lipschitz estimate and the existence of a good completion. Conversion back to uniform volume therefore costs at most $Z^l e^{-ma+o(1)}$. Multiplication by $J$ gives an overall factor $\exp(O(ms))$ including conversion. This is absorbed by the exponent since $p\zeta=m n^{7/12}s^{1/4}$. This proves (3).

Multiplying (3) over all $L$ levels and using $m\ge s^2$ gives the bound on the share of a refined label
$$
 \exp(-\Omega(K p\zeta/s))
          \le \exp(-\Omega(K p^{7/12}s^{1/12})).
$$
The number of refinements is at most $\exp(O(Ks))$, which is harmless since $p\ge K^{1/10}$. Average over residues. The resulting bound is exactly the terminal bound of [the cloud cost note](cloud-cost.md) with $u=1$ in the power parameter. The same proof there, using the offset cube of side $6Q$ as in the active distance note, now proves the theorem.

The proof concerns the global implication for pairs in a full box and typical Poisson dictionaries. For instance, it does not address an implication restricted to pairs for which the opposite records already agree, nor one allowing a different coordinate system to certify danger for each pair.
