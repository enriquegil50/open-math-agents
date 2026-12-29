# Local control of displacements without identifying an auxiliary point

This note concerns the method in [Random centres in four-term progression colourings](../paper/random-centres.pdf), abbreviated RC. The [annular lower bound](cloud-annulus.md) on the cost of the records assumes that certain pairs of points identify a common auxiliary point. We remove that assumption. The result uses only a local restriction on **how far the points move in individual cells**, on a fixed positive fraction of cells chosen by one endpoint. We also give a version using comparisons of scores in just one distant band of a Poisson cloud.

## A volume lemma

Take $p=mn=lb$ coordinates split into $m$ blocks of length $n$, each partitioned into $n/b$ cells of length $b$. Write $v_{[i]}$ for a block, $v_j$ for a cell and $v_{-j}$ for the complement of the cell. All norms are Euclidean. Let $A\subset\mathbb R^p$ be a nonempty finite set. Put
$$
 E_t=\{z:\operatorname{dist}(z,A)\le t\}.
$$
Fix $R>0$, $0<a\le R/4$ and $0<\theta\le1$. For each $w\in A$ choose a set $S(w)$ of at least $\theta l$ cells. For $w,x\in A$ impose a requirement only when $d=x-w$ satisfies
$$
 10^4\le\|d\|/R<2\cdot10^4,\qquad
 10^{-4}\le m\|d_{[i]}\|^2/\|d\|^2\le1024
 \quad\text{for at least }m/64\text{ blocks }i.             \tag{1}
$$
In this case require
$$
               \|d_j\|\le a\quad (j\in S(w)).              \tag{2}
$$

**Lemma.** In every dimension the Lebesgue volumes satisfy
$$
 \log \frac{|E_{2^{17}R}|}{|E_R|}
      \gg_\theta p\min\left(1,\frac{R}{a\sqrt l}\right).     \tag{3}
$$

**Witness points.** For $R\le t\le2R$ call $z\in E_t$ regular if there exists $z'\in E_t$ for which $z'-z$ has block lengths at most $40000R/\sqrt m$ in all blocks and total Euclidean norm in $[14000R,16000R]$. This is a closed condition. If for some $t$ the irregular set $I$ has volume at least $|E_t|/2$, the convolution argument of [the annular note](cloud-annulus.md) gives (3) directly. Indeed take independent $T,T'$ uniform on the cube of half side $15000\sqrt{3/2}R/\sqrt p$. The probability that $T-T'$ fails the indicated test for $z'-z$ is at most $e^{-cp}$ by Hoeffding on the $p$ squared coordinate differences, which have mean $15000^2 R^2/p$ each and are bounded by $6\cdot 15000^2 R^2/p$. The block upper bound is automatic. If $\nu$ is the probability density of $T$, then
$$
 \int (1_I*\nu)^2=\mathbb E|I\cap(I+T-T')|\le |I|e^{-cp}.
$$
Cauchy gives $|E_{2^{17}R}|\ge |I|e^{cp}$ from the support of the convolution. This suffices for $p$ above an absolute constant. In smaller dimensions translate $I$ by a vector with every block of length $15000R/\sqrt m$. Its image is disjoint from $E_t$ by definition and lies in $E_{2^{17}R}$, giving a ratio of at least $3/2$.

Assume henceforth that the regular portion has at least half the volume for every such $t$. If $z$ is regular, fix one witness $z'$ and a point $w\in A$ within distance $t$ of $z'$. For **every** $x\in A$ within $30R$ of $z$, the pair $w,x$ satisfies (1). Indeed the original norm forces a proportion of at least
$$
 \frac{14000^2-8000^2}{40000^2-8000^2}>.085
$$
of all blocks to have length at least $8000R/\sqrt m$. The change is at most $32R$ in full norm and at most $200R/\sqrt m$ except on at most $.0256m$ blocks. This proves (1). In particular all these $x$ have cell coordinates within $a$ of $w_j$ on the same set $S(w)$.

**Sections.** Fix a cell $j$ and freeze the other coordinates at $v$. Form the finite set of centres in that section
$$
 C_j(v)=\{x_j:x\in A,\ \|x_{-j}-v\|\le 2R\}.
$$
Call $c\in C_j(v)$ isolated if every member of $C_j(v)$ within $20R$ of it is within $2a$ of it. Among isolated centres, distance at most $2a$ is an equivalence relation, since $4a<20R$. Choose one representative $c$ of each class using a fixed order. They are more than $20R$ apart.

On this section put the vector field
$$
 B_j(z)=\sum_c \eta(\|z_j-c\|/R)\,(z_j-c),\qquad z_{-j}=v,
$$
where $\eta$ is a continuously differentiable cutoff equal to 1 up to 3 and 0 from 4 on. At most one term is nonzero. The field is measurable because there are only finitely many possible sets of centres. We differentiate $B_j$ only in its own $b$ coordinates. For $z\in E_{2R}$ choose any nearest $x\in A$. Then $x_j\in C_j(z_{-j})$. If $\|z_j-c\|\le4R$ for a representative, then $\|x_j-c\|\le 6R$, hence $\|x_j-c\|\le2a$. Thus $\|z_j-c\|\le2R+2a<3R$. In particular the derivative of the cutoff creates no negative term on $E_{2R}$. For the assembled field $B=(B_j)_{j\le l}$ we have there
$$
 \|B(z)\|\le\|z-x\|+2a\sqrt l\le 2R+2a\sqrt l,\qquad
 \operatorname{div}_j B_j(z)\in\{0,b\}.
$$
Here divergence with subscript $j$ is the sum of the $b$ pure partial derivatives of the corresponding components.

For $z\in E_t$ regular and $j\in S(w)$, the centre $x_j$ of a nearest $x$ is isolated. Indeed any other member of $C_j(z_{-j})$ within $20R$ of $x_j$ comes from some $u\in A$ with $\|u_j-z_j\|\le22R$ and $\|u_{-j}-z_{-j}\|\le2R$. Hence $\|u-z\|\le30R$ and $\|u_j-x_j\|\le2a$ by the witness property. The chosen representative for $x_j$ therefore contributes $b$ to the divergence in that cell. At every such $z$ the sum of the partial divergences is at least $\theta p$.

**Integration.** For $R\le t<t+h\le 2R$ let $\psi$ equal 1 on $E_t$ and 0 off $E_{t+h}$, varying linearly with distance to $A$ in between. Apply integration by parts on each coordinate section and sum. There are no derivatives transverse to a section, so jumps of its list of centres as other coordinates vary cause no term. The Lipschitz cutoff has gradient of norm at most $1/h$ almost everywhere, supported in $E_{t+h}\setminus E_t$ up to null sets. One can see this by taking the nearest point off the finite union of bisecting hyperplanes and differentiating the distance there. Thus
$$
 \frac{\theta p}2 |E_t|
 \le\int \psi\sum_j\operatorname{div}_j B_j
 =-\int B\cdot\nabla\psi
 \le (2R+2a\sqrt l)\frac{|E_{t+h}|-|E_t|}{h}.
$$
Iterate over equal subdivisions of $[R,2R]$ and let their number tend to infinity. This gives
$\log(|E_{2R}|/|E_R|)\ge\theta p R/(4R+4a\sqrt l)$, proving (3).

## Application to the random-centre method

Use all notation and hypotheses of [the annular note](cloud-annulus.md), except the large-cell hypothesis. In particular use $K=2^s,\ p=mn=lb,\ m\ge s^2,\ n\ge K^{1/10},\ p\le K^3$ and $b_*=n^{1/6}s^{-13/6}$. The cells are fixed for each potential choice of scale and size. For $b\ge b_*$ replace identification of an auxiliary point by the following rule. For each point choose at least $\theta l$ cells before seeing the partner. For a test pair of equal inner labels using the same $b$, require that the displacement in each chosen cell be at most $a_s$ in the scaled coordinates of RC Section 5. We allow
$$
 \text{(a)}\quad a_s=C/\sqrt{s},\qquad
 \text{(b)}\quad a_s=C\sqrt{s},\qquad
 \text{(c)}\quad a_s=C
$$
with fixed $C>0$. Option (c) allows the constant $.02$ in the comparison step of RC.

For (a) the lower bound (2) of [the cloud cost note](cloud-cost.md) holds with numerator parameter $u=9$, and $u=25$ for $b\asymp n^{1/6}s^{1/2}$ at all first inner nodes. For (b) it holds with $u=-3$, or $u=13$ for the RC choice. For (c) the corresponding parameters are $u=3$ and $u=19$. These conclusions are about the full-box colour count $F_*$ in that method. All have main power $13/19$. They impose no restriction on arbitrary valid colourings.

To verify the parameters, in the grid coordinates of the annular proof take $R=\sqrt{ms}/(6\chi 2^j)$ and $a=a_s/(6\chi 2^j)$. Thus $a/R\le C/\sqrt m=o(1)$ and
$$
 \frac R{a\sqrt l}=\frac{\sqrt{s}}{a_s}\sqrt{\frac b n}.
$$
On every retained large-cell scale (3) gives the volume bound used there, with an extra factor $1/s$ in its log for option (b) when compared to the untruncated expression. At $b=b_*$ this gives per scale at least a constant times $p n^{-5/12}s^{-1/12}$ in (a) or $p n^{-5/12}s^{-13/12}$ in (b). With $m\ge s^2$ these give $p^{7/12}s^{9/12}$ or $p^{7/12}s^{-3/12}$. At $b\asymp n^{1/6}s^{1/2}$ the corresponding powers of $s$ are $25/12$ or $13/12$ after the same estimate. For (c) take the arithmetic mean of the corresponding exponents of $s$ for (a) and (b) directly in the expression for $R/(a\sqrt l)$. The small-cell bound is unchanged. The cost of the refinements is still negligible.

For the balance with $u=-3$, the formal threshold $P_0=(D^{12\lambda}/s^u)^{1/(12\lambda+1)}$ is at most $D$ for a nonterminal root since $D\ge K^{1/10}$. The seed length still dominates $P_0^{7/12}s^{u/12}$. All other steps of the two previous notes apply unchanged.

## Comparisons in one distant band suffice

For typical large-cell clouds option (b) already follows from a one-sided upper bound on the increase of squared distances to a specified band of centres. For each selected cell of the first point $y$ use its chosen cloud, and write $A_i(y)=\|y-c_i\|^2-b$ within that cell. It suffices to require at every relevant pair $y,z$
$$
 A_i(z)-A_i(y)\le C_1s\qquad
          \text{for all }i\text{ with }100s\le A_i(y)\le 101s.        \tag{4}
$$
No scores of near competitors are used here, and the cloud for this comparison need only be the one selected at $y$. RC implies (4) by its bound on score changes for all centres.

Indeed, with probability tending to one the centres in this band have $y$ in their convex hull at every input and in every candidate large-cell cloud. For fixed $y$ the expected count in the band is at least $e^{45s}$ for sufficiently large $s$, since $b\ge b_*\gg s^2$ with ratio tending to infinity and the cumulative intensity is $(1+u/b)^{b/2}$. All requisite balls lie inside the cloud cube. For each unit vector $e$ the probability for a direction of $c_i-y$ to have projection at most $-1/(2\sqrt b)$ on $e$ is bounded below by an absolute positive constant by the spherical coordinate density. The probability of no such point in the band is therefore at most $\exp(-c e^{45s})$. A $1/(4\sqrt b)$-net of size at most $(1+8\sqrt b)^b$ gives a point with strictly negative projection for every direction, proving the convex hull assertion. The union bound over inputs, cells, scales, sizes and families costs $\exp(O(K^5))$ as in the other notes, assuming this same bound on the number of large-cell families as in RC. Since $K=2^s$, this is admissible. Take convex weights giving barycentre $y$. The weighted average of the score increases in (4) is exactly $\|z-y\|^2$ in that cell, proving (b).

One can also discard any sufficiently small fixed proportion of the band before imposing (4), even after seeing the pair. For each net direction the relevant count exceeds a fixed positive fraction of the expected total with the same type of exponential probability bound by the Poisson lower tail, and the total count is at most twice its mean with the same bound. The set of selected **cells** in the volume lemma must still be fixed at one endpoint before seeing its partner.

**Allowing a large discard.** Even if (4) is required on only an $e^{-s}$ fraction of this band, chosen after seeing both points, option (b) still follows with a changed constant. For each of the net directions the proportion in spherical measure in the band satisfying
$$
 \langle c_i-y,e\rangle> 100\sqrt{s}
$$
is at most $e^{-5s}$ by integrating the spherical coordinate density, since the radial square is at most $2b$ and $b\le K^3$. For example, with first coordinate $u$ on the unit sphere the density is at most $C\sqrt b\exp(-(b-3)u^2/2)$ and the event needs $u>100\sqrt{s/(2b)}$. For mean total count $M\ge e^{45s}$ the count in each such cap is Poisson of mean at most $M e^{-5s}$. Except with probability $\exp(-\Omega(M e^{-s}))$, the total count exceeds $M/2$ and the cap count is at most $Me^{-s}/4$, by the Poisson tails. The same union bound works. Approximating any direction by its net point changes the projection by at most 1. Thus for $e$ along the nonzero cell displacement $d=z-y$ there must be a retained centre with $\langle c_i-y,e\rangle\le101\sqrt{s}$. It follows that
$$
 \|d\|^2-202\sqrt{s}\|d\|\le C_1s,
$$
which implies (b).

**Why the cells must be selected together.** For $b=1,\ a=R/4,\ \theta=1/2$ and $p>2\cdot80000^2$, every difference of length less than $20000R$ satisfies (2) on at least half the cells when the half is allowed to depend on the pair. Indeed fewer than $80000^2$ cells have displacement greater than $R/4$. At fixed such $p$ take a finite grid in $[0,M]^p$ of mesh at most $R/\sqrt p$, including the two ends of each axis. Then $E_R$ contains this cube and $E_{2^{17}R}$ is contained in the cube enlarged on each side by $2^{17}R$. The ratio in (3) tends to one as $M\to\infty$.

The proof of (3) only uses the following local version. For every $w$ and each group of points $x\in A$ in a single ball of radius $30R$, all forming test pairs with $w$, there are at least $\theta l$ cells on which the group has diameter at most $2a$ in each cell. The selection can vary from group to group, as seen in the argument for the isolated centres at a regular point.
