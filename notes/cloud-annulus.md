# Active distances and the danger criterion for random centres

We use the notation of [the cloud cost note](cloud-cost.md), in particular AR for the record cost paper and RC for [the paper on random centres](../paper/random-centres.pdf). Here we relax both comparisons used in RC for points with equal inner labels. We use more of RC’s individual goodness conditions than the cloud cost note does, including the upper band and correction bounds. We allow the cell size to depend on the input as in the other note. The auxiliary-point condition will be used **only for large cells**, and the price lists are no longer assumed.

## A variant of the test in RC

Call a pair of raw points at a first inner node a test pair at scale $j$ if they have the same raw coordinates modulo 6, the same squared norm, and, for their scaled difference $d$,
$$
 10^4 \le \frac{\|d\|}{\sqrt{ms}} < 2\cdot10^4,
 \qquad
 10^{-4}\le\frac{m\|d_i\|^2}{\|d\|^2}\le 1024
 \ \text{in at least }m/64\text{ blocks }i.                    \tag{1}
$$
We may demand that the two extrapolations also belong to the node domain. These are the length and moderation tests for the identity system in RC with its additional inner scaling. Consider only test pairs with the same inner label and choice of $b$ at this scale. Write
$$
 b_* = n^{1/6}s^{-13/6}.
$$

* If $b\ge b_*$ we require the auxiliary point of the cloud cost note with the same radius bound but with identification **only on these pairs**.
* If $b<b_*$ we require the Poisson families with bound (1) of the cloud cost note on their number. Each point must select a good family as in RC Section 5. We retain only the requirements $F\le H-4$ per cell, $a\le\sum F\le a+1$ per block, and
$$
 \left|\sum(T_0+T_\tau)-t a_\tau\right|\le t h^3
$$
per block for each test. Here $h=(sb/t)^{1/4}$, $r=h^{3/2}$, and the corrections use the definition in RC. On a test pair $y,z$ **selecting the same family**, require that at least one extrapolation $x=2y-z$ or $w=2z-y$ meet at least one global danger test for that family. The tests, with sums over all $l=mt$ cells, are
$$
  \sum F\ge m(a+20s),\qquad
  \sum (F-T_0-T_\tau)\ge m(a-t a_\tau)+ C_3 l h^3               \tag{2}
$$
for the individual choices of $\tau$ including 0, with $C_3>1$ fixed. Require no agreement of any words and no local identification of the family in this case. We will specify the typicality condition on the clouds below.

Thus the pair requirement for small cells only forbids a common label and a common family when all the global tests fail at both extrapolations. We do not require even one deep block at an extrapolation.

**Claim.** With these hypotheses the conclusion (2) of the cloud cost note holds with $u=9$ in place of 17 in the numerator of the power of $s$. For the RC cell size $b\asymp n^{1/6}s^{1/2}$ one still has $u=25$ deterministically. In both cases the main power is $13/19$. The outer hypotheses may be weakened as in [the outer annulus argument](annulus.md). The result is a limitation on this approach, not on $h(N)$ itself.

Use $B,L,Q$ from the cloud cost note. Work on any raw cube of side $6Q$ in the middle half of the box and condition on any vector of residues modulo 6. This gives a translated grid of $Q$ points per axis spaced 6 apart. Use grid coordinates below, so replace $\chi$ by $6\chi$, retaining the fixed offset in all scores. The extrapolations stay in the domain since $6Q=o(q)$. Refine the label by the squared norm and the sequence of $b$ choices as before, at a total cost of $O(Ks)$ bits. We condition on residues instead of adding them to the label. This avoids paying $O(p)$ bits, potentially too much in the largest dimensions.

## Large cells

Write $R=\sqrt{ms}/(6\chi 2^j)$ in grid coordinates. For a refined label class $A$, put $A_R=A+RU$ with $U$ now the Euclidean unit ball in dimension $p$. We claim
$$
 |A_{2^{17}R}|\ge |A_R|\exp(c p\min(1,s\sqrt{b/n})).            \tag{3}
$$
At each point of $A_R$ fix a representative in $A$ within $R$, using the first eligible point.

Call $z\in A_R$ regular if there exists $z'\in A_R$ with the lengths of the block vectors of $z'-z$ bounded above by $40000R/\sqrt m$ in all blocks and between $14000R/\sqrt m$ and $16000R/\sqrt m$ in at least $.99m$ blocks. This is a closed condition. If the irregular part $I$ has at least half the volume, take independent random vectors $T,T'$ uniform on
$$
 [-15000\sqrt{3/2}R/\sqrt p,\ 15000\sqrt{3/2}R/\sqrt p]^p.
$$
The required upper bound for $T-T'$ holds always. In each block the expected squared norm is $15000^2 R^2/m$ and the chance to miss the interval is at most $2e^{-c' n}$ by Hoeffding. Thus the failure probability for the combined condition is at most $e^{-c''p}$ by independence across blocks. For the probability density $\nu$ of $T$, this gives
$$
 \int (1_I*\nu)^2 =\mathbb E |I\cap(I+T-T')|\le |I|e^{-c''p}.
$$
Cauchy and the support of the convolution in $A_{2^{17}R}$ give (3).

Otherwise use the regular points. The representative of a witness $z'$ forms a test pair with the representative of $z$ and also with the representative of **every** $\tilde z\in A_R$ within $4R$ of $z$. Indeed each difference changes by at most $6R$ in full norm. Its original norm lies between $14000\sqrt{.99}R$ and $\sqrt{16000^2+.01\cdot40000^2}R$. In at most $.001m$ blocks can it change by more than $200R/\sqrt m$. This proves (1), so the representatives of $z,\tilde z$ use the same auxiliary point.

Partition the regular points according to their representatives' auxiliary points in grid coordinates. Dilate each part about its auxiliary point by a factor $1+1/(1+M)$ where $M=C_0\sqrt{n/b}/s$. The auxiliary radius divided by $R$ in these coordinates is $M$. A point moves by at most $R$, so the images lie in $A_{2R}$, and overlapping images would come from the same part since their antecedents differ by at most $2R$. Thus the volume grows by at least $\frac12(1+1/(1+M))^p$, proving (3).

## Small cells and two kinds of pairs

In a window of $5s$ scales for a fixed prefix, as in the cloud cost note, write $\Delta$ for the scaled grid spacing with the new factor 6. Thus $K^{-40}\le\Delta<K^{-35}$. Include the prefix offset and replace the next digit by a continuous point in a cube of side $X=K^{80}\Delta$ per axis. The point determines its digit by rounding down. An arbitrary completion perturbs each coordinate by less than $\Delta$ relative to the continuous point. In each $b$-dimensional cube use density proportional to $e^F/Z$ relative to uniform volume.

The first type of pair will force a change of winner. The second will set the total step length in (1). As before set $\gamma=1$ for $b\ge4$ and $\gamma=s^{-2}$ otherwise. Take $k_f=\lfloor c_f t\gamma\rfloor$ with small fixed $c_f>0$ and choose
$$
 \delta_f^2=4\cdot 10^8s/k_f .
$$
Here $k_f\to\infty$ and $\sqrt{b+H}\delta_f=o(1)$ uniformly, since $b<b_*$.

**Reflection pairs.** At a point $v$ take the two closest centres $c_1,c_2$ in order and require their separation at least $\sqrt b$, with score gap $g\in[r,2r]$. Require both scores in $[0,1]$ and all other scores above 5. Reflect $v$ in their perpendicular bisector, giving $v'$. Require that $v'$ still be in the cube and satisfy the same conditions with these two centres in reverse order. Thus the displacement has norm $g/\|c_1-c_2\|\le 2r/\sqrt b$. This is a measure-preserving involution on its domain, piecewise a fixed reflection, with no change of $F$. It exchanges the two scores.

**Length pairs.** Pair consecutive strips of width $\delta_f$ in the first coordinate by translation of distance $\delta_f$, starting at the left endpoint and dropping an end piece of width less than $2\delta_f$. Keep a pair only if at both points the same centre wins with score in $[0,1]$, and all others have score above 5. These pairs are disjoint from the reflection pairs and are also given by a measure-preserving involution. Their $F$ differences are at most $2\sqrt{b+1}\delta_f+\delta_f^2=o(1)$.

For the cloud law, except in a boundary strip of negligible relative volume, the probabilities of membership in these pairs are respectively $\gg r$ and $\gg1$. For reflection pairs restrict the first score to $[.1,.2]$, the second to gap in $[r,2r]$, their directions to nonpositive inner product, and require no other centre up to score 6. As in the cloud cost note the intensity gives probability $\gg r$ and the angular condition has probability at least $1/2$. Separation follows from the two radii. All other scores stay above 5 by the triangle inequality. For length pairs use one such first score and no other score up to 6. Boundary exclusions have relative volume $O(b/X)$ or smaller. We can enlarge the finite Poisson cube to contain balls of radius $\sqrt{b+H+10}+3$ around the continuous points. Equivalently for large $s$ the original cloud cube may be used, since a continuous point is within $\sqrt b\Delta$ of an actual grid point and the tests of membership use only scores through 6 with displacements $o(1/\sqrt{b+H})$.

**Typicality.** Require in each such cube, cell and family a volume average of $e^F/Z$ within $K^{-10}$ of 1, and averages of that variable restricted to the two types at least $4c_r r\gamma$ and $4c_f\gamma$, respectively. Here $c_r,c_f>0$ are sufficiently small constants, with $c_r$ allowed to depend on $C_3-1$. These bounds hold with probability tending to one uniformly over the choices made before selecting the clouds. For clarity, divide each axis into $K^{35}$ equal intervals of length in $[K^5,K^{10})$. Within each of the $2^b$ parity classes of subcubes the averages over distinct subcubes are independent since the clouds are needed only within distance $\sqrt{b+H+10}+3$ of each subcube. Each variable is bounded by $e^{H+1}$. Its expectation, averaged over any subcube, equals 1 for the unrestricted variable. For a restricted one it exceeds twice the stated lower bound by the membership probabilities above and $e^F/Z\gg\gamma$ on the events. Boundary strips lose relative volume $O(b/K^5)$ even on one subcube. Hoeffding with deviation $K^{-10}$ on at least $(K^{35}/3)^b$ subcubes per class gives failure probability at most $e^{-K^{12}}$. Fix the partition into groups of coordinates and number $J$ of families for each $(j,b)$ on the whole domain before sampling. Discard dictionaries with $a>tH$, which no input can select. As before the number of tests is $\exp(O(K^5))$, including the choice of residues, $b$, and parity classes.

## Two draws in the same orbits

Fix the refined label, prefix and family at this scale. Draw the digit before asking if it has a completion with that label and family. Under the product of the tilted spatial laws each cell belongs to a reflection pair or a length pair with respective probabilities at least $3 c_r r\gamma$ and $3 c_f\gamma$. Put $k_r=\lfloor c_r t r\gamma\rfloor$. Except with probability $\exp(-\Omega(lr\gamma))$, at least $\lceil .9m\rceil$ blocks contain $k_r$ or more reflection pairs and $k_f$ or more length pairs. Indeed the chance of a bad block is at most $2e^{-\Omega(tr\gamma)}$ by Chernoff, and these events are independent, with $tr\gamma\to\infty$.

Condition on the orbit of each cell, a pair of one of these two kinds or a singleton. On the high-probability event use the first $\lceil .9m\rceil$ qualifying blocks and the first $k_r,k_f$ pairs of each kind there. Freeze all remaining choices. On the selected pairs the orientations remain independent, each of the two orientations having probability in $[.49,.51]$ for large $s$. By a change of variables under each volume-preserving involution the two masses are proportional to the values of $e^F$ there. The two scores differ by $o(1)$. Form two independent draws of these orientations. Except with probability $\exp(-\Omega(lr\gamma))$, between $.4$ and $.6$ of the selected pairs **of each kind** have different orientations in the two draws, by Hoeffding.

In this event suppose both draws have any completions of the given refined label and family. Call them $y,z$ in scaled coordinates and set $d=z-y$. Arbitrary rounding and suffix errors change each point by at most $\sqrt p\Delta$. Before those errors the length pairs contribute between $1.44\cdot 10^8ms$ and $2.4\cdot10^8ms$ to $\|d\|^2$, at most $4\cdot 10^8s$ per block. The reflection pairs add at most
$$
 4k_r r^2/b \le 4c_r t r^3/b=4c_r s h^{1/2}=o(s)
$$
per block. Here we used $t h^4=sb$. Thus the full length lies strictly inside (1), even with rounding. Each block contributes at most $5\|d\|^2/m$, so at least $m/64$ blocks are moderate. The other test-pair conditions hold by construction.

## Failure at both extrapolations

Take $x=2y-z$. In every cell the winner $c$ at $y$ gives
$$
 F(x)\le 2F(y)-F(z)+2\|d_{\rm cell}\|^2-g_c(z).
$$
Every changed reflection pair contributes $g_c(z)\ge r/2$, since the initial gap is at least $r$ and the perturbations change the relevant scores by at most $O((b+H)\Delta)=o(r)$. Hence
$$
 \sum F(x)\le ma+2m+2\|d\|^2-\Omega(l r^2\gamma)<ma.
$$
Indeed $tr^2\gamma=sb\gamma/h\gg s$ with ratio tending to infinity. This rules out the first test.

Here are details on the corrections. The clipped minima at all points in each comparison agree with the true minima, and $F(x)\le H-2$. For the selected pairs this follows from their defining score bounds, the displacements and the triangle inequality. In the other cells $x$ differs from $y$ by at most $2\sqrt b\Delta$, and $F(y)\le H-4$. In comparing $T^\omega$ at $x,y$ one may use the union of the two lists of centres up to score $H+2$ as in RC. In fact their distances to each point are at most $\sqrt{b+H+2}+\|d_{\rm cell}\|$. On the union the penalty has absolute value at most
$$
 (h/(100b))\big(\sqrt{b+H+2}+\|d_{\rm cell}\|\big)^2=o(1),
$$
since variance is bounded by the mean squared distance to any fixed point. Its directional derivative for mass transfer between two entries is also $o(1)$, by the difference of squared distances to the barycentre. Thus entries above $H+2$ at either point cannot enter a minimizing vector there, even after the marking discounts of at most 1. This also covers $b<4$.

For an unchanged cell the two modified minima (ordinary and smoothed) each change by at most $O((b+H)\Delta)$ as the individual entries do, using a common mask. In a length pair both corrections vanish because the only possible winner is separated from all others by a gap greater than 2 throughout. In a changed reflection pair all but the two distinguished centres remain separated by a gap greater than 2, by the same triangle inequality. Their two relevant scores change by at most $O(r)$, with an absolute constant, since the displacement is at most $2r/\sqrt b+2\sqrt b\Delta$ and their distances are at most $\sqrt{b+1}+o(1)$. The smoothed and ordinary minima on these two entries have the same continuity bound. Averaging over masks and summing, for every test,
$$
 \left|\sum (T_0+T_\tau)(x)-\sum(T_0+T_\tau)(y)\right|
 \le C' m k_r r+o(1)
 \le C' c_r l r^2+o(1).
$$
Choose $C'c_r<(C_3-1)/2$. Goodness at $y$, $r^2=h^3$, and the bound on $\sum F(x)$ now rule out all remaining tests (2). The proof with $y,z$ exchanged is identical. This contradicts the small-cell pair condition.

## Counting and balancing

Conditional on the frozen choices above, if the probability of admitting a completion were $\rho$, the two draws would both do so with probability $\rho^2$. The contradiction shows $\rho^2\le\exp(-\Omega(lr\gamma))$. The same exponential bound, with adjusted constants, holds unconditionally for one draw, including the probability of too few pairs.

The conversion from tilted to uniform volume costs at most $(1+o(1))Z^l e^{-ma}$, as in the cloud cost note, because the total clipped score changes by $o(1)$ under rounding to a completion. Volume on the digit cube gives the uniform digit law. Summing over families thus costs only $\exp(O(ms))$ including conversion, absorbed since $tr\gamma/s\to\infty$. The fraction of next digits that can be completed in the given label class at a small-cell scale is at most $\exp(-\Omega(lr\gamma))$.

Use the $L$ disjoint windows of $5s$ scales defined with $6\chi$ instead of $\chi$. If at least half the windows contain a small-cell scale, multiply these digit bounds. In each,
$$
 lr\gamma/s=p n^{-3/8}s^{-5/8} b^{-1/4}\gamma
       \gg p n^{-5/12} s^{-1/12},
$$
using $b<b_*$ and treating $b<4$ by $n^{1/24}\gg s^{2+13/24}$. Otherwise there are $\gg K$ large-cell scales. Use a single congruence class of their indices modulo 17 containing $\gg K$ such scales. The growth intervals in (3) have disjoint interiors and lie between $\sqrt p$ and $Q/\sqrt p$ by the bounds on $\Delta$ in each window. Since $s\sqrt{b_*/n}=n^{-5/12}s^{-1/12}$ they give the same total lower cost, at least a constant times
$$
 Kp n^{-5/12}s^{-1/12}\ge K p^{7/12}s^{9/12}.
$$
For the RC cell size use the stronger estimate from (3) at all retained scales. Sum over the refinements and average over residues. The resulting label estimate on the cube of side $6Q$ replaces the one on the cube of side $Q$ in the cloud cost note. The offset and seed construction in AR is unaffected by this constant enlargement, and the same balance proves the claim.
