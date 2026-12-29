# The two costs of the random-centre method

A supplement to [Random centres in four-term progression colourings](../paper/random-centres.pdf) (RC) and [A limitation of alternating records](../paper/record-cost.pdf) (AR).
All constants below are absolute or can depend on fixed constants in the requirements.

**Question.** Could the exponent $13/19$ be lowered just by changing the dimension of the cells, changing the schedule, choosing the good families and labels more efficiently or coding all the scales jointly?

Here is a limitation on doing that. It applies to the actual auxiliary-point and list requirements and, for small cells, to typical Poisson tables. It does not apply to arbitrary colourings. In particular it gives **no lower bound for $h(N)$**.

## Statement

Use the full raw digit box, residue data, initial tree of outer nodes, and properties 1 and 2 of AR, Section 1. One may also take the weaker outer condition from [the annulus note](annulus.md). Thus $K=2^s,\ q=1+6\cdot 2^K,\ N=q^D,\ 1\le D\le K^3$. At a first inner node of dimension $p=mn$ we have $m\ge s^2$, $n\ge K^{1/10}$. A raw input $u$ gives actual node input $H_0 u$, where $1\le H_0\le 2^{10s^2}$. The scaled point in the identity system is
$$
 v=\chi 2^j u,\qquad \chi=H_0p^2\sqrt{10^8s/n},\qquad |j|\le 10K.
$$
Only this system is tested here. Use $b\mid n,\ t=n/b,\ l=mt,\ r=(sb/t)^{3/8}$ and $H=2\log(Cs)$ as in RC, but allow $b$ to vary from 1 to $n$.

Replace property 3 of AR by the following requirements on the inner label, for each such scale. The choices in them are pointwise. They need not be recovered from the label by itself. Even $b$ may depend on the point and scale. For each $(j,b)$ fix the partition, the family dictionary and the common band parameter $a$ beforehand. Impose pair conditions only on points using the same $b$ there. For each $(j,b)$ use a common auxiliary point identification rule across families, as permitted by the simultaneous identification in RC Section 5.

* **Auxiliary point.** Each scaled point selects a point within distance $C_0\sqrt{p/(bs)}$ of it in the full Euclidean norm. Equal labels at distance at most $c_0\sqrt{ms}$ select the same auxiliary point, for some fixed $C_0,c_0>0$.
* **For $b<n^{1/6}s^{-5/6}$ only**, impose the following conditions as well. In each family, in each of the $l$ cells, use the Poisson cloud and clipped minimum $F$ of RC Section 5 with $Z=\mathbb E e^F$. Use at most
$$
 J\le 2K^8(8n)^m \exp(m(a+1))Z^{-l}
 \tag{1}
$$
families at that scale, with a real number $a$ as in RC. Each point selects one family with
$\sum F\ge ma$, each cell having $F\le H-4$ and all nonwinning gaps $g_i$ greater than $K^{-20}$. Gaps are measured relative to that cell's winner.
* At the same small $b$, write $U_\tau(v)$ for the word of sets of indices with $g_i(v)<\tau$ at dyadic threshold $\tau=2^{-j'}$, $0\le j'\le20s$. For two points $v,w$ with the **same label and selected family**, require equality of these words if the following holds. The word at $v$ is eligible at $w$, meaning that in each cell it contains the winner at $w$ and uses only centres of gap at most 2 there. Also its total price at $w$ must be at most $C_5 l r^2$ for a fixed $C_5>0$. The cell price is
$$
 \frac{\sum_{i\in U_\tau(v)\triangle U_\tau(w)} |g_i(w)-\tau|}
 {N_w(N_w+1)},
$$
with $N_w$ the number of centres in that cell with gap at most 2 at $w$. Use this requirement for all distances, and only on the whole vector. It follows directly from the isolation of a word in its list in RC.

In the small-$b$ case we assume a typicality condition on the clouds, specified and proved below. For some small $b$ the full RC goodness requirements might not be feasible. Our implication needs no feasibility assertion about those choices.

**Theorem.** Let $F_*$ denote the number of colours used, and put $\lambda=1-\log(64/63)/(2\log s)$. Under the requirements above,
$$
 \log F_*\gg (KD)^{(12\lambda+1)/(17\lambda+2)}
                s^{17(\lambda-1/2)/(17\lambda+2)}.
 \tag{2}
$$
For the actual cell size $b\asymp n^{1/6}s^{1/2}$ at all first inner nodes, the 17 in the **numerator of the power of $s$** can be replaced by 25, deterministically, using just the auxiliary-point requirement. For a schedule of uniform types and dimensions at each depth as in AR one can set $\lambda=1$. The lower bound in (2) is $(\log N)^{13/19-o(1)}$, so the main power over the class is sharp by RC.

## The cost of the auxiliary point

Set $B=80s$, $L=\lfloor K/(2B)\rfloor$ and $Q=2^{BL}$. Work on **any** translated raw cube of $Q$ consecutive integers in each of the $p$ coordinates inside the digit box. First suppose that $b$ is fixed at the node. We allow it to vary later. For every fixed label the proportion of points carrying that label is at most
$$
 \exp\big(-cKp\min(1,s\sqrt{b/n})\big).                    \tag{3}
$$

In fact let $A$ be such a label class in the cube, $U$ the Euclidean unit ball and $A_R=A+RU$. Take
$$
 R=c_0\sqrt{ms}/(5\chi 2^j).
$$
Partition $A$ by the auxiliary point in raw coordinates. The $2R$-neighbourhoods of different parts are disjoint, since points at distance at most $4R$ identify their points. Each part lies in a ball about its own auxiliary point of radius $M R$ with $M=(5C_0/c_0)\sqrt{n/b}/s$. Dilate its $R$-neighbourhood about that point by $1+1/(1+M)$. This moves every point by at most $R$. Thus volumes obey
$$
 |A_{2R}|\ge(1+1/(1+M))^p |A_R|.
$$
Start with the least such radius at least $\sqrt p$ and double to the last radius at most $Q/\sqrt p$. These scales are available since $\log_2\chi=O(s^2)$ in absolute value. There are $K/2-O(s)$ doublings. The initial volume is at least $\#A$, by using unit cubes, and the final one is at most $Q^p(1+2/\sqrt p)^p$. The logarithmic loss $O(\sqrt p)$ is negligible since $b\ge1$ and $n\le p$. This proves (3).

## A grid with many switches for small cells

From now on $b<n^{1/6}s^{-5/6}$. In particular $r\sqrt b=o(1)$, $r>K^{-2}$, $lr\ge K^{1/20}$ for large $s$ (use $tr=n^{5/8}b^{-1/4}s^{3/8}$), and the set of thresholds
$$
 \mathcal T=\{\tau=2^{-j'}:256r\le\tau\le 1/4\}
$$
has size comparable to $s$. All belong to the allowed range. We will prove a second proportion bound
$$
 \exp(-cKlr).                                             \tag{4}
$$
In dimension $b<4$ we allow the right side of (4) to be $\exp(-cKlr/s^2)$. Here and below we use the whole collection of $J$ families at each scale, with no restriction on correlations **between** different scales.

Write the raw point as
$$
 u=u_0+\sum_{i=1}^{L} 2^{B(L-i)} d_i,\qquad
 d_i\in\{0,\ldots,2^B-1\}^p.
$$
Fix a prefix through $i-1$, and take a scale $j$ so that
$$
 \Delta=\chi 2^{j+B(L-i)}\in[K^{-40},2K^{-40}).
$$
This is an allowed integer $j$. For any one cell its scaled inputs with suffix set to zero give a translated grid of mesh $\Delta$ with $2^B=K^{80}$ values on each axis. A suffix beyond $d_i$ changes each coordinate by less than $\Delta$. Pair the grid points by flipping one fixed bit in their first coordinate digit so that the distance $\delta$ in a pair belongs to $[r,2r)$. This is possible since $\delta/\Delta$ can be any power of two up to $2^{B-1}$.

For a fixed family, call a pair a switch of type $\tau\in\mathcal T$ if at both endpoints the following happens.

1. The same index wins, with $F\in[-1,1]$ and $|F(v)-F(w)|\le 20r$.
2. There is the same single competitor with gap at most 2, all other gaps exceeding 3. Its two gaps straddle $\tau$, each at distance between $.1r$ and $20r$ from $\tau$.

The endpoints in these conditions refer just to that cell. Switch types are disjoint. Both orientations of a switch have the same type. The switch changes exactly the membership of that competitor at $\tau$, and no other threshold in $\mathcal T$ changes. These membership statements persist for arbitrary suffixes at the two points. Indeed scores of centres within the relevant balls change by $O((b+H)\Delta)=o(K^{-20})$, and centres far outside cannot enter the balls by the triangle inequality.

For each fixed pair, each type occurs with probability $\gg r$ under the cloud law, uniformly in $b$. Here are details accounting for the directions. At the endpoint from which the bit changes in the positive direction require a first centre with score $u'\in[.05,.1]$ and another with score in
$$
 u'+\tau+[.2r,.5r].
$$
Take the first coordinate of the displacement **from the endpoint to the centre** in $[-1.2,-.5]$ for the first centre and in $[.5,1.3]$ for the second. Require no other centre of score at most 5. We may enlarge the sampling cube when needed so all such balls lie in it, as in RC. For large $s$ these conditions give a switch. The second gap decreases by between $2\delta$ and $5\delta$. All other centres stay outside the required neighbourhood because $\sqrt b\,r=o(1)$.

The intensity of scores is $\frac12(1+u'/b)^{b/2-1}$, bounded below on $[0,1]$, and the expected count below 5 is bounded above. Conditionally on the radii, each of the two indicated directional events has probability bounded below. For $b=1$ use the two signs. For $b\ge 2$ the first coordinate density on a sphere of radius $\rho=\sqrt{b+u'}$ is proportional to $(1-x^2/\rho^2)^{(b-3)/2}$ on $(-\rho,\rho)$. Its normalization integral is bounded above by a constant by a Gaussian bound for $b\ge6$ and direct integration for the smaller dimensions. The integrand on the two subintervals with $.6\le |x|\le .9$ is bounded below. Integrating the ordered two-point density with the void factor for no further points gives the stated lower bound. On this event at each endpoint $e^F/Z\gg\gamma$, where
$$
 \gamma=1\quad (b\ge4),\qquad \gamma=s^{-2}\quad(b<4).
$$
Indeed, for $b\ge4$ and $0\le u'\le H$ the expected count below $u'$ is at least $(1+u'/4)^2$ by monotonicity in $b$, giving a uniform upper bound for $Z$ by integration of the void probability. For $b<4$ use $Z\le e^H=(Cs)^2$ instead.

**Typicality.** In every grid under discussion the spatial average of $e^F/Z$ must be within $K^{-10}$ of 1, and the spatial average of $(e^F/Z)1_{\text{switch of type }\tau}$ must be at least $c_1 r\gamma$ for every $\tau\in\mathcal T$, for an absolute $c_1>0$. We require this for each cell in each family, prefix and translated cube at the corresponding scales.

These conditions hold with probability tending to one. Each summand is bounded by $e^{H+1}$ because $Z\ge\mathbb P(F\ge0)=e^{-1}$. Its expectation is 1 or at least $2c_1 r\gamma$, respectively, by the calculation above. In each grid split each coordinate index modulo $K^{45}$. Within one residue class distinct points are at distance at least $K^5$, so the summands are independent. Indeed the score and the switch test only need the cloud up to distance $\sqrt{b+H+6}+2$ from the point, including its partner. Each class contains $K^{35b}$ points. The bounded independent variable inequality of Hoeffding, with deviation $K^{-10}$, gives failure probability at most
$$
 2\exp(-2K^{35b-20}e^{-2(H+1)})\le e^{-K^{12}}
$$
for large $s$. The total number of tests is $\exp(O(K^5))$. In fact the corners and prefixes each have at most $q^p$ choices, there are $K^{45b}$ residue classes, and in (1) we discard dictionaries with $a>tH$ before testing typicality, since no input can select them. Since $Z\ge e^{-1}$, this also bounds the number of families by $\exp(O(K^5))$. These estimates allow the union over first inner nodes, of which there are at most $D$. There is no need to take a union over choices of labels, orders of families or lists.

## The cost of the words, allowing joint encodings

Fix an inner label, an arbitrary prefix, and a family at the scale above. Under the uniform law of the next digit vector, weight each cell grid point by $e^F/Z$ evaluated **before** the suffix, with independent normalization in each cell. The normalizing product lies in $[1-o(1),1+o(1)]$ by typicality and $l\le K^3$. Under this law each cell has probability at least $c_2 r\gamma$ to belong to a switch of any specified type. With probability at least $1-\exp(-c_3l r\gamma s)$, at least half the types have at least $k=\lfloor c_2 l r\gamma/2\rfloor$ switches each. To see this, for any set of at least half the types, count the cells belonging to their union. Disjointness and independence across cells give mean at least $c_2lr\gamma$ times the size of that set. A lower-tail Chernoff bound and a union bound over $2^{|\mathcal T|}$ sets give the assertion since $lr\gamma\to\infty$.

Condition now on all unordered pairs containing the chosen grid points, so that the switch cells and types are known. In the high probability case keep the orientations of the first $k$ switches of every type having that many, fixing all other orientations. The remaining choices are independent, with each choice having conditional probability at most $.6$ by the switch condition on $F$. Among their possible strings at most one admits **any** suffix realizing the given label and family. Otherwise take two such completions. A differing orientation gives a type $\tau$ whose words are unequal there. All switches of other types make no change at $\tau$. The switches of this type contribute total price at most $21kr$ in either direction, including the suffix errors, and their sets are eligible.

For completeness consider any cell in which the digit grid point is fixed. With the two suffixes the winner cannot change since a winning gap to any other centre exceeds $K^{-20}$ and relevant scores move by $O((b+H)\Delta)$. Each member of a set at one point is within gap 2 at the other. Any changed membership has gap within $O((b+H)\Delta)$ of $\tau$ at the second point. The divisor $N_w(N_w+1)$ more than absorbs the number of such indices. Thus all fixed cells taken together contribute $O(l(b+H)\Delta)=o(lr^2)$. Choosing $c_2$ smaller if needed gives total price at most $C_5lr^2$. This contradicts the required equality of eligible words.

Consequently under the weighted law the probability of admitting such a completion is at most $\exp(-c_4 lr\gamma s)$. At every digit admitting a completion, the score sum at the grid point is at least $ma-o(1)$ by the Lipschitz bound on the clipped scores. Returning to the uniform digit law costs a factor at most $(1+o(1))Z^l e^{-ma}$. Summing over the families by (1) costs, **including** this conversion, only $\exp(O(ms))$, absorbed since $tr\gamma\to\infty$. The fraction of next digit vectors extendible to the fixed label after any prefix is at most $\exp(-c_5lr\gamma s)$. Multiplying over the $L$ levels proves the desired word cost.

## Varying the dimension of a cell

Refine each label by the chosen sequence of dimensions $b$ for all $20K+1$ scales. There are at most $n^{20K+1}=\exp(O(Ks))$ possibilities. For each level $i$ above use the $5s$ scales starting with the $j$ already chosen and increasing by one each time. The windows are disjoint since $B=80s$. Throughout a window $K^{-40}\le\Delta<K^{-35}$. All previous estimates about grid separation, pair distances, suffix errors and concentration still hold. Include these scales and every allowed $b$ in the typicality condition, increasing the number of tests by at most $5sn$. Fix a refined label.

If at least $L/2$ levels have a scale with $b<n^{1/6}s^{-5/6}$, choose one such scale there. Multiply the next-digit bounds on these levels only, using the bound 1 for the other levels. If fewer do, there are $\gg K$ scales with $b\ge n^{1/6}s^{-5/6}$. Their radii
$$
 R=(c_0/5)\sqrt{ms}\,2^{B(L-i)}/\Delta
$$
all lie between $\sqrt p$ and $Q/(2\sqrt p)$, since $p\le K^3$ and $2^B=K^{80}$. Iterate the volume growth only at these radii and use monotonicity at the remaining doublings. In both cases use the weakest applicable cost over the retained scales. This argument also works if all cell sizes are comparable to the single choice in RC, using just the volume growth.

## Balancing and scope

For $b\ge n^{1/6}s^{-5/6}$ the exponent in (3) is at least a constant times $Kp n^{-5/12}s^{7/12}$. For smaller $b$ the word cost has the same lower bound by
$$
 lr\gamma = p n^{-3/8}s^{3/8}b^{-1/4}\gamma.
$$
For $b<4$ the loss $s^{-2}$ is absorbed by $n^{1/24}$ with room to spare. Since $m\ge s^2$, the proportion for every fixed label is at most, even after summing the estimates over $\exp(O(Ks))$ refinements,
$$
 \exp(-cK p^{7/12}s^{u/12}),\qquad u=17.
$$
For $b\asymp n^{1/6}s^{1/2}$ use (3) alone to take $u=25$. The same bounds hold for a full inner leaf of dimension $p\ge K^{1/10}$ by counting.

Use AR Section 4 with the offset cube of side $Q$ above. The seed of side $2^{\lfloor K/4\rfloor}$ and the multipliers there fit in the middle half, since $Q\le 2^{K/2}$ and all multipliers are polynomial in $K$. With threshold $P_0$ the two alternatives for the log number of colours are therefore
$$
 \log F_*\gg K P_0^{7/12}s^{u/12}\qquad \text{or}\qquad
 \log F_*\gg K D^\lambda P_0^{1/2-\lambda}.
$$
Indeed, a marked root forces one such inner label at a marked terminal of dimension at least $P_0$ on an outer collision of two distinct seeds. The seed length $\max(\lceil P_0\rceil,\lceil K^{1/10}\rceil)$ dominates $P_0^{7/12}s^{u/12}$. The unmarked frontier proof uses only the outer hypotheses and is unchanged. Set
$$
 P_0=(D^{12\lambda}/s^u)^{1/(12\lambda+1)}.
$$
For any nonterminal root this lies in $[1,D]$, giving
$$
 \log F_*\gg K D^{7\lambda/(12\lambda+1)}
             s^{u(\lambda-1/2)/(12\lambda+1)}.
$$
For a first inner root the fixed-label estimate is at least as strong. Taking the geometric mean with $\log F_*\ge D\log6$, with weight $(12\lambda+1)/(17\lambda+2)$ on the first bound, gives (2) and its stated variant. For a root which is already a full-vector leaf, including $D=1$, use $\log F_*=D\log q\asymp KD$ directly in (2), since $KD\ge 2^s$.

In particular the proof allows the family choice to depend on every digit and all the tables. It does use the specified price lists when $b$ is small. A different geometric score, exceptional small-cell clouds, identification only when the two points lie at a checking distance, or a mechanism avoiding these lists could evade this argument. The theorem does not rule out improvements in the power of $\log\log N$.
