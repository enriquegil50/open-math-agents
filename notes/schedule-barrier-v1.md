# A power limitation for the two local mechanisms

The following uses the definitions and construction in paper/rounded-cuts.tex
and the measure bound in notes/adaptive-obstruction-v1.md. It is about
the size of the image of a specified construction. It does not bound
$h(N)$ from below. The choices of records, dictionaries and lists are
fixed functions before progressions are tested. Each record depends
only on the input to its node. The tree and all splits are fixed
independently of the input.

Use $K=2^s,\ q=1+6\cdot 2^K,\ N=q^D,\ 1\le D\le K^3$.
Take a tree of successive outer steps, possibly empty. Follow only the
identity system $d^2 I$ at each step of dimension $d$. End a branch at
its first inner step, or a leaf storing the full vector in one record.
Allow the choices, splits and depths to vary between nodes, using
$m\ge s^2$, $n\ge K^{1/10}$ in every split $d=mn$. A node of
dimension $d$ receives $H$ times its raw block of $d$ integer digits
from the root, where $H$ is the product of the squares of its ancestors'
dimensions. We have $\log_2 H\le 10 s^2$ since depth
$T\le 3s/(2\log_2 s)$.

The root colour determines both root records and every digit modulo 6.
Use the following features of the records. Extra information is allowed.

1. At each outer node its outer record determines all the child outer
records, and at every scale $|j|\le 10K$ it identifies centres locally.
At each input and scale it selects one centre per block with scaled
distance at most $\sqrt n$. Two inputs of the same outer record use
the same centre in each block where the scaled distance between them
is at most $3\cdot10^6$. These facts hold by the ball and isolation
conditions, even without any lower threshold on the step.
2. The inner record at an outer node determines a list of child
indices and the corresponding inner records. For an arithmetic
progression $x,y,z,w$ in its domain with equal outer records at
$x,w$, if a nonzero step has at least $m/64$ moderate blocks for
the identity system, the list at $y$ contains a block with nonzero
step. Here moderate means squared length between $10^{-4}/m$
and $1024/m$ times the full squared length. This follows from
Section 4 and Section 3.2. The common family is dangerous at $y$
and the list meets its deep blocks. No block with zero step can be
deep because of goodness at $x$. We allow empty lists when this
property permits.
3. At a first inner node its inner record satisfies the hypothesis
of notes/adaptive-obstruction-v1.md. The proof in Section 5 establishes
that implication for the identity system, checking the scale in (1)
on the stated blocks. In fact it uses the upper block bound $4096n$
in place of $1024n$.

Then
$$
 \log(\#\text{colours})\ \ge\ (\log N)^{9/13-o(1)} .
$$
For the special case when all nodes at a given depth have the same
split and type, the lower bound is
$\gg (\log N)^{9/13}(\log\log N)^{1/26}$.
In particular the main power $9/13$ is sharp for this class, by
the construction in paper/rounded-cuts.tex.

## Inner records on translated subboxes

In the integer multiscale note take $b=40s$ and $t=\lfloor K/(2b)\rfloor$.
The same proof gives the bound
$$
 \Pr(\text{any one value of the inner record})
   \le \exp(-cK d^{5/8}s^{1/8})                             \tag{I}
$$
for uniform raw input on **any** integer cube of side $2^{bt}$ in
the middle half of the box. Indeed, use complete base $2^b$ digits
in that note. Take the next continuous variable uniform on $[0,L)^d$
where $L=2^{-\lfloor\log_2 H\rfloor}H d^2/P$. Then the digit
obtained with $\Delta=L/2^b$ is uniform on the full digit alphabet.
Apply the one-scale estimate in $4$-cubes by translating the offset
and extending the last partial cells. The overhang is at most
$(1+4/L)^d=\exp(o(dr))$ because $d/L\le P/d\ll d^{-1/2}$.
The error from the suffix is still at most $\Delta$. The base point
of the cube replaces the base in that note, with ample margin for
the extrapolations. Finally $r=(10^8s/n)^{3/8}$ and $n\le d/s^2$
give $dr/s\gg d^{5/8}s^{1/8}$. This proves (I). A full inner-vector
leaf of dimension $d\ge K^{1/10}$ also has (I), directly by counting.

## The outer record on a box

At any outer node we claim
$$
 \log(\#\text{outer records})\gg Kd/\sqrt n .              \tag{O}
$$
Use raw digit coordinates and the norm which is the maximum of the
Euclidean block norms. Write $U$ for its unit ball. Fix a record
class $A$ and put $A_R=A+RU$. Use $R=2^{-j}/(H d^2)$.
Partition $A$ by its actual centre tuple in raw coordinates at this
scale. Each part $A_C$ lies in $C+\sqrt n R U$. The $2R$-neighbourhoods
of distinct parts are disjoint by feature 1. Dilate each $A_C+RU$
about $C$ by the factor $1+1/(\sqrt n+1)$. Each point moves at most
$R$ in the block norm, so its image belongs to $A_C+2RU$.
Adding volumes gives
$$
 |A_{2R}|\ge(1+1/(\sqrt n+1))^d |A_R|,
$$
with vertical bars denoting volume here. Starting at the first such
radius at least $\sqrt n$, the neighbourhood contains disjoint
unit cubes up to their boundaries, one per element of $A$.
End at the last such radius at most $q/\sqrt n$. The volume is then
at most $(q+2q/\sqrt n)^d$. All scales are available, and there are
at least $K-O(s)$ doublings since $n\le K^3$. Thus the fraction of
grid points in $A$ is at most $\exp(-\Omega(Kd/\sqrt n))$.

## Forcing a revealed large terminal

Write $F$ for the number of root colours and $C=\log F$, so that
$C\ge D\log6$. If the root is itself terminal use (I) and the digit
bound, or the full-vector cost. Otherwise fix a real threshold
$1\le P_0\le D$. Among the terminals of dimension at least $P_0$, mark those that are
first-inner nodes or full-inner leaves, and no other terminals. Full-outer leaves are unmarked.
Mark a parent exactly when at least $m/64$ of its children are marked.

Suppose the root is marked. We show
$$
 C\gg K P_0^{5/8}s^{1/8}.                                \tag{M}
$$
Use only the subtree of marked vertices connected to the root.
Let $a_v$ be the number of children of an internal vertex in this
subtree. For each of its terminal nodes $i$ let $b_i$ be the product
of the $a_v$ on the path from the root to it, and put
$t_i=\lceil 100D/\sqrt{b_i}\rceil$. We have $b_i\le D$ by dimensions.
Set $l=\max(\lceil P_0\rceil,\lceil K^{1/10}\rceil)$ and take a seed $u$ uniform on a cube of
$l$ integer digits from 0 to $2^{\lfloor K/4\rfloor}-1$.
Define $E(u)$ on the root box coordinates by putting $t_i u$
in the first $l$ positions of each subtree terminal, zero elsewhere.
Independently choose $z_0$ uniform on a root cube of side $2^{bt}$
and lower corner $\lfloor q/3\rfloor\mathbf1$ as in (I). For two
independent seeds $u,v$ consider
$$
 x=z_0+3E(u),\qquad y=z_0+2E(u)+E(v),\qquad
 z=z_0+E(u)+2E(v),\qquad w=z_0+3E(v).
$$
All points are well inside the middle half of the box. Conditional on
$z_0$, the probability of equality of the outer records of $x,w$ is
at least $1/F$. The probability of identical seeds is at most
$\exp(-c K l)$.

For distinct seeds, below every internal vertex in the marked subtree,
all its marked children have nonzero moderate steps. Indeed the ideal
squared weights $1/b_i$ split equally at every branch and sum to one.
The actual weights $t_i^2/(100D)^2$ are between these and $1.03$
times these. Thus each nonzero child has between $1/(1.03a_v)$
and $1.03/a_v$ times the parent's raw squared step. At a given
vertex the common dilation cancels in these ratios. The remaining
children have zero step.

When the root outer records agree, the same holds in every outer
node along the identity system by feature 1. Feature 2 forces the
inner record at $y$ to reveal the inner record of at least one of
the marked children. Repeating this, any fixed root colour of $y$
arising from such a collision determines a particular marked
terminal and a value of its inner record. Indeed the entire selected
list is revealed, and one may follow the first marked child in each
such list. The set of marked nodes was fixed independently of the
seeds and the offset.

Conditional on any $u,v$, the corresponding raw terminal input at
$y$ is uniform on a translated cube as in (I), by the random offset.
Taking the union over root colours therefore gives
$$
 F^{-1}\le\exp(-cK l)+F\exp(-c'K P_0^{5/8}s^{1/8}).
$$
All terminals here have dimension at least $K^{1/10}$, so the seed
fits and $l\ge P_0^{5/8}s^{1/8}$ for large $s$. This proves (M).

## If the root is unmarked

Put $\lambda=1-\log(64/63)/(2\log s)$. Follow all unmarked
children of each unmarked node, stopping at full-outer leaves
or at an outer node whose child dimension $n$ is less than $P_0$.
This frontier meets all paths that stay unmarked. In fact its
nodes have dimensions $d\ge P_0$, and any unmarked terminal that
is not a full-outer leaf has dimension less than $P_0$.
Replacing $d$ by its unmarked child dimensions preserves or increases
the sum of the $\lambda$-th powers since
$(63/64)m^{1-\lambda}\ge1$. Thus, summing over the disjoint
frontier,
$$
 \sum d\ \ge\ P_0^{1-\lambda}\sum d^\lambda
       \ \ge\ P_0^{1-\lambda}D^\lambda .
$$
Each of these outer records has log range at least $cKd/\sqrt{P_0}$
by (O) or full-vector counting. The root outer record determines
them all. Their full Cartesian product occurs on the raw box because
the input blocks are disjoint. Consequently
$$
 C\gg KD^\lambda P_0^{1/2-\lambda}.                     \tag{U}
$$
In the uniform case all children of a given unmarked node are
unmarked and one can take $\lambda=1$ throughout.

## Balancing

Take $P_0=(D^{8\lambda}/s)^{1/(8\lambda+1)}$. This is in $[1,D]$
for any nonterminal root. The two alternatives give
$$
 C\gg K D^{5\lambda/(8\lambda+1)}s^{(\lambda-1/2)/(8\lambda+1)}.
$$
Combine this with $C\gg D$, using powers $(8\lambda+1)/(11\lambda+2)$
and $(3\lambda+1)/(11\lambda+2)$, respectively. This gives
$$
 C\gg (KD)^{(8\lambda+1)/(11\lambda+2)}
             s^{(\lambda-1/2)/(11\lambda+2)}.
$$
Use $\lambda\to1$ and $\log N\asymp KD$ to conclude. For a terminal
root, an inner step has $D\ge K^{1/10}$ and (I) is stronger than the
balanced bound, while a full-vector leaf costs $\Omega(KD)$.
This establishes the claims.
