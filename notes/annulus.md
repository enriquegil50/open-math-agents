# Centre identification only at the tested distances

Use the notation of [A limitation of alternating records](../paper/record-cost.pdf).
In property 1 keep the requirement that the parent's outer record
determines all child outer records. Keep the assigned centres with
the same radius bound. Replace the local identification requirement
by the following one. Fix any constant $0<\theta\le1$. At each scale each point $w$
selects a set $S(w)$ of at least $\theta m$ blocks, before seeing
its partner. The sets may depend on the point and the scale.
Take two distinct points $x,w$ of the node with equal outer records,
with the same raw coordinates modulo 3 and of the same Euclidean norm.
Use $d=mn$ for the dimension and $H$ for the dilation to the node.
Measure differences in **raw** coordinates below. At an allowed
scale $j$ write $R=2^{-j}/(H d^2)$. Only require agreement when
$$
 10^4 \le \frac{\|x-w\|}{3R\sqrt m}<2\cdot10^4
 \quad\text{and at least }m/64\text{ blocks are moderate}.
 \tag{A}
$$
Call a block moderate when its squared norm of the difference lies in
$[10^{-4},1024]$ times $\|x-w\|^2/m$. Require agreement
of the selected centres on each moderate block belonging to $S(w)$.
The condition is for ordered pairs. The original property implies
this one since a moderate block in (A) has scaled length below
$32\cdot60000<3\cdot10^6$.
A point of the node in this paragraph is identified with its raw
coordinates. The progression with these endpoints exists in the box,
since the raw difference is divisible by 3. No hypothesis about the
two inner records is used here.

**Claim.** Both conclusions of the supplement still hold, allowing
constants to depend on $\theta$. It suffices to prove (O) with this
weaker condition.

Append the norm squared and the residues modulo 3 to the outer
record locally at this node. This costs $O(K+d)$ bits and ensures
that the two auxiliary equalities always hold in each class $A$.
Let $U$ be the product of $m$ Euclidean unit balls of dimension $n$.
Use $A_t=A+tU$, with Lebesgue volume denoted by vertical bars.
Write $E=A_R$ and select a representative $x\in A$ with
$z\in x+RU$ for each $z\in E$, measurably by the first eligible one.

Put $\epsilon=\min(.01,\theta/2)$. Take $B=2^{17}$.
We prove uniformly over nonempty classes that
$$
 |A_{BR}|\ge \exp(c_\theta m\sqrt n)|E|.                 \tag{B}
$$

## Either the neighbourhood grows or there are common witnesses

Call $z\in E$ regular if there is $z'\in E$ with
$\|z_i-z'_i\|\le 120000R$ in all blocks $i$, and in at least
$(1-\epsilon)m$ blocks with
$$
 40000 R\le \|z_i-z_i'\| \le 50000 R.
$$
This defines a measurable set since the constraints are closed on
a compact set. Let $I$ be the irregular subset.

Suppose $|I|\ge|E|/2$. Let $T,T'$ be independent uniform vectors on
the cube $[-aR/\sqrt n,aR/\sqrt n]^d$ with $a=45000\sqrt{3/2}$.
The difference satisfies the first condition in every block because
$2a<120000$. In each block its mean squared length is
$45000^2 R^2$. Hoeffding's inequality for the $n$ independent bounded
squared coordinate differences gives failure probability at most
$2e^{-c_0 n}$ for the indicated interval of lengths, with absolute
$c_0>0$. Independence of blocks and a union bound give probability
at most $2^m(2e^{-c_0 n})^{\epsilon m}\le e^{-c_\theta' d}$
of failing the combined test, for large $n$. Writing $\nu$ for the
Lebesgue probability density of $T$, we have
$$
 \int(1_I*\nu)^2
    =\mathbb E |I\cap(I+T-T')|\le |I|e^{-c_\theta'd}.
$$
Indeed, a good difference cannot join even one point of $I$ to a
point of $E$. The support lies in $A_{BR}$ since $a+1<B$.
Cauchy gives $|A_{BR}|\ge |I|\exp(c_\theta'd)$, proving (B)
in this case. Here the support assertion refers to $1_I*\nu$.

## Dilation on a subset of blocks

Otherwise use all regular $z$. If $x$ represents $z$ and $\tilde x$
represents any $\tilde z\in E$ with $\tilde z-z\in4RU$, take the
representative $w$ of one witness $z'$ for $z$. The choice of $w$
may use any eligible point of $A$ within $R$ in block norm of $z'$,
independently of the fixed representatives of points to be dilated. Each of the two
differences from $w$ changes the lengths of $z-z'$ by at most
$6R$ in every block. The root mean squared block length divided by
$R$ for each difference lies strictly between 30000 and 60000,
by
$$
 (1-.01)39994^2>30000^2,\qquad
 50006^2+.01\cdot120006^2<60000^2.
$$
The $(1-\epsilon)m$ indicated blocks are moderate for both pairs.
By (A), on their intersection with $S(w)$ both representatives
agree with $w$ in the choice of centre. This intersection, of size
at least $\theta m/2$, works for **every** such $\tilde z$.

For each regular $z$ choose a set $J$ of at least $\theta m/2$
such blocks, and keep a single $J$ holding on a subset of volume
at least $2^{-m-1}|E|$. Measurability follows by using the first
eligible witness representative and set of blocks. For instance
one may take any representative at distance at most $R$ in block
norm from a witness, giving finitely many closed feasibility tests.
Partition the retained part by the tuple of centres on $J$.
Dilate just those blocks in each part about the specified centres
in raw coordinates, by the factor $1+1/(\sqrt n+1)$.
A point moves at most $R$ in block norm, so its image lies in $A_{2R}$.
If two images coincide their antecedents differ by at most $2R$
in block norm, hence use the same tuple. The dilation is injective
on each part. Thus
$$
 |A_{2R}|\ge 2^{-m-1}(1+1/(\sqrt n+1))^{\theta mn/2}|E|
 \ge \exp(c_\theta m\sqrt n)|E|
$$
for large $n$. This proves (B) also in this case.

Start with the least allowed $R\ge 3\sqrt n$ and multiply by $B$
until the next multiplication would give a radius greater than
$q/\sqrt n$. The number of steps is $(K-O(s))/17+O(1)$ and the
scales are allowed since $\log_2(Hd^2)=O(s^2)$. At the start we
have volume at least $3^d\#A$ from cubes of side 3 centred at the raw points,
since those points are in a fixed residue class. At the end it is
at most $(q+2q/\sqrt n)^d$. Iterating (B) gives
$$
 \log(q^d/(3^d\#A))\gg_\theta K m\sqrt n.
$$
Summing the cardinality estimate over the $3^d$ choices of
residue cancels the factor $3^{-d}$. The extra norm label costs
$O(K)$ bits, negligible since $m\sqrt n$ tends uniformly to infinity.
This proves (O) with a changed constant. The marked case did not
use any identification condition. It still uses the determination
of child outer records by their parent. Hence the supplement applies
with this new hypothesis.

The conclusion relies on the tested blocks being fixed at one
endpoint before comparing it with its partner. A condition allowing
an arbitrary choice of a small subset after both endpoints are
known would need a further argument.
