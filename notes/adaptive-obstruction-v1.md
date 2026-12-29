# An integer multiscale limitation for the inner record

Use Sections 3 and 5 of paper/rounded-cuts.tex. Here $a$ denotes the
left end of the band. Write $G$ for the probability of goodness for
one uniform shift, $h=P^{-1/2}$, $r=h^{3/2}$. The assumptions include
$K=2^s,\ p=mn\le K^3,\ m\ge s^2,\ n\ge K^{1/10}$. Write
$q=1+6\cdot 2^K$. We use only the system $p^2 I$.

Allow the domain to be $H\{0,\ldots,q-1\}^p$ for any positive
integer $H$ with $\log_2 H\le 10s^2$. Let a label on that domain
have the following property.
At each dyadic scale $j$, $|j|\le 10K$, there is a dictionary of
at most $\lceil K^8/G\rceil$ shifts. Each vertex $v$ selects a
shift, arbitrarily but before pairs are tested, good there for the scaled point
$2^j p^2 v$. If $x=2y-z,y,z,w=2z-y$ are in the domain and
$$
 g=2^j p^2(z-y),\quad p\le\|g\|^2<4p,\quad
 \#\{i:10^{-4}n\le\|g_i\|^2\le1024 n\}\ge m/64,
 \tag{1}
$$
where $i$ indexes blocks, then if $y,z$ have equal labels and
selected the same shift at this scale, one of $2^j p^2 x$ and
$2^j p^2 w$ must be dangerous for this shift. No condition is
imposed here if the selected shifts differ. We allow this implication to be required only
when $\|y\|=\|z\|$.

**Claim.** Such labels require $\Omega(Kpr/s)$ bits. This is within
$O(s^2)$ of the total local cost for this system in Section 5. We allow
one joint label for all scales, dictating no special decomposition.
The claim concerns the stated mechanism. It does not impose this
local implication on arbitrary valid colourings. For example, a valid
colouring could use a different system or use other information from
the outer pair.

Append the squared norm to the label. This costs $O(K)$ bits,
negligible since $pr/s\to\infty$. We can now assume equal norms
inside a label and prove the stronger bound for the enlarged labels.

## One scale, arbitrary representatives

Fix a scale, an offset $c\in\mathbb R^p$ and a label. For a measurable
set of $t\in[0,4)^p$ suppose there is a representative $v(t)$ of the
label, satisfying
$$
 \|2^j p^2 v(t)/P-c-t\|_\infty\le \delta/100.
 \tag{2}
$$
Assume also that the extrapolations of any two representatives
stay in the domain. We only need the case of
a measurable choice, automatic if one chooses the first eligible
representative in a fixed ordering. We claim the relative volume of
this set is at most $\exp(-c_1pr)$ for an absolute $c_1>0$.

For a fixed selected shift $\sigma$ take $u=t+c+\sigma$. Under
uniform $t$, each coordinate of $u$ ranges over an interval of
length four. We may translate these intervals by individual integers
to make their left endpoints belong to $[0,1)$, applying the same
translations to the true arguments of the representatives. Products
of uniform laws on these new intervals will be the reference measure.
Under the tilted law of independent coordinates, multiply the density
of each by $e^{F(u)}/Z$, with $Z$ as in Section 5. Every representative
assigned this shift has mean $F$ at least $a$ in its true arguments,
so its ideal vector $u$ has mean $F$ at least $a-\delta/100$.

We show that under the tilted law, the part assigned this shift has
measure at most $\exp(-c_2pr)$. Changing back and taking the union
bound over the dictionary gives the one-scale claim. Indeed
$$
 \lceil K^8/G\rceil Z^p e^{-p(a-\delta/100)}
 \le 2K^8(4/\delta)^m e^{1.01p\delta}
 =\exp(O(ms))=\exp(o(pr))
$$
by the band estimate and $p\delta=10ms$.

## Typical blocks under the tilted law

All the coordinate intervals contain $[1,3]$. A block is usable if
it admits the following disjoint pairs of its entries.

* $k=\lfloor .001nr\rfloor$ pairs with one entry in
  $2+[r,2r]$ and one in $2-[r,2r]$.
* $k_0=\lfloor .01n\rfloor$ pairs from $2+[.27,.48]$
  with separations between $12.875h^2$ and $13.125h^2$.

The probability of failure is $\exp(-\Omega(nr))$.
For the first test each interval has mass at least $e^{-1/4}r/4$
and the usual binomial lower tail suffices. For the second, put
$w=h^2/8$ and fit as many intervals of length $208w$ as possible
end to end into $2+[.27,.48]$. Divide each into $208$ consecutive
bins of length $w$ and pair the first $104$ with the last $104$
by translation by $104w=13h^2$. Pair entries up to the smaller count
in each pair of bins. The total available number is the minimum,
over all choices of one bin from each pair, of the number of entries
in the chosen bins. Every such union has length $.105-o(1)$ and
probability at least $(.105-o(1))e^{-1/4}/4>.019$. A binomial
tail and union bound over $2^{O(h^{-2})}=\exp(o(n))$ choices prove
the second test. Endpoint conventions for bins can be half open.

By independence the probability that fewer than $.98m$ blocks
are usable is at most $2^m\exp(-\Omega(mnr))$,
that is, $\exp(-\Omega(pr))$.

## Orbits and well-separated orders

Act in every block by permutations of the entries in $[1,3]$,
holding the other entries fixed. Conditional on the set of indices
inside $[1,3]$, their tilted law is exchangeable. In particular a
uniform random permutation preserves the law and the usable blocks.

Take a configuration with $m'\ge.98m$ usable blocks. Choose the
indicated pairs there. All orders of these pairs belong to its orbit.
There is a binary code on the $m'k+m'k_0$ choices of order, of size
$\exp(\Omega(pr))$, in which two distinct codewords differ on at least
one third of each of the two collections of pairs. Take independent
uniform codewords and use the binomial tail and union bound. The
first collection has size at least $(.00098-o(1))pr$.

We verify that no two such orders can both belong to the part of
the label assigned to this shift, even after any common permutation
within the orbit. First compute in the ideal arguments.
The second kind of changed pairs contributes at least
$$
 (2\cdot.98\cdot .01\cdot12.875^2/3-o(1))ph^4>1.07 ph^4
$$
to the sum of squared steps and at most
$2\cdot .01\cdot13.125^2 nh^4<3.45nh^4$ per block.
The first kind contributes at most $32 k r^2=o(nh^4)$ per block.
Returning to original scaled coordinates multiplies squared lengths
by $P^2=h^{-4}$. The errors of (2) contribute at most
$2P\delta/100=o(1)$ in each step coordinate. Therefore $p\le
\|g\|^2<4p$ and the block condition in (1) follows from the total
and the per-block upper bound of $4n$. The ideal vectors are
different by more than the tolerance in (2).

The sum of $F$ over the two positions of a changed pair near 2 goes
down by at least $2r$ at either extrapolation. Indeed, writing the
two entries relative to 2 as $v,-v'$ for $r\le v,v'\le2r$, their
new distances to 2 are $2v+v'$ and $2v'+v$. Use
$F(t)=1/4-|t|+t^2$ near the integer. Such pairs lower the global
mean by $\Omega(r^2)=\Omega(h^3)$. The second kind adds at most
$7h^4$ to the mean by the quadratic identity. Thus the mean $F$ of
each extrapolation lies below the danger threshold whenever the
two representatives were good, since $\delta=o(h^3)$ and all errors
are bounded by $3\delta/100$ in each ideal extrapolated coordinate.

For each $G_b$ the first kind of pairs can add to the ideal mean at most
$2\cdot .001r\cdot 3\cdot4r=.024h^3$ by the Lipschitz bound.
For the second kind all the paths stay away from the cuts, hence
$G_b=F$ there and the same $7h^4$ estimate applies. Since good
representatives have mean $G_b$ at most $a-\tau_b+2h^3$, the
Lipschitz errors $O(\delta)$ leave both extrapolations below every
global danger threshold. This proves the claimed incompatibility.

Under a uniform common permutation each order of the code is
uniform over the orbit. As at most one can be assigned the label and
this shift, the proportion of the orbit so assigned is at most the
reciprocal code size. Averaging over the tilted law and including
the exceptional configurations proves the required tilted estimate.

## Many scales on the integer box

Use $b=\lceil 40s\rceil$ and $T=\lfloor K/(2b)\rfloor$. For each of
$T$ levels, independently choose a uniform $t_l\in[0,4)^p$.
Write $A=\lfloor\log_2 H\rfloor$, $\theta=2^{-A}Hp^2$ and
$\Delta=2^{-b}\theta/P$. Put $d_l=\lfloor t_l/\Delta\rfloor$
coordinatewise and use the integer point
$$
 v/H=\lfloor q/4\rfloor\mathbf1+\sum_{l=1}^T 2^{b(T-l)}d_l.
$$
Here $4/\Delta<2^b$ for large $s$ since $p^2/P\to\infty$, and
$\Delta\ll K^{-34}=o(\delta)$. The whole support of $v/H$ is between $q/4-1$
and $q/4+2^{K/2}$ in each coordinate, so both extrapolations stay
in the box.

Fix a label and any prefix of digit vectors through level $l-1$.
At scale $j=-A-b(T-l+1)$, with $|j|\le10K$, the contribution of the prefix and base is a
fixed offset after division by $P$. The next digit contributes
$\Delta d_l$ and the remaining suffix has norm at most $\Delta$
in the supremum norm at that scale. Hence (2) holds for every
completion. The union of next-digit cells admitting any completion
of this label has relative volume at most $\exp(-c_1pr)$ by the
one-scale estimate. The conditional probability of an eligible digit
is at most this number at every stage, including after any eligible
prefix. Successive conditioning gives probability at most
$\exp(-c_1Tpr)$ for the enlarged label. A fibre of an original label has probability at
most $\exp(O(K)-c_1Tpr)=\exp(-\Omega(Kpr/s))$ by summing
over values of the norm. This distribution on inputs is independent
of both the dictionaries and the labels.
