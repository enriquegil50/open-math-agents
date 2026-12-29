# Single-shift limitation for rounded-cuts-v1

This concerns the same local experiment as Section 7 of torus-centres.tex,
with the new definitions of regularity, goodness and danger.
Write $h=P^{-1/2}$ and $r=h^{3/2}$. The number of bits necessary for
the isolated test on real vectors is $\Omega(p r)$.
All asymptotics below are uniform for the parameters in the inner step.

Take zero shift and work in coordinates $v_i/P$.
Start each block with the n midpoint quantiles of the density
$\phi=e^F/Z$ on $[0,1]$. Thus the fraction of points in any interval
differs from its measure by at most $2/n$. The smallest distance to the
integers exceeds $\eta$ as the density is at most 2. Means of F deviate
from the auxiliary mean by $O(1/n)$, and means of $T_0+T_b$ by $O(h/n)$,
by the bounded variations (or by integrating level sets).
Consequently all the required close-cut counts and mean T tests hold,
since $n h^2\to\infty$ and $nr\to\infty$.
Move all points in $[.17,.20]$ by one common amount of size $O(1/\sqrt n)$
to make the mean F equal to $a+\delta/2$. This works by continuity,
since their fraction is bounded below, the derivative of F there stays
strictly negative and $|a+\delta/2-\mathbb E_{\rm aux}F|\le 2/\sqrt n+\delta$.
The shift stays away from every cut and does not change any T test or count.

Use two types of disjoint pairs, with a binary choice of order in each.
In each block use
$$
 k_s=\lfloor 10^{-3}nr\rfloor,\qquad k_f=\lfloor 10^{-3}nh\rfloor
$$
pairs of the respective types. For the first type choose matched
quantiles $b,-b$ modulo 1 with $r\le b\le2r$ by symmetry, lifting
the second value to $-b$ in the reals. Such shifts by integers leave
the point tests unchanged.

For the other type, some interval of length $h/10$ in $[h/4,3h/4]$
has no cut and stays at distance at least $h/100$ from the cuts.
Indeed there are at most two dyadic points in that range, so a gap
of length at least $h/6$ exists. Select pairs from this interval of
separation in $[41r,42r]$. To verify abundance, the interval contains
at least $.06nh$ quantiles for large n since $\phi\ge e^{-1/4}$.
Use a gap of $\lfloor41.5\phi(0)nr\rfloor$ in the quantile indices.
The physical gap is $(41.5+o(1))r$ because $\phi(t)=\phi(0)+O(h)$
there. There are at least $.05nh$ candidate pairs, of maximum degree
two as edges on quantile indices. Greedy selection gives the required
disjoint pairs. All extrapolations of these pairs stay strictly in
$(0,h)$ without meeting any cut since $r=o(h)$.

Every choice of bits is good with exactly the same score and all
the same empirical counts per block. Take a code on $mk_s+mk_f$ bits
of size $\exp(\Omega(mk_s))$ in which distinct words differ on at least
one third of each of the two collections of bits separately. This
exists by taking independent uniform words and applying the binomial
tail bound and a union bound, using $k_f\ge k_s$.

For a distinct pair y,z, each changed pair of the second type contributes
between $2(41r)^2$ and $2(42r)^2$ to the sum of squared steps in the
normalized coordinates. Since $hr^2=h^4=P^{-2}$, the sum on this type
alone is at least $(2\cdot41^2/3000-o(1))p/P^2>p/P^2$, and the
per-block sum is at most $3.528 n/P^2$. The first type contributes
at most $O(n r^3)=o(n/P^2)$ per block. This proves the total and
block tests of the old Section 7, with the block count following
from the per-block upper bound of $4n$ in the original coordinates.

For either extrapolated endpoint, a changed pair of the first type
takes its two values from $\pm b$ to $\pm3b$, lowering F per coordinate
by $2b-8b^2\ge r$. This lowers the total F by at least a constant
times $p r^2=p h^3$, while the second type can add at most $8p h^4$
by the quadratic identity. Thus the mean F stays below the danger
threshold. Every $G_b$ is 3-Lipschitz. The first type therefore increases
its sum by at most $2\cdot10^{-3}p r\cdot12r=.024p h^3$.
On a changed pair of the second type, $G_b$ has second derivative
at most $2-1/h$ on smooth pieces, with continuous derivative along
the paths, as F has curvature 2, $T_0$ has curvature $1/h$ and
$T_b$ is convex away from its cut. The contribution from the linear
part cancels on each swapped pair. Equivalently, summing the two
second differences gives an upper bound $(2-1/h)$ times the sum
of squared steps of the pair. Therefore these pairs lower the
global sum by at least $p h^3/2$ for large s. No mean $G_b$ reaches
its danger threshold. Neither extrapolated point is dangerous.

All points in the code must receive different labels in the isolated
test. This proves the asserted lower bound, including for any extra
condition depending only on the empirical measures in the blocks
that holds for the common quantile configuration. It is not a bound
on the colouring number for the integer problem.
