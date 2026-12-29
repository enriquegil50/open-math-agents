# Several simultaneous shifts on one system

This note uses the scores and tests of Section 5 of paper/rounded-cuts.tex.
Put $h=P^{-1/2}$ and $r=h^{3/2}$, so $P^{-2}=h^4$.
Use $p=mn$ as in that manuscript. Let $a$ be a positive integer at most
$1/h$. To avoid conflict denote the left end of the band by $A$.

There are $a$ different shifts on $p$ coordinates and a finite set of
real vectors, good for every shift, with the following property.
For every pair $y,z$ in the set with
$$
 p\le\|g\|^2<4p,\quad
 \#\{j:10^{-4}n\le\|g_j\|^2\le1024n\}\ge m/64,\qquad g=z-y,
$$
require equal labels to imply that at least one of $2y-z,2z-y$ is
dangerous for at least one of the $a$ shifts. Then the labels require
$\Omega(pr)$ bits. The empirical distributions in every block for
every shift are independent of the point in the example. The variable
coordinates near the integer cuts of different shifts are disjoint.
This is a worst case over fixed lists of shifts. It need not model
random shifts chosen separately at each vertex or several different
linear systems.

## The signs and the extra pairs

Use real coordinates $v_i/P$ before adding the shifts. There are
$k=\lfloor10^{-3}nr\rfloor$ sign pairs for each shift in every block.
Let $R=mk$. The total number of positions used per block for signs is
$2ak=O(n h^{1/2})=o(n)$. On a sign pair the two possible states before
shifts are $(-r,r)$ and $(r,-r)$. Give the pair the same shift in both
coordinates. For its own shift add zero. For every other shift add $.33$.
Also allocate $k_0=\lfloor n/100\rfloor$ extra pairs in every block.
On such a pair the two states before shifts are $(-d/2,d/2)$ and its
reverse for $d=13h^2$. Add $.35$ for every shift.

All remaining positions have value zero before the shifts. We can
complete their shifts to give regularity and mean $F$ equal to
$A+\delta/2$ on every block for every choice of orders. To see this,
for each shift and block start with the $n$ midpoint quantiles of
the auxiliary law in Section 5. Replace the $k$ smallest positive
quantiles by $r$ and the $k$ largest by $1-r$ for its own signs.
These original quantiles were within $r$ of the integer cut. Thus
each mean of $T_0+T_b$ changes by at most $4kr/n\le.004h^3$
by the Lipschitz bound, and each mean $W_b$ by at most $.006r$
using $0\le W_b\le3$. The quantile errors before the replacement
were $O(h/n)$ and $O(1/n)$ as in Section 7. The change in mean
$F$ is $o(1)$.

Use quantiles in $[.31,.37]$ for all foreign signs and extra
pairs. The interval has auxiliary probability at least $.06 e^{-1/4}$
and we require $.02n+o(n)$ positions. For clarity about the mean
of $F$, choose any $2 k_0$ quantiles within
$[.336,.364]$, whose probability exceeds $.021$. This changes the
mean of $F$ by at most $.02\cdot .014+o(1)$ by its Lipschitz bound.
Foreign signs cost $o(1)$ in mean $F$. All the replacements just
described stay a fixed positive distance from all cuts, except
for the own signs treated above. They do not affect the $T$ tests,
and their contributions to the $W$ tests are exponentially small.

To adjust the mean of $F$ exactly, translate all quantiles in
$[.16,.22]$ by one common amount of absolute value at most $.02$.
The derivative of $F$ has magnitude at least $.52$ on $[.14,.24]$
and is negative, and the shifted fraction exceeds $.045$. The
available range in either direction therefore exceeds $.00046$,
enough by the previous estimate and the band's centering. The
moved values stay away from all cuts. The smallest distance to the
integers stays above $\eta$ as in Section 7. All point tests are
unchanged when any of the pairs are swapped. Distinct shifts in
this construction disagree by distance $.33$ on each of their
own sign positions.

## Encoding inputs

Use a binary matrix of $a$ rows and length $l=\lfloor R/100\rfloor$
per row. Encode each row into its $R$ sign pairs as follows. Put
$q=\lceil 1000 R h\rceil$. For large parameters $q=o(l)$ and
$q\to\infty$. Split the $l$ input bits into chunks intended to
have sizes $q,2q,4q,\ldots$, padding just the last with zeros.
For each chunk of padded size $t$ use an injective code of length
$16t$ and minimum distance at least $4t$. For example, greedy
deletion works since a Hamming ball of radius $4t$ has volume
at most $2^{16t H_2(1/4)}$ where $H_2(1/4)<.82$. The sum of
the padded sizes is at most $2l+q$, so there are enough pairs.
Fix any unused signs.
If a row changes and the last differing index is $j$, the number
of sign pairs changed in that row is between $4q$ and
$16(2j+q)$ by the same geometric sum.

Encode the full matrix also into the $mk_0$ extra pairs by a binary
code of minimum distance at least $mk_0/3$. This is possible by
greedy deletion since $al=O(pr/h)=o(p)$ and $mk_0\sim p/100$.
The point set has $2^{al}<\exp(K^5)$ elements.

## Testing any edge

Suppose two inputs differ in every row, with the sum of their
last differing indices at most $l$. The total number of changed
sign pairs is at most $16(2l+aq)=O(R)$, since $a\le1/h$ and
$1/h=o(R)$. Their entire contribution to the sum of squared
steps in normalized coordinates is $O(pr^3)=o(ph^4)$.
The changed extra pairs contribute between
$(338/300-o(1))ph^4$ and $3.38ph^4$. Thus $p\le\|g\|^2<4p$
in original coordinates. The extra pairs alone contribute at
most $3.38n$ per block there. The number of blocks with extra
contribution at least $10^{-4}n$ exceeds $m/4$ by summation.
At most $4m/1024$ blocks can have squared norm greater than
$1024n$, proving the second requirement.

For each shift separately its changed own signs reduce the sum of
$F$ at either extrapolated endpoint by at least $2r$ per pair as
in Section 7. The total reduction is at least
$8rq\ge 8000r R h\ge 7ph^4$ for large parameters. The other
pairs, all away from cuts, add at most $2\cdot3.38ph^4+o(ph^4)$.
Thus the global score stays below the danger threshold.
For $G_b$ the contribution of the changed own signs is at most
$2R\cdot 6r\le.012ph^3$ by 3-Lipschitz continuity. For every
other changed pair $G_b=F$ over the whole extrapolation, contributing
a total $O(ph^4)$. Hence the mean $G_b$ increases by less than
$h^3$ and neither extrapolated endpoint is dangerous for this shift.

Equal labels are therefore forbidden for **every** edge in the
last-index model of notes/joint-words-v1.md with length and budget
both $l$. The hypotheses there hold since
$a^2\log(2l)\ll h^{-2}s=o(pr)$ using $m\ge s^2$, $n\ge K^{1/10}$
and $p\le K^3$. Thus the label cost is at least $(1-o(1))l$.
This proves the assertion.
