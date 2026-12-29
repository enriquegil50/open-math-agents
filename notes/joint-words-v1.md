# A bound for simultaneous interval-word tests

Take $a$ rows of $n$ binary entries. Give the matrices arbitrary labels with
the following requirement. If two matrices differ on every row (that is,
the two strings in each corresponding row are unequal) and the total
number of bit differences is at most $B$, then their labels must differ.
The same proof will only require that the sum of the **last indices**
where they differ in the individual rows, indexing from one, is at most $B$.

Write $M=(n+1)^a$, $t=\lceil\log_2(4M(a+1))\rceil$. Given $0<c<1$,
use $b=\lceil(t+\log_2(2a))/c\rceil$. For $B\le n$, we claim
$$
 \log_2(\#\text{labels})\ \ge\ (1-c)(B-ab)-t.                 \tag{1}
$$
In particular, when $a^2\log(2n)=o(B)$ there must be at least
$(1-o(1))B$ bits. This is a result for a word model. It does not assert
that actual colourings must solve this problem on unrestricted matrices.

## Argument

Fix a nonempty label class $A$ of density $2^{-m}$, let $x$ be uniform
in $A$, and for $k\in\{0,\ldots,n\}^a$ define the fibre $A_k(x)$ by
requiring agreement with $x$ outside the first $k_i$ places of row $i$,
for every $i$. Use $S(k)=\sum k_i$ and $f(k)=\log_2 |A_k(x)|$.
There is some $x$ for which simultaneously

* $f(k)\ge S(k)-m-t$ for all $k$,
* for all $k$ such that $k_i+b\le n$ for every $i$, and for each $i$,
  $$f(k+b\mathbf1)-f(k+b\mathbf1-be_i)\ge
       f(k+be_i)-f(k)-t.                                   \tag{2}$$

Indeed the first inequality fails at fixed $k$ with probability at most
$2^{-t}$ by multiplying the size threshold by the number of fibres.
For the second, condition on the entries fixed in the largest fibre.
Let $I$ be the additional $b$ entries of row $i$, and $J$ the additional
$b(a-1)$ entries of all other rows jointly. Write $p$ for the conditional
joint law and $p_I,p_J$ for its marginals. At a sampled pair,
$$
 2^{f(k+b\mathbf1)+f(k)-f(k+b\mathbf1-be_i)-f(k+be_i)}
     =p(I,J)/(p_I(I)p_J(J)).
$$
The probability that this is less than $2^{-t}$ is at most $2^{-t}$
by summing over the discrepant pairs. The union bound works by the
choice of $t$.

For such an $x$, take a global minimizer $k$ of $f(k)-cS(k)$. Comparison
with zero gives $(1-c)S(k)\le m+t$. If $m<(1-c)(B-ab)-t$, then
$S(k)+ab<B\le n$, so (2) applies, and minimality gives
$$
 f(k+b\mathbf1)-f(k+b\mathbf1-be_i)\ge cb-t\ge\log_2(2a).
$$
Among $A_{k+b\mathbf1}(x)$ the proportion agreeing with $x$ on the whole
of row $i$ is at most $1/(2a)$, since even requiring agreement only on
its additional $b$ entries costs this factor. Thus some matrix from this
fibre differs on every row. The total of the last indices of differences
is at most $S(k)+ab<B$, a contradiction. This proves (1) by taking
a largest class. Letting $c$ tend slowly to zero proves the asymptotic
statement.

## A weighted variant

Suppose now that labels must differ whenever all rows change and
$$
 \sum_{i=1}^a d_i^2\le B^2,\qquad d_i=\text{last differing index in row }i.
$$
Since $\sum d_i^2\le(\sum d_i)^2$, (1) applies without change.
Consequently a method that distinguishes every simultaneous disagreement
at a fixed total squared cost cannot automatically save a factor
$\sqrt a$ in the label length, even though some row has last differing
index at most $B/\sqrt a$. The same implication holds for Hamming
weights in place of the last indices. The range $B\le n$ is essential
to this formulation.
