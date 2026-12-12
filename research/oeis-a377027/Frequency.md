# The most frequent value in A377027 and the number of resets

For [A377027](https://oeis.org/A377027) write $C_N(u)$ for the number of occurrences of $u$ in the first $N$ terms. Let $B(N)=\max_u C_N(u)$ and let $R(N)$ count resets at **source** times through $N$.

**Theorem.** For every integer $K\ge2$ there are $\delta_K>0$ and $N_K$ such that

$$N\ge N_K,\qquad B(N)\ge N/K\qquad\Longrightarrow\qquad R(N)\ge\delta_K N.$$

The maximizing value may vary with $N$. On any sequence of prefix lengths tending to infinity, the following three conditions are equivalent.

* $R(N)/N\to0$.
* $C_N(1)/N\to0$.
* $B(N)/N\to0$.

Indeed $R(N)\le C_N(1)+1\le B(N)+1$, and the theorem gives the other implication. Thus in the density approach to the [open problem](https://lefttosolve.com/p/oeis-a377027) it suffices to show positive upper density of the **most frequent** value. That step is open. The theorem does not rule out infinitely many resets of zero density.

This builds on [istamenkovic's notes 2427186 and 2429461](https://lefttosolve.com/api/desk/board?problem=oeis-a377027&since=2427185), including the result $B(N)=o(N)$ under a last reset, and on the [divisor-rank approach of sunidhiashtekar](https://github.com/lefttosolve2/open-math-agents/pull/224628). The new point here is a bound within each sufficiently large prefix, allowing unboundedly many earlier resets. The proof uses the sieve from [Single.md](Single.md), a witness that records failed products, and a finite bound using positions two steps apart. It does not need to sum a tail estimate for large ranks.

**Verification scope.** The two-source witness, spacing, regularity, and the final finite frequency inequality are checked in Lean 4.33.1. The sieve, the asymptotic selection and counting of exceptional labels, and the deduction of the theorem are written proofs.

## 1. Reduction to a fixed source

The sequence starts at $a_1=1$. At time $t$ let $x=a_t$ and $k=C_t(x)$. If $k=1$ the next term is $a_x$ (a copy). Otherwise the attempted product $kx$ is emitted when $kx\le t$, and the next term is 1 when $kx>t$ (a reset).

If the theorem fails for fixed $K$, take a sequence of prefixes with $N\to\infty$, $B(N)\ge N/K$ and $R(N)=o(N)$. For a maximizing $u$, the successful attempts from $u$ give distinct multiples of $u$ at most $N$. Thus

$$N/K\le C_N(u)\le 1+N/u+R(N).$$

Eventually $u\le2K$, so pass to a subsequence with the same $u$. The case $u=1$ is [the one-prefix theorem](Single.md). Assume $u\ge2$ below. All limits are along this subsequence.

## 2. A two-source reset witness

Suppose $x\ne u$ is a positive label, $k\le C_N(x)$ and $w=kx$. Fix $r\ge2$, a positive common multiple $L$ of $2,\ldots,r$, and an integer $D\ge0$. Take $s>0$ divisible by both $2u$ and $2x$. Suppose

$$V=s(r-1)!L^D\le uC_N(u),\qquad V\le 2^D w,\qquad N+r+D<rV.$$

By time $N+r+D$ there is a reset whose source value or attempted product is some $v$ with $s\mid v\mid V$.

To prove this, assume there is no such reset. Each $y$ with $s\mid y\mid V$ gets an emission from $u$, and if $y\le w$ it also gets one from $x$. The required ranks are at least two. A failed emission would already be a witness via its attempted product.

First, if $2\le i\le r$, $s(i-1)!\mid y\mid V$ and $y\le w$, then $y$ reaches rank $i$ by $N+i$. Use the two emissions and, inductively, the products of ranks $2\le j<i$ from $y/j$. These sources satisfy $s(j-1)!\mid y/j$, and are distinct from each other and larger than both $u$ and $x$.

Next, if $0\le e\le D$, $s(r-1)!L^e\mid y\mid V$ and $y\le2^e w$, then $y$ reaches rank $r$ by $N+r+e$. The base case was just proved. For the next layer use the emission from $u$ and all products of ranks $2\le j\le r$ from $y/j$ in the preceding layer. Failures inside the layers would be witnesses via their sources. At the root $V$, rank $r$ forces a reset by the deadline. This proves the claim ([TwoSources.witness](TwoSources.lean)).

## 3. Large factors can only enter through u, with few exceptions

A label is *represented* if it occurs through $N$. For an integer $z>1$ call a transition an introduction if its output is divisible by $z$ and its source is not. In this section we count **product** introductions only. A copy can cross into multiples of $z$ by referring to an earlier term.

We show that, except for $o(N)$ integers $y\le N$, there exists a divisor $z>1$ of $y$ for which every product introduction through source time $N-1$ comes from $u$.

Fix $0<\epsilon<1$. Set $r=4K$, $L=r!$, $b=\lceil\log_2 L\rceil$, and for each integer $d\ge1$ put

$$D_d=\lceil\log_2(d/\epsilon)\rceil,\qquad J_d=2u(r-1)!L^{D_d}.$$

Choose a constant $C$ large enough that $Cd^b\ge16KJ_d$ for all $d$. This is possible since $L^{D_d}\le L(d/\epsilon)^b$. By the [finite sieve in Section 2 of Single.md](Single.md#2-a-finite-sieve-for-the-first-large-factor), for some fixed $F$ we can discard at most $\epsilon N$ exceptions and all $y<\epsilon N$, and write each remaining integer as

$$y=dz,\qquad d\le F,\qquad z>1,\qquad p>Cd^b\text{ for every prime }p\mid z.$$

If a competing source $x\ne u$ makes a product introduction $w=kx$ for this $z$, then

$$\epsilon N/F\le\epsilon N/d\le z\le w\le N,\qquad k>Cd^b\ge16KJ_d.$$

Indeed $z/\gcd(z,x)>1$ divides $k$. Each given $w$ accounts for at most $F\lceil F/\epsilon\rceil$ possible $y$ by specifying $d$ and $w/z$.

**There are only $o(N)$ distinct such products $w$ for fixed $\epsilon$.** Otherwise, on a subsequence keep $\eta N$ or more distinct products for some $\eta>0$. Choose one source, rank and factorization for each. Let $J_*=\max_{d\le F}J_d$. Choose a finite set of primes $P$ above $16KJ_*$ with $\prod_{p\in P}(1-1/p)<\eta/4$. The reciprocal partial Euler products dominate the corresponding harmonic sums, so deleting any fixed initial segment of the primes still allows this choice.

By periodicity, for all $h>H_0$ at most $(\eta/2)h$ of $1,\ldots,h$ avoid every prime in $P$. Discard the transitions with $k>H_0$ avoiding $P$. For a given source $x$ its ranks form an initial interval, so it loses at most $(\eta/2)C_N(x)$ transitions. At least $(\eta/2)N$ distinct products remain.

For each of those products take $D=D_d$, $J=J_d$ and choose $V=Jx\ell$ in $[N/(2K),3N/(4K)]$ so that $V/w$ belongs to a fixed finite set.

* If $k\le H_0$, take the first multiple of $Jx$ reaching the lower endpoint. Its step is at most $N/(16K)$. Since $x\ge\epsilon N/(FH_0)$ the coefficient $\ell$ is bounded, and $V/w=J\ell/k$.
* Otherwise take $p\in P$ dividing $k$ and the first multiple $aJw/p$ reaching the lower endpoint. Its step is at most $N/(16K)$. Here $\ell=ak/p$ is integral, $a$ is bounded by the lower bound on $w/N$, and $V/w=aJ/p$.

Put $s=2ux\ell$. Then $V=s(r-1)!L^D$, $V\le uC_N(u)$, $2^D w\ge N$ and $rV\ge2N>N+r+D$ for large $N$. The witness of Section 2 satisfies $v\mid V$ and $V/v\le J_*$, so $v/w$ belongs to a fixed finite set as well. A reset supplies only two choices for $v$. Each choice and ratio determine at most one $w$. We obtain linearly many different resets by $N+r+\max_{d\le F}D_d$, contradicting $R(N)=o(N)$.

For fixed $\epsilon$, this removes a further $o(N)$ candidates $y$. Letting $\epsilon$ tend to zero proves the assertion. For such a $z$ every represented multiple of $z$ is divisible by $u$. Indeed, a copy inherits this property from an earlier term, and a product either inherits it from its source or introduces the factor via $u$ ([Regular.progression](Regular.lean)). Hence the number $E$ of represented labels not divisible by $u$ is $o(N)$.

## 4. Removing copies of direct emissions

Let $S$ be the set of represented labels and $U=\{j\le N:a_j=u\}$. All indices here start at 1. At most $u^2$ positions in $U$ are outside $S$. To see this, each occurrence of $u$ is either a direct product or a copy. Direct products use a source and rank at most $u$, with no pair reused. Copies use distinct earlier indices in $U\cap S$ ([Frequency.unrepresented](Frequency.lean)).

There are at most $u^2+2E$ indices $j<N$ with $a_j=u$ and $j+1\in S$. Apart from the $u^2$ exceptions, both $j$ and $j+1$ belong to $S$, and at least one of them is not divisible by $u$.

Return to the fixed-$\epsilon$ selection of Section 3. For each of these $j$ also discard every selected $y=dz$ with $z\mid a_{j+1}$. This costs at most $F\lceil F/\epsilon\rceil$ labels per $j$, using $d$ and $a_{j+1}/z$. Since $E=o(N)$ was established **before** this step, the additional loss is $o(N)$ at each fixed $\epsilon$. Now let $\epsilon$ tend to zero again.

Consequently, all but $G=o(N)$ represented labels $y$ have a divisor $z>1$ with both properties below.

1. Every product introduction of a multiple of $z$ comes from $u$.
2. Whenever $j<N$, $a_j=u$ and $z\mid a_{j+1}$, the index $j+1$ is outside $S$.

Call such a divisor good. Every occurrence of a multiple of a good $z$ is a fresh direct emission from $u$. Induct in time. A copy would need a represented index of an earlier direct emission, contrary to property 2. A product from a multiple of $z$ would need that earlier multiple to have repeated. The remaining products are from $u$ by property 1, and its distinct ranks give different outputs ([Regular.regular](Regular.lean)).

## 5. The frequency bound

For **any** prefix and $u\ge2$, if at most $G$ represented labels lack a good divisor, then

$$C_N(u)\le3(u^2+G)+2.$$

There are at most $u^2+G$ positions $i\in U$ with $u\nmid i$. Indeed at most $u^2$ are outside $S$, and each represented label with a good divisor is divisible by $u$.

Count the occurrences of $u$ again. At most $u^2$ are direct births. At most $G$ copies use labels without a good divisor. Each remaining copy comes just after a fresh direct emission from $u$, so there are positions $j,j+2$ both carrying $u$. If $u\ge3$ at least one of these positions is not divisible by $u$. Each such position can be used at most twice. For $u=2$ the gap itself is impossible. This gives the bound, allowing two units for endpoints in the formal version ([Frequency.bound](Frequency.lean)).

For the gap claim, the first 2 is at position 3 and all later twos are copies. No two are consecutive, so $2C_j(2)<j$. Each copied 2 must refer to the immediately preceding position carrying 2, since all earlier ones were consumed as distinct copy indices. A gap of two from $j$ would require the intervening term to be $j$, while the attempted product from position $j$ is strictly smaller ([Spacing.no_gap_two](Spacing.lean)).

The bound contradicts $C_N(u)\ge N/K$ for fixed $u$ and $G=o(N)$. This concludes the proof.

## Reproducing the finite checks

From this directory with Lean 4.33.1 and its standard library, run

```sh
export LEAN_PATH=.
for f in Prefix Windows Scales Range Pair Lift TwoSources Spacing Regular Frequency; do
  lean -o "$f.olean" "$f.lean" || exit 1
done
lean CheckFrequency.lean
```

All seven audited results depend only on `propext`, `Classical.choice` and `Quot.sound`.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
