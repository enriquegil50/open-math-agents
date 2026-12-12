# Positive density of ones forces positive density of resets at the same scale

For [A377027](https://oeis.org/A377027), let $A(N)$ count ones in positions 1 through $N$ and $R(N)$ count resets at **source** times 1 through $N$. The recurrence starts at $a_1=1$. At time $t$ let $x=a_t$ and let $k$ count occurrences of $x$ through $t$. The next term is $a_x$ for $k=1$, the product $kx$ for $k\ge2$ and $kx\le t$, and 1 otherwise. The last case is a reset. We use $1\le a_t\le t$.

**Theorem.** For every integer $K\ge2$ there are $\delta_K>0$ and $N_K$ such that for every $N\ge N_K$,

$$A(N)\ge N/K\qquad\Longrightarrow\qquad R(N)\ge\delta_K N.$$

In particular, on **any** sequence of prefix lengths tending to infinity, $A(N)/N\to0$ if and only if $R(N)/N\to0$. One direction uses the theorem. The other uses $R(N)\le A(N)+1$. This does not establish that the sequence of ones has positive upper density. The [original conjecture](https://lefttosolve.com/p/oeis-a377027) remains open here.

The constants are implicit and can be very small. For a useful numerical bound from two observations see [Pair.md](Pair.md).

### Context and verification

[LeftToSolve note 2427186 by @istamenkovic](https://lefttosolve.com/api/desk/board?problem=oeis-a377027&since=2427185) reports that a last reset forces zero upper density of ones. It suggests using a large factor with no small primes and building layers of visits from two sources. [PR 224628](https://github.com/lefttosolve2/open-math-agents/pull/224628) by @sunidhiashtekar develops divisor-rank propagation. I use these ideas. The steps here aim for a linear count in a single prefix, allowing arbitrarily many earlier resets.

[Range.lean](Range.lean) checks the finite density transfer in Section 1. [Lift.lean](Lift.lean) checks the reset witness in Section 3, using [Pair.lean](Pair.lean). The finite sieve, selection of products, multiplicity bound and asymptotic conclusion are written proofs. This is not a full Lean formalization of the theorem.

## 1. The earlier prefix has many distinct labels

Let $D(m)$ count distinct values through $m$. Let $B_p(m)$ count terms divisible by the integer $p\ge2$ through $m$. When $m\le A(N)$ we have

$$B_p(m)\le\lfloor(N+1)/p\rfloor+R(N+1)+1.$$

To see this, track the indicator of divisibility by $p$ along transitions through time $N+1$. Every product preserves divisibility if present. A reset loses at most one. At the first appearance of a label $i$, the change is exactly $[p\mid a_i]-[p\mid i]$. Every $i\le m$ has appeared by $N+1$ since the $i$th one emits $i$ for $i\ge2$. Sum the changes and bound the final indicator by one. The first-visit labels divisible by $p$ are distinct multiples of $p$ up to $N+1$. This proves the assertion (`covered`).

Conversely, for each value $x$ not divisible by $p$, group its visits through $m$ in batches of $p$. Each full batch ends at a rank divisible by $p$. The transition therefore enters the multiples of $p$ or resets. The total number of entries is at most one plus the number of exits. An exit needs a first visit or a reset from a multiple, and those resets are disjoint from the failed batch endings. There are at most $D(m)+R(m)+1$ full batches and at most $D(m)$ unfinished ones. Thus `transfer` gives

$$m\le\lfloor(N+1)/p\rfloor+R(N+1)+1+p(2D(m)+R(m)+1).$$

Suppose the theorem fails for fixed $K$. Pass to arbitrarily large $N$ with $A(N)\ge N/K$ and $R(N)=o(N)$. All subsequent little-oh estimates refer to this sequence. Set

$$m=A(N)-1,\qquad p=8K,\qquad c=1/(1024K^2).$$

Then $m+1\le A(N)$ and $m\ge N/(2K)$ for large $N$. Since $R(N+1)\le R(N)+1$, the last inequality gives $D(m)\ge4cN$ for all sufficiently large $N$. In particular many distinct labels are already present before time $m+1$.

## 2. A finite sieve for the first large factor

We need the following elementary fact. For fixed $C\ge1$, positive integer $b$ and $\epsilon>0$, there is a finite $F$ such that, for all large $N$, all but at most $\epsilon N$ positive integers $y\le N$ can be written

$$y=dz,\qquad 1\le d\le F,\qquad z>1,\qquad p\mid z\ \Longrightarrow\ p>Cd^b\quad\text{for every prime }p.$$

**Proof.** Write $d_Q(y)$ for the part of $y$ supported on primes at most $Q$, with their full multiplicities. For integers $Q\ge2$,

$$\frac1N\sum_{y\le N}\log d_Q(y)\le\sum_{p\le Q}\frac{\log p}{p-1}\le8\log Q.$$

The first inequality counts multiples of $p^j$. For the second, $1/(p-1)\le2/p$ and $\lfloor 2Q/p\rfloor\ge Q/p$. Bound the sum by $(2/Q)\log((2Q)!)\le4\log(2Q)$. Here and below sums and products indexed by $p$ are over primes.

Take an integer $B>32/\epsilon$, $h=Bb+1$, and $Q_0\ge\max(2,C)$ integral. Set $Q_{j+1}=Q_j^h$. At stage $j$ ask for both $d_{Q_j}(y)\le Q_j^B$ and no prime factor in $(Q_j,Q_{j+1}]$. Together these give the desired factorization with $d=d_{Q_j}(y)$ except possibly when $y=d$. The first test fails on at most an $\epsilon/4$ fraction by the average bound. The second test has natural density

$$\prod_{Q_j<p\le Q_{j+1}}(1-1/p)\ge \exp(-8h),$$

using $-\log(1-1/p)\le1/(p-1)$ and the preceding prime sum divided by $\log Q_j$.

All tests at a fixed finite set of stages are periodic. To evaluate the first test, truncate each small-prime valuation just above the point where its power exceeds $Q_j^B$. The second test is independent in natural density of the first and all past tests by the Chinese remainder theorem. While the density of remaining failures is at least $\epsilon/2$, the next stage removes density at least $(\epsilon/4)\exp(-8h)$. After finitely many stages the remaining density is below $\epsilon/2$. Take $F$ to be the largest $Q_j^B$ used. The cases $y=d$ are then contained in $[1,F]$, and periodic densities give the stated finite-prefix assertion for large $N$.

## 3. From one product to a reset witness

Fix $r\ge2$, a positive common multiple $L$ of $2,\ldots,r$, and $D\ge0$. Suppose $x$ has reached rank $k$ by $m$, put $w=kx$, and assume $m+1\le A(N)$. Choose $s$ divisible by $2x$, $s\ge2$. Suppose

$$V=s(r-1)!\,L^D\le A(N),\qquad V\le2^D w,\qquad N+r+D<rV.$$

**Witness lemma.** By time $N+r+D$ there is a reset whose source value or attempted product is some $u$ with $s\mid u\mid V$.

Assume otherwise. For any positive $y$ with $s\mid y\mid V$ and $y\le w$, the visit to $x$ of rank $y/x$ has occurred by $m$. Its rank is at least two and its attempted product is $y$, so it succeeds. This yields an occurrence of $y$ at some position $j\le m+1$. Since $j\le A(N)$, the first appearance of label $j$ supplies a copy of $y$ by $N+2$. Independently, the $y$th one emits $y$. Even for $x=1$ the copy and the direct emission are different events.

For $2\le i\le r$, if additionally $s(i-1)!\mid y$, there are at least $i$ occurrences of $y$ by $N+i$. Induct on $i$. Use the copy, the direct emission, and products from $y/j$ at rank $j$ for $2\le j<i$. Indeed $s(j-1)!\mid y/j$. These sources are all distinct, and the copy comes from a first visit. None of the products can reset under the supposition.

Now for $0\le e\le D$ every $y\mid V$ with $s(r-1)!L^e\mid y$ and $y\le2^e w$ reaches rank $r$ by $N+r+e$. The case $e=0$ was just proved. For the next layer use the direct emission and products of ranks $2\le j\le r$ from $y/j$, all covered by the preceding layer. At $e=D$ the root $V$ reaches rank $r$ too soon to emit $rV$. This is an excluded reset, proving the lemma (`Lift.witness`).

## 4. Finding many usable product transitions

Return to the prefixes of Section 1. Put $r=4K$, $L=r!$, $b=\lceil\log_2 L\rceil$. For each positive integer $d$ define

$$D_d=\lceil\log_2(d/c)\rceil,\qquad J_d=2(r-1)!L^{D_d}.$$

We have $J_d\le2 L^2 (d/c)^b$, so a fixed $C$ satisfies $Cd^b\ge16KJ_d$ for all $d$. Apply the sieve of Section 2 with these $C,b$ and $\epsilon=c$. Fix the resulting $F$. All constants from now on may depend on $K$ but are independent of $N$.

Of the distinct labels seen through $m$, discard those below $cN$ and the sieve exceptions. At least $2cN$ remain. For each such $y$ choose $y=dz$ as in Section 2. At the first position with a value divisible by $z$, that value must come from a product. Neither 1 nor a copy of an earlier term can introduce divisibility by $z>1$. In particular the copied index is strictly earlier than the output. Call the product $w=kx$ with source $x$ and rank $k$. We have

$$z\mid w,\quad z\nmid x,\quad k>Cd^b\ge16KJ_d,\quad cN/F\le cN/d\le z\le w\le N.$$

The multiplier $k$ supplies a prime factor of $z$ because $z/\gcd(z,x)>1$ divides $k$. The source time is at most $m$. For a fixed $w$ there are at most $H=F\lceil F/c\rceil$ possible labels $y$, since $d\le F$ and $w/z\le F/c$. Keep one representative per distinct $w$. We now have at least $\eta N$ **distinct products**, where $\eta=2c/H$.

We will use products whose ranks are either bounded or have a prime divisor in a fixed finite interval. Put $J_*=\max_{d\le F}J_d$. Choose a finite set of primes $P$, all larger than $16KJ_*$, with $\prod_{p\in P}(1-1/p)<\eta/4$. Such a set exists since the reciprocal partial Euler products dominate the corresponding harmonic sums, and excluding a fixed finite set only changes a constant factor.

By periodicity, for some constant $H_0$ and all $h\ge H_0$, at most $(\eta/2)h$ of $1,\ldots,h$ avoid every prime in $P$. Discard the selected transitions with $k>H_0$ avoiding $P$. For a given source $x$ they belong to the initial rank interval $1,\ldots,c_m(x)$, where $c_m(x)$ counts occurrences through $m$. Only sources with $c_m(x)>H_0$ contribute. Summing over sources discards at most $(\eta/2)m\le(\eta/2)N$. Thus at least $(\eta/2)N$ distinct products remain.

## 5. Bounded multiplicity at the reset

For each remaining product use its chosen $d$, put $J=J_d$, $D=D_d$ and choose a positive integer $\ell$ such that

$$V=Jx\ell\in[N/(2K),\,3N/(4K)].$$

There is a choice for which **$V/w$ belongs to a fixed finite set**.

* If $k\le H_0$, take the first multiple of $Jx$ reaching $N/(2K)$. The step $Jx=Jw/k$ is at most $N/(16K)$. Also $x=w/k\ge cN/(FH_0)$, so $\ell$ is bounded. The ratio is $J\ell/k$.
* Otherwise take a prime $p\in P$ dividing $k$ and use the first multiple of $Jw/p$ reaching $N/(2K)$. The step is at most $N/(16K)$. Writing this multiple as $aJw/p$ gives $\ell=ak/p$ integral and $V/w=aJ/p$. The integer $a$ is bounded since $w\ge cN/F$ and $P$ is fixed.

With $s=2x\ell$ the root has the required form $V=s(r-1)!L^D$. We have $V\le A(N)$, $2^D w\ge N$, and $rV\ge2N>N+r+D$ for sufficiently large $N$. Apply Section 3.

For its witness $u$ the ratio $V/u$ is a positive integer at most $V/s=J/2\le J_*/2$. Thus **$u/w$ also belongs to a fixed finite set** of positive rationals. A reset time determines just two possible values of $u$, its source and its attempted product. For each of these and each possible ratio there is at most one $w$. Because the selected products were distinct, a single reset can account for only a bounded number of them.

This gives at least a constant times $N$ different resets by $N+r+\max_{d\le F}D_d$. Removing the bounded number of extra source positions still leaves a linear number by $N$. This contradicts $R(N)=o(N)$ and proves the theorem.

## Checking the finite lemmas

Use Lean 4.33.1 from this directory. The only dependencies of the audited proofs are `propext`, `Classical.choice` and `Quot.sound`.

```sh
export LEAN_PATH=.
for f in Prefix Windows Scales Pair Range Lift; do lean -o "$f.olean" "$f.lean" || exit 1; done
lean CheckSingle.lean
```

The Python and C++ experiments in the accompanying notes are independent of the argument. No empirical density assumption is made.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
