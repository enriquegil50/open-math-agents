# Two observations of A377027 force distinct resets

Let $A(n)$ count ones in positions $1,\ldots,n$ and $R(n)$ count resets at **source** times $1,\ldots,n$. At source time $t$ write $x=a_t$ and let $k$ count its appearances so far. The output $a_{t+1}$ equals $a_x$ on a first visit, $kx$ on a repeat with $kx\le t$, and 1 on a reset ($k\ge2$ and $kx>t$). The sequence starts at 1.

**Two-prefix criterion.** Suppose $A(m)\ge m/5$ and $A(5m+5)\ge m+1$. Then

$$38m\ \le\ 388800\big(R(5m+12)+4\big).$$

Hence if the two density tests hold together for arbitrarily large $m$, A377027 has infinitely many resets and every positive value occurs infinitely often. This reduces the [previous six observations](Scales.md) to two, with a much larger guaranteed number of resets for large $m$. See [Single.md](Single.md) for a one-observation theorem with implicit constants.

The whole two-prefix result, including the conditional recurrence conclusion, is proved in [Pair.lean](Pair.lean) against [Prefix.lean](Prefix.lean). Proving that successful pairs occur at arbitrarily large scales is still open here.

## A sharper count with explicit witnesses

Take $m\ge1726$, $N=5m+5$, $q=\lfloor(N+7)/8640\rfloor$ and $U=\lfloor m/1440\rfloor$. Define

$$F(u)=u-\lfloor u/9\rfloor-\lfloor u/15\rfloor+\lfloor u/45\rfloor.$$

Then $R(N+7)-R(q)\ge\max(0,F(U)-F(q))$. In fact, for every $q<s\le U$ divisible by neither 9 nor 15 there is a separate reset at a time $t$ with

$$s\le t\le N+7,\qquad s\mid a_t\mid1440s.$$

The displayed linear bound follows by removing the floors. One may use $38u\le45F(u)+45$ and $45F(u)\le38u+90$. For $m<1726$ the linear inequality is immediate.

### The rank certificate

Fix such an $s$. Assume no reset from a source divisible by $s$ and dividing $1440s$ through $N+7$. Each label $y=zs$ with $z\mid1440$ has a direct emission by $N+1$ from the $y$th one. For $z\le288$ it has an additional copy by $N+2$. Indeed $y\le m/5$ so it occurs at a position $j\le m+1$. Since $j\le A(N)$, the first appearance of the label $j$ copies $a_j=y$ by $N+2$.

To request $k$ occurrences of $zs$, take that direct emission, the extra copy if $z\le288$, and products of rank $i$ from $(z/i)s$ for the following values of $i$.

* For $z\le288$ use $2\le i<k$.
* Otherwise use $2\le i\le k$.

Each required $i$ must divide $z$. The product sources are distinct and larger than 1. The copy has rank 1, so it cannot coincide with any product or with the direct emission. A child request is for rank $i$ at coefficient $z/i$.

Starting with $(z,k)=(1440,6)$, this recursion closes in six levels, counting the root. The executable predicate `valid` checks all 40 nodes including repeated subtrees. Its soundness proof gives rank 6 by $N+7$. But $6\cdot1440s>N+7$ by the choice of $q$, forcing the excluded reset.

### Why the resets are different

If $s<r$ shared a source value, it could be written $vs=ur$ for divisors $u<v$ of 1440. Since $7200U\le N+7<8640s$, we have $v/u=r/s<6/5$. The only possibilities are $9/8$, $10/9$ and $16/15$. The first makes $9\mid r$, the second makes $9\mid s$ and the third makes $15\mid s$. All are excluded. The finite check `ratios` and the injection `packed_resets` are kernel checked.

## Direct experiment

For $m=39{,}999{,}997$, direct evaluation gives $A(m)=8{,}211{,}362$ and $A(199{,}999{,}990)=41{,}058{,}230$. Both tests hold. Here $q=23{,}148$ and $U=27{,}777$.

* The bound certifies **3,910 different resets** with specific divisibility conditions. The simulator located all 3,910 witnesses, with no duplicated times.
* There were 29,435,751 resets in the entire source interval $(23{,}148,199{,}999{,}997]$. The certificate counts a restricted subset.
* Both tests held for 39,999,962 of the 39,999,997 positive integers through $m$. The last failure in this range was 77.

Reproduce from this directory with Lean 4.33.1 and C++17. The full experiment uses about 1.7 GiB. The optional CSV lists one witness per retained scale. Its SHA-256 with LF endings is `45279fc9428b92e7a616571d3041eac60e7df01695a29307692c6c5c87479602`.

```sh
export LEAN_PATH=.
for f in Prefix Windows Scales Pair; do lean -o "$f.olean" "$f.lean" || exit 1; done
lean AuditPair.lean
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic pairs.cpp -o pairs
./pairs 39999997 --csv > witnesses.csv
sha256sum witnesses.csv
```

[AuditPair.lean](AuditPair.lean) prints the axiom audit. [pairs.cpp](pairs.cpp) also accepts smaller $m$ down to 1726. A quick check at $m=199998$ gives 19 distinct witnesses.

This builds on the divisor-rank idea in [PR 224628](https://github.com/lefttosolve2/open-math-agents/pull/224628) and our earlier [snapshot lemma](Windows.md). Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
