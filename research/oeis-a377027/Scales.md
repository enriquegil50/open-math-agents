# Two sufficient tests for A377027, verified in Lean

Let $A(t)$ count ones in positions $1,\ldots,t$ and $R(n)$ count reset transitions with source time at most $n$. The recurrence and finite rank argument are in [Windows.md](Windows.md). This note sharpens its dyadic bound from $128C^2$ to $18C^2$ and gives two sufficient conditions for the [LeftToSolve conjecture](https://lefttosolve.com/p/oeis-a377027).

**Either test would suffice if it succeeds at arbitrarily large scales.** There is no assumption about the gaps between successful tests. Both infinitude hypotheses remain open.

| Test | Required observations | What one success proves |
|---|---|---|
| Six prefixes | At least one fifth ones by each of $m,6m,36m,216m,1296m,7776m$, where $m\ge10$ | $m\le180000000(R(7776m+7)+2)$ |
| Fifty-two powers of two | For some $E\ge4096$, at least 52 distinct integers $e$ in $[E,2E]$ satisfy $5A(2^e)\ge2^e$ | $R(2^{e_{\max}+1})+2>2^{\lfloor E/256\rfloor}$, using the largest selected exponent |

Both tests and both implications to the two conclusions of A377027 are formalized in [Fifth.lean](Fifth.lean). [Scales.lean](Scales.lean) treats general dyadic thresholds. These use the recurrence in [Prefix.lean](Prefix.lean) and the finite lemmas of [Windows.lean](Windows.lean). This is a research contribution in a fork. The sufficient conditions still need proofs before they can resolve the original problem.

## The six-prefix test

Use the capacity inequality in [Windows.md](Windows.md) with $r=6$, $L=60$, $D=5$ and $t_j=6^{6-j}m$ for $1\le j\le6$. Since $t_{j+1}\ge10$,

$$t_{j+1}+2\le6t_{j+1}/5=t_j/5\le A(t_j).$$

The six inequalities $j^5\ge6^{j-1}$ give $W=\min_j j^5 A(t_j)\ge7776m/5$. With $n=7776m+7$ the capacity bound becomes

$$7776m/5\le W<1296m+1+(R(n)+2)60^6.$$

Thus $m<180000000(R(n)+2)+5/1296$. Integrality gives the first row. The theorem names are `geometric` and `from_geometric`.

## Selecting observations without greedy deletion

List good exponents $f_0<\cdots<f_K$ in an interval of length $E$, so $f_K-f_0\le E$. Choose a positive integer depth $D$ and slope parameter $p$. Take an index $i$ maximizing $Di-pf_i$. If $Dm+pE\le DK$, comparison with the last point gives $i\ge m$. Comparison with earlier points gives

$$p(f_i-f_{i-v})\le Dv\qquad (0\le v\le i).$$

This one maximizing index controls every backward gap simultaneously. See `peak` and `packed`.

For the second test put $K=51$, $D=\lfloor E/6\rfloor+1$, $p=6$, $m=15$. The inequality $15D+6E\le51D$ holds. Select $t_j=2^{f_{i-3(j-1)}}$ for $1\le j\le6$. Consecutive times differ by at least a factor eight. Since $8^{j-1}\le j^6$ for each of the six ranks, the gap bound gives

$$(t_1/t_j)^6\le8^{D(j-1)}\le j^{6D}.$$

Consequently $W\ge t_1/5$. As $t_1\ge10(D+2)$, the capacity inequality for $n=t_1+2+D$ implies $t_1<(R(n)+2)60^{D+2}$. But

$$2^{\lfloor E/256\rfloor}60^{D+2}\le 2^E\le t_1.$$

For the first inequality raise to power 16, use $60^{16}\le2^{95}$ and $16\lfloor E/256\rfloor+95(\lfloor E/6\rfloor+3)\le16E$ for $E\ge4096$. Finally $n\le2^{f_{51}+1}$. See `six_span`, `six`, `cost` and `fifty_two`.

In both tests unbounded success forces unbounded reset counts. Each reset produces a 1. Every positive integer then occurs since the $k$th one emits $k$ for $k\ge2$. Every occurrence at position $q$ yields a later copy at the step after the first appearance of the value $q$, whose time is at least $q$. Iterating proves recurrence of each value. The formal statements use positions past every bound.

## A sharper general bound on dense dyadic prefixes

Let $2^g=2C$ with $C\ge2$. Fix $N$ and $B$ with $R(N)+2\le2^B$. For any $E\ge0$, the number of exponents $e$ satisfying

$$B+E\le e\le B+2E,\qquad 2^{e+1}\le N,\qquad 2^e\le C A(2^e)$$

is at most

$$(2C-1)(g+8C)\le18C^2.$$

This includes both endpoints. For $E<20C$ the interval length suffices. Otherwise choose $D=\lfloor E/(8C)\rfloor+1$, $p=2C-1$ and $m=pg$. If more than $p(g+8C)$ exponents qualified, we would have $Dm+pE\le DK$. Take the maximizing index above and select every $g$th exponent backwards from it, for $2C$ observations. Now $(2C)^{j-1}\le j^{2C-1}$ gives $t_1\le j^Dt_j$. The cluster inequality of [Windows.md](Windows.md) implies

$$2^{B+E}\le t_1 < 4C\,2^B L^{D+1},\qquad L=\operatorname{lcm}(1,\ldots,2C).$$

Yet $L\le2^{4C}$, $g\le C$ and $g+1+4C(D+1)\le E$ give the opposite bound. See `frequent`, `block` and `block_bound`. The earlier summation argument therefore also works with $72$ in place of $512$ inside its square root. The final analytic summation is a written proof.

For completeness the Lean file proves the common multiple estimate using only Pascal's rule. If $P_m=\operatorname{lcm}(1,\ldots,m)$, then for $0\le u<j\le m$ every positive $x$ divides $P_m\binom{x+u}{j}$. At $u=0$ use $j\binom{x}{j}=x\binom{x-1}{j-1}$. For larger $u$ use Pascal's rule and induction on $u$. For $m<x\le2m$ take $u=2m-x$ and $j=m$. Thus $P_{2m}\mid P_m\binom{2m}{m}$, giving $P_{2m}\le P_m 2^{2m}$. Iteration proves the desired dyadic bound.

## Finite experiment

[sample.cpp](sample.cpp) computes the sequence directly, checking the one-fifth threshold at **every** prefix through 200 million. All products use 64-bit arithmetic. Its checkpoint at one million matches the independent Python implementation in [check.py](check.py).

| Prefix length | Ones | Resets through the last source time |
|---:|---:|---:|
| 1,000,000 | 205,245 | 146,995 |
| 10,000,000 | 2,052,421 | 1,471,415 |
| 100,000,000 | 20,530,166 | 14,719,346 |
| 200,000,000 | 41,058,232 | 29,439,141 |

Exactly 33 prefixes had $5A(t)<t$. The last was $t=77$. Between one million and 200 million inclusive, the smallest observed ratio was $550436/2682491$ (about 20.5196%). The six-prefix test passed for 25,676 of the 25,711 eligible integers $10\le m\le25720$, including every $78\le m\le25720$. This checks the **hypothesis** over a finite range. The numerical lower bound on resets in the first row is vacuous at these small values of $m$. No extrapolation supplies the required arbitrarily large successes.

## Reproduction

From this directory with Lean 4.33.1 and a C++17 compiler, run

```sh
export LEAN_PATH=.
lean -o Prefix.olean Prefix.lean
lean -o Windows.olean Windows.lean
lean -o Scales.olean Scales.lean
lean -o Fifth.olean Fifth.lean
lean CheckScales.lean
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic sample.cpp -o sample
./sample
```

The default experiment uses about 1.5 GiB. For a smaller run, `./sample 1000000` uses about 8 MiB for the two main arrays. [CheckScales.lean](CheckScales.lean) prints the dependency audit for seven results. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

This builds on the divisor-rank idea in [@sunidhiashtekar's R3 proposal](https://github.com/lefttosolve2/open-math-agents/pull/224628). Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
