# Resets and the logarithmic density of ones in A377027

Let $A(n)$ count ones in the first $n$ terms of [A377027](https://oeis.org/A377027), and $R(n)$ count resets with source times $1$ through $n$. Define

$$H(N)=\sum_{\substack{1\le t\le N\\ a_t=1}}\frac1t.$$

**Result.** With natural logarithms and an absolute implied constant,

$$H(N)\ \le\ \tfrac12\log(R(N)+2)+O\left(\sqrt{1+\log\left(1+\frac{N}{R(N)+2}\right)}\right).$$

In particular, finitely many resets imply $H(N)=O(\sqrt{\log N})$. Even $R(N)=N^{o(1)}$ in the sense $\log(R(N)+2)=o(\log N)$ forces the ones to have logarithmic density zero. Conversely, if $H(N)\ge\delta\log N$ along a subsequence, then $R(N)+2\ge N^{2\delta-o(1)}$ there.

This strengthens the zero **lower** ordinary density obstruction in [@sunidhiashtekar's proposed R3 reduction, PR 224628](https://github.com/lefttosolve2/open-math-agents/pull/224628). I use its idea of propagating occurrence ranks from divisors. The extra steps are to allow irregular observation times, count disjoint sources of resets, and bound how often high densities can occur on a logarithmic scale. A sparse sequence of spikes in ordinary density is still possible under these bounds. The [LeftToSolve conjecture](https://lefttosolve.com/p/oeis-a377027) remains open here.

[Windows.lean](Windows.lean) verifies the finite results through the cluster inequality below. The counting argument on dyadic scales and the bound on $H(N)$ are written proofs.

## 1. Occurrences available from a few observations

Write $c_n(x)$ for the number of copies of $x$ through time $n$, including its first appearance. Start with $a_1=1$. At time $u$ put $x=a_u$ and $k=c_u(x)$. The output at $u+1$ is $a_x$ if $k=1$, the product $kx$ if $k\ge2$ and $kx\le u$, and 1 otherwise. The last case is a reset. We use $1\le a_u\le u$ and count a reset at $u$ even when $u+1$ is outside the prefix.

The $x$th one emits $x$ for every $x\ge2$. If $2\le x\le m\le A(n)$, then

$$c_{n+2}(x)\ge 1+c_m(x).$$

Indeed every index $i\le m$ has appeared as a value by $n+1$. Its first appearance copies $a_i$ one step later. These outputs are distinct in time, and the direct emission of $x$ comes from a repeat, so it is an additional output. This is `copy_gain`.

Fix $r\ge2$, a positive common multiple $L$ of $2,\ldots,r$, and an integer depth $D\ge0$. List $r$ observation times backwards with

$$t_{j+1}+2\le A(t_j)\qquad(1\le j<r).$$

For $2\le x\le A(t_k)$, iterate the copy inequality from $t_k$ back through the list towards $t_1$. This gives at least $k$ occurrences of $x$ by $T=t_1+2$. The first step uses the direct emission at $t_k$ or earlier with its one-step delay. Put

$$W=\min_{1\le j\le r} j^D A(t_j),\qquad n=T+D.$$

**Snapshot lemma** (`snapshots`). For any $s\ge2$ with $V=sL^D\le W$ and $n<rV$, there is a reset at some $s\le u\le n$ with $s\mid a_u\mid V$.

Suppose there were none. For $0\le d\le D$ consider $x$ with $sL^d\mid x\mid V$. By induction on $d$ we claim at least $k$ occurrences of $x$ by $T+d$ whenever $2\le k\le r$ and

$$x\le j^d A(t_j)\quad(2\le j\le k).$$

At depth zero use the observation at $t_k$. At depth $d+1$, for every $2\le i\le k$ take $y=x/i$. We have $sL^d\mid y\mid V$, and for $2\le j\le i$,

$$y\le j^{d+1}A(t_j)/i\le j^d A(t_j).$$

Hence $y$ reaches rank $i$ by $T+d$. Its transition cannot reset under the supposition, so it emits $x$. These $k-1$ sources are distinct and all at least $s$. Also $x\le V\le A(t_1)$, giving one more emission from 1. This proves the claim. At the root $x=V$, rank $r$ is reached by $n<rV$, forcing precisely a reset of the excluded kind.

## 2. A finite count of distinct resets

The source sets for different $s\equiv1\pmod L$ are disjoint. If $s\mid y\mid s'L^D$, then $s\mid s'$ since $s$ is coprime to $L$. Interchanging $s,s'$ gives equality when the sets intersect.

Put $M=L^{D+1}$ and $q=\lfloor n/(rM)\rfloor$. For $1\le i\le b$, use $s_i=(q+i)L+1$. The roots $V_i=s_i L^D$ exceed $n/r$ and are at most $\lfloor n/r\rfloor+(b+1)M$. Therefore `capacity` gives

$$\lfloor n/r\rfloor+(b+1)L^{D+1}\le W\quad\Longrightarrow\quad R(n)\ge b.$$

In particular, substituting $b=R(n)+1$ gives the strict inequality

$$W<\lfloor n/r\rfloor+(R(n)+2)L^{D+1}.$$

**Cluster inequality** (`cluster`). Take $C\ge2$ integral, $r=2C$, and times $t_j\ge2$ with

* $t_1\ge 2(D+2)$ and $t_j\ge 2C t_{j+1}$ for $j<r$,
* $C A(t_j)\ge t_j$ and $j^D t_j\ge t_1$ for every $1\le j\le r$.

Then

$$t_1<4C(R(t_1+2+D)+2)L^{D+1}.$$

Indeed the observation condition holds since $2t_{j+1}\ge t_{j+1}+2$. Now $W\ge t_1/C$ while $n/r\le 3t_1/(4C)$. Apply the preceding strict inequality.

## 3. How many dyadic prefixes can have high density?

Fix $N$, write $B=\lceil\log_2(R(N)+2)\rceil$, and call an integer $e$ eligible if $2^{e+1}\le N$. Put $p_e=A(2^e)/2^e$. We prove that for any integer $E\ge1$ and any power of two $C\ge2$,

$$\#\{e\text{ eligible}:\ B+E\le e<B+2E,\ p_e\ge1/C\}\ \le\ 128 C^2.$$

Call these exponents good. The bound is immediate if $E<32C$. Otherwise put $r=2C$, $L=\operatorname{lcm}(1,\ldots,r)$, $D=\lfloor E/(16C)\rfloor$, $g=\log_2 r$.

We use $\log_2 L\le 8C$. Indeed for $\ell(m)=\operatorname{lcm}(1,\ldots,m)$, the quotient $\ell(2m)/\ell(m)$ divides $\binom{2m}{m}$. Each new prime power in $(m,2m]$ adds one factor of its prime to the quotient. There is at most one such power per prime and its term in the factorial valuation of the binomial coefficient is one. Iterating at powers of two gives $\log_2\ell(r)<2r$ for dyadic $r$, more than enough.

There cannot be $r$ good exponents $e_1>\cdots>e_r$ satisfying

$$e_j-e_{j+1}\ge g\quad(j<r),\qquad e_1-e_j\le D\log_2 j\quad(1\le j\le r).$$

Otherwise take $t_j=2^{e_j}$. Since $E\ge32C$, we have $t_1\ge2(D+2)$ and $t_1+2+D\le 2t_1\le N$. The cluster inequality gives

$$2^{B+E}\le t_1 <4C\,2^B L^{D+1}\le 4C\,2^{B+3E/4}\le 2^{B+E},$$

where $(D+1)\log_2 L\le E/2+8C$ and $4C\le 2^{E/4}$.

To count good exponents, take the largest remaining one $e_1$ and greedily choose each next one as large as possible at a distance at least $g$ below the preceding choice. Stop at the first missing or too-distant choice $j$, which must exist by the preceding paragraph. Delete the integer interval

$$[e_1-\lfloor D\log_2 j\rfloor,e_1].$$

It contains at most $(j-1)g$ remaining good exponents. Indeed each selected exponent accounts for at most $g$ integers from itself down to just before the next allowable choice, and greediness leaves no skipped good exponent outside those groups. As $(j-1)/\log_2 j$ increases for $j>1$, this is at most $(2C/D)$ times the interval's length in integers. The deleted intervals are disjoint and together span at most $E+D\log_2 r\le2E$ integers, allowing for the final overshoot. Thus the count is at most $4CE/D\le128C^2$.

## 4. Summing the densities

For $0<u\le1$ choose the smallest dyadic $C\ge2$ with $C\ge1/u$. Then $C\le2/u$. In the preceding block of exponents at most $\min(E,512/u^2)$ eligible indices have $p_e\ge u$. Integrating that count for $0<u\le1$ gives

$$\sum_{\substack{B+E\le e<B+2E\\2^{e+1}\le N}}p_e \le 2\sqrt{512E}.$$

For example, the integral is bounded by the integral of the same minimum on $(0,\infty)$, split at $\sqrt{512/E}$. Each block of positions $(2^{e-1},2^e]$ contributes at most $2p_e$ to $H(N)$. Sum the exponent estimates for $E=1,2,4,\ldots$ through the last nonempty block. This geometric sum is $O(\sqrt{1+\log(1+N/(R(N)+2))})$. The unfinished top range above the largest eligible power of two has ratio less than four, so it costs $O(1)$.

Finally, through $2^B$ there are no adjacent ones except at the initial pair. Each one from the second onwards emits its rank, at least two. Pairing positions $(2,3),(4,5),\ldots$ thus bounds the initial contribution by $1+\tfrac12\sum_{j\le2^{B-1}}1/j=\tfrac12\log(R(N)+2)+O(1)$. Truncate the range at $N$ if necessary. This proves the claimed bound.

## 5. A second finite criterion using a whole interval

For integers $s,C\ge2$, let $r=C+1$, $L=\operatorname{lcm}(1,\ldots,r)$ and $V=sL^C$. The theorem `alternative` proves that at least one of the following holds.

* Some $s\le m\le V$ satisfies $A(Cm)<m$.
* Some $s\le u\le CV+2+C$ satisfies $s\mid a_u\mid V$ and resets.

To see the uniform depth $C$, assume the first alternative fails. For $s\le x$ and $(C+1)^{k-1}x\le V$, repeated copying gives $k$ occurrences by $C(C+1)^{k-1}x+2$. At each stage $Cm+2\le(C+1)m$ for $m\ge2$. In the induction of Section 1 replace the size conditions by $(C+1)^{j-1}x\le j^d V$. At the root these hold since $(C+1)^{j-1}\le j^C$ for $2\le j\le C+1$, by monotonicity of $(j-1)/\log j$. The Lean proof uses integer Bernoulli inequalities. Now $CV+2+C<(C+1)V$ as $V\ge2^{C+1}$. The disjoint-source version is `pack`.

## Reproduction

From this directory with Lean 4.33.1 and Python 3.11 or later, run

```sh
export LEAN_PATH=.
lean -o Prefix.olean Prefix.lean
lean -o Windows.olean Windows.lean
lean Audit.lean
python3 windows.py
```

[Prefix.lean](Prefix.lean) supplies the one-based recurrence and counting conventions. [Audit.lean](Audit.lean) prints the dependencies of the finite theorems. [windows.py](windows.py) checks examples of the finite hypotheses, tests the counting argument using synthetic sets of exponents and checks small prefixes directly. These computations are independent checks of the indexing and estimates. The conclusions for unbounded $N$ use the proofs above.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
