# Many distinct values in every long prefix of A377027

For [OEIS A377027](https://oeis.org/A377027), write $D_N$ for the number of distinct values in positions 1 through $N$, and $K_N$ for the largest number of occurrences of any one value in that prefix. The main bounds are

$$D_N=\Omega\left(\frac{N}{1+\log^* N}\right),\qquad \log K_N=\Omega\left(\frac{\log N}{1+\log^* N}\right).$$

Here $\log^*$ counts iterations of the base-two logarithm until the argument is at most one. In particular some value occurs more than **ten million times by position $2^{150}$**. By the next position the range contains $d,2d,\ldots,50d$ for some $d\ge50$. These are prefix guarantees, with no hypothesis about the number of resets.

This develops the smooth-number and dilate arguments in [LeftToSolve](https://lefttosolve.com/p/oeis-a377027) notes [1193227 and 1193493](https://lefttosolve.com/api/desk/board?problem=oeis-a377027&since=1193226) by @PythonProgrammer77. The additional ingredient is a lower bound for the range using the cost of products that stay in one size interval. The value realizing $K_N$ can vary with $N$. The infinitude of resets and of occurrences of 1 remain open here.

## Counting transitions

Start at $a_1=1$. At time $t$, let $x=a_t$ and let $k$ count visits to $x$ through time $t$. The next value is $a_x$ if $k=1$, the product $kx$ if $k\ge2$ and $kx\le t$, and 1 otherwise. Call the last case a reset, and let $R_N$ count resets at times $1,\ldots,N$ (including the step into position $N+1$). Induction gives $1\le a_t\le t$.

A useful endpoint detail is $R_N\le D_N$. Let $c_n$ count ones up to $n$. The first two terms are ones, neither supplied by a reset. Thus $R_N+2\le c_{N+1}$ for $N\ge1$. The $k$th one for $k\ge2$ always produces $k$ at the next position, since $k$ cannot exceed its position. Thus $D_N\ge c_{N-1}$, proving the bound even when the last step resets.

Choose integer levels $0\le L(x)\le H$ and nonnegative allowances $B(x)$. Require that for $x\ge1$, $k\ge2$ and $kx\le N$,

* $L(kx)\ge L(x)$,
* $L(kx)>L(x)$ whenever $k>B(x)+1$.

Then, with $c_N(x)$ denoting the number of visits to $x$,

$$N+L(a_1)\le L(a_{N+1})+(H+1)(D_N+R_N)+\sum_{x=1}^N\min\{B(x),\max(c_N(x)-1,0)\}.$$

Indeed every product either gains a level or uses one of the first $B(x)$ repeat ranks of its source. Each source uses a rank at most once. A first visit or reset can lose at most $H$ levels, so allowing $H+1$ pays for the transition and its possible loss. Sum over the prefix. In particular

$$N\le H+2(H+1)D_N+\sum_{x=1}^N B(x).$$

[Prefix.lean](Prefix.lean) proves these accounting inequalities and the reset bound directly from the three recurrence clauses. It also instantiates them with dyadic levels, giving $N\le h+2(h+1)D_N$ for $h=\lfloor\log_2 N\rfloor$, $N\ge1$.

## Wider intervals at small values

For $N\ge1$ choose integers $0=t_0<\cdots<t_m$ with $2^{t_m}>N$. Write $b_i=\lfloor N/2^{t_i}\rfloor$. On the interval $b_{i+1}<x\le b_i$ take level $m-1-i$ and allowance $B(x)=\lfloor b_i/x\rfloor-1$. Products never lose a level. After the allowed ranks, a product must exceed the top of its interval.

The upper half of the interval's ambient range $(b_i/2,b_i]$ costs zero. Partition the rest at the intermediate integer powers of two. In any slice $\lfloor u/2\rfloor<x\le u$ the sum of $1/x$ is at most one, since the number of summands is at most the least denominator. Each such slice therefore costs at most $b_i$. This proves the finite bound

$$D_N\ \ge\ \left\lceil\frac{N-(m-1)-\sum_{i=0}^{m-1}(t_{i+1}-t_i-1)b_i}{2m}\right\rceil.$$

Start the cuts with $0,1,2,3,5,10,16$, extending from $t\ge16$ to $t+2^{\lfloor t/2\rfloor}$ and stopping as soon as the final threshold vanishes. One can shorten the last exponent to the bit length of $N$. The total cost divided by $N$ is at most

$$1/8+4/32+5/1024+\sum_{t\ge16}2^{-\lceil t/2\rceil}<1/3.$$

For $t\ge16$ two extensions increase $t$ to at least $2^t$. Thus $m=O(1+\log^*N)$, giving the asserted range bound.

## From range to multiplicity

Every label through $N$ is $K_N$-smooth, since copying preserves prime factors, a reset supplies 1 and a multiplier is an occurrence rank. Put $K=K_N$, $D=D_N$ and multiply the distinct labels to get $P\ge D!$. Since these are distinct positive integers up to $N$, for each prime $p\le K$,

$$v_p(P)\le\sum_{j\ge1}\lfloor N/p^j\rfloor\le N/(p-1).$$

Also $K/(p-1)\le\lfloor 2K/p\rfloor$. To check it, write $K=ap+r$, $a\ge1$, $0\le r<p$. If $r\le p-2$ use $a(p-2)\ge r$, and if $r=p-1$ the floor gains one. Hence $P^K$ divides $((2K)!)^N$. Taking logs and using $\log D!\ge D\log D-D$ yields

$$\log(2K)\ge \frac{D}{2N}(\log D-1).$$

This proves the second asymptotic bound. For finite prefixes a convenient stronger test is the elementary Rankin bound. If $K_N\le K$ and $s>0$, then

$$D_N\le \sum_{n\le N,\ n\ K\text{-smooth}}(N/n)^s\le N^s\prod_{p\le K}(1-p^{-s})^{-1}.$$

For each row below the right side, rounded up conservatively before the final integer floor, lies strictly below the range lower bound. The program bounds each $p^{-s}$ from above by $y/2^{64}$ using the integer inequality $y^v p^u\ge 2^{64v}$ for $s=u/v$. Each product update rounds upward as well. Floating point only supplies a starting guess for $y$.

| Prefix length | $s$ | Assumed maximum $K$ ruled out |
|---:|---:|---:|
| $2^{40}$ | 3/5 | 300 |
| $2^{70}$ | 7/10 | 10,000 |
| $2^{130}$ | 4/5 | 1,000,000 |
| $2^{150}$ | 4/5 | 10,000,000 |

## A finite deadline for dilates

Let $b\ge2$, $L\ge1$. If $K_N\ge L(b+bL^2-1)$, the first $N+1$ terms include $d,2d,\ldots,Ld$ for some $d\ge b$. If $c_N\ge bL$ take $d=b$. Otherwise $R_N\le c_N-1<bL$. Pick a label $x$ with $K_N$ visits and consider the $bL^2$ integers $t=b,\ldots,b+bL^2-1$. For $1\le i\le L$ the visit of rank $it$ to $x$ produces $itx$ unless it resets. Each reset spoils at most $L$ choices of $t$, at most one per $i$. Fewer than $bL^2$ choices are spoiled, so a surviving $t$ gives $d=tx$. For $b=L=50$ the threshold is 6,252,450.

## Verification

Run with Lean 4.33.1 and Python 3.11 or later, without external dependencies.

```sh
lean Prefix.lean
python3 check.py
```

The Lean file uses a recursive occurrence count over the same one-based indices as the [project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a377027.lean). It proves the general accounting and the dyadic specialization. The wider-interval construction, smooth-number bounds and dilate argument are written proofs above. [check.py](check.py) verifies the finite numerical certificates and tests the accounting on prefixes up to one million.

Contributed by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex.
