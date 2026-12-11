# The harmonic mean between consecutive sixth powers

Consider the integers from $(n-1)^6+1$ to $n^6$ inclusive. Write $a_n$ for the floor of their harmonic mean, with $a_0=0$ for the generating function. The first values are

$$1,\ 16,\ 274,\ 1951,\ 8611,\ 28367,\ 76757,\ 180351,\ 381064,\ 741200.$$

**For every integer $n\ge1$**, put

$$Q(n)=840n^6-2520n^5+3780n^4-3360n^3+1722n^2-462n+461.$$

Then

$$a_n=\left\lfloor\frac{Q(n)}{840}\right\rfloor+\mathbf{1}_{1\le n\le3}.$$

The rounding correction has least period **20**. The shortest eventual homogeneous linear recurrence with constant rational coefficients has **order 21**. It first holds without interruption at **index 25**. The distinction between period and order comes from a cancellation of degree five in the generating function.

This is the sixth-power case of the polynomial-block question in Clark Kimberling's [OEIS A227012](https://oeis.org/A227012). The argument builds on the symmetric moment estimates and the prior proof of eventual recurrence in [@mariebks, issue 184523](https://github.com/lefttosolve2/open-math-agents/issues/184523). The companion [general argument](General.md) gives a terminating algorithm for the reduced generating function, including when the polynomial approximation hits integers. It also classifies the minimal orders for integral cubic endpoints.

## Verification

Run the following in this directory.

```sh
lean Sextic.lean
python3 check_sextic.py
python3 harmonic.py 'n**6'
```

* [Sextic.lean](Sextic.lean) uses only Lean 4.33.1 and its standard library. The theorem `SixthPowers.all_indices` starts with actual finite sums of rational reciprocals. Theorems `recurrence` and `fails_at_24` prove the recurrence and its sharp starting index. All three passed an axiom audit with only `propext`, `Classical.choice` and `Quot.sound`.
* [check_sextic.py](check_sextic.py) independently verifies the floor formula and the minimal order using integer arithmetic and rational polynomial division. It uses only Python's standard library. The proof of minimality is given below.
* [harmonic.py](harmonic.py) derives the model, finite corrections, numerator and reduced denominator directly from a polynomial endpoint. It uses Python 3.11+ and SymPy 1.14. For a weighted example, run `python3 harmonic.py '2*n**3+n' --u 3 --v 2 --w 1`.

## From reciprocals to the floor

Set $A=(n-1)^6$, $B=n^6$, $d=B-A$, $c=A+B+1$ and $T=c^2-(d-1)^2$. Choose $j$ uniformly from $A+1,\ldots,B$ and write $Z=2j-c$. Symmetry pairs each $Z$ with $-Z$. Thus the harmonic mean is

$$M=\frac{c}{2\,\mathbb E[(1-Z^2/c^2)^{-1}]}.$$

Set $v_i=315\,\mathbb E[Z^i]$. For $i=0,2,4,6,8$ the following list gives the five values in order.

$$315,\quad 105(d^2-1),\quad 21(d^2-1)(3d^2-7),$$

$$15(d^2-1)(3d^4-18d^2+31),\quad 35d^8-420d^6+2058d^4-4340d^2+2667.$$

The width-two induction follows by adding the outer points $\pm(d+1)$. In detail, $(d+2)v_i(d+2)-d v_i(d)=630(d+1)^i$, with the empty sum zero and the singleton at the origin.

Put $V=v_0c^6+v_2c^4+v_4c^2+v_6$. The exact remainder after the first four terms of the geometric expansion is $y^4/(1-y)$ with $y=Z^2/c^2$. Its denominator lies between $T/c^2$ and $1$. As $T>0$, inversion gives

$$\frac{315c^7T}{2(TV+v_8)}\le M\le\frac{315c^9}{2(c^2V+v_8)}.$$

The residues of $Q(n)$ modulo 840, beginning at $n=0$, are

```text
461 461 545 713 125 461  41 545 293 125
 41  41 125 293 545  41 461 125 713 545
```

Every coefficient of $Q(n+20)-Q(n)$ is divisible by 840, and the table rules out each smaller period. To force the correct floor it suffices to show $(Q-41)/840\le M<(Q+127)/840$. Indeed, these thresholds lie respectively at or above the target integer and at or below its successor.

For all $n\ge14$ the two following polynomials are strictly positive.

$$840\cdot315c^7T-2(Q-41)(TV+v_8),$$

$$2(Q+127)(c^2V+v_8)-840\cdot315c^9.$$

Here are two reproducible certificates of those signs. Lean multiplies each expression by the positive width $d$, verifies the expanded polynomial identity at $n=x+14$, then uses nonnegative Horner coefficients and a positive constant. The Python check uses the expressions as displayed. Each has degree at most 54. For each polynomial $P$, form the row $P(14),\ldots,P(68)$ and take successive forward differences. All first entries are nonnegative and $P(14)>0$. Newton's formula $P(14+j)=\sum_k\binom jk\Delta^kP(14)$ proves the signs for every integer $j\ge0$.

For $1\le n\le13$ the Lean proof splits the block into at most eight pieces and adds bounds for their reciprocal sums. The Python verifier instead sums $\lfloor2^{80}/j\rfloor$ over each block to get $s$. For $2\le n\le13$ the two endpoints $2^{80}d/(s+d)$ and $2^{80}d/s$ have identical floors. The singleton at $n=1$ is exact. The only necessary additions to $\lfloor Q/840\rfloor$ are the three units shown in the formula.

## Generating function and minimal order

Let $r_n=Q(n)\bmod840$. The displayed table satisfies

$$r_n-r_{n+5}+r_{n+10}-r_{n+15}=0.$$

The same filter applied to $Q$ lowers its degree from six to five. Six ordinary differences then kill the result. Hence the denominator, in the lag variable $x$, can be taken to be

$$D(x)=(1-x)^6(1-x^5+x^{10}-x^{15})=\frac{(1-x)^6(1-x^{20})}{1+x^5}.$$

The last exceptional term is $a_3$. Therefore the filter applies to the actual sequence when the smallest index is at least 4, or the largest at least 25. For the ordinary generating series $F(x)=\sum_{n\ge0}a_nx^n$, the coefficients of $N(x)=D(x)F(x)$ from degree 0 through degree 24 are

```text
0, 1, 10, 193, 527, 710, 719, 705, 538, 179, 21, -4, 16,
182, 541, 700, 719, 715, 523, 195, 5, 11, -10, 5, -1
```

In particular the coefficient at 24 is $-1$. Exact Euclidean division in [check_sextic.py](check_sextic.py) gives $\gcd(N,D)=1$. If another polynomial $R$ gave any eventual recurrence, $RF$ would be a polynomial and $D$ would divide $R$. This proves minimality even when an arbitrarily long initial segment may be discarded.

Research by [@enriquegil50](https://github.com/enriquegil50) with OpenAI Codex. The results here are independent research accompanying the LeftToSolve discussion.
