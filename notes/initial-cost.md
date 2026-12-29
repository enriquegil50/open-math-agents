# Quadratic cost of the first energy witness, even for a partition

This note tests one possible improvement to the lower bound in [Erdős problem 160](https://www.erdosproblems.com/160). In Hunter's reduction each colour on the first two thirds of the interval must be free of nontrivial three-term progressions. A proof by density increments can replace this absence by a deficit in the number of representations of points as midpoints. The initial sift in [Entropy and repeated shifts](../paper/entropy.pdf), Section 3, then finds a set of log inverse density $O(L^2)$ witnessing a constant excess of energy, for input log inverse density $L$. See also the [initial data in Çıracıoğlu's argument](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/801c64992b1151700671f42918f958cc5c7af67b/upper-bound/AIproof.md). The cost is sharp if we use only that deficit, even with access to the whole partition.

The distinction between a deficit and absence is essential. The examples below have many progressions. We also check the three patterns using two distinct colours twice each. All three are asymptotically as frequent as in a uniform random colouring. Thus the examples show precisely where information about the original problem has been dropped.

## Statement

Let $0\le\delta<1/2$ and $B>0$ be fixed. Take integers $L\to\infty$ and put $\epsilon=L^{-1+\delta}$. There exist cyclic groups $G$ of order $N$ coprime to 6, with $L^B\le\log N\le L^{O_B(1)}$, and partitions into $k=\lceil e^{20000L}\rceil$ nonempty sets $A_i$. All group averages use uniform probability, $\mu_U=1_U/\mathbb E 1_U$ and $*$ denotes normalized convolution. The following hold uniformly.

1. $\mathbb E 1_{A_i}=(1+o(1))/k$. At every $x\in A_i$,
   $$
              (\mu_{A_i}*\mu_{A_i})(2x)\le e^{-100 L^\delta}.     \tag{1}
   $$
2. For $q=1+8\epsilon^2$ we have the exact norm bound
   $$
              \|\mu_{A_i}*g\|_2\le\|g\|_q
              \quad\text{for all functions }g.                  \tag{2}
   $$
   In particular, for every probability density $V$ and $P=\log\|V\|_\infty$ we have $\log\|\mu_{A_i}*V\|_2^2\le16\epsilon^2 P$. The least $\log(N/|U|)$ with $\|\mu_{A_i}*\mu_U\|_2^2\ge 1.05$ is $\Theta(\epsilon^{-2})$. The same order of cost is necessary for the **sum** of the log inverse densities of two witnesses for a cross energy at least $1.05$, by Cauchy. At $\delta=0$ this is quadratic in $\log k$.
3. For each fixed pattern of two distinct colours $i,j$ used twice each, the uniform fraction of $(x,d)\in G^2$ realizing the pattern at $x,x+d,x+2d,x+3d$ is
   $$
                            (1+o(1)) k^{-4}.                       \tag{3}
   $$
4. The least sum of costs for a factor $1.2$ increment on a rectangle of the matrix $\mu_{A_i}(x-y)$ is $\Theta(\epsilon^{-1})$. For each colour there is a translated set of cost $O(\epsilon^{-1})$ where its relative density increases by a factor at least $1.2$. The set can be chosen to be a translate of a Bohr set of rank $O(\epsilon^{-1})$ and fixed positive radius. Thus (2) is a limitation on finding the energy witness. It is not a limitation of that strength on all density increments.

**The precise step being tested.** In Section 3 of the entropy paper, take the initial Bohr set to be $G$ with empty frequency set. All its regular shrinks and the initial averaging sets are $G$. Then $\beta=1$ there and the set of missing-sum tests is $2\cdot A_i$. Also $N(\mathbb E 1_{A_i})^2>4$. The use of absence of progressions leading to the displayed inequality labelled 'missing' in the source can be replaced by (1). From that inequality through the first energy witness, no further use of absence is needed. The log inverse density parameter of the paper is $20000L+O(1)$. This comparison does not apply to subsequent steps on translated subsets, where absence would be inherited but (1) need not be.

## One factor and its product

Let $D=\lceil 2048 L/\epsilon^2\rceil$. Use $D$ distinct primes $p_j>100$ and let $G$ be the product of their cyclic groups and one extra cyclic group of prime order distinct from the $p_j$ and greater than 100. By the Chinese remainder theorem the product is cyclic. For example take $p_j$ in successive dyadic intervals starting at $2^7$, and use Bertrand's postulate again for the extra factor to ensure $\log N\ge L^B$ with $\log N=O(D^2+L^B)$. We also have $\log N\gg D^2$. The extra factor is left uniform.

On a factor put $\theta=2\pi x/p_j$,
$$
       u(x)=\cos\theta-\cos2\theta,\qquad
       v(x)=(\cos\theta+\cos2\theta)/2.
$$
Write $f_j=1+\epsilon u$. For sufficiently large $L$ these are strictly positive probability densities. Orthogonality gives
$$
 \mathbb E u^2=1,\quad u*u=v,\quad
 f_j*f_j=1+\epsilon^2 v,\quad
 \mathbb E_x f_j(x)v(2x)=-\epsilon/4.                         \tag{4}
$$
In the last identity the negative coefficient at frequency 2 is crucial. Use the same names for the functions on different factors. Set $f=\prod_{j=1}^D f_j$.

**Norm estimate.** Put $p=1+4\epsilon^2<q\le2$. For a probability density $g$ on a single factor let $H(g)=\mathbb E g\log g$ and $z=u*(g-1)$. Then $\mathbb E z=0$, $\|z\|_\infty\le4$, and
$$
     \|z\|_2^2\le \|u\|_2^2\|g-1\|_1^2\le 2H(g)
$$
by Young's convolution inequality and Pinsker's inequality. Therefore
$$
  \|f_j*g\|_4^4=\mathbb E(1+\epsilon z)^4
  \le1+(12+O(\epsilon))\epsilon^2 H(g)\le\|g\|_p^4.
$$
The last step follows for sufficiently large $L$ from Jensen in the $g$ law, $\log\|g\|_p^4\ge 4(p-1)H(g)/p$. Absolute values and scaling extend the bound to all functions.

This estimate tensorizes. For two factors, apply the first estimate in the first variable at fixed second variable after convolution in the second. Then move the $L^p$ norm in the first variable outside the $L^4$ norm in the second by Minkowski, and apply the second estimate. Induction, including the trivial last factor, gives
$$
                      \|f*g\|_4\le\|g\|_p .                     \tag{5}
$$
A translation of $f$ works equally well.

## Removing exceptions and making a partition

Keep the set
$$
 S=\left\{x:\ \log f(x)\le 6000L,\quad
           \sum_{j=1}^D v(2x_j)\le-D\epsilon/8\right\},
       \qquad h=f1_S .
$$
Under density $f$ the coordinates are independent. Using (4) and $|v|\le1$, Hoeffding bounds the probability of failing the second condition by $\exp(-D\epsilon^2/128)\le e^{-16L}$. Also $\mathbb E f^2=(1+\epsilon^2)^D\le e^{2049L}$, so Markov bounds the other loss by $e^{-3951L}$. Consequently
$$
   \mathbb E h\ge1-2e^{-16L},\qquad
   (h*h)(2x)\le(f*f)(2x)\le e^{-D\epsilon^3/8}
                              \le e^{-256L^\delta}\quad(x\in S). \tag{6}
$$
The second estimate uses $\log(1+t)\le t$ in (4).

Take $k$ independent uniform translations $a_i$ on $G$, and write
$f^{[i]}(x)=f(x-a_i)$ and $h^{[i]}(x)=h(x-a_i)$. With probability tending to one
$$
      D_0(x)=k^{-1}\sum_{i=1}^k h^{[i]}(x)=1+O(e^{-12L})
                               \quad\text{for all }x .             \tag{7}
$$
Indeed, the summands lie in $[0,e^{6000L}]$, so for each point the failure probability is at most $2\exp(-2k e^{-12024L})$. This permits the union over $N$ points. We impose a second high probability property of these translations in the pattern calculation below.

Given the translations, independently at each point $x$ choose colour $i$ with probability
$$
             p_i(x)=h^{[i]}(x)/(kD_0(x)).
$$
The resulting colour classes satisfy $A_i\subseteq S+a_i$. Let $b_i=kp_i$ and $c_i=k1_{A_i}$. With positive probability, simultaneously for all $i$,
$$
 \|\widehat{c_i}-\widehat{b_i}\|_\infty\le N^{-1/4},
 \qquad \|c_i*c_i-b_i*b_i\|_\infty\le N^{-1/4}.             \tag{8}
$$
For the first apply Hoeffding to real and imaginary parts of the normalized Fourier coefficients. For the second, for each sum write the convolution as a sum over disjoint unordered pairs. Its expectation differs from $b_i*b_i$ by at most $k^2/N$ from the single diagonal point since doubling is invertible. Hoeffding gives both assertions with failure at most $O(kN)\exp(-cN^{1/2}/k^4)=o(1)$ after taking the union. Additional high probability requirements will be checked below.

By (7), (8) at frequency zero and the total mass in (6),
$\mathbb E c_i=1+O(e^{-12L})$. Equations (6)–(8) and $A_i\subseteq S+a_i$ imply (1), including the diagonal contribution.

## Exact norm bound after rounding

We first show that convolution by $E=\mu_{A_i}-f^{[i]}$ has $L^p\to L^2$ norm at most $O(e^{-4L})$. Test on $\|g\|_p=1$. The convolution of $g$ with $f-h$ has $L^1$ norm at most $2e^{-16L}$ by (6) and $L^4$ norm at most one by (5) and $0\le f-h\le f$. Its $L^2$ norm is at most $(2e^{-16L})^{1/3}$ by interpolation. The error from $b_i-h^{[i]}$ is bounded pointwise in absolute value by $O(e^{-12L}) f^{[i]}$, so it is harmless by (5). For convolution by $c_i-b_i$, split $g$ at $|g|=N^{1/4}$. The low part has $L^2$ norm at most $N^{1/8}$ by $\|g\|_1\le1$, so (8) and Parseval give error at most $N^{-1/8}$. The high part has $L^1$ norm at most $N^{-(p-1)/4}$, giving $L^2$ error at most $2k N^{-(p-1)/4}$ by Young. This is $o(e^{-4L})$ since $\epsilon^2\log N\gg L^2/\epsilon^2$. Normalizing $c_i$ now costs $O(e^{-12L})$ in operator norm by the estimates just proved. This proves the assertion, with $\mathbb E E=0$.

Take a probability density $g$ and let $a=\|g\|_q\ge1$. With $t=(1-1/p)/(1-1/q)\to1/2$, interpolation and (5) give
$$
     \|f^{[i]}*g-1\|_2^2\le\|g\|_p^2-1\le a^{2t}-1\le t(a^2-1).
$$
We record the elementary bound
$$
           \|g-1\|_q^2\le C(a^2-1)/(q-1).
$$
Indeed, for $z\ge0$,
$$
 z^q-1-q(z-1)\ge\frac{q(q-1)(z-1)^2}{2(z+1)^{2-q}}
$$
by integration of the second derivative. Taking expectations and using Hölder gives
$\|g-1\|_q^2\le 2(a^q-1)\|g+1\|_q^{2-q}/(q(q-1))$.
Now use $\|g+1\|_q\le2a$ and $(a^q-1)a^{2-q}\le a^2-1$. Consequently
$$
   \|\mu_{A_i}*g-1\|_2
    \le \left(\sqrt{t}+O(e^{-4L}/\sqrt{q-1})\right)\sqrt{a^2-1}
    \le \sqrt{a^2-1}.
$$
Here $p<q$ and the error term comes from $E*(g-1)$ and $\|g-1\|_p\le\|g-1\|_q$. Squaring and using the mean proves (2) for densities. Positivity and scaling give the full result.

## Achieving the order and comparing direct increments

On any $r=\lceil\epsilon^{-2}\rceil$ of the first $D$ factors, let $U$ impose angular distance at most $\pi/6$ from zero. Its log inverse density is $O(r)$. At each of the $r$ corresponding coordinate characters $|\widehat{\mu_U}|\ge\sqrt 3/2$. By (6), (7) and (8) the normalized colour coefficient there differs from that of $f^{[i]}$ by $O(e^{-12L})$ and has magnitude at least $\epsilon/3$. Thus Parseval, including frequency zero, gives $\|\mu_{A_i}*\mu_U\|_2^2\ge1+r\epsilon^2/12>1.05$.

**Testing the matrix before taking its autocorrelation.** Compare the large submatrices in [Kelley and Lyu, Section 3.2](https://arxiv.org/pdf/2505.01587#page=10). Here for a fixed colour we test the mean of the matrix
$M(x,y)=\mu_{A_i}(x-y)$ on rectangles $U\times V$, instead of the mean of the kernel $\mathbb E_z M(x,z)M(y,z)$ in the energy test. Put $P_U=\log(N/|U|)$ and similarly for $V$. We show that
$$
          \mathbb E_{U,V} M\ge1.2
     \quad\text{requires }P_U+P_V=\Omega(\epsilon^{-1})
$$
and that this order suffices.

On the same factors let $w$ be the product with single factor $1+\sqrt{2\epsilon}(\cos\theta+\cos2\theta)$. Its squared Fourier magnitudes are exactly $|\widehat f|$. The proof of (5), using $\sqrt{2\epsilon}$ in place of $\epsilon$ and a plus sign in the perturbation, gives $\|w*g\|_2\le\|g\|_{1+8\epsilon}$. By Parseval and Cauchy,
$$
  \mathbb E_{x\in U,y\in V} f^{[i]}(x-y)
    \le\|w*\mu_U\|_2\|w*\mu_V\|_2
    \le\exp(8\epsilon(P_U+P_V)).
$$
The mean for $b_i$ has the same upper bound with a factor $1+O(e^{-12L})$ by domination. For $c_i$ the extra error is at most $N^{-1/4} e^{(P_U+P_V)/2}$ by (8) and Parseval. This is $o(1)$ if $P_U+P_V=O(\epsilon^{-1})$. Normalizing gives the necessity.

To see sufficiency, take $r'=\lceil\epsilon^{-1}\rceil$ of the first $D$ factors. In each, restrict $U-a_i$ to the arc of radius $\pi/64$ centred at the available angle nearest to $\pi/2$, and $V$ to the arc of the same radius centred at zero. Each restriction retains a proportion at least $1/128$ since $p_j>100$. The angles of $x-y-a_i$ on those factors lie in $[.4\pi,.6\pi]$, where $u\ge.5$. The remaining factors are unrestricted, so the mean of $f^{[i]}(x-y)$ is at least $(1+\epsilon/2)^{r'}\ge1.5$. Replacing $f^{[i]}$ by $h^{[i]}$ costs at most $2e^{-16L}128^{r'}=o(1)$ since the density of $x-y$ is bounded above by $128^{r'}$. Now apply (7), the same error bound from (8), and normalization. This proves sufficiency. Fixing a suitable $y\in V$ by averaging gives the direct density increment on $U-y$, a translate of a Bohr set of radius $2\sin(\pi/128)$ and rank $r'$.

## Patterns with two colours

Fix a pattern $(s_0,s_1,s_2,s_3)$ in which $i\ne j$ occur twice each. First evaluate
$$
                    \mathbb E_{x,d}\prod_{a=0}^3 f^{[s_a]}(x+ad).
$$
This factors over the coordinates. On one coordinate the four linear forms are pairwise independent uniform under the original $(x,d)$ law. Write $u_a=u(x+ad-a_{s_a})$ with all entries taken in that coordinate. The mean of their product of densities is
$$
       Z_j'=1+\epsilon^3 R_j+O(\epsilon^4),\qquad
       R_j=\sum_{a<b<c}\mathbb E u_a u_b u_c,                      \tag{9}
$$
where in this display the subscript $j$ of $Z_j',R_j$ indexes the coordinate, independently of the colour names. We have $|R_j|\le32$. Over the random translations the mean of $R_j$ vanishes because one colour occurs only once in each triple. Across coordinates these variables are independent. Hoeffding and a union bound over at most $6k^2$ choices show that, with probability tending to one,
$$
             \left|\sum_{j=1}^D R_j\right|\le C\sqrt{DL}
$$
for large enough absolute $C$, simultaneously with (7). Fix such translations. Since $\epsilon^3\sqrt{DL}+D\epsilon^4=O(L^{-1+2\delta})=o(1)$, multiplying (9) gives $1+o(1)$, uniformly in the patterns.

Replacing the $f^{[s_a]}$ by $h^{[s_a]}$ changes this by $o(1)$. To prove it, give $(x,d)$ density proportional to the product of the four $f$ factors. The coordinates remain independent. In each coordinate and at each of the four slots, the marginal of $x+ad-a_{s_a}$ relative to uniform is
$$
                    (1+\epsilon u)(1+O(\epsilon^2)).
$$
Indeed, condition on that slot under the uniform law. The other three $u$ terms each have mean zero by pairwise independence and are bounded by 2, and the normalization is (9). Thus the mean of $v$ at twice this shifted slot is $-\epsilon/4+O(\epsilon^2)\le-3\epsilon/16$, and the expectation of the single factor $1+\epsilon u$ is $1+\epsilon^2+O(\epsilon^3)$, using $\mathbb E u=0$ under the original uniform law and normalization of the marginal. The probability of failing the second condition of $S$ is at most $e^{-D\epsilon^2/512}$. The first fails with probability at most $e^{-6000L}e^{3000L}$ by Markov and multiplying the single-factor expectations. Thus all four slots pass with probability $1-o(1)$. Using (7) gives the same estimate $1+o(1)$ for the product of the $b_i$ in their respective slots.

When $d\ne0$ the slots are distinct because $N$ is coprime to 6. The expected empirical average of the indicator product therefore equals the average of the probability product up to $1/N$ for $d=0$. Changing one point's colour alters the empirical average by at most $4/N$. Bounded differences gives failure probability at most $2\exp(-c N^{1/2})$ for error $N^{-1/4}$, allowing the same union over patterns. Since $N^{-1/4}=o(k^{-4})$, we obtain (3) and can satisfy all the earlier empirical requirements simultaneously.

**Monochromatic counts.** The same construction may be required to have uniform fractions
$$
     (1+o(1))k^{-3}e^{-512L^\delta},\qquad
     (1+o(1))k^{-4}e^{-1024L^\delta}
$$
for three, respectively four, consecutive slots all in a specified colour. Indeed the three-slot single-coordinate mean is exactly $1-\epsilon^3/4$ by (4), averaging on the middle point. For four slots each of the two consecutive triples gives the same cubic term. The other triples have no admissible frequency relation. For slots $(0,1,3)$ it would require frequencies proportional modulo the prime to $(2,-3,1)$, with each entry in $\{\pm1,\pm2\}$. This is impossible for primes above 100. The remaining triple is its reversal. Thus the four-slot mean is $1-\epsilon^3/2+O(\epsilon^4)$. Multiply using $D\epsilon^3=2048 L^\delta+o(1)$ and $D\epsilon^4=o(1)$. The same tilted marginal and truncation estimates apply, giving relative error $o(1)$. The errors $O(N^{-1/4})$ of the bounded differences estimates are smaller than either displayed main term by a factor tending to zero. This adds only $2k$ tests and proves the assertion, including the existence of nontrivial monochromatic progressions since the diagonal totals at most $1/N$.

As a check on the comparison with the interval problem, repeat the colouring periodically on $[MN]$ with $M\to\infty$. Each ordered residue pair for $(x,d)$ occurs $M^2/6+O(M)$ times among the pairs $x,d\ge1$, $x+3d\le MN$. This follows by summing the available number of starts for the steps in the prescribed residue class. Thus the pattern fractions in (3) also hold for ordinary progressions in these intervals, with additional relative error $O(1/M)$. In particular these partitions do not solve the colouring problem.
