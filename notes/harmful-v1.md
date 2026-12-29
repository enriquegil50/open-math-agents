# Counting only the harmful points in a density increment

**Historical draft.** For a stronger estimate from a prior project see [Çıracıoğlu](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean) and for further proposals see [Lewis](https://github.com/ZachL111/erdos-142). This draft does not claim an improvement over them.

This candidate replaces Sections 4–8 of [Entropy and repeated shifts in Roth's theorem](../paper/entropy.tex). Keep Sections 2–3, including the initial sift. With $R=\log(2L)$ we propose
$$
 \log n\ll L^4 R^{16},
$$
where $A$ is a nonempty three-term-progression-free subset of the cyclic group of odd order $n$ and $L=\max(L_*,\log(2/\alpha_0))$ for its density $\alpha_0$. This gives
$\log(N/r_3(N)),\ \log h(N)\gg (\log N)^{1/4}/(\log\log N)^4$
by Section 9 and the colouring argument of that paper.

## Notation and target

Keep $P=\lceil L^{12}\rceil$, $H_i$ and $D$ of the earlier Section 3, with $i$ counting replacements, and start with $f=\mu_{A'}$ and its first witness $V\subset H_0$. Put
$$
 \ell(V)=\log(2|D|/|V|),\quad F_V=\sqrt\beta\, f*\mu_V,\quad
 M(U,V)=\langle F_U,F_V\rangle,\quad \phi=\beta(f\circ f).
$$
Thus $M(U,V)=\mathbb E_{u\in U,v\in V}\phi(u-v)$ for independent uniform points. Use $M_q$ for the corresponding $q$-moment norm. Write
$$
 b=M(V,V),\qquad x=\log b,\qquad
 A_*=C_* L^2 R^{10},\qquad \mathcal P(V)=\log x-\ell(V)/A_*.
$$
Only sets with $x>0$ will be retained. Take $C_*$ a sufficiently large absolute constant. The budget $A_*$ is unrelated to the progression-free set. The initial state has $b\ge 1.05$ and $\ell(V)\le C_0 L^2$, hence $\mathcal P(V)>-3.1$ for large $L$. We keep
$$
 \mathcal P(V)\ge -3.2,\qquad x\ge e^{-3.2}>.04,\qquad
 \ell(V)\le A_*(3.2+\log(4L))\le 3 A_* R.                 \tag{1}
$$
The last two follow from the first and $x\le\lambda\le4L$ when $\beta\|f\|_\infty\le e^\lambda$. Throughout, $f$ is the convolution of $\mu_{A'}$ with zero or more probability densities.

Start with $\lambda$ the least power of two at least $2L$ and successively halve, down to 1. Take
$$
 \varepsilon=10^{-8}/R,\quad \delta=\varepsilon^2/100,\quad
 \eta=\varepsilon\delta^2/10^6 .
$$
For each cap we show how to improve $\mathcal P$ by replacements and then obtain a regular Bohr set $T$ of radius at least $\rho(2dL)^{-C}$ and rank at most
$$
 d+O(\lambda L^2 R^{15})
$$
such that for the final witness at this cap
$$
 M_{f*\mu_T}(V,V)\ge (1-10\varepsilon) b.                 \tag{2}
$$

If $\lambda>1$ and $\beta\|f*\mu_T\|_\infty\ge e^{\lambda/2}$, remove all earlier probability factors by contraction to get log density gain $g\ge\lambda/3$ relative to the original density $\alpha$ in this local step. Otherwise at $\lambda>1$ change $f$ to $f*\mu_T$ and halve the cap, keeping the final $V$. Then $x$ falls by at most $11\varepsilon$, hence $\mathcal P$ falls by at most $600\varepsilon$ by the lower bound in (1). Over at most $3R$ such changes for large $L$, the total loss is below $.01$. This justifies (1) inductively, since replacements increase the potential. At $\lambda=1$ the new energy alone gives $\beta\|f*\mu_T\|_\infty\ge (1-10\varepsilon)\exp(.04)>1.03$ by averaging, and therefore a constant log gain. Only the rank and radius of the accepted trial are charged. Thus Section 9 gives rank $O(L^3 R^{15})$ and $\log n\ll L^4 R^{16}$ when the radius loss is included.

## Concentration and the harmful sets

At fixed $\lambda,f$ take a current $V\subset H_i$. If
$$
  M_2(V,V)^2>(1+\eta)b^2,
$$
apply the earlier sifting lemma (ii) to $V,V$ with $q_0=\lceil100/\eta\rceil$. One of the two resulting sets has self-energy at least
$(1-4/q_0)\sqrt{1+\eta}\, b\ge e^{\eta/4}b$ by Cauchy. Retain that set and increase $i$ by one. Its cost $\ell$ rises by at most $\lambda q_0+\log4$. Hence the potential increases by at least
$$
 \eta/(8\lambda)-O(\lambda/(\eta A_*))\ge \eta/(16\lambda)
$$
uniformly for sufficiently large $L$.

Otherwise $\mathbb E_{V,V}(\phi/b-1)^2\le\eta$. Set
$$
 K_V(u)=\mathbb E_{v\in V}\phi(u-v),\quad
 V_0=\{v\in V:K_V(v)\ge(1-\delta)b\},\quad
 S=\{g:\phi(g)\ge(1-\delta)b\}.
$$
By Jensen and Chebyshev, $|V_0|\ge (1-\varepsilon/10^6)|V|$, and for
$p(u)=\Pr_{v\in V_0}(u-v\in S)$ we have
$\mathbb E_{u\in V}(1-p(u))\le 2\varepsilon/10^6$.
Fix
$$
 w=100\lambda/\delta,\qquad B=10^6 Rw .
$$
At each integer $s\ge1$ consider only
$$
 E_s=\{u\in H_{i+1}:p(u)\ge e^{-s},\ K_V(u)<(1-\varepsilon)b\}.
$$

### Replacement when a level is too big

Suppose $|E_s|> e^{Bs}|V|$. In particular $0<t=ws/A_*<3\cdot 10^{-6}$ by (1). Use $q=\lceil10s/\delta\rceil$. The moment on $E_s,V_0$ is at least $(1-\delta)b e^{-s/q}>1$. By sifting (ii) there are $U\subset E_s$, $W\subset V_0$ such that
$$
 \ell(U)\le\ell(V)-Bs+ws,\qquad \ell(W)\le\ell(V)+ws,
 \qquad M(U,W)\ge (1-2\delta)b.                             \tag{3}
$$
Write $x_U=\log M(U,U)$ and $x_W=\log M(W,W)$. These logs exist by (3), though they need not both be positive. Cauchy yields
$$
 x_U+x_W\ge 2x-8\delta .                                  \tag{4}
$$
One also has
$$
 \max(x_U,x_W)\ge x+\delta/2.                             \tag{5}
$$
Indeed, if both self-energies are at most $(1+\delta)b$, then
$\|F_W-F_V\|_2^2\le 3\delta b$ because $W\subset V_0$. Therefore
$$
 M(U,W)\le M(U,V)+\sqrt{3\delta(1+\delta)}\,b
  <(1-\varepsilon+\sqrt{3\delta(1+\delta)})b<(1-2\delta)b,
$$
a contradiction. The low value of $K_V$ in the definition of $E_s$ is essential here.

If either $x_U$ or $x_W$ is at least $x(1+4t)$, retain that side. By (3) the potential rises by at least $\log(1+4t)-t\ge t$. Otherwise $\delta/2<4tx$ by (5), and by (4)
$$
 x_U\ge x-4tx-8\delta\ge x(1-68t).
$$
Retain $U$, whose potential therefore increases by at least
$\log(1-68t)+(B/w-1)t\ge t$. In either case advance $i$ by one. The new witness is contained in $H_i$ for the new index.

In every replacement the rise is at least $1/A_*$ for large $L$. The potential is at most $\log(4L)$ and the total decrease between caps is less than $.01$. Hence across all these procedures the number of replacements is $O(A_* R)<P-1$. This bound applies up to any first exhaustion of the domains, excluding that possibility.

## One comparison and positivity

We stop replacing when the concentration condition holds and
$|E_s|\le |V|e^{Bs}$ for all $s\ge1$. Draw $m=\lceil C B/\varepsilon\rceil$ independent uniform points $Y$ from $V_0$ with sufficiently large absolute $C$, and denote the empirical version of $p$ by $p_Y$. With probability at least $1/2$ we have both
$$
 \mathbb E_{u\in V}(1-p_Y(u))\le\varepsilon/100,\qquad
 \#\{u\in H_{i+1}:K_V(u)<(1-\varepsilon)b,\
 1-p_Y(u)<(1-p(u))/4\}\le\varepsilon |V|.
$$
For the first use $\mathbb E_{u\in V,Y}(1-p_Y(u))\le2\varepsilon/10^6$ and Markov. For the second use $K_V(u)\ge (1-\delta)b p(u)|V_0|/|V|$. On $E_1$ this gives $p\le 1-.9\varepsilon$, so the binomial lower tail for failures gives error $\exp(-c\varepsilon m)$. On $E_{s+1}\setminus E_s$ for $s\ge1$, the union over successful subcollections gives $2^m e^{-3sm/4}\le e^{-c sm}$. The case $p=0$ gives no successes. Summing these bounds proves the second claim with probability above $.9$. The first estimate has failure probability below $.01$.

As in Section 6, take a regular $D_0\subset D$ with radius a factor between $\kappa/(80dP)$ and $\kappa/(40dP)$ times that of $D$. Then $H_i+(D_0-D_0)\subset H_{i+1}$. Counting shifted good tuples gives $X\subset D_0$ of relative size at least
$\frac12(|V_0|/|D|)^m$. For each $t,t'\in X$ we have $p_Y(u)=p_{Y'}(u+t-t')$ for associated good tuples. For all but $\varepsilon|V|$ points of $V$ it follows that $K_V(u+t-t')\ge b(1-\varepsilon-4(1-p_Y(u)))$. Indeed outside the exceptional set, either $K_V$ already exceeds the required threshold or the true failure rate is at most four times the empirical one. Use the preceding lower bound for $K_V$ and the equality for the tuples. Averaging over $V$ loses at most a further $\varepsilon+4\varepsilon/100$ in units of $b$. Thus the function
$$
 J(z)=\mathbb E_{u\in V} K_V(u+z)
$$
satisfies $J(0)=b$, $\hat J=\beta|\hat f|^2|\hat\mu_V|^2\ge0$, and $J(t-t')\ge(1-3\varepsilon)b$. So the mass of $\hat J$ outside $\operatorname{Spec}_{1/2}(X)$ is at most $4\varepsilon b$ by averaging over $t,t'$ and using $1-|\hat\mu_X|^2\ge3/4$ there. Apply local Chang to $X$ with phase error $\varepsilon$ on this spectrum to obtain $T$. Then
$$
 M_{f*\mu_T}(V,V)=\sum_\gamma \hat J(\gamma)|\hat\mu_T(\gamma)|^2
       \ge (1-6\varepsilon)b,
$$
as required. The radius is at least $\rho(2dL)^{-C'}$, and the added rank is $O(m A_* R)$.

Indeed $m=O(\lambda R^4)$ and $A_* R=C_* L^2 R^{11}$. This gives the stated rank bound. In the variance replacement the constant $C_*$ can absorb the term $O(\lambda/(\eta A_*))$ since $\eta$ is a fixed positive multiple of $R^{-5}$.
