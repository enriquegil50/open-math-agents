# Repeated smoothing under decreasing density caps

Draft for adversarial examination, 29 Dec 2026. Target
$$r_3(N)\le N\exp[-c(\log N/\log\log N)^{1/5}].$$
In particular $\log h(N)\gg(\log N/\log\log N)^{1/5}$ in Erdős 160 by Hunter's extension on the initial half. This is a proposed bound for Roth's theorem itself. Main sources are the arguments of Kelley–Meka, Bloom–Sisask, [Raghavan](https://arxiv.org/abs/2603.27045) and Danil Pokulevskii's [multilevel 2/11 proposal](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550696), in particular the two sifts, growth levels and restart bookkeeping in the Max packet. We do not assume any 2/11 theorem. The proposed change is to keep the pair witnessing high energy when replacing the density by a convolution with a new Bohr probability, then apply multilevel sifting again at a much smaller cap. No previous trial frequencies need persist when doing so.

## 1. Local input

We work in $G=\mathbb Z/n$ of odd order. Use normalized averages, convolution and Fourier transform. Write $b(E)=|E|/n$, $\mu_E=1_E/b(E)$, $\tilde f(x)=f(-x)$ for real functions, $f\circ g=f*\tilde g$. A probability density has average one. We use standard regular Bohr-set facts as in Raghavan, Appendix A. With $B(\Gamma,\rho)=\{x:\forall\gamma\in\Gamma,\ |1-\gamma(x)|\le\rho\}$, $d=\max(1,|\Gamma|)$, $B_t=B(\Gamma,t\rho)$, $|B_t|\ge(t/4)^d|B|$ for $0<t\le1$, and $|B|\ge(\rho/8)^d n$ for $\rho\le1$. For the latter, partition each character circle into $\lceil 2\pi/\rho\rceil\le8/\rho$ equal arcs and subtract one element of a largest product cell from all its elements. Regularity means $|B_{1+u}|=(1+O(d|u|))|B|$ for $|u|\le c/d$. Any prescribed relative scale at most one admits a regular shrink within a factor two. All radii used for the main Bohr sets are at most one.

Start with a 3-AP-free subset of $G$ of density $\alpha_0>0$, fix $L=\max(L_*,\log(2/\alpha_0))$ large and absolute $L_*$, and iterate. At each step $A\subset B$ is 3-AP-free of relative density $\alpha\ge\alpha_0$ on a regular Bohr set $B$ of rank $d$, radius $\rho$ (initially $B=G$ with empty frequency set and radius one). Take two regular shrinks $B^{(1)}$ of $B$ and $B^{(2)}$ of $B^{(1)}$ with respective relative radii between $\kappa/(2d)$ and $\kappa/d$ for sufficiently small absolute $\kappa>0$. If any translate of either has relative $A$-density at least $(1+10^{-6})\alpha$, pass to this translate with no added rank. Otherwise, by averaging the local densities over translations in $B_{1+\kappa/d}$ (which contains $A-B^{(i)}$), the average for each is at least $(1-10^{-7})\alpha$. The upper bound and union bound give one translation where both densities are at least $(1-10^{-4})\alpha$. Translate $A$ back by this common shift. Put $A'=A\cap B^{(1)}$, $\alpha'=|A'|/|B^{(1)}|$, $\beta=b(B^{(1)})$, $E=2\cdot B^{(2)}$, $C=2\cdot(A\cap B^{(2)})$. Here $2\cdot$ is the image under the doubling automorphism, so $E$ has the same rank and radius as $B^{(2)}$ and is regular. Stop if $(\alpha')^2|B^{(1)}|\le4$. Otherwise
$$\beta(\mu_{A'}*\mu_{A'})(x)<1/4\qquad (x\in C)$$
since only a trivial progression is possible.

Take a regular $D$ shrinking $E$ by a factor in $[\kappa/(2d),\kappa/d]$, $P=L^{12}$ rounded up, $H_i=D_{1-\kappa/d+i\kappa/(dP)}$ for $0\le i\le P$, and $\nu=\mu_{H_0}\circ\mu_{H_0}$. We have $|H_0|\ge.99|D|$ and $\mu_E\le2\mu_{E_{1+2\kappa/d}}*\nu$ by containment and regularity. Put $B_+=(B^{(1)})_{1+10\kappa/d}$ and $g=\mu_{A'}-\mu_{B_+}$. We have $E-B^{(1)}\subset B_+$, $b(B_+)\le1.001\beta$, hence $|\beta(g*g)|\ge1/2$ on $C$. For even $p_0\asymp L$ sufficiently large,
$$\mathbb E_\nu[\beta(g\circ g)]^{p_0}\ge\tfrac12\mathbb E_{\mu_E}|\beta(g*g)|^{p_0}\ge4^{-p_0}.$$
Here the expectation is of the power. Indeed on every translate of $\nu$, expansion of $(g*g)^{p_0}$ is dominated term by term in absolute value by the expansion for $(g\circ g)^{p_0}$ averaged against $\nu$, using $\hat\nu\ge0$. Every nonnegative integer moment of $F=\beta(g\circ g)$ against $\nu$ is nonnegative. On the support of $\nu$ we have $|\beta(\mu_{A'}\circ\mu_{A'})-(1+F)|\le.001$ by taking $\kappa$ small enough, using that for such a translation $B_+$ intersects its translate in a set containing $B^{(1)}$. With $r=16p_0$ the binomial theorem and the $p_0$ term alone give
$$\|\beta(\mu_{A'}\circ\mu_{A'})\|_{L^r(\nu)}
\ge \binom r{p_0}^{1/r}4^{-p_0/r}-.001>1.08.$$

## 2. Sifting a bounded probability density

At any trial we have a nonnegative density $f$ of mean one with $\beta\|f\|_\infty\le e^\lambda$, $\lambda\ge1$. Write $\varphi=\beta(f\circ f)$. Then $0\le\varphi\le e^\lambda$. Start with $f=\mu_{A'}$. Given a positive integer $q$ and nonempty $U,V\subset D$ write
$$M_q=(\mathbb E_{x\in U,y\in V}\varphi(x-y)^q)^{1/q}.$$
If $M_q\ge1$ there are subsets of $U,V$ each with relative size at least $e^{-\lambda q}/4$ on which, as alternatives,

* the fraction with $\varphi(x-y)<(1-\eta)M_q$ is at most $4(1-\eta)^q$ for given $0<\eta<1$, or
* the average of $\varphi$ is at least $(1-4/q)M_q$.

For each of $q$ independent uniform shifts $t$ retain $x$ with probability $\beta e^{-\lambda} f(x+t)$, using separate coins for the two sides. Retain the intersection over the shifts. For the relative sizes $z_1,z_2$, $\mathbb E z_i=(\beta e^{-\lambda})^q$, $\mathbb E z_1z_2=(\beta e^{-2\lambda})^q M_q^q$. Under the tilt by $z_1z_2$ the chance that either specified size is too small is at most $1/4$ per side. The tilted expectation of the fraction in the first assertion is bounded by $(1-\eta)^q$. For the second assertion the tilted expected mean of $(1-\varphi/M_q)_+$ is at most $1/q$ by $(1-u)_+u^q\le1/q$. Markov gives both alternatives (separate choices).

Take $\lambda_0=2^J$ the least power of two at least $2L$, and initial cap $\lambda=\lambda_0$, so $1/\alpha'\le e^\lambda$. Sift $H_0,H_0$ with $q=r$, $\eta=.005$ and the first assertion. This gives a pair of mean at least $1.05$ with costs
$$ \ell(Z)=\log(2|D|/|Z|)\le C_0 L^2.$$

## 3. Scales of the cap and the growth loop

Use stages $j=0,\ldots,J$ with $\lambda=\lambda_j=2^{J-j}$,
$$a=1+\min(j,J-j),\quad \zeta=10^{-6}/a^2,\quad
 q=\left\lceil Q\min\left(\frac{L^2}{\lambda^2 a^2},\frac L{\sqrt\lambda}\right)\right\rceil,\quad
 V_*=\frac{M a^4 L^2}{q}.$$
Constants are in the order $Q$ sufficiently large, $C_1$ sufficiently large given $Q,C_0$, $M$ sufficiently large given $C_1$, and $L_*$ sufficiently large given all of them. In particular with $H=100/\zeta$ we may ensure $H/q\le \zeta$ uniformly, since the first choice in the minimum is $\gg4^j/a^2$ and the second $\gg\sqrt L$. Put $w=10\lambda q$. We have $w\le V_*/8$ by $q\ll Q L/\sqrt\lambda$.

At the start of a stage we have a pair $U,V\subset H_i$ of mean $\Lambda\ge1.04$, where $i$ is the number of completed expansions so far in all stages of this density increment. Start a phase with this mean. Write $\Sigma$ for the sum of the positive integer indices $s$ of completed expansions in this phase and maintain the lower bound
$$ b=\Lambda\exp[-(2H+20)\Sigma/q]\ge(1-\zeta)\Lambda $$
on the current mean. Order the sides so $\ell(U)\ge\ell(V)$. Apply sifting with $\eta=H/q$ and the first assertion to get $W_1,W_2$ with probability at least $1-\zeta$ of the event $x-y\in S$, where $S=\{\varphi\ge(1-\eta)b\}$. If one side has self-energy $\mathbb E_{W_l,W_l}\varphi(x-y)>8b$, restart a new phase with that side on both sides. The phase starting mean increases by a factor at least four. Otherwise form
$$p(x)=\mathbb P_{y\in W_2}(x-y\in S),\qquad
P_s=\{x\in H_{i+1}:p(x)\ge e^{-s}\},\qquad 1\le s\le q.$$


If some $|P_s|>\exp(V_* s)|W_1|$, expand by using the pair $(P_s,W_2)$. Its $q$-moment norm is at least $\exp(-s/q)(1-\eta)b\ge1$. Sift by the second assertion. The new mean is at least $b\exp[-(2H+20)s/q]$. Increase $i$ by one and $\Sigma$ by $s$ and continue. When there is no expansion we have our final $W_1,W_2$ for the current stage.

Here is the bookkeeping justifying these claims.

* Each sift increases either cost by at most $\lambda q+\log4$. Thus at an expansion, before reordering, $\ell(U')\le\ell(U)-V_*s+w$ and $\ell(V')\le\ell(V)+w$. Only the side previously more expensive has to fall. The sum falls by at least $V_*s/2$. If the starting maximum in a phase was $F_0$, the smaller cost before any expansion is at most $F_0$ and the larger after it is at most $F_0+w$ by induction. At the final sift in the phase, including a restart, the maximum is at most $F_0+2w$.
* Since $\Lambda\le e^\lambda$ with the natural exponential, only $O(\lambda)$ phases can occur per stage. The total increase in the maximum across the stages, including the final sifts and copying an individual side, is at most a constant times $\sum_j\lambda_j^2 q_j=O(Q L^2)$. Indeed $\sum a^{-2}=O(1)$ and the rounding part costs $O(L^2)$. Thus choose $C_1$ so all costs are at most $C_1L^2$.
* Within a phase $\Sigma\le4C_1L^2/V_*$. This makes $(2H+20)\Sigma/q\le \zeta/2$ with $M$ large. Before sifting a proposed expansion, $s V_*<\ell(W_1)\le C_1L^2$, so its moment norm exceeds one. These inequalities can be applied up to the first possible failure. The number of expansions per stage is $O(\lambda L^2/V_*)=O(\lambda q)$ so the total is $O(L^2)<P-1$. Costs of copying a final witness to the next stage are zero, as specified below.


## 4. A smoothing step at the current cap

Use $u=\lceil 100/\zeta\rceil$, $\epsilon=\zeta/(100u)$ and $m=\lceil C V_*/\epsilon^2\rceil$ with large enough absolute $C$. For independent uniform $y_1,\ldots,y_m\in W_2$ let $p_Y(x)$ be the empirical mean of $1_S(x-y_j)$. When $p(x)\le\exp(-s)$ and $s\ge1$ an integer, we have
$$\Pr(|p_Y(x)-p(x)|>\epsilon)\le2\exp(-c\epsilon^2sm).$$
For $s\le 2\log(2)/\epsilon+1$ one may use the Bernstein exponent $c'\epsilon^2m/(p(x)+\epsilon)\gg\epsilon^2sm$. Beyond that range the upper tail is at most $2^m\exp(-s\epsilon m)$, and the lower tail is absent. Thus for $x\in H_{i+1}$, counting separately $P_1$, $P_{s+1}\setminus P_s$ and the complement of $P_q$, the expected number of exceptions is at most
$$2|W_1|\exp(V_*-2\epsilon^2m)
+2|W_1|\sum_{s=1}^{q-1}\exp((s+1)V_*-c\epsilon^2sm)
+2|D|\exp(-c\epsilon^2qm).$$
This is at most $\epsilon |W_1|/2$ by $q V_*\ge M L^2$, $V_*\gg L$ and the cost bound for $W_1$. Call tuples with at most $\epsilon|W_1|$ exceptions good. They have probability at least $1/2$.

Let $D_0\subset D$ be a regular shrink with ratio between $\kappa/(80duP)$ and $\kappa/(40duP)$, so $H_i+u(D_0-D_0)\subset H_{i+1}$. By averaging the sums $Y+(t,\ldots,t)$ for good tuples and $t\in D_0$ all lying in $D^m$, some sum gives a set $X$ of $t$ values of density
$$ |X|/|D_0|\ge (|W_2|/|D|)^m/2\ge\exp(-O(mL^2)).$$
For $t,t'\in X$ and corresponding tuples $Y,Y'$, $p_Y(x)=p_{Y'}(x+t-t')$. On any translate of $W_1$ remaining in $H_{i+1}$ before and after the shift the mean absolute deviation of $p$ across this shift is at most $4\epsilon$. Telescoping for $u$ shifts and using $p$ initially on $W_1$, we obtain for
$$\psi=(\mu_X\circ\mu_X)^{*u},\quad K=\varphi*\mu_{W_1}*\tilde\mu_{W_2}$$
the estimate
$$ (\psi*K)(0)\ge (1-\eta)b(1-\zeta-4u\epsilon)\ge (1-3\zeta)b .$$
The orientation is immaterial as $\varphi,\psi$ are even. Cauchy and self-energy bounds give
$$ \sum_\gamma|\hat K(\gamma)|
 =\beta\sum_\gamma |\hat f(\gamma)|^2|\hat\mu_{W_1}(\gamma)\hat\mu_{W_2}(\gamma)|\le 8b.$$

Use local Chang on $X\subset D_0$ at threshold $1/2$. This supplies a regular Bohr set $T$ of rank at most $d+O(mL^2)$ and radius at least $\rho(2dL)^{-C_2}$ with $|1-\gamma(t)|\le \zeta/1000$ on $T$ for $|\hat\mu_X(\gamma)|\ge1/2$. Here $m$ and the reciprocal accuracy are polynomial in $L$. A proof of the needed version is included below.

The absolute Fourier mass of $\psi*K$ outside that spectrum is at most $8b\,4^{-u}$. Hence
$$ ((\mu_T\circ\mu_T)*\psi*K)(0)\ge(1-4\zeta)b .$$

## 5. Resetting the density cap

Put $f_{\rm new}=f*\mu_T$ and $\varphi_{\rm new}=\beta(f_{\rm new}\circ f_{\rm new})$. The expression above is precisely
$$ \beta\langle \mu_X^{*u}*f_{\rm new}*\mu_{W_1},\mu_X^{*u}*f_{\rm new}*\mu_{W_2}\rangle .$$
By Cauchy–Schwarz and $L^2$ contraction by probability measures, at least one of the two sets $W$ has
$$\mathbb E_{W,W}\varphi_{\rm new}(x-y)
=\beta\| f_{\rm new}*\mu_W\|_2^2\ge(1-4\zeta)b.$$
Also $\beta\|f_{\rm new}\|_\infty$ is at least this large. At $j<J$, if it is smaller than $\exp(\lambda/2)$, pass to stage $j+1$ with $W,W$ and $f_{\rm new}$. No change of support or location of $W$ is needed. The starting mean of the next stage is at least $1-5\zeta$ times the starting mean of this one. Since $\sum_j \zeta_j\le4\cdot10^{-6}$, the means are always above $1.04$, including at the end for the bound on the supremum.

Otherwise, or at stage $J$, stop this local step. For some absolute $c>0$ the outcome is
$$ \beta\|\mu_{A'}*\mu_T\|_\infty\ge
\beta\|f_{\rm new}\|_\infty\ge\exp(c\lambda_j).$$
Indeed $f_{\rm new}$ is $\mu_{A'}*\mu_T$ convolved with all earlier trial probabilities, so those factors can be discarded. The final cap has $\lambda_J=1$. The density of $A'$ on a translate of $T$ is therefore at least $\alpha'\exp(c\lambda_j)\ge\alpha\exp(0.01\lambda_j)$ taking $c=0.02$. This gives the next regular Bohr set and 3-AP-free subset. The old trial sets do not enter its rank or radius.

## 6. Costs and termination

Using $m\ll a^{12} L^2/q+1$,
$$m L^2\ll a^{14}\big(L^2\lambda^2+L^3\sqrt\lambda\big)\ll L^3\lambda.$$
For the last inequality $\lambda/L\le4\,2^{-j}$ and $\lambda^{-1/2}=2^{-(J-j)/2}$ absorb the polynomial factors in $a$. Thus the final choice costs rank $O(L^3\lambda_j)$ and inverse radius multiplier $(2dL)^{O(1)}$. Across density steps $\sum\lambda_j=O(L)$ since each logarithmic gain dominates $\lambda_j$ times a fixed constant. Preliminary same-rank increases occur only $O(L)$ times too. Consequently the final rank is $O(L^4)$ and the radius, including the last shrink, is at least $\exp(-O(L\log L))$. At termination
$$ n\exp[-O(L^5\log L)]\le |B^{(1)}|\le4/(\alpha')^2\le\exp(O(L)).$$
Infinite continuation is impossible as the density cannot exceed one. Thus $\log n\ll L^5\log L$. Embed $[N]$ into $G$ of order $2N+1$ with no new 3-AP and invert this inequality.

## Local Chang argument

For a regular $D_0$ of rank $d$, radius $R$, and relative density $\xi$ of $X$, put $k=\lceil C\log(4/\xi)\rceil$. Take a regular shrink $D_1$ by a factor $\asymp\kappa/(dk)$. Choose a maximal subset of the large spectrum with all nonempty signed sums of distinct members outside $\{|\hat\mu_{D_1}|\ge1/2\}$. If it contains $k$ members use the product of $1+\tfrac14\Re(w_\gamma\gamma)$ with phases making the real averages over $X$ at least $1/2$. By $\log(1+t)\ge t-t^2$ and Jensen the average product on $X$ is at least $\exp(k/16)$. On the other hand
$\mu_{D_0}\le2\mu_{(D_0)_{1+C'\kappa/d}}*\mu_{D_1}^{*k}$ by containment and regularity, for the appropriate absolute $C'$. Thus the average on $X$ is at most $(2/\xi)(1+(5/4)^k2^{-k})$, a contradiction. Each large character is thus a signed sum of these generators plus a member of the $D_1$ spectrum at threshold $1/2$. On $(D_1)_{c\tau/d}$ the latter is within $\tau/2$ of one by translation and regularity. Adjoin the generators to the original frequencies, take radius $\min(c'\tau R/(d^2k),\tau/(2k))$ with small $c'$ and regularize. This proves the claimed rank and polynomial radius with $\tau=\zeta/1000$.
