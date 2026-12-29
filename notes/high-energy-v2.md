# High-energy phases and a lower cutoff for the caps

Variation of notes/capped-lower-v1.md. The proposed estimate is
$$
\log n\ll L^5(\log L)^{1/2},\qquad \log h(N)\gg (\log N)^{1/5}(\log\log N)^{-1/10}.
$$
We want all accepted nontrivial Bohr rank costs to be $O(L^3/\sqrt{\log L})$ times the logarithmic gain. Take $\lambda_0$ as before, now ending at the last dyadic cap $\lambda_J\in[\frac18\log L,\frac14\log L)$, which need not equal 1. Set $a=1+\min(j,J-j)$ as before. On reaching the last cap with a self-witness $W$ use local Chang directly on $W\subset D$ with threshold $\theta=e^{-\lambda_J/2}/100$ and fixed accuracy $10^{-4}$. In
$$ M=\beta\sum|\hat f|^2|\hat\mu_W|^2\ge1.04$$
the contribution off this spectrum is at most $10^{-4}$ by the cap and Parseval. Hence $\beta\|\mu_{A'}*\mu_T\|_\infty\ge(1-10^{-4})^2(M-10^{-4})$ for this Bohr set of additional rank $O(L^2 e^{\lambda_J})$. This is a fixed gain at negligible rank. With this choice the stages before $J$ need only pay $\ll a^{O(1)} L^3\sqrt{\lambda}$ each since $\sqrt{\lambda}/\sqrt{\log L}\gg2^{(J-j)/2}$.

## Early and late phases of a stage

Use $q=\lceil L/(a^2\sqrt\lambda)\rceil$, $V_*=M_* a^4 L^2/q$, $H=100/\zeta$ as before. In each stage $q\gg\sqrt L/(1+\log L)^2$ exceeds any required polynomial in $a$. Let $B_*>1000$ be a large fixed constant. As long as the incoming phase mean is below $\exp(B_*q)$ run the usual growth loop, including ordinary self-energy restarts, with these parameters. There are $O(B_*q)$ such phases, so their total addition to the maximum cost is $O(B_*\lambda q^2)=O(B_* L^2/a^4)$. If an early phase ends with no expansion, the ordinary smoothing argument applies.

When a phase begins with mean $\ge\exp(B_*q)$, switch permanently for this stage. It then starts with a self-witness $U,U$ (by a previous restart, or the reset in the preceding stage). The first stage begins from the initial pair, which can also be made a self-pair with no loss by Cauchy. Use $q_c=1000$ for the first sift and $\eta=1/10$. For current self-mean $b$ select $W_1,W_2$ with probability at least $1-4(9/10)^{1000}$ that $\varphi(x-y)\ge0.9 b$. If either self-energy exceeds $8b$, restart with it. Otherwise define $p(x)$, $P_s$ as usual with the new event, for $1\le s\le q$. If there is expansion $|P_s|>e^{V_*s}|W_1|$, then
$$
  \mathbb E_{P_s,W_2}\varphi\ge0.9 b e^{-s},\qquad
  \mathbb E_{P_s,P_s}\varphi\ge(0.9)^2 b e^{-2s}/8\ge b e^{-5s}.
$$
The second bound uses the positive semidefinite kernel and the self bound for $W_2$. Use $P_s$ on both sides, increase $i$, and repeat, with NO second sift. If no expansion is possible perform ordinary sampling and smoothing with fixed parameters, for example $u=10$, $\epsilon=10^{-4}$, $m=\lceil C V_*/\epsilon^2\rceil$ and accuracy $10^{-4}$ on the spectrum. This gives the next self-mean $\ge b/2$ by the same calculation.

To check the late loop, let $\Sigma$ be total late expansion indices and $R$ be total late restarts in a stage. For every prefix,
$$
  0\le\ell(U)\le F_{\rm start}+1002\lambda R-\tfrac12 V_*\Sigma,
  \qquad
  \log b\ge B_*q+(\log 8)R-5\Sigma.
$$
Here $F_{\rm start}$ is the cost on entering the late loop, $V_*\gg\lambda$, and the terminal sift adds at most $1002\lambda$ outside the display. Thus $R\le\lambda+5\Sigma$ since $\log b\le\lambda$. For large $L$, $V_*\ge 30000\lambda$ and hence
$$\Sigma\le4(F_{\rm start}+1002\lambda^2)/V_*.$$
The cost increase is at most $1002\lambda^2+1002\lambda$ by substitution including the final sift. Summing over stages gives $O(L^2)$ including early phases, since $\sum\lambda^2\ll L^2$. Choose $C_1$ to dominate all these costs after fixing $B_*$ and before $M_*$. Taking $M_*$ sufficiently large gives $\Sigma\le q$ and in particular log mean after smoothing still $\ge (B_*-6)q$. Hence this case resets the constant lower bound on the mean to $1.05$ as necessary. The mean is not required to stay as large as at entry. $P=\lceil L^{12}\rceil$ still dominates the expansion count. The stage rank bound follows from $mL^2\ll a^{14}L^3\sqrt\lambda$. This suffices for the displayed claim after summing and using the same final volume bound as in v1.
