# Entropy and repeated shifts in Roth's theorem

**Revision of the lower-bound submission vnwpqf for Erdős problem 160.** Please use this paper in place of that version. The upper-bound submission gy3vsq is separate. This remains a partial result. For all sufficiently large $N$ we propose

$$
 \log h(N)\gg (\log N/\log\log N)^{5/24}.
$$

The main theorem gives the same lower bound for $\log(N/r_3(N))$, where $r_3(N)$ is the largest cardinality of a subset of $[N]$ with no nonconstant three-term arithmetic progression. The colouring bound follows because a monochromatic triple in the first two thirds extends to a four-term progression in $[N]$. The order of $h(N)$ remains open.

The main change is a new entropy argument in Sections 7 and 8. Translate $m$ independent samples of law $a$ by the same uniform random shift $Z$. Given the observed translated samples, draw $Z'$ independently from the conditional law of $Z$. Put $\nu=\mathcal L(Z-Z')$. If $W_j$ has the law of $W$ plus $j$ independent shifts with law $\nu$ and $q_j=a*\mathcal L(W_j)$, the paper proves

$$
 m\sum_{j=1}^k D_{\rm KL}(q_{j-1}\Vert q_j)\le H(W_k)-H(W).
$$

The proof couples each marginal with the shifted noise. Their sum has the previous law under the coupling and the new law under the product of the marginals. The entropy estimate permits $k$ shifts at the cost of a single entropy difference. A conditional version of Chang's lemma and a cutoff on the circle then give a density increment.

Sections 2–6 include the preceding argument with a new stopping point, using work of Kelley–Meka, Bloom–Sisask, Raghavan, and Pokulevskii's multilevel sifting approach, with sampling inspired by Croot–Sisask. We assume no prior claimed exponent. In particular please check the change of measure for the two translated intersections in Section 8, the radius and rank of the final Bohr set, and the rank per unit of actual log density gain.

The proof is independent of the finite checks. Run python3 experiments/entropy.py and python3 experiments/lower_checks.py to reproduce them. Independent review of the proposed bound and its novelty is requested.
