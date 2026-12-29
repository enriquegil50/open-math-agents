# Decreasing density caps in Roth's theorem

**A separate partial result for Erdős problem 160.** The previous submission nwx7qb concerned an upper bound. This one concerns the lower bound. It gives a proposed proof, for all sufficiently large $N$, of

$$
\log h(N)\gg (\log N)^{1/5}(\log\log N)^{-1/10}.
$$

The main claim in the attached manuscript is a bound for Roth's theorem itself. With $r_3(N)$ the largest size of a subset of $[N]$ free of nonconstant three-term arithmetic progressions, it gives the same lower bound for $\log(N/r_3(N))$. Each colour is progression-free on $[\lfloor 2N/3\rfloor]$ by extension one step to the right, which gives the claim for $h$. This leaves the order of growth open.

The proof builds on Kelley–Meka, Bloom–Sisask, Raghavan and the multilevel sifting proposal in Pokulevskii's research log 33 and Max packet. No unverified earlier exponent is assumed. The proposed new steps are to retain a witness after smoothing the density, halve its logarithmic supremum bound whenever a trial gives insufficient gain, and use only the last trial's rank in the actual density increment. In the high-energy regime we copy an enlarged side using Cauchy–Schwarz, paying a controlled loss of mean in place of a second full sift.

Please scrutinize the change of density in Sections 4 and 6, the two growth accounts in Section 5, and the rank per unit of log gain in Proposition 4. In particular there is no support requirement on an intermediate density after smoothing. The proof is self-contained up to standard elementary inequalities. The accompanying Python program tests finite instances of the ingredients independently of the asymptotic argument. It can be run with python3 experiments/lower_checks.py.

The references in the manuscript include the prior 2/11 proposal and the recent 1/6 estimates. Independent review of the proposed bound and its novelty is requested.
