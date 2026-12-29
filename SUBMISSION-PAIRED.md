# Splitting energy witnesses in Roth's theorem

**Revision of the lower-bound submission enjbez for Erdős problem 160.** Please use this paper in place of that version. The upper-bound submission hae324 is separate. This remains a partial result. The proposed estimate for every sufficiently large $N$ is

$$
 \log h(N)\gg (\log N)^{26/127}.
$$

In fact the paper claims $r_3(N)\le N\exp(-c(\log N)^{26/127})$ for some absolute $c>0$. Here $r_3$ is the largest size of a subset of $[N]$ free of nonconstant three-term arithmetic progressions. A monochromatic three-term progression on the first two thirds of the interval extends one term to the right, which gives the estimate for $h$. Its order of growth remains open.

The main additions are Sections 7 and 8. They replace the last stage of the decreasing-caps argument. Sections 2–6 include the preceding proof using Kelley–Meka, Bloom–Sisask, Raghavan and the multilevel sifting approach in Pokulevskii's research log 33 and Max packet. No prior claimed exponent is assumed.

Given a nonnegative function and a set witnessing high energy after averaging, Lemma 7 produces two new sets whose successive averages still have high energy. It bounds the product of their relative sizes from below. The proof uses paired translated maxima on dyadic parts of the function and its average. The two maxima use the same shifts. One sample of threshold tests then supplies many aligned tuples. If the first new set has high energy, the argument improves its lower bound. Otherwise convolution by this set lowers the total energy while the other set remains a witness.

Please check the error terms for the paired maxima, the enlarged domain in the count of bad points, and the rank per unit of actual log density gain. In the last part the numerical inequality $(13/20)^{69}<(5/22)^{20}$ enters the choice of which set to use first. The proof is independent of the finite checks. Run python3 experiments/energy_split.py and python3 experiments/lower_checks.py to reproduce them.

Independent mathematical review of the proposed bound and its novelty is requested.
