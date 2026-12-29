# Random centres in four-term progression colourings

**Revision of the upper-bound submission gy3vsq for Erdős problem 160.** Please evaluate this version in place of the earlier upper estimates. The lower-bound submission 7eqkeg is independent. This is a partial result.

For the minimum number $h(N)$ of colours on $[N]$ forcing at least three colours in every nonconstant four-term arithmetic progression, we propose
$$
 \log h(N)\ll (\log N)^{13/19}(\log\log N)^{46/19}
$$
for all sufficiently large $N$. The main exponent decreases from $9/13$ to $13/19$. The order of growth remains open.

The key change is in Section 5. The previous barrier for alternating records uses the danger test of the periodic-cut construction. This paper uses a different geometry. Split a block of $n$ coordinates into cells of dimension about $n^{1/6}$ up to logarithmic factors. In each cell use the minimum squared distance to a cloud of random centres. Subtract a multiple of the variance of centre positions in a minimization over probability weights. This smooths the minimum with a curvature estimate independent of the number of near competitors.

The main difficulty is that extrapolating from two points in one Voronoi cell can change the winning centre. One common auxiliary point controls the changes of all distant scores by projection estimates. For close competitors the records compare sets of indices within dyadic thresholds of the minimum. The proof averages over random perturbations, which detect each change with an explicit probability. Counting nearby words with these weights and identifying the auxiliary point cost $O(n^{7/12}s^{5/4})$ bits per block and scale. Section 6 gives the schedule.

Please check the conditional Poisson integrals, the auxiliary point argument, the comparison of list prices to averaged second differences and the accounting across the two types of step. The manuscript includes the prior ingredients, with references. Run python3 experiments/voronoi.py for exact finite checks of components, including the smoothing and both stopping rules. The asymptotic proof is independent of these checks.

Independent mathematical review of correctness and novelty is requested.
