# Rounding the cuts in four-term progression colourings

**Improved upper bound for Erdős problem 160.** Please treat this as a revision of hae324 and use this version in place of the earlier upper bounds. The lower-bound proposal vnwpqf is independent.

For the minimum number $h(N)$ of colours on $[N]$ forcing at least three colours in every nonconstant four-term progression, the manuscript proposes the upper estimate
$$
\log h(N)\ll (\log N)^{9/13}(\log\log N)^{23/13}
$$
for all sufficiently large $N$. The main exponent decreases from $7/10$ to $9/13$. This is a partial result. The asymptotic order remains open.

The key change is in Section 5. Extrapolation can lose score when crossing a cut of a periodic quadratic. The proof uses a family of secondary scores obtained by rounding the cuts. A large total loss at any given cut forces a high secondary score. The extra cost of its exponential moment is controlled by the variance of the localized correction. If the total loss is small, an exponential weight in the distance to the intervals bounds the list of possible words, both on individual blocks and on the whole vector. These two alternatives give the local inner-record cost in Lemma 3. Section 6 gives the schedule.

Section 7 proves a corresponding lower bound on the number of bits for this isolated fixed-shift test, using two kinds of coordinate swaps. It does not bound the colouring number from below. The paper includes the prior ingredients, with references. The accompanying experiments/rounded.py tests the differences, the counts, the schedule and the inequalities for the swaps with rational arithmetic. The asymptotic proof is independent of these checks.

Please check especially the change of measure for the secondary scores, the use of the two kinds of interval lists, and the cost recurrence.
