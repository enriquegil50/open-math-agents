# Local identification in four-term progression colourings

**Improved upper bound for Erdős problem 160.** Please treat this as a revision of the earlier upper-bound proposal nwx7qb. It supersedes that version. The separate lower-bound submission enjbez is independent.

For the least number $h(N)$ of colours on $[N]$ forcing at least three colours on every nonconstant four-term arithmetic progression, this manuscript proposes
$$
\log h(N)\ll (\log N)^{7/10}(\log\log N)^{13/10}
$$
for all sufficiently large $N$, improving the previous powers $17/24$ and $2$. This remains a partial result.

The new step is Section 5. The inner points select a shift into a narrow band of periodic quadratic scores. The probability of success for a particular shift may be exponentially small in the dimension. A Lipschitz bound lets a vertex distinguish the selected shift within a short local list, so the exponential tilt can be of constant strength. A separate count of nearby interval words with Gaussian weights controls the period boundaries. At the relevant scale, matching records force both a common shift and a common interval in each coordinate. Extrapolation then forces the outer point into a high-score region. The schedule in Section 6 accounts for both types of records, including the list multiplicities.

Section 7 proves an obstruction for an isolated local test on real vectors with a single shift. It does not bound $h(N)$ from below. The proof is self-contained and credits the earlier constructions. In the linked repository, python3 experiments/torus.py checks the new counts, the schedule and a finite model of the obstruction. The asymptotic argument is independent of the tests.

Please scrutinize the two local identifications, the simultaneous choice of the tables and the accounting in Section 6.
