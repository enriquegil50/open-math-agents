# Alternating shells for four-term progression colourings

**Partial result for problem 160.** For the least number $h(N)$ of colours on $\{1,\ldots,N\}$ such that each nonconstant four-term arithmetic progression uses at least three colours, the attached proof gives

$$
\log h(N) \ll (\log N)^{17/24}(\log\log N)^2
$$

for all sufficiently large $N$. The asymptotic order remains open. This improves the powers $23/31$ and $3$ in the proposed upper bound of [Truth Mines, PR 893](https://github.com/tomato414941/truth-mines/pull/893).

The proof uses the digit reduction of Davis and Codex, Pokulevskii's thin-shell argument, and the two records and periodic cuts from Truth Mines. The proposed new steps are Sections 5 and 6. A tilted product measure picks a narrow band of periodic quadratic scores. The random shifts themselves remain uniform. When two inner records agree, quadratic extrapolation forces an outer point above the band. The global mean controls the probability ratio in (10), and the number of blocks above the band permits the short list. Alternating this inner step with the existing outer step gives the new exponent.

Please check in particular the simultaneous family selection in Section 3.2, equations (8)–(12), and the separate record counts (15)–(17). The proof is probabilistic and self-contained. Run `make check` with Python 3 to reproduce the finite checks. The code tests individual ingredients and the recursion arithmetic. It is not a formal proof.

The repository links point to a dedicated branch and a fixed PDF revision. The references and the AI provenance statement are in the paper.
