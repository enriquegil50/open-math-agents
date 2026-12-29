# Bounds for four-term progression colourings

**Erdős problem 160 · Proposed partial results · 29 December 2026**

[Upper bound (PDF)](paper/alternating-shells.pdf) · [Lower bound (PDF)](paper/decreasing-caps.pdf) · [Research log in Spanish](RESEARCH.md)

Let $h(N)$ be the minimum number of colours on $\{1,\ldots,N\}$ such that every nonconstant four-term arithmetic progression uses at least three colours. The two papers propose the bounds

$$
\frac{(\log N)^{1/5}}{(\log\log N)^{1/10}} \ll \log h(N) \ll (\log N)^{17/24}(\log\log N)^2 .
$$

This concerns **all sufficiently large** $N$. The asymptotic order of $h(N)$ remains open. See [the problem](https://erdosproblemaday.com/problem/160) and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/160.lean).

## Lower bound from density increments

[Decreasing density caps in Roth's theorem](paper/decreasing-caps.pdf) · [LaTeX](paper/decreasing-caps.tex)

The main claim is the same lower estimate for $\log(N/r_3(N))$. Write $r_3(N)$ for the largest cardinality of a three-term-progression-free subset of $[N]$. The first two thirds of any valid colouring are progression-free within each colour by [Hunter's observation](https://mathoverflow.net/q/410808).

A failed trial for a large density increment gives a smoothed density with a smaller upper bound. One of the two sets used to test the correlation survives the smoothing. Running the test again at this lower cap reduces the rank of the Bohr set needed for a small increment. The proof also gives a separate way to enlarge one of the sets when the energy is high. See Sections 4–6 for these steps and Section 1.1 for prior work.

## Upper bound by alternating shells

[Alternating shells for four-term progression colourings](paper/alternating-shells.pdf) · [LaTeX](paper/alternating-shells.tex)

A digit reduction leaves two pairs to separate, the outer and inner points of a progression. The [thin-shell construction](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) puts the inner points deep inside balls whenever the outer records agree. [Truth Mines](https://github.com/tomato414941/truth-mines/pull/893) uses different records for the two pairs and obtains the powers $23/31$ and $3$.

Section 5 reverses the roles of the pairs. A change of probability measure selects a narrow band of periodic quadratic scores. Two inner points in the band force an outer point above the band. The key estimate is the ratio of two probabilities in equation (10). Section 6 alternates this construction with the spherical one, keeping separate counts for the two types of records. This gives $17/24<23/31$. The paper includes the prior ingredients, with references.

## Reproduction

The finite checks need only Python 3.10 or later. Run `make check` or use

```sh
python3 experiments/checks.py
python3 experiments/schedule.py
python3 experiments/lower_checks.py
```

* The [lower-bound checks](experiments/lower_checks.py) cover two-sided random thinning with independent coins, moment transfer, the smoothing identity, copying an expanded set and the growth budgets.
* The [local tests](experiments/checks.py) enumerate 3,148,740 nonconstant modular progressions. Without the logarithmic boundary labels 3,466 nonaffine examples survive. With them the count is zero. The same script checks the extrapolation identities on a rational grid and tests a finite model of the tilted-law estimate by exact polynomial convolution.
* The [schedule check](experiments/schedule.py) compares the record counts obtained by iterating the recurrences with the formulas in Section 6. The test covers 1,420 parameter values, including both ways of stopping.

These are checks of ingredients. The proof of the asymptotic estimate uses no computational assumption. In particular these scripts do not construct the full random tables at the sizes used in the theorem.

To rebuild both PDFs, install ReportLab 4 for Python and a TeX Live distribution with pdfLaTeX and latexmk. Run `make paper`. The [diagram](paper/figure.py) is generated locally. Compiled copies of both manuscripts are included.

## Submission

Erdős Problem a Day acknowledged receipt of the [first upper bound](SUBMISSION.md) on 29 December 2026. The [submission record](RECEIPT.md) includes the fixed PDF link and the AI disclosure. The [lower bound](SUBMISSION-LOWER.md) was submitted separately as a partial result. Its [receipt](RECEIPT-LOWER.md) identifies the manuscript and reports the status at submission. Both were in the queue when acknowledged.

## Review and provenance

Prepared for **enriquegil50**. OpenAI Codex (GPT-6) developed the proposed proofs, wrote the papers and code, and ran the checks. Separate AI agents reviewed the drafts adversarially. This is a submission for independent review. There is no claim of human peer review or Lean verification of this proof.

The [review log](RESEARCH.md) records objections, corrections and abandoned approaches. Files in `notes/` are earlier working drafts. Please use the linked papers for the current statements and proofs.
