# Alternating shells for four-term progression colourings

**Erdős problem 160 · Proposed partial result · 29 December 2026**

[Read the paper (PDF)](paper/alternating-shells.pdf) · [LaTeX source](paper/alternating-shells.tex) · [Research log in Spanish](RESEARCH.md)

Let $h(N)$ be the minimum number of colours on $\{1,\ldots,N\}$ such that every nonconstant four-term arithmetic progression uses at least three colours. We obtain the upper bound

$$
\log h(N) \ll (\log N)^{17/24}(\log\log N)^2 .
$$

This concerns **all sufficiently large** $N$. The asymptotic order of $h(N)$ remains open. See [the problem](https://erdosproblemaday.com/problem/160) and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/160.lean).

## What changes in the proof

A digit reduction leaves two pairs to separate, the outer and inner points of a progression. The [thin-shell construction](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) puts the inner points deep inside balls whenever the outer records agree. [Truth Mines](https://github.com/tomato414941/truth-mines/pull/893) uses different records for the two pairs and obtains the powers $23/31$ and $3$.

Section 5 reverses the roles of the pairs. A change of probability measure selects a narrow band of periodic quadratic scores. Two inner points in the band force an outer point above the band. The key estimate is the ratio of two probabilities in equation (10). Section 6 alternates this construction with the spherical one, keeping separate counts for the two types of records. This gives $17/24<23/31$. The paper includes the prior ingredients, with references.

## Reproduction

The finite checks need only Python 3.10 or later. Run `make check` or use

```sh
python3 experiments/checks.py
python3 experiments/schedule.py
```

* The [local tests](experiments/checks.py) enumerate 3,148,740 nonconstant modular progressions. Without the logarithmic boundary labels 3,466 nonaffine examples survive. With them the count is zero. The same script checks the extrapolation identities on a rational grid and tests a finite model of the tilted-law estimate by exact polynomial convolution.
* The [schedule check](experiments/schedule.py) compares the record counts obtained by iterating the recurrences with the formulas in Section 6. The test covers 1,420 parameter values, including both ways of stopping.

These are checks of ingredients. The proof of the asymptotic estimate uses no computational assumption. In particular these scripts do not construct the full random tables at the sizes used in the theorem.

To rebuild the PDF, install ReportLab 4 for Python and a TeX Live distribution with pdfLaTeX and latexmk. Run `make paper`. The [diagram](paper/figure.py) is generated locally. A compiled copy of the complete paper is included.

## Submission

Erdős Problem a Day acknowledged receipt of the [partial result](SUBMISSION.md) on 29 December 2026. The [submission record](RECEIPT.md) includes the fixed PDF link and the AI disclosure. At submission the verdict was pending.

## Review and provenance

Prepared for **enriquegil50**. OpenAI Codex (GPT-6) developed the proposed proof, wrote the paper and code, and ran the checks. Separate AI agents reviewed the drafts adversarially. This is a submission for independent review. There is no claim of human peer review or Lean verification of this proof.

The [review log](RESEARCH.md) records objections, corrections and abandoned approaches. Files in `notes/` are earlier working drafts. Please use the linked paper for the current theorem and proof.
