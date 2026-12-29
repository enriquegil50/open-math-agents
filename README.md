# Bounds for four-term progression colourings

**Erdős problem 160 · Proposed partial results · 29 December 2026**

[Upper bound (PDF)](paper/random-centres.pdf) · [Lower bound (PDF)](paper/entropy.pdf) · [Research log in Spanish](RESEARCH.md)

Let $h(N)$ be the minimum number of colours on $\{1,\ldots,N\}$ such that every nonconstant four-term arithmetic progression uses at least three colours. The upper-bound manuscript in this repository proposes
$$
 \log h(N) \ll (\log N)^{13/19}(\log\log N)^{46/19}.
$$

**Correction to the lower-bound comparison.** After submitting 7eqkeg I located a stronger prior result on three-term progressions. [Çıracıoğlu's Lean statement](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/801c64992b1151700671f42918f958cc5c7af67b/upper-bound/AIInterval.lean) and [proof overview](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/801c64992b1151700671f42918f958cc5c7af67b/upper-bound/AIproof.md) give, by Hunter's reduction,
$$
 \log h(N)\gg (\log N/\log\log N)^{1/4}.
$$
I inspected the statement and have not independently rebuilt the Lean project. [Lewis](https://github.com/ZachL111/erdos-142/blob/c0163026763a1b1c40c5179f3836a8f07d004b18/recorded-products/recorded-products.pdf) proposes a further improvement for every fixed power below $1000/3637$ in a series of research manuscripts. I have not verified that chain. The local [entropy paper](paper/entropy.pdf) gives a separate argument with a weaker power, $5/24$. Its submission record below is historical.

This concerns **all sufficiently large** $N$. The asymptotic order of $h(N)$ remains open. See [the problem](https://erdosproblemaday.com/problem/160) and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/160.lean).

## Earlier lower-bound work from density increments

[Entropy and repeated shifts in Roth's theorem](paper/entropy.pdf) · [LaTeX](paper/entropy.tex)

The main claim of this earlier manuscript is $\log(N/r_3(N))\gg (\log N/\log\log N)^{5/24}$. Write $r_3(N)$ for the largest cardinality of a three-term-progression-free subset of $[N]$. The first two thirds of any valid colouring are progression-free within each colour by [Hunter's observation](https://mathoverflow.net/q/410808).

A failed trial for a large density increment gives a smoothed density with a smaller upper bound. One of the two sets used to test the correlation survives the smoothing. Running the test again at this lower cap reduces the rank of the Bohr set needed for a small increment. The proof also gives a separate way to enlarge one of the sets when the energy is high. See Sections 4–6 for these steps and Section 1.1 for prior work.

Sections 7 and 8 use an entropy estimate. For $V=G$ the shift distribution is already in [Fei, Definition 2.3](https://arxiv.org/abs/2611.38354). This reference and [Hosseini, Kelley and Lovett](https://arxiv.org/abs/2612.03344) were added after submission 7eqkeg, with no change to the proof. Add a common uniform shift $Z$ to $m$ independent samples of law $a$, observe the shifted tuple and draw $Z'$ afresh from the conditional law of $Z$. Write $\nu$ for the law of $Z-Z'$. If $W_j$ has the law of independent noise $W$ plus $j$ independent shifts with law $\nu$ and $q_j=a*\mathcal L(W_j)$, then

$$
m\sum_{j=1}^k D_{\mathrm{KL}}(q_{j-1}\Vert q_j) \le H(W_k)-H(W).
$$

The estimate follows by coupling each new noise variable to every member of the sample. Addition recovers the previous law under that coupling and gives the next law when applied to independent marginals. The proof uses this to keep a high-probability event through repeated shifts. A trigonometric cutoff bounds the radius loss in passing to a Bohr set.

The [previous paper on splitting witnesses](paper/paired-shifts.pdf) and [source](paper/paired-shifts.tex) gave the power $26/127$. An [alternative using level sets](notes/level-terminal-v1.md) gives $17/82$. The [original paper](paper/decreasing-caps.pdf) and [source](paper/decreasing-caps.tex) used a smaller cutoff and gave $1/5$ with a logarithmic loss.

### Limits of the initial sift

[Quadratic cost of the first witness](notes/initial-cost.md) gives cyclic partitions into $k$ nearly equal classes with an arbitrarily large polynomial in $\log k$ as a lower bound for $\log |G|$. Every point has at most $e^{-100}$ times the expected number of representations as the midpoint of two points of its own class. For each normalized class density $f$, the least log inverse density of a set $U$ giving $\|f*\mu_U\|_2^2\ge1.05$ is $\Theta((\log k)^2)$. The least total log inverse density for a rectangle $U\times V$ with mean of $f(x-y)$ at least $1.2$ is $\Theta(\log k)$. The example is a partition after random rounding. It still has monochromatic progressions and essentially random counts of the patterns AABB, ABAB and ABBA. It limits a proof that keeps just the midpoint deficit.

### Why the lower-bound argument changes witnesses

A [cyclic example](notes/witness-barrier.md) shows that the cost of retaining a particular witness can be $\Theta(P^2/\log P)$ in entropy deficit, even if **all** its pairs have high correlation. Here $P$ is the logarithm of the reciprocal of the witness density. A suitable subset of relative size $\asymp(\log P)/P$ cuts the required cost to $\Theta(\log P)$. The example uses the lines in a finite projective plane. The level sets in the proof do expand in this example. The limitation concerns a proposed simplification of the trials with only the initial cap and energy hypotheses.

## Upper bound with random centres

[Random centres in four-term progression colourings](paper/random-centres.pdf) · [LaTeX](paper/random-centres.tex)

The inner pair of a progression can share a nearest centre and still lose it on extrapolation. Section 5 uses the difference of two squared distances, which is an affine function. A competitor that overtakes the winner must have more than doubled its gap in the opposite direction. An auxiliary point controls far competitors and the records compare sets of near competitors at dyadic thresholds. A variance penalty controls second differences of a smoothed minimum, independently of how many centres are competing.

The argument averages over perturbations of the individual scores. Each change of membership is detected with an explicit probability. Using it in the count of possible lists reduces the cost per block of length $n$ to $O(n^{7/12}s^{5/4})$ bits per scale, where $s$ is logarithmic in the bit length of a digit. The schedule in Section 6 gives the main exponent $13/19$.

### Limits of the random-centre method

[Using only the global tests](notes/global-tests.md) shows that the main power $13/19$ persists even if equal inner labels for the same selected family need only force one high global score at one extrapolation, at the distances tested in RC. No auxiliary point, word comparison or block threshold is required. The argument for large cells uses sections with one cell from each block. A logarithmic gradient integrated over the heat flow gives a field of positive divergence. Clipping a cell component can decrease this divergence by at most a constant times the cell dimension, even where individual second derivatives are large and negative. The conclusion depends on the specified outer recursion, goodness tests and typical random tables. It does not bound $h(N)$ from below.

The [cloud cost note](notes/cloud-cost.md) gives a lower bound of $\exp((\log N)^{13/19-o(1)})$ on the number of colours actually used on full digit boxes under the listed requirements on the records. They include auxiliary-point identification for large cells and the separation of competing centre sets in small cells with typical random tables. A [second note](notes/cloud-annulus.md) replaces the latter condition with the danger test itself and requires both comparisons only at the tested distances. The dimension of a cell may depend on the input. The main power is sharp under these assumptions. Improving the general upper bound remains possible by changing how the records work.

A [volume lemma using sections](notes/section-growth.md) removes auxiliary-point identification. It suffices to limit displacements on a fixed positive fraction of cells chosen by an endpoint. In typical clouds this already follows from one-sided comparisons on an $e^{-s}$ fraction of a single distant band of centres. The note includes an example where choosing the cells for each pair independently loses the conclusion.

### Earlier construction with rounded cuts

[Rounding the cuts in four-term progression colourings](paper/rounded-cuts.pdf) · [LaTeX](paper/rounded-cuts.tex)

A digit reduction leaves two pairs to separate, the outer and inner points of a progression. The [thin-shell construction](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) puts the inner points deep inside balls whenever the outer records agree. [Truth Mines](https://github.com/tomato414941/truth-mines/pull/893) uses different records for the two pairs and obtains the powers $23/31$ and $3$.

Section 5 reverses the roles of the pairs. It identifies a shift into a narrow band of periodic quadratic scores. The new ingredient is a second family of scores obtained by rounding the cuts. If a pair crosses boundaries at a large total cost, one of these scores rises upon extrapolation. For small costs an exponential weight bounds the number of nearby interval words. The records then force a common interval in each coordinate. Section 6 alternates the two constructions. Section 7 proves that the inner test on a single fixed shift needs the stated power of the dimension, even for points with identical coordinate distributions per block.

The [previous paper](paper/torus-centres.pdf) and [source](paper/torus-centres.tex) use Gaussian weights and give the powers $7/10$ and $13/10$. The [original paper](paper/alternating-shells.pdf) and [source](paper/alternating-shells.tex) give $17/24$ and $2$.

## Limits of the earlier construction with periodic cuts

[A limitation of alternating records](paper/record-cost.pdf) · [LaTeX](paper/record-cost.tex)

On the full boxes $N=q^D$, any construction satisfying the three requirements in the supplement must actually use at least $\exp((\log N)^{9/13-o(1)})$ colours. Thus varying the dimensions and branching of these records cannot improve the main power. The argument counts images of the maps, allowing joint encodings. It includes point-dependent lists and dictionaries with a point-dependent choice of shift.

An [annular variant](notes/annulus.md) retains these conclusions when centre agreement is required only at the tested distances and only on a fixed positive proportion of blocks selected at one endpoint.

The limitation is specific to the earlier construction. The new random-centre test drops the hypothesis on periodic cuts. Arbitrary valid colourings need not meet these three requirements. The lower estimate for $h(N)$ is the separate one obtained from Roth's theorem.

### Several fixed shifts

An additional limitation of the inner test is proved in the [binary-word lemma](notes/joint-words-v1.md) and its [geometric application](notes/joint-geometry-v1.md). If a list of up to $1/h$ shifts is fixed in advance, with $h$ the rounding width of Section 5, there are choices for which even a joint label must use $\Omega(pr)$ bits. The proof allows arbitrary nonlinear labels. It concerns a single system of real coordinates. The lemma does not apply to arbitrary integer colourings.

## Reproduction

The finite checks need only Python 3.10 or later. Run `make check` or use

```sh
python3 experiments/checks.py
python3 experiments/schedule.py
python3 experiments/lower_checks.py
python3 experiments/torus.py
python3 experiments/rounded.py
python3 experiments/joint_words.py
python3 experiments/record_cost.py
python3 experiments/energy_split.py
python3 experiments/sign_layers.py
python3 experiments/fixed_moment.py
python3 experiments/levels.py
python3 experiments/entropy.py
python3 experiments/witness_barrier.py
python3 experiments/voronoi.py
python3 experiments/cloud_cost.py
python3 experiments/sections.py
python3 experiments/global_tests.py
python3 experiments/initial_cost.py
```

* The [random centre tests](experiments/voronoi.py) use rational arithmetic to check 112,288 masked second differences, 5,440 cases of complete gap agreement, 10,006 cases of separation and both stopping rules in 3,104 schedules. The controls include 354 failed extrapolations when only the nearest centre is recorded.
* The [fixed witness tests](experiments/witness_barrier.py) include 599,160 ordered line pairs, 135 weighted identities, 16 exact energies and 252,018 nonzero shifts of quadratic preimages. They also show that a related experiment with dependent noise can lose entropy.
* The [entropy tests](experiments/entropy.py) enumerate 96 conditional sampling experiments with 960 steps, as well as 8,238 tuples for the sift. They use rational probabilities and interval bounds for logarithms. Reversing the relative entropy leads to 30 finite counterexamples and 84 cases of infinite relative entropy.
* The [energy split checks](experiments/energy_split.py) include 375 comparisons for asymmetric translated maxima, 155 full passing laws, 1,465 fibre checks and 4,401 cost allocations. One negative control shows why points outside the witness enter the count of exceptions.
* The [level-set checks](experiments/levels.py) cover an [alternative terminal lemma](notes/level-terminal-v1.md), including exact rational comparisons throughout the interval table.
* The [fixed-moment controls](experiments/fixed_moment.py) test an [auxiliary spectral calculation](notes/fixed-moment.md) and two choices of sampling law. The lower-bound paper does not assume this approach works.
* The [sign layer certificates](experiments/sign_layers.py) check finite auxiliary models. The optional search described in that file needs python-sat. These models are exploratory.
* The [lower-bound checks](experiments/lower_checks.py) cover two-sided random thinning with independent coins, moment transfer, the smoothing identity, copying an expanded set and the growth budgets.
* The [local tests](experiments/checks.py) enumerate 3,148,740 nonconstant modular progressions. Without the logarithmic boundary labels 3,466 nonaffine examples survive. With them the count is zero. The same script checks the extrapolation identities on a rational grid and tests a finite model of the tilted-law estimate by exact polynomial convolution.
* The [initial cost checks](experiments/initial_cost.py) use rational arithmetic and formal character products for the three-term and four-term biases, the role of independent translations, a finite product norm estimate and passage to intervals.
* The [global test checks](experiments/global_tests.py) compare the two sides of the heat equation identity by numerical integration on unions of boxes, then use rational arithmetic for the clipping estimate and the exponent balances.
* The [section checks](experiments/sections.py) verify 48 discrete summation identities and test the cancellation of linear terms by a barycentre.
* The [cloud cost checks](experiments/cloud_cost.py) cover reflection pairs, changes at dyadic thresholds, the weights on pairs, margins at the tested distances and the power balances in both notes.
* The [record cost checks](experiments/record_cost.py) cover swap margins, matching bins, integer prefixes, variable trees and exponent balances.
* The [simultaneous-shift checks](experiments/joint_words.py) cover conditional fibre counts, multiscale binary codes and the score margins of the example.
* The [rounded-cut tests](experiments/rounded.py) include 74,304 second differences, 3,750 interval counts, 48 discrete tilts, 3,104 schedules and 4,752 checks of the two kinds of swap. A negative control fails 80 times when a correction term is dropped.
* The [previous upper-bound tests](experiments/torus.py) compare 3,104 schedules, 1,372 Gaussian counts and all 8,128 pairs in a toy sign code for Section 7.
* The [original schedule check](experiments/schedule.py) compares the record counts obtained by iterating the recurrences with the formulas in Section 6. The test covers 1,420 parameter values, including both ways of stopping.

These are checks of ingredients. The proof of the asymptotic estimate uses no computational assumption. In particular these scripts do not construct the full random tables at the sizes used in the theorem.

To rebuild all eight PDFs, install ReportLab 4 for Python and a TeX Live distribution with pdfLaTeX and latexmk. Run `make paper`. The [diagram](paper/figure.py) is generated locally. Compiled copies of all manuscripts are included.

## Submission

[Erdős Problem a Day](https://erdosproblemaday.com/submit) acknowledged the following partial results. The acknowledgements document entry into the review queue. They do not certify the proofs.

| Claim | Submission | Receipt |
| --- | --- | --- |
| Upper bound with random centres, replacing gy3vsq | [Text](SUBMISSION-CENTRES.md) | [fvzrwx](RECEIPT-CENTRES.md) |
| Entropy lower bound, replacing vnwpqf | [Text](SUBMISSION-ENTROPY.md) | [7eqkeg](RECEIPT-ENTROPY.md) |
| Upper bound with rounded cuts, replacing hae324 | [Text](SUBMISSION-ROUNDED.md) | [gy3vsq](RECEIPT-ROUNDED.md) |
| Improved upper bound, replacing nwx7qb | [Text](SUBMISSION-TORUS.md) | [hae324](RECEIPT-TORUS.md) |
| Improved lower bound, replacing enjbez | [Text](SUBMISSION-PAIRED.md) | [vnwpqf](RECEIPT-PAIRED.md) |
| Original lower bound via Roth's theorem | [Text](SUBMISSION-LOWER.md) | [enjbez](RECEIPT-LOWER.md) |
| Original upper bound | [Text](SUBMISSION.md) | [nwx7qb](RECEIPT.md) |

## Review and provenance

Prepared for **enriquegil50**. OpenAI Codex (GPT-6) developed the proposed proofs, wrote the papers and code, and ran the checks. Separate AI agents reviewed the drafts adversarially. This is a submission for independent review. There is no claim of human peer review or Lean verification of this proof.

The [review log](RESEARCH.md) records objections, corrections and abandoned approaches. The `notes/` directory contains earlier working drafts and the two supplementary notes on simultaneous shifts. Please use the linked papers for the current statements and proofs.
