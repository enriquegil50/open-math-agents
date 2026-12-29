# Alternating shells for four-term progression colourings

Research draft. All asymptotics below are as h (an integer) goes to infinity. Write K=2^h and use bits for logarithmic costs. The claim is that the minimum number of colours H(N) such that every nontrivial four-term arithmetic progression in [N] uses at least three colours satisfies
$$\log H(N)\ll (\log N)^{17/24}(\log\log N)^{C}$$
for an absolute C. This is an upper bound only.

## Setup

We use the digit argument of Davis (also in notes/multiscale-v1.md), the outer localization from Pokulevskii's thin-shell argument [log 32](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265), and the idea of two asymmetric records and protecting periodic parabolas from [Truth Mines](https://github.com/tomato414941/truth-mines/blob/bff69b73bd69b3b53945cbf226a183ace30a4d36/TruthMines/ProgressionColors/QuadraticScores.md). The proposed changes are the reverse localization using a tilted product measure and iteration.

Set D=2^{ceil(17h/7)}, q=6·2^K+1, N=q^D. Record digit mod 6, floor(10 digit/q), and the floors of the logs to base 5/4 of 1+digit and q−digit modulo 20. Also record total squared digit norm. At cost O(D) this reduces a failure to an integer vector progression x,y,z,w with nonzero step and equal colours on x,w and on y,z, by the elementary digit argument in v1. We index the interval from 0.

For finite integer vectors of dimension p consider two records O and I. Their obligation is that
O(x)=O(w), I(y)=I(z)
on an affine four-term progression imply step zero. At each recursive call the possible inputs have coordinate magnitudes at most 2^{2K}. All domains can just consist of reachable vertices. Every transformation to a child uses an integer matrix with entries bounded by 2p² and passes the unscaled coordinates. Our depth will be O(log h), so starting from digits the bit length increases by O(h log h)<K/2, justifying the bound. The number of input vectors in any call is < exp(K^5). Full exact identification on either one of O or I at cost O(Kp), the other empty, suffices.

## Two recursions

Split p=mn, with n≥K^{0.1}, m≥h^{10}. We only need powers of two up to D. Given two records on n entries costing o and i bits (lowercase letters here are variables), the following costs suffice on p entries. Constants are absolute. Use A large and fixed.
   
* Forward: O costs A(Kp/√n + m o), I costs A h (h+i).
* Reverse: I costs A(K p h^4 / n^{2/7} + m i), O costs A h (h+o).

Each formula uses a fresh construction. Labels from all systems below are concatenated. Each scale requires only the local information, not separate child calls.

### Spreading and scales

There are two integer linear maps M with operator norm ≤2p², the first p² times the identity, such that for every nonzero vector d in one map at least m/64 blocks satisfy
$$10^{-4}\|d\|^2/m \le \|(Md)_j/p²\|^2 \le 1024\|d\|^2/m.$$
To see this take the other map to be p² times a Haar orthogonal transformation, rounded entrywise. With positive probability no unit vectors supported on ≤m/32 blocks each have inner product above .95 in absolute value after applying the rotation to the first. Indeed 1/100 nets over the supports give at most 2^{2m}201^{p/16} pairs, and the spherical cap bound at .93 is O(√p (1−.93²)^{(p−3)/2}) per pair by integrating the density of one spherical coordinate. The rounding error after division is at most 1/p in operator norm. If both systems had fewer than m/32 blocks above the lower cutoff, a unit d and its rotation would each be within .03 of normalized projections supported on that many blocks, a contradiction. At most 4m/1024 can exceed the higher cutoff.

For each system use scalings v ↦ 2^s Mv, |s|≤10K, s integral. In the good system choose the active scale so the step g=2^s Md has in each of the moderate blocks squared length between 10000 and 10^{12} in the forward case (take 2^s p²‖d‖/√m in [10^4,2·10^4)), or at least 10^{-4} n in the reverse case (take 2^s p²‖d‖/√p in [1,2)). In the latter case ‖g‖²≤16p. The integer nonzero input step has norm between 1 and 2^{3K}, so these scales exist. The records themselves never know d.

### Family selection and the opposite record

At a fixed system and scale sample independent families. For either construction let G be the probability of goodness at any one vertex, and B an upper bound on the probability of danger there. These are uniform and we will have B/G ≤ exp(−m). Use ceil(K^8/G) families. Every vertex has a good family, and fewer than K^8 dangerous ones simultaneously, for some choice. Indeed the two failure probabilities per vertex are bounded by exp(−K^8) and (2e·exp(−m))^{K^8} by independence and the binomial tail. Union over vertices, systems, scales costs at most poly(K) exp(K^5). Take a good family by the first index rule and store its index in the active-side record (O forward, I reverse).

Each dangerous family specifies ≥m/64 deep blocks at that vertex. Across all scales, for a given system and vertex there is a list of O(h) block indices meeting the deep sets of all its dangerous families. Uniform sampling with replacement misses a test with probability at most (63/64)^{length}, and the number of tests is O(K^9). Store the list and the opposite-side child records there in the opposite parent record. All choices use fixed tie breaking. Store the active-side child records in the active record on every block. Use the same child construction for both sides on the union of reachable vertices for this block and system. In particular neither type of child record is repeated per scale. With matching parent labels, the two child equalities hold at any block selected by either endpoint on the opposite side.

In both recursions, at the active scale a collision will imply danger of the selected family at one vertex of the opposite pair. A deep block in that vertex's list must have step zero by the child construction (applied before scaling). This makes its scaled block identical at all four vertices, contradicting incompatibility of goodness at the first pair and depth at that block.

### Forward

Use scaled vectors here. In each block independently choose ceil(1000/v) uniform centres in a large cube, where v is the volume fraction of a radius √n ball and the cube contains every test ball, including radius √n+3·10^6. Goodness means nearest squared distance in (n−5000,n] on every block. Depth means nearest squared distance ≤ n−10000. Danger means depth on ≥m/64 blocks. A block fails goodness with probability ≤ exp(−1000)+1001 exp(−2500), and is deep with probability at most 1001 exp(−5000). Consequently G≥exp(−m) and B≤2^m exp(−4000m/64).

For all the selected random data we can also require the enlarged test balls contain ≤R=ceil(exp(10^8√n)) centres in their respective block families. Their expected count is at most 1001 exp(3·10^6√n). Use the binomial tail and union over blocks, vertices, systems, scales and families (at most exp(O(K^5)) tests). At each vertex and block identify the selected nearest centre among the enlarged ball's candidates. A fixed collection of K^8 independent random functions to [2R] suffices with positive probability, since each isolates the target with probability ≥1/2, and the union bound still applies. Store a successful hash index and value. Per scale the active cost is O(m√n). Matching outer records force a common family and common nearest centre in every moderate block because endpoints there are separated by at most 3·10^6. The squared distance of y to that centre equals 2/3 of the squared distance at x plus 1/3 of that at w minus 2‖g_j‖². Hence the family is dangerous at y, as required.

### Reverse

Take t=(n/h²)^{2/7}, P=t^{3/2}, λ=t^{−1/2}, δ=10^{−7}/P². Each family supplies independent uniform shifts σ∈[0,1) per coordinate. For scaled input v put u=v_i/P+σ, r={u}. Score a block by the mean S of F(r)=(r−1/2)² over its n coordinates. In each block call the following configuration regular.

1. All r are farther than η=2^{−10h} from the ends.
2. Summing over offsets c=0 and c=±2^{−l} for 0≤l≤10h, at most C₀ n h/t pairs (coordinate,offset) have r+c at distance ≤1/t from an integer. Take C₀=2000.

A single upper band [a,a+δ] of scores is chosen as follows. Under the product density exp(λF)/Z on [0,1), with Z the integral of exp(λF), each one-coordinate marginal density is bounded by 2. Thus regularity has probability ≥3/4 for large h by Markov and union bounds. Also |S−E_λ F|≤2/√n with probability ≥3/4 by Chebyshev. Cover this latter interval by ≤2/δ bands of length δ; one has probability at least δ/4 jointly with regularity. Fix such a band for all blocks. Goodness is regularity and membership in the band on every block.

Under uniform shifts, the per-block probability is at least
$$ (δ/4) Z^n \exp(−λ n(a+δ)). $$
Since log Z ≥ λ E_0 F and E_λ F − E_0 F ≤ λ by differentiating the expectation (variance ≤1), this gives −log G=O(p/t), using n=t^{7/2}h² and a≤E_λ F+2/√n. A block is deep if S≥a+2δ. Danger means at least m/64 deep blocks AND overall mean ≥a+5δ. By the exponential moment bound B≤ Z^p exp(−λp(a+5δ)). Thus
$$ B/G ≤ (4/δ)^m \exp(−4λpδ) ≤ \exp(−m) $$
for large h, since λnδ=10^{−7}h² and log(4/δ)=O(h).

Protect the periodic cuts as follows. In addition to choosing a good family, store a Hamming separation colour of all floors floor(u+c) modulo K^{20}, indexed by coordinates and offsets. Distinct arrays at Hamming distance ≤(C₀+1000) p h/t receive different colours. A greedy colouring by the volume of a ball costs O(p h²/t) bits at this scale. Matching I at y,z implies the full arrays of actual floors coincide at the active scale. Indeed at most 16p/t coordinates have |g_i|>P/t by the norm bound. Elsewhere floors can differ only at the exceptional offset pairs counted by regularity at y. Hence the arrays of residues are equal, and the maximum displacement ≤4√p/P rules out aliasing.

Thus in each coordinate the two inner points have the same integer part. Their distances to either end of this unit interval have ratio ≤2, by the dyadic offsets and regularity. For example, if 0<r_y<r_z/2, some dyadic c satisfies r_y<c≤r_z and the floors after subtracting c disagree. For distances to the right end use c in [1−r_z,1−r_y) and add it. The finite dyadic range suffices by the η bound. So both extrapolated outer points are in that closed unit interval. The periodic parabola agrees at the two ends. On every block
$$ S(x)=2 S(y)−S(z)+ 2\|g_j\|²/(nP²) ≥ a−δ+2\|g_j\|²/(nP²). $$
In particular ≥m/64 blocks gain at least 2000δ in the last term. Thus x has ≥m/64 deep blocks and overall mean ≥a+5δ, so it is dangerous. The cost of this local part over scales is O(Kp h²/t) = O(Kp h^4/n^{2/7}). This proves the claimed recursions.

## A schedule and cost audit

Use forward first with n=K², m=D/K². At the next child dimension K² the multiplicities of O and I, ignoring factors A and h, are D/K² and 1. Now alternate reverse and forward. Define
$$ a_j=\lceil 100 (3/2)^j \log_2 h\rceil,\quad b_j=\lceil 4 a_j/5\rceil,\quad b_{−1}=a_{−1}=0. $$
In cycle j reverse with m=2^{a_j−a_{j−1}}. Stop with full O and empty I on the new child if a_j≥1.02h. Otherwise use forward with m=2^{b_j−b_{j−1}}. Stop with full I and empty O there if b_j≥.61h. At most O(log h) cycles are needed. As long as b_{j−1}<.61h we have a_j≤1.15h for large h, so after reverse the residual dimension 2^{2h−a_j−b_{j−1}} exceeds K^{.1}. After any performed forward it is 2^{2h−a_j−b_j}≥K^{.1}. All splitting factors exceed h^{10} for sufficiently large h.

The direct forward payment at the root is O(D). At a later node after cumulative exponents a,b the dimension is p=K² 2^{−a−b}, the multiplicities are (D/K²)2^b for O and 2^a for I, each up to a common overhead ≤(C h)^{2j+4} in cycle j. The lists use the opposite multiplicity. Their indices contribute at most O(h² log h)(Ch)^{O(log h)}(2K^{3/7+.61}+K^{1.15})=o(D) across nodes. Before overhead and fixed powers of h, the ratios to D of direct reverse and forward payments are bounded respectively by
$$ 2^{(2a_j−5b_{j−1})/7},\qquad 2^{(b_j−a_j)/2}. $$
For j=0 the first ratio is at most h^{30}; for j≥1 its exponent is ≤−.08a_j. The second exponent is ≤−.09a_j. Thus the sum, including factors h^4 (C h)^{2j+4}, is polynomial in h because a_j grows at least as 100(3/2)^j log₂ h. Full O at a leaf has ratio at most 2^{h−a_j} and full I has ratio at most 2^{4h/7−b_j}, both exponentially small even after overhead. Total cost is O(D h^C) for a fixed C. Since log N is comparable to D K, restricting from the next h proves the claim at arbitrary sufficiently large N.
