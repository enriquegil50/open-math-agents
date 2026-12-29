# More centres in a family for the inner step

Draft replacing the inner step of [Alternating shells](../paper/alternating-shells.tex). Notation, outer step, digit reduction, spreading lemma, scales and list construction as there. This is a candidate for
$$\log h(N)\ll (\log N)^{7/10}(\log\log N)^{9/2}.$$

Let $K=2^s$, $p=mn\le K^3$, $m\ge s^2$, $n\ge K^{1/10}$. As in Section 3, at the relevant scale the scaled step $g$ satisfies $\|g\|^2\le16p$, with at least $m/64$ blocks having $\|g_j\|^2\ge10^{-4} n$. We claim an inner step with costs $A s(s+u)$ in O and $A(Kp s^{8/3}/n^{1/3}+mv)$ in I, for child costs $u,v$.

Set $t=(n/s^2)^{1/3},\ P=t^{3/2},\ \delta=10^{-7}/P^2$. A centre is a uniform $\sigma\in[0,1)^p$. Use the unit-periodic $F(r)=(\{r\}-1/2)^2$ to define block scores
$$S_j(v)=\frac{1}{n}\sum_{i\text{ in block }j} F(v_i/P+\sigma_i).$$
For each block use the two regularity conditions of Section 5 with $\eta=2^{-10s}$ and threshold $1/t$ for the offset pairs. Use the auxiliary marginal $e^F/Z$ (parameter equal to one). Its density is at most 2, so the band argument of that section gives a common $[a,a+\delta]$ with tilted probability at least $\delta/4$ of regularity and membership, per block. A centre is good at $v$ when all blocks are regular and in this band. Under uniform shifts the probability $G_0$ is independent of the vertex, with
$$G_0\ge(\delta/4)^m Z^p e^{-p(a+\delta)}.$$
A centre is dangerous at $v$ if at least $m/64$ blocks are deep, meaning $S_j(v)\ge a+2\delta$, and the overall mean is at least $a+5\delta$. By exponential Markov its probability is at most $B_0=Z^p e^{-p(a+5\delta)}$. Hence $B_0/G_0\le e^{-4m}$ for large $s$ by $n\delta=10^{-7}s^2$.

In one family take $\lceil1/G_0\rceil$ independent centres. A family is good at $v$ if some centre is good there, of probability $G\ge1-1/e$. We need every dangerous *centre*, not just one per family. Take $\lceil K^8/G\rceil$ independent families, for each scale and system. As before all vertices have some good centre with high probability. The total number of dangerous centres per fixed vertex, system and scale is binomial of mean at most $O(K^8 B_0/G_0)$, so fewer than $K^8$ suffice simultaneously with high probability by the same tail bound. Each such centre defines its own deep set. Across $O(K)$ scales, the same $O(s)$-length list hits all deep sets for the system. Store this list and opposite child records in O.

At each vertex $v$, per system and scale, consider all centre IDs over all those families with overall mean at least $a-4/P$. The expected number is
$$O(K^8/G_0) Z^p e^{-p(a-4/P)} \le O(K^8) (4/\delta)^m e^{p\delta+4p/P} \le \exp(Cp/P)$$
as $\log(4/\delta)=O(s)$ and $p/P=ms\sqrt n$. The binomial tail ensures a bound $R=\lceil e^{2Cp/P}\rceil$ simultaneously by union over the $O(K)\exp(K^5)$ tests. Fix good data. Choose a good centre per input by first ID. Using $K^8$ random functions of all centre IDs into $[2R]$, each vertex has a function isolating the chosen ID within the above candidate list, simultaneously for some choice. Store the hash index and value in I. The periodic $F$ is 1-Lipschitz. Thus at the relevant scale, if $y,z$ have matching I, the selected ID at $z$ is among the candidates at $y$, since their overall scores for that ID differ by at most $\|g\|/(\sqrt p P)\le4/P$. So the selected centres coincide.

Store also the Hamming colour from Section 5 for the chosen centre per vertex. Equal I now ensures the exact extrapolation identities, unchanged from that section since $P^2=t^3$. The chosen centre is dangerous at $x$. At any deep block hit by its stored list the two child equalities in the common unscaled system force step zero, contradicting depth at $x$ and goodness at $y$. This proves the inner rule, since $O(p/P+s)$ bits for the centre and $O(ps^2/t)$ for the guard per scale fit the claimed budget.

## Schedule

Use $\ell=\lceil\log_2 s\rceil,\ L=2^\ell,\ D=2^{\lceil7s/3+15\ell\rceil}$. Apply the outer rule first with $n=K^2$. As in Section 6 set
$$ a_j=\min(\lceil1.02s\rceil,\lceil30(7/5)^j\ell\rceil),\qquad b_j=\lceil4a_j/5\rceil.$$
Use the same splits, with the full-O stopping test $a_j\ge1.02s$ and full-I test $b_j\ge.70s$. Child dimensions are at least $K^{.1}$ since after an outer step $a+b\le1.836s+1$ and after an inner step $a+b\le1.72s+1$. A truncated last inner split follows $a_{j-1}<.875s$. Thus the minimum split exponent is $\ge2\ell$ for large s.

The same multiplicities give direct inner and outer costs relative to $D$, up to constants to the power $j+1$, at most
$$ L^{j+1+8/3-15}2^{(a_j-2b_{j-1})/3},\qquad L^{j+1}2^{(b_j-a_j)/2}.$$
At $j=0$ the first exponent of $L$, including the exponential, is at most $-4/3$. For $j\ge1$ it is at most $j-34/3-2(7/5)^{j-1}$ up to a constant multiplier. For the second it is at most $j+1-3(7/5)^j$ up to a constant. These are negative with exponentially growing magnitude. The list indices are negligible as in the original, with $\max b\le.816s+1$, and the leaf ratios have main factors $2^{s-a_j}$ and $2^{2s/3-b_j}$. Thus the total cost is $O(D)$. With $\log N_s\asymp K D$, we have $D\asymp(K D)^{7/10} L^{9/2}$. The same restriction argument applies.
