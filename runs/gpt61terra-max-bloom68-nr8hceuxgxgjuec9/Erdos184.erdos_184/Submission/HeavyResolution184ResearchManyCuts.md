# Many-cut signed comparison and grouped global refactorization

## Scope and results

This note proves an exact fractional comparison across **many complete
cuts**, with no lower bound or fixed negative gap in the signed dual. Its
probabilistic hypothesis depends on a **constant** tail probability, not on
the number of part pairs; the key is an elementary fourth-moment bound for
quadratic Rademacher polynomials. It also gives a separate, unrestricted
integral refactorization for a class of hosts whose original parts can be
grouped into a bounded number of large equipartite blocks. Neither theorem
solves the universal small-threshold problem.

All graphs are finite and simple, every cycle is **simple**, and
`D_v=d_G(v)` is always the degree in the original host `G`. There is no
claim of literature priority. The colored-detachment theorem used in the
integral part is explicitly identified below; finite tests do not replace
that input. `Submission/Spec.lean` was not altered. The accompanying
optimizer-free verifier is `HeavyResolution184ResearchManyCutsVerify.py`.

Let `V(G)=U_1 disjoint-union ... disjoint-union U_r`, with `r>=2` and
nonempty parts, and suppose **every** edge between distinct parts is in
`G`; edges inside a part are arbitrary. Put
\[
 s_i=|U_i|,\quad n=\sum_i s_i,\quad m=\binom r2,\quad
 F=\bigcup_{i<j}E_G(U_i,U_j).
\]
Fix `theta>0`, and let
\[
 L=\max\{4,\lceil\theta(n-1)\rceil\},\qquad h=n-L.           \tag{1}
\]
Independently choose uniform signs `xi_i in {-1,+1}` and set
\[
 S=\sum_i s_i\xi_i,\qquad \delta=\Pr(|S|>h).                \tag{2}
\]

Put
\[
 \eta=\frac{2\sqrt3-3}{15}>\frac1{33}.                      \tag{2a}
\]
**Many-cut theorem.** If `delta<eta` (in particular, if `delta<=1/33`),
then the entire cross-edge graph `F` has an **exact fractional partition
into actual cycles of original mass at least `theta`**. In particular, for
every signed `y` satisfying
`y(C)<=0` for all original-`theta`-heavy cycles,
\[
 \boxed{\quad\sum_{e\in F}y_e\le0.\quad}                     \tag{3}
\]
No upper or lower bound on the entries is needed for (3). With the actual
LP dual's `y_e<=1`, it follows that
\[
 \boxed{\quad p_\theta(G)\le\sum_i |E(G[U_i])|.\quad}       \tag{4}
\]
The fractional packing itself also proves (4); (3) shows the exact
cancellation of arbitrarily weak negative credits.

For a convenient size-only condition, set `Q=sum_i s_i^2`. Hoeffding's
inequality gives the sufficient hypothesis
\[
 h\ge0,\qquad h^2>2Q\log(30+20\sqrt3).                       \tag{5}
\]
The simpler, slightly stronger `h^2>2Q log 66` also suffices. In
particular it suffices that `s_max < h^2/[2n log(30+20 sqrt(3))]`.
The exact condition (2) can be substantially better than this estimate.

The theorem is for a complete multipartite **cross subgraph**, not for an
arbitrary graph with approximately complete cuts. It gives exact
fractional coverage of that cross subgraph, but is not by itself an
integral rounding theorem. Section 3 gives a complementary integral result
under a different bounded-group hypothesis.

## 1. A constant-probability balancing lemma

For `i<j` write `chi_ij(xi)=xi_i xi_j` and let
`chi(xi) in R^m` have these coordinates. A distribution on signs has
pairwise separation probability `1/2` exactly when `E chi=0`. We prove:

**Lemma 1.1.** Let `A` be an event under the uniform sign distribution.
If `Pr(A)>1-eta`, there is a probability distribution supported on `A`
with `E chi=0`. It may be chosen rational and supported on at most `m+1`
sign vectors. Symmetrizing it under global sign reversal also makes every
individual sign unbiased, without changing the induced cuts or the pair
correlations.

**Proof.** First consider a nonzero quadratic polynomial
\[
 Z(\xi)=\sum_{i<j}a_{ij}\xi_i\xi_j,\qquad
 \sigma^2=\sum_{i<j}a_{ij}^2>0.
\]
Orthogonality of distinct pair characters gives `E Z=0` and
`E Z^2=sigma^2`. We need only the elementary bound
\[
 E Z^4\le15\sigma^4.                                          \tag{6}
\]
For completeness, extend `a_ij` symmetrically with zero diagonal and put
`R_i=sum_k a_ik^2`. Expanding `Z^2` in the orthogonal sign characters gives
\[
 \begin{aligned}
 E Z^4={}&\sigma^4
 +4\sum_{i<j}\Bigl(\sum_k a_{ik}a_{jk}\Bigr)^2\\
 &+4\sum_{i<j<k<\ell}
  (a_{ij}a_{k\ell}+a_{ik}a_{j\ell}+a_{i\ell}a_{jk})^2.
 \end{aligned}                                                \tag{7}
\]
The first sum is at most `sum_{i<j} R_i R_j<=2 sigma^4`, since
`sum_i R_i=2 sigma^2`. By Cauchy's inequality, the last sum is at most
three times the sum of `a_e^2 a_f^2` over disjoint unordered edge pairs,
which is at most `3 sigma^4/2`. Equation (6) follows.

We use a one-sided fourth-moment inequality. Write
`Z_+=max(Z,0)`, `Z_-=max(-Z,0)`,
\[
 p=\Pr(Z<0),\quad \mu=EZ_+=EZ_-,\quad
 U=EZ_+^2,\quad V=EZ_-^2,\quad
 K_\pm=EZ_\pm^4.
\]
Since `EZ=0` and `sigma>0`, both `U` and `V` are positive. Hölder and
Cauchy give
\[
 U^3\le\mu^2K_+,\qquad \mu^2\le pV,\qquad V^2\le pK_-.
\]
With `t=V/sigma^2 in (0,1)` this yields
\[
 \begin{aligned}
 p\,EZ^4&\ge\frac{U^3}{V}+V^2
 =\sigma^4\left(\frac1t-3+3t\right)\\
 &\ge(2\sqrt3-3)\sigma^4.
 \end{aligned}
\]
Using (6),
\[
 \boxed{\Pr(Z<0)\ge\eta=\frac{2\sqrt3-3}{15}>\frac1{33}.} \tag{8}
\]
This strictly improves the elementary `1/60` estimate obtained by applying
Hölder to `E|Z|` without separating the positive and negative moments.

Suppose, for a contradiction, that the origin is not in the convex hull of
`{chi(xi): xi in A}`. Since this is a finite, nonempty set, strict
separation gives a nonzero `a in R^m` with `a.chi(xi)>0` for **every**
`xi in A`. The corresponding nonzero `Z` has `Pr(Z<0)<=Pr(A^c)<eta`,
contradicting (8). Thus the origin is in the convex hull. Carathéodory's
theorem gives at most `m+1` support points. Because all points have integer
coordinates, a rational basic feasible convex combination exists as well;
equivalently choose an affinely independent supporting subfamily and solve
its rational linear system. This proves the lemma. ∎

The constant in (8) is best possible if one uses **only** zero mean and
the fourth-moment bound 15: put `r=(1+sqrt(3))/2` and let an arbitrary
random variable take values `-r`, `1`, and `0` with probabilities
`eta`, `r eta`, and `1-(1+r)eta`, respectively. It has mean zero,
`EZ^4=15(EZ^2)^2`, and negative probability `eta`. This does **not**
show sharpness for quadratic sign polynomials. In that narrower class,
`Z=-(xi_1+xi_2)(xi_3+xi_4)` has negative probability `1/8`, so no
universal lower bound larger than `1/8` is possible. The number of pair
characters appears nowhere in the proven tail assumption; the bound is
stronger than requiring the bad-event probability to be `O(1/m)`.

## 2. Proof of the many-cut theorem

Take `A={|S|<=h}` in Lemma 1.1. The resulting distribution `mu` has
`Pr_mu(xi_i != xi_j)=1/2` for every distinct `i,j`, and is supported on
cuts for which
\[
 2t=n-|S|\ge L\ge4,                                           \tag{9}
\]
where `t` is the smaller side's number of vertices. Both sides are unions
of whole original parts, so all edges across such a cut are in `F`.
Write their sizes as `t<=q`.

The cut `K_{t,q}` has an explicit exact fractional partition into
alternating `2t`-cycles. Index its sides `A_0,...,A_{t-1}` and
`B_0,...,B_{q-1}`, cyclically modulo their sizes, and take the `tq` cycle
occurrences
\[
 (A_i,B_j,A_{i+1},B_{j+1},\ldots,A_{i+t-1},B_{j+t-1}),
 \qquad 0\le i<t,\quad0\le j<q.                            \tag{10}
\]
Because `2<=t<=q`, these are actual simple cycles. Every edge of the cut
occurs exactly `2t` times: for either of its two incident positions in
(10), each of the `t` offsets determines one pair `(i,j)`. Give each
occurrence coefficient `1/(2t)`. Every cut edge then has load 1.

The original host has `D_v<=n-1`, so every cycle in (10) has
\[
 W_G(C)\ge\frac{2t}{n-1}\ge\frac{L}{n-1}\ge\theta.       \tag{11}
\]
Mix the cut partitions with coefficient `2 mu(cut)`. An edge between
`U_i,U_j` belongs to its cut with probability exactly `1/2`, and hence
receives load exactly 1. An edge inside an original part is never used.
This proves the packing and (3)--(4), including arbitrary inside edges in
`G`. The proof also works when `L` is odd; `2t` is even and (9) is an
inequality, not a parity assumption. ∎

**Explicit correction under a stronger hypothesis.** The separating
argument above is existential, though it produces a finite rational LP
certificate. When `m delta<=1/4`, one can write the correcting weights
directly. Let expectations below be under the full uniform sign law, and
set
\[
 v=E[1_A\chi],\quad M=E[1_A\chi\chi^{\mathsf T}],\quad
 z=M^{-1}v,\quad w(\xi)=1-z^{\mathsf T}\chi(\xi).           \tag{12}
\]
The full pair characters are orthonormal, so
`M=I-E[1_{A^c} chi chi^T]`. Consequently
\[
 \|v\|_2\le\sqrt m\,\delta,\quad
 \|I-M\|_{op}\le m\delta,\quad
 |z^{\mathsf T}\chi|\le\frac{m\delta}{1-m\delta}\le\frac13.
\]
Thus `w>=2/3` on `A`. Normalizing `1_A w` gives a probability distribution,
and `E[1_A w chi]=v-Mz=0`. The direct formula is useful for computation,
but its `O(1/m)` hypothesis is **not** needed in Lemma 1.1.

**Limitation of this cut method.** For any distribution with all pair
correlations zero, `E S^2=Q`. Therefore support on `|S|<=h` is impossible
when `h^2<Q`. This is a limitation of representing the comparison as a
pairwise-balanced mixture of long bipartite cuts, not a counterexample to
heavy packing. In fact equal-sized parts have an exact Hamilton comparison
at threshold 1, as shown next.

## 3. Equipartite Hamilton switches and bounded groups

We use a standard external colored-detachment theorem of Bahmanian and
Rodger, *Multiply Balanced Edge Colorings of Multigraphs*, Theorem 2:
`/corpus/src/1710.03836/Multiply_Balanced_Edge_Colorings_of_Multigraphs.tex`,
lines 75--89. In the loopless case used here, a vertex with `q` clones can
be detached so total multiplicities and individual color degrees are
rounded to floor/ceiling averages; a color whose support is connected stays
connected on its **edge support** when all color-degree/clone ratios are
even integers. The exact statement and its use for arbitrary whole-block
patterns are also recorded in `HeavyResolution184ResearchTripartite.md`,
§2. We additionally use the classical Walecki Hamilton decompositions of
complete graphs and of `K_{2k}` minus a perfect matching.

### 3.1. Equal original parts

Let `F=K_{q,...,q}` have `r>=2` parts, each of size `q`, so `n=rq` and
`D=(r-1)q`. Suppose `n>=3`, excluding only `K_{1,1}`. In any host on the
same vertices containing all its cross edges, `F` has an exact fractional
partition into Hamilton cycles of original mass greater than 1. Moreover,
`F` has an unrestricted Hamilton-cycle packing leaving no cross edge if
`D` is even, and leaving a perfect matching of `n/2` cross edges if `D`
is odd. Thus for the exact equipartite host, parity shows
\[
 p^{\rm int}_1(F)=\begin{cases}0,&D\text{ even},\\
                               n/2,&D\text{ odd}.
                 \end{cases}                                  \tag{13}
\]
The fractional statement is immediate: a Hamilton cycle exists by
alternating through the `r` parts in each of the `q` layers. The full
part-permutation and within-part-permutation group is edge-transitive, so
the Hamilton-cycle orbit, scaled by `D/2`, loads every edge exactly once.
Every orbit cycle spans the host and has mass at least `n/(n-1)>1`.

For completeness, the integral assertion follows from the stated
detachment theorem and Walecki as follows. Amalgamate each part to one
vertex; the multigraph is `q^2 K_r`. A selected color will have degree
`2q` at each amalgamated vertex and connected support. After simultaneous
detachment, (A5) makes the uncolored graph the simple equipartite graph,
(A2) makes the selected color 2-regular on all clones, and (A7) makes it
connected. It is therefore one Hamilton cycle.

* If `r` is odd, Walecki decomposes `K_r` into Hamilton cycles. For each
  such cycle take `q` distinct colors, each containing `q` parallel copies
  of each of its edges. Their aggregate is `q^2 K_r`.
* If `r>=4` is even, first choose a perfect matching `M`. Walecki gives a
  Hamilton decomposition `H^-` of `K_r-M`. There is also a Hamilton
  decomposition `H^2` of `2K_r`: delete the extra vertex from Walecki's
  Hamilton cycles of `K_{r+1}` to obtain Hamilton paths whose endpoint
  pairs form a perfect matching; relabel it to `M` and close each path by
  its matching edge. These cycles cover `K_r+M`; add `H^-` to cover `2K_r`.
  For even `q`, take `q/2` copies of each pattern `qH` for `H in H^2`.
  For odd `q`, take `(q-1)/2` copies of each `qH`, plus one `qH` for each
  `H in H^-`. The residual amalgamated color is `qM`; its clone degree is
  exactly 1, so it becomes a perfect matching.
* For `r=2`, use `floor(q/2)` colors with `2q` parallel edges each, and
  the residual `q` parallel edges if `q` is odd. The same detachment
  applies; `q>=2` when a Hamilton color is selected. The exceptional
  `q=1` is just one residual edge.

Every pattern fits its block-pair capacity, and all colors are detached
simultaneously. This proves the integral assertion without selecting from
the fractional orbit. In the odd-degree exact host, every vertex has odd
residual degree after any cycle packing, giving the matching lower bound
in (13). ∎

### 3.2. A bounded-number-of-large-groups theorem

Partition the indices of the original parts into `k` nonempty groups
`I_1,...,I_k`. Suppose that within each group all original parts have the
same size; different groups may have different sizes. Write
\[
 X_j=\bigcup_{i\in I_j}U_i,\qquad N_j=|X_j|,\qquad
 N_j\ge\theta(n-1)+2\quad(1\le j\le k).                     \tag{14}
\]
Then, with original host degrees and **arbitrary** edges inside the
individual `U_i`,
\[
 \boxed{\quad p_\theta(G)\le |E(G)\setminus E(F)|,\qquad
 p^{\rm int}_\theta(G)\le |E(G)\setminus E(F)|+(k-1/2)n.\quad}
                                                                    \tag{15}
\]
There is no evenness assumption. When `k=O_theta(1)` this is a linear
unrestricted integral remainder on top of the ignored inside edges. The
construction is independent of any previously given fractional support.

**Proof.** Within each `X_j`, the cross edges form a complete equipartite
graph. If there is only one original part there are no such edges. Otherwise
its order is at least 3 by (14), so §3.1 supplies an exact fractional
Hamilton partition and an integral Hamilton packing leaving at most `N_j/2`
edges. Each cycle has original mass at least `N_j/(n-1)>=theta`.

Between different groups `X_i,X_j` all edges are present. The fractional
partition (10), with the smaller side size `min(N_i,N_j)`, is original-
`theta`-heavy by (14). For the integral version, delete at most one vertex
from each side to leave even sizes `p<=q`. The deleted edges number at most
`N_i+N_j`, and the retained complete bipartite graph is partitioned into
`q/2` cycles
\[
 (A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{p-1},B_{2j+p-1}),
 \qquad 0\le j<q/2,                                         \tag{16}
\]
with `B` indices modulo `q`. Each cycle is simple and has length `2p`.
For every `A_i`, its neighbors in the cycles range over both parity classes
of `B` exactly once: for `i>0` they have consecutive offsets, while for
`i=0` the offsets are `0,p-1`, of opposite parity because `p` is even.
Thus the cycles are edge-disjoint and cover the retained bipartite graph.
Here `p>=min(N_i,N_j)-1`, so (14) makes every such cycle original-heavy.

The within-group and between-group edge sets are disjoint. Summing their
losses gives
\[
 \sum_j N_j/2+\sum_{i<j}(N_i+N_j)
 =(k-1/2)n,
\]
proving (15). ∎

Neither (14) nor the equipartite grouping is automatic. In particular,
(15) does not assert a linear rounding of an arbitrary fractional solution,
or does it handle arbitrary overlapping cells by simply summing many
`O(n)` losses.

## 4. Exact finite instances and reproducibility


The improvement from `1/60` to `eta` is used by an explicit instance.
Take ten parts of size 2, so `n=20`, and `theta=8/19`. Then `L=8`,
`h=12`, and exactly 22 of the 1,024 uniform sign vectors are bad:
\[
 \frac1{60}<\delta=\frac{11}{512}<\frac1{33}<\eta.
\]
For an independent exact certificate, choose uniformly a cut whose smaller
side contains 3 parts with probability `1/2`, or one whose smaller side
contains 4 parts with probability `1/2`. A fixed pair of distinct parts is
separated with respective probabilities `7/15` and `8/15`, so the mixture
separates it with probability `1/2`. For every such cut the smaller side
has 6 or 8 vertices; the cycles (10) therefore have length at least 12
and original mass at least `12/19>theta`, regardless of inside edges.
Mixing these partitions with twice the cut probabilities gives load exactly
1 on each of the 180 cross edges and zero on the inside edges. The verifier
materializes all 30,240 actual cycle occurrences and checks every load by
integer arithmetic, including a concrete host with arbitrary inside edges.
This example crosses the **old sufficient-hypothesis** boundary; it does
not assert that the old conclusion fails or that the cut-packing result is
sharp.

Consider the genuinely unequal parts `[4]^6 [2]^5`: `r=11`, `n=34`.
At `theta=4/17`, (1) gives `L=8,h=26`. The only bad signs are the two
constant signs and the ten signs obtained from them by flipping one of
the five size-2 parts. Therefore
\[
 \delta=3/512<1/60,\qquad m\delta=165/512>1/4.
\]
The constant-probability theorem applies even though the simple
`m delta<=1/4` sufficient bound does not. The verifier independently solves
the three-orbit version of (12), obtaining
\[
 z_{LL}=-761/107399,\quad z_{LS}=-510/107399,\quad
 z_{SS}=-259/107399.
\]
Here the actual correction weights are positive, and the code checks every
pair correlation exactly. It then materializes **265,920 actual cycle
occurrences** across all good cuts up to global sign, verifies exact load 1
on all 520 cross edges using integer arithmetic, and checks the weights in
a concrete arbitrary-inside host as well as the complete-host lower bound.
This example is not a counterexample: the exact cross graph is even.
Indeed the two equal-size groups have orders 24 and 10 and satisfy (14);
their internal degrees and both group orders are even, so the §3.2
refactorization in fact covers all 520 cross edges integrally by
original-`4/17`-heavy cycles.

A second unequal example `[4]^7 [2]^7`, with `n=42`, `theta=1/6`, has
`delta=1/1024` and `m delta=91/1024<1/4`. The verifier checks every pair
marginal in the explicit inverse correction and materializes actual cycles
on three cuts. It also checks the fourth-moment/tail estimates on 60,304
exhaustive or seeded quadratic polynomials; 380 equipartite detachment
inputs; 120 literal even complete-bipartite decompositions; 11 small
actual equipartite Hamilton packings; and a full 8-cycle partition of the
even graph `K_{2,2,2,4,4}`, with original weights checked. These are finite
checks, not a proof of the general detachment theorem.

From `/workspace/leanproject` run:

```text
python3 -B Submission/HeavyResolution184ResearchManyCutsVerify.py
sha256sum Submission/Spec.lean
```

The unresolved questions are unchanged: there is no proof here that
`p_c(G)=O(n)` for all even graphs at any fixed small `c>0`, no unrestricted
superlinear small-`c` deficit, and no general additive-`O(n)` rounding
for arbitrary fractional heavy-cycle packings. The exact unrestricted
quadratic deficit at `c>=1`, the weak-credit localization, the other
special classes, and the recorded specification hash are in
`HeavyResolution184Research.md` and its companion notes.
