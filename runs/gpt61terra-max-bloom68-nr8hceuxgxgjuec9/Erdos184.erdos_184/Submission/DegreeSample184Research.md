# Degree-scaled edge sampling for hereditary reservoirs

## Status and main conclusions

This note **does not prove or disprove Erdős 184**.  Its results are paper
proofs, not Lean formalizations, and do not change `Submission/Spec.lean`.
The sampled-reservoir lemma is valid, with explicit constants and a stronger
probability estimate than merely positive probability.  There is also a
local-lemma strengthening which, under an explicit expansion hypothesis,
preserves *all* cuts without any alteration.  Neither result supplies the
missing universal edge-disjoint path routing.

All graphs are finite and simple.  Let `n=|V(G)|`, let `d=Delta(G)>=2`,
and retain each edge independently with probability `q=d^(-delta)`, where
`0<delta<1` is fixed.  The sampling results also hold for nonempty graphs
if the integer `d` is only an upper bound on maximum degree; the empty graph
is trivial.  Expansion is used only for `n>=2`.  The main facts are:

* For any `0<epsilon<delta`, let `K=8/(delta-epsilon)`.  With probability at
  least `1-2 d^(-12)`, at most `n/d^2` sampled edges can be removed so that
  every `s`-vertex induced subgraph has at most `K s^(2-epsilon)` edges.
  In particular the requested choice `epsilon=delta/2`, `K=16/delta` works.
  The expected number removed is at most `2n/d^14`.
* On that high-probability event, this alteration certifies that **every
  subgraph of the original, unaltered sample** has a cycle/edge partition of
  at most `B_delta n` pieces.  The original sample can therefore be kept
  intact for routing: exceptional edges can be made singletons only if they
  remain at the eventual decomposition stage.  A stronger support-size bound holds for
  every subgraph of the *altered* sample.  The distinction matters.
* If `h(G)>=64 d^delta ln d`, the **same sample**, with positive probability
  at least `exp(-8n/d^5)`, is already locally sparse, has sampled degree at
  most `2qd`, and preserves every cut between `q/2` and `2q` times its
  original size.  This follows from the asymmetric Lovasz local lemma, not
  from an unjustified intersection of two positive-probability events.
* There are explicit obstructions to routing a prescribed load-one family
  of actual edge-disjoint paths from `G-R_0` through the sample `R_0` or any
  altered subgraph of it.  One has a growing cut expansion and superlinearly
  many original cross edges; a second is a Hamming product where almost all
  source paths survive but the sample has too few edges even for long
  connectors.  Both original graph families are linearly decomposable by
  other methods.  Thus they refute particular routing shortcuts, not the
  conjecture.

Merely saying that an all-empty sample occurs with positive probability
would be vacuous: `(1-q)^|E(G)|>0`.  The estimates, retained-degree/cut
properties, and routing analysis below are the substantive content.  For the
universal alteration, "with high probability" means as `d -> infinity`,
uniformly in `n` and `G`; for fixed `d`, (1.4) is a numerical probability
bound, not a claim that the failure probability tends to zero as `n` grows.

Write `tau(H)` for the least number of simple cycles and singleton edges in
an edge partition of `H`.  The only external partition theorem used in the
main lemma is the proved Conlon--Fox--Sudakov (CFS) local-sparsity corollary:
for fixed `0<epsilon<1` and `K>=1`, there is `B=B(epsilon,K)` such that a
finite simple graph in which every `s`-vertex induced subgraph has at most
`K s^(2-epsilon)` edges satisfies `tau(H)<=B|V(H)|`.  See *Cycle packing*,
`/corpus/src/1310.0632/1310.0632.tex:212-234`.  An edge subgraph of a
locally sparse graph is locally sparse, but `tau` itself is **not** assumed
monotone under edge deletion.

## 1. Universal degree-sampling alteration

Fix `0<epsilon<delta`, put

\[
 \gamma=\delta-\epsilon,\quad K=8/\gamma,\quad p=2-\epsilon,
 \quad q=d^{-\delta}.                                            \tag{1.1}
\]

Let `R_0` be the sampled graph.  A nonempty set `S` is **bad** if
`G[S]` is connected and

\[
 e_{R_0}(S)>K|S|^p.
\]

Let `Z` be the union of all bad sets, and define

\[
 D=E(R_0[Z]),\qquad R=R_0-D.                                   \tag{1.2}
\]

Thus an edge is removed only if **both** endpoints are exceptional.  One can
remove even fewer edges by taking the union of the sampled internal edge sets
of the bad sets themselves.  The user's more drastic rule, removing *all*
sampled edges incident to `Z`, also works, with the slightly weaker numerical
bound recorded below.

**Theorem 1.** For every such `G` and `d`, deterministically after (1.2),

\[
 e_R(U)\le K|U|^p\quad\text{for all }U\subseteq V(G).            \tag{1.3}
\]

Moreover

\[
 \begin{aligned}
 \Pr(v\in Z)&<4d^{-15}\quad(v\in V),\\
 \mathbb E|Z|&<4n d^{-15},\\
 \mathbb E|D|&<2n d^{-14},\\
 \Pr(|D|>n/d^2)&<2d^{-12}.                                    \tag{1.4}
 \end{aligned}
\]

For the incident-edge deletion `D_inc`, instead
`E|D_inc|<4n d^(-14)` and `Pr(|D_inc|>n/d^2)<4d^(-12)`.
For `d<=2K` there are no bad sets at all, deterministically.  All constants
are independent of `n` and the graph.  The definition of `Z` permits finite
but potentially exponential enumeration; no efficient algorithm for the
alteration, the LLL outcome, or the CFS partitions is claimed here.

### Proof: rooted connected sets

For a vertex `v`, the number of connected `s`-sets of `G` containing `v`
is at most `(ed)^(s-1)`.  Here is a precise count.  Fix an ordering of the
at most `d` neighbors of each vertex, and assign each connected set its
canonical rooted breadth-first spanning tree.  Encoding a child by its
neighbor slot embeds that tree in the infinite rooted `d`-slot tree.  The
encoding determines the original vertex set, so it is injective.  The number
of rooted `d`-slot trees with `s` vertices is

\[
 \frac1s\binom{ds}{s-1}.                                       \tag{1.5}
\]

For example, this is the coefficient from `T=z(1+T)^d`, by Lagrange
inversion; equivalently it is the standard cycle-lemma count of the `s`
blocks of child-slot bits.  If `k=s-1>=2`,

\[
 \frac1{k+1}\binom{d(k+1)}k
 \le (ed)^k\frac{(1+1/k)^k}{k+1}\le(ed)^k.
\]

The cases `k=0,1` are immediate.  The count refers to connected sets in the
**original** graph, not just to sampled components.

### Proof: tail and exceptional vertices

For fixed `S`, write `s=|S|` and `m=e_G(S)`.  We use the integer `m`, with

\[
 m\le \frac{s\min(s,d)}2.
\]

Let `k=floor(K s^p)+1`.  If `k>m`, badness is impossible.  Otherwise a
union bound over sampled `k`-edge subsets gives

\[
 \Pr(S\text{ bad})\le\binom mkq^k
 \le\left(\frac{e m q}{k}\right)^k
 \le\left(\frac e{2K}d^{-\gamma}\right)^k
 \le d^{-8s}.                                                   \tag{1.6}
\]

For the third inequality use

\[
 \frac{\min(s,d)}{s^{1-\epsilon}}\le d^\epsilon:
\]

if `s<=d` the left side is `s^epsilon`, and if `s>=d` it is at most
`d^epsilon`.  For the final inequality, `e/(2K)<1`,
`k>=K s^p>=Ks`, and `K gamma=8`.  This also handles nonintegral thresholds
without writing a binomial coefficient with a nonintegral lower argument.

Using (1.5), for each vertex

\[
 \Pr(v\in Z)
 \le\sum_{s\ge2}(ed)^{s-1}d^{-8s}
 =\frac{e d^{-15}}{1-e d^{-7}}<4d^{-15},                        \tag{1.7}
\]

because `d>=2` and `e<3`.  Since `D` is internal to `Z`,
`|D|<=d|Z|/2`; the incident-edge rule has `|D_inc|<=d|Z|`.  Expectations
and Markov's inequality give (1.4) and its incident-edge variant.  We did
**not** multiply the exceptional-vertex probability by `qd`: badness and
sampled degree are correlated.  For a tiny exact illustration see Section 6.

Finally, a connected `S` bad in `R` would also have been bad in `R_0`, so
`S subseteq Z` and all of `R_0[S]` was removed, a contradiction.  For an
arbitrary `U`, let `C_i` be the connected components of **`G[U]`**.  There
are no original, hence no sampled, edges between them.  Since `p>1`,

\[
 e_R(U)=\sum_i e_R(C_i)\le K\sum_i |C_i|^p
       \le K\left(\sum_i|C_i|\right)^p=K|U|^p.
\]

This is the missing component/superadditivity step.  If `d<=2K`, then
`e_G(S)<=ds/2<=Ks<=Ks^p` for every nonempty `S`, giving the small-degree
claim.  This completes the proof.  In particular, taking `epsilon=delta/2`
gives the stated `K=16/delta`.  ∎

The restriction `epsilon<delta` is essentially sharp for a uniform
**high-probability** alteration theorem.  Fix any `delta<epsilon<1` and
constants `K,C`.  For `G=K_(d+1)`, the sampled edge count has mean
`(1+o(1))d^(2-delta)/2` and, by Chernoff, is at least
`d^(2-delta)/4` with high probability.  But
`K(d+1)^(2-epsilon)+C(d+1)=o(d^(2-delta))`.  Thus even after `Cn` removals
the whole vertex set violates the proposed bound with high probability.
At `epsilon=delta`, the same calculation rules out `K<1/2`, but does not
settle larger `K`.  These observations do not contradict the vacuous
positive-probability empty-sample event.

### Which reservoir is hereditary?

CFS gives a constant `B=B(epsilon,K)` such that every (not necessarily
induced) subgraph `J` of `R` has

\[
 \tau(J)\le B|V(J)|.                                            \tag{1.8}
\]

This is simultaneous: after the sample is fixed, the same local inequality
holds for every edge- and vertex-deleted subgraph.  For a subgraph `H` of
**the raw sample** `R_0`, partition `H-D` by CFS and make the actual edges
`H intersect D` singletons.  Hence

\[
 \tau(H)\le B|V(H)|+|E(H)\cap D|.                              \tag{1.9}
\]

On the high-probability event in (1.4), the right side is at most
`(B+d^(-2))n <= (B+1/4)n` for *every* `H subseteq R_0` at once.  Thus the
raw sample has exactly the ambient-`n` hereditary property needed by the CFS
bridge lemma.  Equation (1.9) does **not** give a constant times `|V(H)|` for
a tiny `H` containing many exceptional edges; only (1.8) does that.

These are separate partitions for separate `H`; no one common partition is
claimed to restrict to all subgraphs.  In particular, the fact that `R_0`
itself has a short partition would not by itself suffice.  For example,
`tau(K5)=2` but `tau(K4)=3`.

## 2. Simultaneous expansion, and the alteration hazard

Put

\[
 h(G)=\min_{1\le |S|\le n/2}
       \frac{e_G(S,V\setminus S)}{|S|}.
\]

First, if an arbitrary property `E` of the **raw** sample has failure
probability at most `eta`, then the same sample satisfies both `E` and
`|D|<=n/d^2` with probability at least

\[
 1-\eta-2d^{-12}.                                               \tag{2.1}
\]

No independence between `E` and `D` is needed.  A merely positive probability
for `E` does not by itself justify intersection: it must exceed the displayed
failure probability, or a different argument must be supplied.  Whenever
(2.1) applies, keep `R_0` for routing and use `D` only as the certificate in
(1.9).  This is important because actually deleting `D` can destroy expansion.

For a concrete high-probability event, let `h=h(G)>0` and
`rho=n exp(-qh/8)<1`.  Chernoff bounds and a union bound over the smaller side
of each cut show that the probability of any failure of

\[
 \frac q2 e_G(S,V\setminus S)
 \le e_{R_0}(S,V\setminus S)
 \le 2q e_G(S,V\setminus S)\quad\text{for all }S                \tag{2.2}
\]

is at most `2rho/(1-rho)`.  Indeed, a particular side of order `s<=n/2` has
expected cut size at least `qhs`, and each tail has probability at most
`exp(-qhs/8)`; there are at most `n^s` choices.  In particular, if
`qh>=16 ln(2n)`, then `rho<=1/(4n)`, and (2.1) and (2.2) hold together with
probability at least

\[
 1-\frac{2}{4n-1}-2d^{-12}>0.                                  \tag{2.3}
\]

The raw sample on this event has `h(R_0)>=qh/2`, maximum degree at most
`2qd`, and the hereditary ambient-`n` partition certificate (1.9).  For
any actual deletion with `|D|<=n/d^2`, the only unconditional cut conclusion
is additive:

\[
 e_{R_0-D}(S,V\setminus S)
 \ge \frac q2 e_G(S,V\setminus S)-|D|.                          \tag{2.4}
\]

For the inside-only deletion in (1.2), the lost cut edges are also at most
`Delta(R_0)|S intersect Z|`.  Thus small sides can lose their entire cut;
(2.4) does preserve at least `qh|S|/4` for
`|S|>=4n/(d^2 qh)`.  The raw-certificate observation avoids discarding even
these small cuts.

### A no-alteration local-lemma theorem

The logarithm in (2.3) can be made a logarithm of `d` if only **positive
probability** is required, independently of how large `n` is.

**Theorem 2.** With the parameters (1.1), if

\[
                         qh(G)\ge64\ln d,                       \tag{2.5}
\]

then with probability at least `exp(-8n/d^5)` the raw sample `R_0` is
`(epsilon,K)`-locally sparse and satisfies all inequalities (2.2).  In
particular, it has maximum degree at most `2qd`, minimum degree at least
`qh/2`, and (1.8) holds with `R=R_0` and no exceptional edges.

**Proof.** For every original connected `S` of size `s>=2`, include the
local-density bad event from Section 1.  For every original connected `S`
with `1<=s<=n/2`, include both failures of (2.2) for its cut.  By (1.6),
the first event has probability at most `d^(-8s)`.  The cut lower and upper
tails have probabilities at most `exp(-qhs/8)` and `exp(-qhs/3)`,
respectively, hence are also at most `d^(-8s)` by (2.5).

Give every event with center `S` weight `x_S=d^(-5s)`.  The event depends
only on the independent edge indicators incident with `S`.  Two events with
centers at distance at least two in `G` have disjoint indicator sets.  By
(1.5), the total weight of all event centers containing any fixed vertex is
at most

\[
 3\sum_{s\ge1}(ed)^{s-1}d^{-5s}
 =\frac{3d^{-5}}{1-ed^{-4}}<4d^{-5}.
\]

The weighted dependency sum for an event with center `S` is therefore at
most

\[
 4(d+1)d^{-5}s\le 3s/8.
\]

All weights are at most `1/32`; consequently the product of `1-x_T` over
its dependency neighbors is at least `exp(-3s/4)`.  Since
`d^(-8s)<=d^(-5s) exp(-3s/4)`, the asymmetric Lovasz local lemma applies.
Its usual lower bound on the avoidance probability is
`product(1-x_S)>=exp(-8n/d^5)`, because the sum of all weights is at most
`4n/d^5`.

Avoiding all density events gives local sparsity by the component argument
in Section 1.  To extend the cut bounds from connected sets to any
`S` of size at most `n/2`, partition `G[S]` into components `C_i`.  There
are no original edges between these components, and their cut edge sets are
disjoint; sum their two-sided inequalities.  Use the complement for larger
sides.  Singleton cuts give the degree statements.  ∎

There is also an unconditional degree version.  For an arbitrary graph,
include singleton cut events only at vertices with original degree at least
`64 d^delta ln d`.  The same proof gives, with probability at least
`exp(-8n/d^5)`, a locally sparse raw sample in which every such vertex has
sampled degree between `q/2` and `2q` times its original degree.  If the
minimum degree meets the threshold this applies to every vertex, even when
`h(G)` is small.  It makes no degree claim at lower-degree vertices and
does not give all-cut expansion.

### Why neither positive probability nor cleanup may be silently upgraded

For every fixed `epsilon,K`, choose `d` so large that `K_(d+1)` itself is
bad.  In a disjoint union of `r` such cliques, each entire clique is sampled
with the fixed positive probability `q^binom(d+1,2)`.  As `r` tends to
infinity, the probability that the raw sample is locally sparse tends to
zero.  Thus Theorem 2 is an existence statement, not a uniform high-
probability no-deletion assertion as `n` grows with `d` fixed.  Conversely,
(1.7) gives `Pr(Z nonempty)<4n d^(-15)`; in particular, the raw sample is
locally sparse with high probability if `n=o(d^15)` and `d` grows.  For any
fixed `c>=0`, increasing `K` to `(c+16)/(2(delta-epsilon))` yields
`Pr(Z nonempty)<4d^(-15)` whenever `n<=d^c`.  This polynomial-size corollary
also follows qualitatively by comparing with the existing CFS `n`-scaled
sampling lemma; it is not claimed as a new literature result.

Even the user's **incident** deletion can destroy an excellent raw expander
on a high-probability event while its deletion budget is tiny.  Fix
`epsilon,K` and choose `s` with
`binom(s,2)>K s^(2-epsilon)`.  Choose an integer
`J>delta binom(s,2)`.  For `t -> infinity`, let

\[
 G_t=(K_t^{\square J})[K_s],\quad
 n=s t^J,\quad d=sJ(t-1)+s-1,                                   \tag{2.6}
\]

where `[K_s]` is the clique blow-up: every base vertex is replaced by a
`K_s`, and adjacent base fibers are completely joined.  The base adjacency
has spectral gap `t`; the blow-up has gap `st`.  The cut Rayleigh inequality
therefore gives `h(G_t)>=st/2=Omega(d)` for this fixed `J`.  Moreover
`qh(G_t)/ln n -> infinity`, so (2.2) holds with high probability.

The `t^J` internal fiber-clique edge sets are disjoint.  Each is fully
sampled with probability `q^binom(s,2)`, and

\[
 t^J q^{\binom{s}{2}}=\Theta(t^{J-\delta\binom{s}{2}})\to\infty.
\]

With high probability at least one fully sampled fiber is bad; all its
vertices lie in `Z` and become isolated if all edges incident to `Z` are
deleted.  By (1.4)'s incident variant, that deletion simultaneously has
size at most `n/d^2` with high probability.  Thus the sample can satisfy
strong two-sided cut expansion *before* the advertised cleanup and lose it
completely *afterward*.  Also, (2.5) holds for large `t`, so this same family
shows that Theorem 2's no-deletion local sparsity cannot be upgraded to a
uniform high-probability statement even under its expansion hypothesis.
The cleanup example concerns that specific deletion rule; it does not rule
out a more careful expansion-preserving alteration.  The inside-only rule can
also destroy connectedness on a clique with a long pendant path; the verifier
gives an exact finite toy instance.  Keeping the raw sample and using (1.9)
avoids the problem in either case.

## 3. What the CFS bridge lemma does, and does not, give

CFS proves the following sufficient condition
(`/corpus/src/1310.0632/1310.0632.tex:301-316`).  A spanning reservoir `R'`
of maximum degree `Delta`, every subgraph of which costs at most `bn`
cycle/edge pieces, gives a `(2+ell/2+b)n` partition of `G` if, for every
pair of vertices `u,v`, there are at least

\[
 12\sqrt{\ell n}\,\Delta+2\ell n                                \tag{3.1}
\]

edge-disjoint paths of length at most `ell` in `R'` from `N_R'(u)` to
`N_R'(v)`.  In our application take the **raw** `R_0` and
`b=B+1/4` on the event in (1.4); used exceptional edges need not be put
aside, and only unused exceptional edges become singletons.  This is a
valid combination of the alteration with the proved CFS theorem, provided
(3.1) is actually verified.

The alteration and expansion estimates do not provide (3.1).  A collection
of positive-length edge-disjoint paths starting in `N_R'(u)` has at most
`Delta^2` members, since their distinct first edges are incident to at most
`Delta` vertices, each of degree at most `Delta`.  Even if distinct
zero-length paths are allowed, at most `Delta` more are available.  Thus
(3.1) requires

\[
 \Delta\ge12\sqrt{\ell n}-1.                                    \tag{3.2}
\]

If `delta>=1/2`, then on the useful event `Delta<=2qd` we have
`Delta<=2sqrt(n)` for every simple `G`, so this **particular** CFS routing
criterion cannot hold for any `ell>=1`.  This does not rule out a different
router.

The mismatch remains even with Theorem 2's all-cut expansion.  For fixed
dimension `J=3` and even `t`, take `G=K_t^{\square 3}`.  Then `n=t^3`,
`d=3(t-1)`, `h(G)=t/2`, and `qh(G)/ln d -> infinity`.  Theorem 2 gives a locally
sparse, all-cut-preserving sample with `Delta<=2qd=o(sqrt(n))`; (3.2) fails.
This graph is not a counterexample to Erdős 184: full Hamming products have
linear partitions, as recalled below.  It only shows that the proposed
lemma does not automatically verify the existing bridge hypothesis.

There is another accounting issue: an `R'`-path and a source path in
`G-R'` can meet at internal vertices.  Their edge-disjoint union is even,
but need not be one simple cycle.  The CFS conclusion pays `O(ell)` pieces
per source path.  If `ell` grows, this is not an `O(n)` conclusion without
an additional simple-cycle or global repacking argument.

## 4. A sparse-cut demand obstruction with superlinear cut size

Let `m -> infinity`, and choose an even
`t=2 floor(m^(delta/2)/2)`.  Take two `m`-cliques `A,B`, indexed by
`Z/mZ`.  For `j=0,...,t-1`, add the perfect matching

\[
 M_j=\{a_i b_{i+j}:i\in\mathbb Z/m\mathbb Z\}.
\]

For large `m`, `t>=2` and `m>=3t`.  The graph is regular of degree
`d=m-1+t`, on `n=2m` vertices, and

\[
 h(G)=t\to\infty,\qquad qh(G)=\Theta(m^{-\delta/2})\to0.        \tag{4.1}
\]

For the expansion equality, the cut `A` has ratio `t`.  For any smaller
side with `a` vertices in `A` and `b` in `B`, if both are at most `m-t`,
the two clique cuts contribute at least `t(a+b)`.  Otherwise, say
`a=m-j>m-t`.  Then `b<=j<t`; the clique cut contributes at least
`(m-t)j>=2tb`, and the crossing contribution from the selected `A`
vertices is at least `t(a-b)`.  Again the total is at least `t(a+b)`.

Let `r` be the number of sampled edges across `A,B`.  It has mean `qmt`;
Chernoff gives `r<=2qmt=o(m)` with high probability.  On that event,
`M_0-R_0` contains at least `m-r=m-o(m)` one-edge source paths.  They are
pairwise vertex-disjoint, so their endpoint load is one and their number is
at most `n/2`.  Every connector for one of them crosses the same cut, and
edge-disjoint reservoir connectors can close at most `r=o(m)` of them, even
without a length restriction.  This remains true for any `R subseteq R_0`.

All the other desirable raw-sample properties can hold simultaneously with
high probability here: `n=O(d)`, so (1.7) says the raw sample is locally
sparse with no deletion; both sampled clique sides have edge expansion
`Omega(qm)` by the same cut Chernoff/union bound as in Section 2; and all
sampled degrees lie between constant multiples of `qd`.  This does **not**
force every Lovasz partition or every choice of source paths to fail: the
particular one-edge paths can simply be singleton pieces.

The cut itself has `mt=omega(n)` edges, so paying *all* original cut edges
as singletons would be superlinear.  Nevertheless the graph is easy: each
`M_(2j) union M_(2j+1)` is one Hamilton cycle of `K_(m,m)`, so the entire
cross graph costs `t/2` cycles; Walecki partitions the two cliques in
`O(m)` pieces.  The obstruction is to universal prescribed-demand routing
or naive cut charging, not to the unrestricted partition number.

## 5. An edge-budget/length obstruction with actual source paths

This second family separates sampled-reservoir capacity from even the
availability of edge-disjoint source and backup paths in the full graph.
It is different from an assertion about arbitrary abstract demands.

Let `k` run through odd integers, put

\[
 \alpha=\frac{\delta}{2(1-\delta)},\qquad
 t=2\left\lfloor\frac{k^\alpha}{2}\right\rfloor,\qquad
 G=K_t^{\square k},\quad n=t^k,\quad d=k(t-1).
\]

For large `k`, `t` is even and tends to infinity.  This graph has
`h(G)=t/2`: the spectral gap is `t`, giving the lower bound, and cutting
half of one coordinate gives equality.  Also

\[
 \frac{qd}{k}=\Theta(k^{-\delta/2})\to0.                        \tag{5.1}
\]

On vertex words `x in (Z/tZ)^k`, let `x*` add `t/2` in every coordinate.
The pairs `{x,x*}` form a perfect matching and have graph distance exactly
`k`.  Because `k` is odd, exactly one vertex in each pair has an even
number of coordinates in the upper half of the alphabet; use these `n/2`
vertices as representatives.

Choose a fixed integer `L=ceil(2/delta)` and put `r=t/2`; eventually
`r>2L`.  For each representative, change its coordinates one at a time.
At the `j`th stage the two canonical endpoints in the `j`-fiber differ by
`r`.  Write their coordinate values as `a` and `a+r`, `0<=a<r`.  Give this
stage the following `L+1` possible paths:

* the edge `a--(a+r)`;
* for `i=1,...,L`, the two-edge path
  `a--((a+i) mod r)--(a+r)`.

All other coordinates are held fixed.  These candidate edge sets are
**pairwise disjoint across every stage of every representative**.  Indeed,
for fixed coordinate and fiber, each opposite pair belongs to exactly one
representative stage.  The direct and upper-to-lower edges are distinct;
a lower-to-lower edge could be repeated only by the reverse offset `r-i`,
which is not in `1,...,L` because `r>2L`.  Different coordinate fibers
have disjoint edges.

A particular stage has no unsampled candidate with probability exactly
`q(2q-q^2)^L`.  Choose an unsampled candidate at every stage when possible,
and discard that representative otherwise.  The concatenation is a simple
path: the intermediate coordinate at stage `j` is neither its old nor its
new value, whereas all earlier stages have the old `j` value and all later
stages the new one.  Different surviving source paths are edge-disjoint,
all lie in `G-R_0`, and their terminal load is one.  The expected number
discarded is at most

\[
 \frac n2 kq(2q-q^2)^L=o(n),                                    \tag{5.2}
\]

because `k q^(L+1)=o(1)`.  Markov gives `(1-o(1))n/2` source paths with
high probability.  For each such source, choose at each stage a *different*
candidate in the full graph.  These yield simple backup paths, all
edge-disjoint from all sources and from one another.  Thus the full graph
with the selected source edges removed can route all these pairs.

On the other hand, `E|E(R_0)|=qnd/2` and a Chernoff bound gives
`|E(R_0)|<=qnd` with high probability.  Every connector for one of these
pairs has at least `k` edges, so any edge-disjoint reservoir linkage can
route at most

\[
 |E(R_0)|/k\le nqd/k=o(n).                                      \tag{5.3}
\]

Intersecting with the alteration event (1.4) is legitimate by a union
bound: it fails with probability `o(1)` as `d -> infinity`.  The source paths
remain outside the altered reservoir, and (5.3) remains valid for every
subgraph of `R_0`.  Thus even a hereditary CFS-sparse reservoir cannot
close most of this actual load-one source family.  This example has
`qh(G)=Theta(k^(-delta/2))`, so it does not contradict Theorem 2's
hypothesis.

Again this is not a graph counterexample.  The full Cartesian product of
complete graphs has `tau(G)<=5n/4`, by Walecki and the Hamilton decomposition
of products of cycles; see the explicit argument in
`Submission/HierarchyRouter184Research.md`, Section 3.1.  Nor does (5.3)
prove that a different source partition, a different density of reservoir,
or cycles mixing several source paths cannot work.

## 6. Prior work, finite checks, and remaining gap

* CFS already proves the hereditary local-sparsity theorem and samples
  edges at `q=n^(-epsilon)` (or below); see
  `/corpus/src/1310.0632/1310.0632.tex:212-246,326-383`.  The present
  alteration uses `d^(-delta)` and works without a relation between `n` and
  `d`, at the cost of a small exceptional edge set.  The `n<=d^c`
  no-deletion case is therefore not a substantive novelty over CFS.
* `LinkedReservoir184Research.md` and `HierarchyRouter184Research.md` sample
  **vertices** into small induced reservoirs and prove restricted expansion
  and routing class theorems.  They do not prove this degree-scaled
  edge-sampling alteration.  `UniversalReservoir184Research.md` supplies
  conditional tree-of-crossbars certificates and discusses cut/integrality
  obstructions; those conditions are not consequences of the alteration.
* `OverlapDense184Research.md`, Section 8.3, already gives strongly expanding
  linearly decomposable graphs with very distant arbitrary terminal pairs
  that cannot all be routed even with the entire graph as reservoir.  The
  Hamming construction in Section 5 instead uses actual edge-disjoint
  **complement** source paths and has full-graph backup routes; its failure
  is specifically the edge budget of the degree-sampled reservoir.  It has
  weaker relative expansion.  No literature-wide priority claim is made.

From `/workspace/leanproject`, run

```text
python3 Submission/DegreeSample184ResearchVerify.py
```

The standard-library checker exhausts 59,809 host/sample pairs on labelled
graphs through five vertices, including nontrivial **toy** parameters
`epsilon=1/2,K=1/2`, and checks 1,052,741 actual subgraphs using an exact
cycle/edge partition dynamic program.  It verifies 26,705 rooted connected-
set count inequalities, integer threshold handling, all three deletion
rules, a disconnected-bad-set witness, and the raw-reservoir singleton
certificate.  For each of the 1,099 labelled host graphs through five
vertices it also finds a no-deletion toy-sparse sample satisfying all cut
inequalities for `q=1/2`; this is a finite check, not an LLL proof.  Its
triangle toy example has
`E[deg_(R_0)(v) 1_(v in Z)]=1/4` but `q d Pr(v in Z)=1/8`, explicitly catching
an invalid independence shortcut.

The checker also verifies exact binomial witness bounds, three numerical
log-tail checks at genuinely nontrivial sizes for the stated constants,
finite arithmetic for the clique sharpness example, and the LLL
constant/dependency bookkeeping; a connected raw sample where even the
inside-only repair isolates vertices despite a small deletion budget; exact
cut expansion and explicit full partitions for small two-clique examples;
exhaustive cuts in four clique blow-ups and four even Hamming products; and
the Hamming candidate-edge disjointness, actual source paths, backup paths,
and reservoir edge-budget bounds.  The latter finite instances are
illustrations, not proofs of the asymptotic statements.  The very large
constants in Theorem 1 would make all these small graphs automatically
sparse, which is why a different toy threshold is explicitly used to test
nontrivial alterations.

The initial and final SHA-256 of `Submission/Spec.lean` is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
The missing global step remains a way to choose/repack source paths, route
or bypass them at linear cost, and amortize the hard boundaries and path
intersections for arbitrary graphs.  None of the statements here establishes
that step or resolves Erdős 184.
