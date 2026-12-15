# A rank-light residual with no global density-gain or sampled-demand routing

## Verdict

This work does **not** prove or disprove Erdős–Gallai.  In particular, it does
not establish the requested universal source-selection/partition lemma.  It
gives an exact counterexample to a natural, non-circular **residual
rank-heavy-cycle / density-gain / universal sampled-routing lemma**, stated
below.  The counterexample is stronger than a bad prescribed matching: its
long demands are actual edge-disjoint paths in the source, have endpoint load
one, extend to an actual `O(n)`-piece source partition, and can be rebuilt
**after any fixed linear number of exceptional edges is deleted**.  The
sample is simultaneously CFS-sparse and a strong mixer inside each of two
large dense regions.  The residual is reached by a previous clearing whose
cost is bounded by the **original** inverse-strength mass of the edges it
clears.

The graph is nevertheless easy: it has an explicit partition into fewer
than `n` cycles, and the residual, even after those exceptional deletions,
has an `O(n)` partition by a non-circular CFS minimum-degree argument.
Thus the example does **not** refute a dichotomy that *selects a different
source family*, clears local dense cells, transfers credit between owners,
or repacks several source paths together.  Those operations are exactly the
unproved universal step.  It also does not refute all conceivable density
potentials or all possible degree-adaptive reservoirs.

`Submission/Spec.lean` is unchanged.  Arguments here are mathematical paper
proofs, not Lean formalizations.  The independent finite checks are in
`RoutingDichotomy184ResearchVerify.py`.

## 1. The proposed lemma that fails

Let `kappa_G(e)` be the maximum edge-connectivity of a subgraph of the
**original** graph `G` containing `e`, and put

\[
 \Phi_G(F)=\sum_{e\in E(F)}\frac1{\kappa_G(e)},
 \qquad \Phi_G(G)\le n-c(G).
\]

Write `tau(F)` for the minimum number of simple cycles and singleton edges
in an edge partition.  Fix `0<delta<1`; sample every edge independently with
`q=Delta(G)^(-delta)`, obtaining `R`.  By
`DegreeSample184Research.md`, with high probability a set of at most `O(n)`
sampled edges certifies `tau(J)=O_delta(n)` **simultaneously for every**
`J subset R`.  This is an ambient-`n` statement for the raw sample; deleting
edges does not make `tau` monotone.

A tempting universal residual lemma would permit a preceding actual clearing
paid by original rank, then discard `Cn` more edges and assert at least one
of the following, with fixed parameters:

* **Sparse:** the residual `H` is `(epsilon,Gamma)`-locally sparse;
* **Long:** `H` contains a cycle of original mass at least a fixed `c>0`,
  or a cycle of length at least
  \(c(m/n)g_{\lfloor\log_2(m/n)\rfloor}\), where `m=|E(H)|` and the
  positive sequence `g_j` satisfies `sum_j 1/g_j < infinity`;
* **Universal routing:** every edge-disjoint family of simple source paths
  in `H` with endpoint load one, even one completable by `O(n)` actual
  source cycles and singletons, can be individually linked by pairwise
  edge-disjoint paths in `R`, except for source paths containing at most
  `Cn` edges in total.

The last quantifier is deliberately strong.  It is not the same as finding
one favorable path family.  Counting unlinked **edges**, not just unlinked
paths, is essential: `O(n)` long paths cannot automatically be paid as
`O(n)` singleton edges.  The long-cycle alternative models both constant
original-mass charging and a CFS-style summably improving global
average-density gain.  Any such summable `g_j` must tend to infinity.

**Counterexample theorem.** For every fixed `delta`, `C`, `c`,
`0<epsilon<1`, `Gamma>=1`, and such sequence `g_j`, there are arbitrarily
large simple `G` for which, with probability `1-o(1)` over the specified
independent sample, all three alternatives fail **for every** set of at most
`Cn` additional residual edges.  The preceding clearing consists of actual
edge-disjoint cycles/singletons and costs at most a fixed constant times its
own original inverse-strength mass.  On the same event the raw sample itself
is locally sparse, every one of its subgraphs has a linear CFS partition,
and the sample in each of two large original cliques has all cuts preserved
within factors `q/2` and `2q`.  The path family in the routing failure can be
completed by at most `B_C n` source cycles and singletons, for a fixed
constant `B_C` independent of the graph order.

The same counterexample also works with independent edge probabilities
`kappa_G(e)^(-delta)`, or with `(min(deg_G(u),deg_G(v)))^(-delta)` on
`e=uv`; see §3.  The theorem concerns the universal-demand clause above.  It
does not assert that *every possible selected* source family is difficult.

## 2. The construction and exact original strengths

Let `t` tend to infinity through odd integers.  Set

\[
 s=t^2,\quad \alpha=\delta/2,\quad
 h=2\left\lfloor t^\alpha/2\right\rfloor.
\]

For large `t`, `h` is positive and even, `h -> infinity`, and `h=o(t)`.
Take two disjoint cliques `A,B` of order `s`.  Divide each into `t` groups
`A_i,B_i` of order `t`.  For each `i`, add a set `U_i` of `h` independent
hubs, adjacent to **every** vertex of `A_i union B_i` and to no other
vertices.  The `U_i` are disjoint.  There are no `A`–`B` edges and no
hub–hub edges.  Then

\[
 n=2t^2+th,\qquad d=\Delta(G)=t^2-1+h,\qquad
 q=d^{-\delta}.
\tag{2.1}
\]

A private vertex has degree `d`; a hub has degree `2t`.  In particular

\[
 q\to0,\qquad qh\to0,\qquad q t^2/\log t\to\infty.
\tag{2.2}
\]

Every original clique edge has strength exactly `s-1`, and every hub edge
has strength exactly `2t`.  Indeed, the full graph is `2t`-edge-connected:
a cut splitting either large clique has at least `s-1>=2t` edges; if
neither is split and they are on the same side, a nonempty opposite set of
hubs contributes at least `2t` edges; if they are on opposite sides, each
hub contributes `t` cut edges.  A hub singleton attains `2t`.  A clique
witnesses strength `s-1`; a witness of connectivity at least `s` cannot
contain a hub, whose entire degree is `2t<s`, and without hubs lies inside
one `K_s`.  Thus, exactly,

\[
 \Phi_G(G)=s+ht,\qquad n=2s+ht.                                \tag{2.3}
\]

Let `F_0` retain all within-group clique edges and all hub edges, but no
clique edge between different groups.  It is the disjoint union of `t`
gadgets on `2t+h` vertices.  In particular

\[
 \begin{aligned}
 e(F_0)&=t^2(t-1+2h),\\
 \Phi_G(F_0)&={t^2(t-1)\over t^2-1}+ht
              ={t^2\over t+1}+ht=o(n),\\
 \operatorname{circ}(F_0)&\le 2t+h.
 \end{aligned}                                                   \tag{2.4}
\]

A simple cycle in a gadget uses at most `2t` clique edges and `2h` hub
edges.  Its original mass is at most

\[
 {2t\over t^2-1}+{h\over t}=o(1).                              \tag{2.5}
\]

These are exact original strengths, not strengths recomputed in the
residual.  The latter are much smaller on within-group edges.

The claimed cheap full-graph partition is explicit.  Walecki partitions
each odd `K_s` into `(s-1)/2` Hamilton cycles.  The hub edges in gadget `i`
form `K_(h,2t)` and have a partition into `t` cycles of length `2h`:
label the hubs `x_0,...,x_(h-1)` and private vertices `y_(j,0),y_(j,1)`
for `j in Z/tZ`; for each `j` take the cyclic sequence

\[
 x_{2a},\ y_{j+a,0},\ x_{2a+1},\ y_{j+a,1}
 \quad(a=0,\ldots,h/2-1).
\]

All indices on the `y`'s are modulo `t`.  Since `h/2<=t`, each cycle is
simple, and as `j` varies every hub–private edge occurs exactly once.  Thus
`G` has `2t^2-1<n` cycles.  Using Walecki separately on the `2t` small
`K_t` groups gives a cycle-only partition of `F_0` with `2t^2-t<n` cycles.

## 3. One favorable independent sample, and an actual rank-paid clearing

All the following properties hold simultaneously with probability `1-o(1)`.

1. `R` itself is `(delta/2,16/delta)`-locally sparse.  Indeed `n=O(d)`, so
   the connected-bad-set estimate in DegreeSample §1 gives
   `Pr(R is not sparse) <= 4n d^(-15)=o(1)`.  CFS consequently partitions
   **every** subgraph `J subset R` in `O_delta(|V(J)|)` pieces.
2. The sample degree within `F_0` is at most `t/100` at every vertex.  Each
   such degree is dominated by `Bin(2t,q)`; for large `t` the probability
   of reaching `t/100` is at most `(200e q)^(t/100)`, and `n=O(t^2)`.
3. If `X` is the number of sampled hub edges, then `X=o(n)`.  There are
   `2ht^2` hub edges and `E X=2qht^2=o(n)`; Markov suffices.
4. In each of `A,B`, every cut of the sampled clique has between `q/2` and
   `2q` times its original edges.  For a cut with smaller side of order
   `a`, Chernoff gives failure probability at most
   `2 exp(-qsa/24)`.  A sum over at most `s^a` sides is `o(1)` by (2.2).
   Standard matrix Bernstein and degree concentration additionally give
   absolute nontrivial normalized spectral radius
   `O(sqrt(log s/(qs)))=o(1)` for each sample clique.  Indeed, the centered
   adjacency is a sum of independent edge matrices of norm at most one,
   with variance norm at most `qs`; Bernstein bounds its norm by
   `O(sqrt(qs log s))`.  All degrees differ from `qs` by the same order.
   After normalizing, the adjacency matrix differs from `J/s` in norm by
   `O(sqrt(log s/(qs)))`.  This extra spectral observation is not needed
   for the obstruction.

Now fix such a sample.  In each of `A` and `B`, take the graph of
**unsampled** clique edges joining different groups.  Its minimum degree is
at least `s-t-2qs >= s/2`.  The established CFS linear-minimum-degree
theorem partitions each such graph into at most `C_0 s` cycles/singletons.
Call their union `J_cross`.  All its edges have original strength `s-1`, and
`Phi_G(J_cross)>=s/2`, so this preceding clearing has cost

\[
 2C_0s\le4C_0\Phi_G(J_{\rm cross}).                             \tag{3.1}
\]

The remaining source is exactly `F_0-R`.  We never use an edge of `R` in
the preceding clearing.  Thus the bad state is reached by an actual,
non-circular, globally rank-paid clearing, not just an arbitrary formal
edge subset.  It is **not** claimed that every individual clearing cycle has
original mass at least one.

### The same obstruction under original-strength-adaptive sampling

The choice `h=Theta(t^(delta/2))` also makes the argument work if edges are
sampled **independently** at probability `kappa_G(e)^(-delta)`, or at
`min(deg_G(u),deg_G(v))^(-delta)` for `e=uv`.  These are different sampling
rules from the requested common `q`, so no claim about their edge marginals
is being substituted for (2.1).  In either rule, a clique edge is sampled
with probability `p_A=Theta(t^(-2delta))` and a hub edge with probability
`p_U=(2t)^(-delta)`.  Therefore

\[
 p_A s/\log t\to\infty,\qquad p_Uh=O(t^{-\delta/2})\to0.       \tag{3.2}
\]

The same Chernoff/Markov proofs give, simultaneously, local clique mixing,
`Delta(R intersect F_0)<=t/100`, and only `o(n)` sampled hub edges.  All
preceding and subsequent arguments apply with `p_A` in place of `q` on
clique cuts.  To certify the **whole** adaptive sample as locally sparse,
couple it below an independent sample at the common probability
`d^(-delta/2)`: for large `t`, every original edge strength and every
smaller endpoint degree is at least `sqrt(d)`.  DegreeSample §1 and
`n=O(d)` then give, with high probability, a locally sparse dominating
sample with parameters `(delta/4,32/delta)`.  Its subgraph `R` inherits the
density inequality.  This coupling is a certificate only; the actual
adaptive edge trials remain independent with their specified probabilities.

## 4. Failure of the long, sparse, and self-financing alternatives

Let `D` be **any** set of at most `Cn` edges of `F_0-R`, possibly selected
after observing the entire sample, and put

\[
 H=F_0-R-D,\qquad m=e(H).
\]

The sampled-degree bound and `n<=3t^2` for large `t` give

\[
 m\ge t^2(t-1)-nt/200-Cn\ge t^3/2,\qquad
 t/6\le m/n\le 3t/2.                                             \tag{4.1}
\]

Every cycle of `H` remains within one gadget.  Consequently its length is at
most `2t+h<=3t` and its original mass obeys (2.5).  Its length divided by
`m/n` is at most 18.  As `m/n -> infinity`, **no** fixed `c>0` and summably
improving gain `g_j` can meet the long-cycle threshold in §1 for large `t`.
This includes the usual CFS `log^2(m/n)` gain.  Nor is there an original
mass-`c` cycle.  This is not an artifact of retaining isolates: `F_0` has
minimum degree at least `t-1`, the sample removes at most `t/100` incidences
per vertex, and isolating one more vertex costs at least `t/2` incidences
of `D`.  Hence at most `4Cn/t=o(n)` vertices are isolated and the density
on the nonisolated support is still `Theta(t)`.

The graph is not fixed-parameter locally sparse, even after `D`: among the
`2t` group cliques, one loses at most `Cn/(2t)=O_C(t)` exceptional edges.
It loses at most `t^2/200` sample edges.  That `t`-set therefore still
contains at least `t^2/3` edges for large `t`, exceeding
`Gamma t^(2-epsilon)`.

Finally, even unrestricted cycle/edge partitions **of this residual itself**
cannot be self-financed by its own original mass.  A piece covers at most
`2t+h<=3t` edges, so (2.4) and (4.1) imply

\[
 \tau(H)\ge {t^2\over6},\qquad
 \Phi_G(H)\le t+ht,\qquad
 {\tau(H)\over\Phi_G(H)}\ge {t\over6(h+1)}\to\infty.              \tag{4.2}
\]

This lower bound permits arbitrary mixing **within `H`**; it is not an
artifact of assigning each clique its own cycles.  It does not forbid using
already-cleared original edges or a global bank of original rank in a
*different* proof.  Indeed `Phi_G(G)=Theta(n)` and suffices numerically to
pay `O(n)`; the point is that the surviving owner's mass has vanished.

## 5. Load-one actual source paths, robust to linear deletions

Work in `H` for an arbitrary `D` as above.  Mark a private vertex if either

* at least `t/100` incident within-group edges were deleted by `D`; or
* at least `h/4` incident hub edges were deleted by `D` or sampled into `R`.

At most `200Cn/t` vertices are marked for the first reason and at most
`4(Cn+o(n))/h` for the second.  Their total is `o(n)`.  Call a gadget good
if each of its two private groups has fewer than `t/4` marked vertices.
All but `o(t)` gadgets are good.

In a good group let `z>=3t/4` be its number of unmarked vertices.  The
remaining induced group graph has minimum degree at least
`z-1-t/50`: at most `t/100` neighbors were sampled and at most `t/100`
were exceptionally deleted.  Set `k=floor(t/40)`.  We can choose `k`
edge-disjoint Hamilton paths on these `z` vertices with all `2k` endpoints
pairwise distinct.  Inductively, after `j<k` paths, the maximum number of
removed edges at any vertex is `2j`, so Dirac's theorem still gives a
Hamilton cycle.  At most `4j<z` edges of that cycle meet an already used
endpoint; cut another cycle edge to obtain the next Hamilton path.

Pair the `k` paths in `A_i` and `B_i` in each good gadget.  Choose one
endpoint from each path as its port.  Both ports have more than `3h/4`
available neighbors in the **same** `U_i`, so choose a common hub and
concatenate the two paths through it.  Each port vertex is used only once;
therefore all hub edges and all group edges used by the resulting paths are
pairwise distinct, even if hubs are reused.  Their other endpoints are all
distinct.  Thus

\[
 p=k(t-o(t))=(1+o(1))n/80\ge n/100,\qquad |E(P)|\ge3t/2.    \tag{5.1}
\]

Every path joins `A` to `B` and lies in `H`.  It has exactly two hub edges
and at most `2(t-1)` clique edges, so its **original** mass is at most
`1/t+2/(t+1)=O(1/t)`; the entire demand family has original mass `O(n/t)`.
Every sample connector for such a pair uses at least two sampled hub edges,
since the only `A`–`B` routes in `G` pass through hubs.  Hence pairwise
edge-disjoint sample connectors can individually close at most `X/2=o(n)`
paths, even without length restrictions or restrictions on intersections
with source paths.  The unclosed paths contain `Omega(nt)` **distinct** source edges;
individual singletonization exceeds `Cn` for large `t`.

### Completion to an actual source partition

The constructed `p` paths are not merely an arbitrary demand subfamily.
Their removal, together with `R intersect F_0`, has maximum degree at most
`t/12`: a private vertex loses at most two group edges per chosen path and
one port edge, a hub at most two port edges per path, and the sample degree
is at most `t/100`.  The following elementary CFS application completes the
remaining actual edges in `O_C(n)` cycles/singletons.

Take the disjoint gadgets of `F_0`.  Besides a deletion of maximum degree at
most `t/12`, allow any set `D` of at most `Cn` deleted edges.  Mark vertices
with `D`-degree at least `t/16`; there are at most `32Cn/t`.  A gadget with
at least `t/4` marked vertices is bad; there are `O_C(n/t^2)=O_C(1)` such
gadgets, so singletonizing all of their remaining edges costs `O_C(n)`.
In other gadgets, singletonize remaining edges incident to marked vertices,
also at cost `O_C(n)` because their original degrees are at most `2t`.
Every remaining vertex then has degree at least

\[
 t-1-t/12-t/16-t/4\ge (2t+h)/6
\]

for large `t`.  CFS's linear-minimum-degree theorem clears each remaining
actual gadget for `O(2t+h)` pieces; their total vertex support is `n`.
This proves the `B_C n` completion in §1, and also proves `tau(H)=O_C(n)`
without presupposing Erdős–Gallai.  The source family may, of course, be
replaced by another family: the calculation does not rule out favorable
source selection or joint repacking.

## 6. Required stress tests and what they say

* **Hamming.** For `X=K_t^{square k}`, `n=t^k`, `d=k(t-1)`, every edge has
  original strength `d`, so `Phi_X(X)=n/2`.  For adjacent `u,v`, their line
  provides `t-1` edge-disjoint `u`–`v` paths; each alternate value in each
  other coordinate gives one further disjoint three-edge path.  Thus every
  cut has at least `d` edges, and a vertex cut attains `d`.  Its `kn/t`
  coordinate lines have total support `kn`, and independently partitioning odd-`t` lines
  costs `kn(t-1)/(2t)=Theta(kn)` cycles.  When `k` is even and `k=O(t)`,
  pair coordinate directions: each `K_t square K_t` fiber decomposes into
  Hamilton cycles of length `t^2`, giving exactly `nd/(2t^2)=O(n)` cycles.
  Their original mass is `t^2/d`, so this is a genuine rank-paid merger,
  despite superlinear total fiber support.  For the complementary actual
  long-source/sample capacity obstruction at other parameters, see
  DegreeSample §5.  The high-alphabet bridge certificate in
  SpectralStructure §4 uses a **correlated** product sample, not the
  independent sample in the theorem above.
* **Dyadic clique hierarchy.** In `K_M`, `M=2^ell`, assign each edge to
  the cross-biclique of its least common dyadic interval.  Original
  strengths are all `M-1`, original mass is `M/2`, and owner supports sum
  to `M ell`.  Separately clearing the owners costs exactly
  `M(ell+1)/4`, while clearing the entire even clique costs `M-1` pieces.
  Local cost is not controlled by local original mass; the owners must be
  mixed or globally subsidized.
* **`K_{a,b}`.** For even `2<=a<=b`, every edge has original strength
  `a`, `Phi=b`, and exactly `b/2` cycles of length `2a` partition the graph;
  the edge-count bound proves optimality.  If `a=o(b^delta)`, the
  `b^(-delta)` sample has `o(b)` edges with high probability even though
  `ab` may be superlinear.  Prescribed load-one length-two source paths can
  fail to route, but their `O(b)` edges can be singletonized; one must not
  confuse that weaker obstruction with §5.
* **Two hubs.** Sharing two nonadjacent vertices among Hamming cells gives
  small vertex separators and defeats arbitrary global matching routing,
  yet cell supports sum to `O(n)` and the product cycles clear them.  The
  regular 2-connected repair in OverlapDense §7 removes the objection that
  this is only a high-degree-hub artifact.  The new construction uses
  growing *local* hub sets: deleting all hub edges would cost `Theta(hn)`,
  so §5 survives `Cn` exceptions.  **Finite-check correction:**
  `SpectralStructure184ResearchVerify.py:1151` prints “14 cross-cell
  demands versus capacity four” for its `r=4,d=4` fixture, but does not
  verify that capacity.  For the natural corresponding-vertex matching,
  four neighbors of one hub in each of two cell pairs give eight literal
  edge-disjoint routes through that hub.  The mathematical note's general
  hub-incidence bound is correctly `rd=16` here, not four; it does not
  establish failure for this small fixture.  Our 318-vertex product control
  has 158 distinct-terminal demands versus the valid full-host bound 32.
* **High-girth spectral graphs.** If girth is at least five, every induced
  `u`-vertex subgraph is C4-free.  Counting common neighbors and applying
  Cauchy gives `e(U)<=u^(3/2)`.  The CFS sparse theorem handles the graph
  and every residual directly.  Non-bipartite LPS graphs can also have
  girth much larger than degree and absolute nontrivial eigenvalues
  `<=2 sqrt(d-1)`: sufficiently distant matching demands cannot all be
  routed even using the *whole* graph, but this is irrelevant to CFS
  clearing.  In even degree and girth `g`, an Eulerian cycle partition uses
  at most `nd/(2g)` cycles.

## 7. The remaining gap

The counterexample rules out the exact residual lemma in §1, not the
requested existential structural theorem.  A valid universal replacement
must, without assuming a cheap partition in advance, **select** a compatible
source and/or group paths into cycles; identify locally clearable dense
structures even when their remaining original mass is tiny; and transfer or
reserve original-rank credit across earlier deletions without paying total
nested support.  It must also keep all actual reservoir layers edge-disjoint
and account for source/connector intersections.  Neither a hereditary
sample, local spectral mixing, an inverse-strength sum, nor one arbitrary
long-cycle clearing outcome supplies that selection.  The disjoint dense
cells here provide an easy escape; Hamming and the dyadic hierarchy show why
summing such cells' supports or clearing fixed owners is not universal.

For example, individual closure can fail while the two source paths on
opposite sides of a small separator are repacked together using source
edges.  Conversely, saying “choose a source with no paths and `O(n)`
completed cycles” would assume precisely the desired conclusion.  No
non-circular general rule bridging those two extremes is proved here.

## 8. Verification

From `/workspace/leanproject`:

```text
python3 Submission/RoutingDichotomy184ResearchVerify.py
```

The checker verifies exact original strong-component thresholds for the
small constructions; 628 actual cycle pieces for four values of `t`; 503,400
finite strength/degree-adaptive coupling checks; 6,859 literal source
families after one deletion in each toy gadget; and a raw sample with three
actual load-one sources but only one possible individual sample linkage.  A
separate `t=121` gadget has three literal `242`-edge sources after sample
and exceptional deletions, with remaining minimum degree 120.  The checker
also covers the requested dyadic, Hamming, biclique,
two-hub, and high-girth finite controls, including all 16,383 nonempty
induced subsets of the Heawood graph, plus large-parameter scaling.  These
are finite tests, not proofs of the asymptotic assertions.  The existing
DegreeSample, DenseCore, SpectralStructure, and OverlapDense verifiers were
also rerun successfully.

The SHA-256 of `Submission/Spec.lean` before and after this work is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
