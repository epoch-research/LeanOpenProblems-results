# Universal degree-adaptive sampling and the joint-routing gap

## Verdict

This note does **not** prove or disprove the Erdős–Gallai linear cycle/edge
partition conjecture.  It establishes a universal *reservoir* lemma and a
precise obstruction to two natural sampling rules; neither supplies the
missing joint source selection, edge-disjoint routing, or repacking theorem.
All arguments here are paper proofs, not Lean formalizations.  No priority
claim is made.  `Submission/Spec.lean` is unchanged.

We write `tau(H)` for the least number of simple cycles and singleton edges
in an edge partition.  The only partition input below is the established
Conlon–Fox–Sudakov (CFS) theorem: for fixed `0<epsilon<1` and `Gamma`, a
graph satisfying `e(U)<=Gamma |U|^(2-epsilon)` for every `U` has
`tau(H)=O_{epsilon,Gamma}(|V(H)|)`.  Its density hypothesis is hereditary;
`tau` itself is not assumed monotone.

## 1. A universal geometric-mean degree sample

**Theorem 1.** Fix `0<delta<1`, an integer `Q>=1`, and `eta>0`. There are
`epsilon=delta/16` and `K=K(delta,Q,eta)` with the following property. In
any finite simple graph `G`, let `d_v` be its original vertex degrees, and
independently retain each edge `uv` with any probability at most

\[
                   (d_u d_v)^{-\delta/2}.                       \tag{1}
\]

For the resulting `R` there is a sample-dependent set `Z` such that

\[
 \Pr(v\in Z)\le\eta d_v^{-Q}\quad(d_v>0),\qquad
 \mathbb E\,|E_R(Z,V)|\le
       \eta\sum_{v:d_v>0}d_v^{1-Q},                            \tag{2}
\]

and the graph `R-Z` is `(epsilon,K)`-locally sparse.  Here `E_R(Z,V)`
means all sampled edges with at least one end in `Z`. Isolates do not
belong to `Z`. In particular, for any fixed `a,theta>0`, a suitable choice
of `eta` gives `|E_R(Z,V)|<=a n` with probability at least `1-theta`,
uniformly in `n` and `G`. On that same event, **every** subgraph `J` of
the raw sample has

\[
 \tau(J)\le B_{\delta,Q,\eta}|V(J)|+|E(J)\cap E_R(Z,V)|
           \le B_{\delta,Q,\eta}n+a n.                         \tag{3}
\]

More generally, fix `0<theta<=1` and write `ell=min(d_u,d_v)`,
`h=max(d_u,d_v)`. The interpolating rule
`p_uv=(ell^(1-theta) h^theta)^(-delta)` is dominated by (1) with
`delta` replaced by `delta'=2delta min(theta,1/2)`. Thus it has the same
universal guarantee, with constants depending on `theta`. This includes
both the geometric-mean rule (`theta=1/2`) and the maximum-degree rule
(`theta=1`), but not the lower-degree rule `theta=0`. If every edge instead
satisfies `h<=ell^C` for some fixed `C>=1`, the lower-degree rule *is*
dominated by (1) with `delta'=2delta/(C+1)`, and the theorem applies.

There is no order/degree comparison and no assertion that the actual raw
sample is itself locally sparse. The alteration certifies the raw sample;
physically removing it before routing can destroy connectivity. However,
one may adjoin any fixed number `t` of forests of `G` to `R` and still have
an `O(n)`-edge sparsity alteration: retain the forest edges, delete only the
other edges of `E_R(Z,V)`, and use the local-sparsity constant `K+t`. In
particular, adjoining a spanning forest gives a reservoir, and even an
altered sparse reservoir, that is connected within every original component.
This alone does not supply simultaneous edge-disjoint routes or control the
number of source/connector intersections.

### Proof

Set `p=2-epsilon`. Call a **nonempty** `S` bad if
`e_R(S)>K(|S|-1)^p`, and let `Z` be the union of all inclusion-minimal bad
sets. For `K>=1`, bad sets have size at least three. If `S` is a minimal
bad set of size `s`, then `F=R[S]` is connected: otherwise its proper
components `S_i` satisfy
`sum_i (|S_i|-1)^p <= (s-1)^p`.  Minimality also implies

\[
 \delta(F)>K\bigl((s-1)^p-(s-2)^p\bigr)
          \ge K(s/3)^{1-epsilon}.
\]

Put `k=floor(K(s/3)^(1-epsilon))`. For `K>=2`, `k>=K s^(1-epsilon)/6`.
If `k>s-1` no such `F` exists. Otherwise `F` has a spanning tree of maximum
degree at most

\[
 B=\lceil 2s/k\rceil+2.                                         \tag{4}
\]

For completeness, (4) follows from Win's spanning-tree theorem: a connected
graph `X` with `c(X-S)<=(B-2)|S|+2` for every `S` has a spanning tree of
maximum degree at most `B`.  The theorem is stated in
`/corpus/src/1602.05922/1602.05922.tex:398-407`. For our `F`, if
`|S|>=k/2`, the right side is at least `s+2`. If `0<|S|<k/2`, each
component of `F-S` has more than `k/2` vertices, so there are fewer than
`2s/k<=B-2` components. The case `S=empty` follows from connectedness.

Let `beta=delta(1-epsilon)/2-epsilon>0`, and define

\[
 r_\eta=\max\left\{1,\frac{\ln(3/\eta)}{3\ln 3}\right\},\quad
 K=\left\lceil\max\left\{12,\sqrt{576/\delta},
       \frac{48(Q+3)}{\delta},\frac{4(1+r_\eta)}{\beta}\right\}\right\rceil.
\]

Since `epsilon<1/2`, these choices give, for all `s>=3`,

\[
 \frac{\delta k}{4}\ge B+Q,
 \qquad B\le\frac{12}{K}s^{epsilon}+3.                         \tag{5}
\]

Indeed, `delta K/48>=12/K` and `delta K/48>=Q+3`, while
`s^(1-epsilon)>=s^epsilon` and `s^(1-epsilon)>=1`.

Fix a vertex `v`, an abstract labeled `s`-vertex graph `F` of minimum degree
at least `k` and `m` edges, and one of its spanning trees `T` of maximum
degree at most `B`. For an injective embedding of `F` into `G` rooted at
`v`, all image degrees are at least `k`. Independence and (1) give

\[
 \Pr(F\subseteq R)
 \le k^{-\delta m/2}\prod_{x\in V(F)}d_{\phi(x)}^{-\delta d_F(x)/4}.
                                                                    \tag{6}
\]

Sum (6) over embeddings. After discarding the condition on the non-tree
edges and allowing non-injective tree maps, summation from the leaves to the
root gives at most `d_v^(-Q)` for the product: a vertex has at most `B`
children, at most `d_w` choices per child, and weight at most
`d_w^(-B-Q)`. Thus the sum is at most `d_v^(-Q) k^(-delta m/2)`.

There are at most `s^(s-2)` labeled trees and `binom(M,m)` labeled graphs
with `m` edges, where `M=binom(s,2)`. Let
`t=floor(K(s-1)^p)+1` and `y=k^(-delta/2)`. Since
`t>=K s^(2-epsilon)/4`,

\[
 {eMy\over t}\le 2eK^{-1}(K/6)^{-\delta/2}s^{-\beta}
                 \le \tfrac12 s^{-\beta}
\]

for large enough `K`. Using `binom(M,m)<= (eM/m)^m`, the union bound over
`m>=t` and the trees is at most

\[
 2d_v^{-Q}s^{s-2}s^{-\beta t}
 \le 2d_v^{-Q}s^{-(\beta K/4-1)s}.                            \tag{7}
\]

By the displayed choice of `K`, `r:=beta K/4-1>=r_eta>=1`; hence

\[
 \sum_{s\ge3}2s^{-rs}\le\frac{2\,3^{-3r}}{1-3^{-r}}
                         \le 3\,3^{-3r}\le\eta.
\]

Thus the sum of (7) over `s>=3` is at most `eta d_v^(-Q)`. This proves
the first part of (2); summing original degrees over marked vertices proves
the second, without assuming independence of the marking and the sample
degrees.

No subset of `V\Z` is bad, since any bad set contains a minimal bad set.
Therefore `R-Z` is locally sparse. For (3), apply CFS to the *actual*
`J-Z` and take its remaining sampled edges as singletons. Markov's inequality
and `sum_{d_v>0}d_v^{1-Q}<=n` give the stated probability. □

## 2. The natural lower-degree/strength sample can fail the same certificate

Fix `0<delta<1`. Let `a` tend to infinity through odd integers and let
`b` be divisible by `(a-1)(a+1)` and satisfy `b>=2^(a^2)`. Put
`G=K_{a,b}`, with sides `A,B`, and `n=a+b`. Every edge has strength exactly
`a`: the whole graph is `a`-edge-connected and its `B` endpoint has degree
`a`. Thus sampling with either `min(d_u,d_v)^(-delta)` or the original
strength rule `kappa_G(uv)^(-delta)` is independent sampling with
`q=a^(-delta)`.

First, the following deterministic bound is useful. For fixed
`0<epsilon<1` and `Gamma`, any `(epsilon,Gamma)`-locally sparse subgraph
`J` of `K_{a,b}` has

\[
 |E(J)|\le L b+a^2 2^a,\qquad
 L=\left\lceil(\Gamma 2^{2-epsilon})^{1/epsilon}\right\rceil. \tag{8}
\]

Indeed, group vertices of `B` by their exact `J`-neighborhood
`X subset A`. If `|X|=r>L` and the group has at least `r` vertices, those
vertices and `X` induce a `K_{r,r}`, contradicting sparsity. Every
high-degree type therefore contains fewer than `a` vertices; the total
number of high-degree edges is at most `a^2 2^a`. All other `B` vertices
contribute at most `L` edges each.

Chernoff concentration gives, with probability tending to one,

\[
 |E(R)|=(1+o(1))ba^{1-\delta}=\omega(n),\qquad
 \Phi_G(R):=\sum_{e\in R}1/\kappa_G(e)
             =(1+o(1))ba^{-\delta}=o(n).                       \tag{9}
\]

By (8), **every** deletion making `R` fixed-parameter locally sparse must
remove `(1-o(1))ba^(1-delta)=omega(n)` edges. This remains true with fully
adaptive deletions, and despite the sampled edges' `o(n)` original
inverse-strength mass. Thus neither this strength-adaptive nor this
lower-degree-adaptive independent sample has a universal `O(n)`-edge
local-sparsity alteration. The same example rules out covering the sample by
a fixed number of fixed-parameter locally sparse subgraphs plus `O(n)`
exceptional edges: their union is itself fixed-parameter locally sparse.

This is not a decomposition lower bound. In fact **every** subgraph of
`K_{a,b}` has a partition into at most `3n` cycles and singletons: group
`B` vertices by their exact neighborhood in `A`, partition each resulting
complete bipartite graph using at most `3(|X|+|B_X|)/2` pieces, and sum.
Here `a2^a=o(b)`. For the bipartite bound, remove at most one vertex from
each odd side, paying at most the sum of the side sizes in singletons. If
a side is then empty, stop. Otherwise, if the remaining sides have sizes
`2r<=2s`, the `s` cycles indexed by
`j=0,...,s-1` have consecutive vertices

\[
 (x_{2i},y_{2(j+i)},x_{2i+1},y_{2(j+i)+1})_{i=0}^{r-1},
\]

with `y`-indices modulo `2s`. They are simple and use every edge exactly
once. Thus the bound and the later even-balanced Hamilton decomposition are
constructive. A sparse-density certificate is strictly stronger than the
ambient hereditary cheap-reservoir property on this example.

## 3. The larger-degree sample and the unresolved joint choice

On the same `G`, every fixed `theta>0` interpolating rule above samples an
edge with `q=a^(-delta(1-theta))b^(-delta theta)`. Its expected edge count
is `b a^(1-delta(1-theta))b^(-delta theta)=o(b)`, so `|R|=o(b)` with high
probability, by Markov. In particular this applies to the geometric-mean
and maximum-degree rules.

The following deterministic construction works for **every** edge set `R`,
not just random ones. Write `B_0` for vertices of `B` with no incident edge
in `R`. Then `G-R` has a Lovász-sized path/cycle partition, at most `n/2`
pieces, containing at least

\[
 \frac{|B_0|-a}{2}\ge\frac{b-|R|-a}{2}                         \tag{10}
\]

edge-disjoint paths of length `2a`, with pairwise distinct endpoints in
`B_0`. No other path in the partition ends at one of these endpoints.

To prove this, split all but fewer than `a+1` vertices of `B_0` into blocks
of size `a+1`. Each `K_{a,a+1}` has `(a+1)/2` Hamilton paths with all
`B` endpoints distinct: adjoin one `A` vertex, decompose the even
`K_{a+1,a+1}` into Hamilton cycles using the formula above, and delete the
new vertex. These are the designated long paths.

Put the fewer than `a+1` unused `B_0` vertices in `T`. Group the vertices
of `B\B_0` by their exact source neighborhood `X subset A`, with `k=|X|`.
When `k` is odd, clear every full block of `k+1` group vertices with
`(k+1)/2` paths by the same construction. When `k` is positive and even,
clear the largest even-size group of at least `k` vertices with half as
many cycles by the formula above; put any exceptional vertices in `T`.
Groups with `k=0` are cleared at zero cost. Apply Lovász to the actual
remaining source graph on `A union T`. Every cleared group costs at most
half its `B`-vertex count, while the last graph costs at most `(a+|T|)/2`;
since the cleared groups and `T` partition `B`, the total is at most
`(a+b)/2`. Additional paths have endpoints outside the designated `B_0`
vertices.

Consequently, for the sampled `R`, there are `(1-o(1))b/2` such paths and
`(1-o(1))ab=omega(n)` distinct source edges on them. **None** has any
reservoir link, since its endpoints are isolated in `R`. Their designated
endpoint load is one. The saturated-core reselector used in the bridge note
also retains every designated path in full: the non-designated paths avoid
all designated `B_0` vertices, and, inductively, each designated path's
unique endpoints remain available when it is processed. This obstructs
that prescribed Lovász-sized source partition, not the choice of a
different source, adding a spanning forest to the reservoir, or different
trimming and repacking.

The obstruction is only to **prescribed** paths, not to all joint choices.
Reserve instead all edges incident to two vertices of `A`. Partition the
remaining `K_{a-2,b}` into length-`2(a-2)` paths with distinct `B`
endpoints, using blocks of `a-1`. Connect each through one reserved
`A` vertex, and pay the other star's edges singly. This is an actual
`3b/2`-piece partition; the two-star reserve is locally sparse and all
connector and source edges are disjoint.

Thus the universal lemma in §1 genuinely constructs a cheap raw reservoir,
but neither it nor the original-strength rank sum produces a compatible
source family.  The favorable correlated choice in this example does not
extend automatically to arbitrary graphs.  Moreover,
`RoutingDichotomy184Research.md` gives a different residual where a locally
sparse sample mixes well inside large regions, yet a load-one long-path
family with an `O(n)` completion cannot be individually routed even after
any `O(n)` exceptional deletions. `JointBridge184Research.md` supplies a
valid restricted spectral theorem, but its layer-capacity condition still
requires a relation such as `d >= (ln n)^(2+xi)`; high-girth graphs show that
arbitrary far-apart demands cannot replace this hypothesis.

The remaining universal gap is therefore a **non-circular, simultaneous**
selection/repacking theorem: construct a source partition and globally
edge-disjoint connector layers (or group paths by another mechanism), while
paying actual leftover edges and source/connector intersections, and while
amortizing nested/overlapping choices against a valid global budget. An
existence statement that simply starts with a known `O(n)` cycle partition
would restate the conjecture rather than prove it.


## Verification

`python3 Submission/UniversalSampleGap184Verify.py` checks actual path,
cycle, singleton, neighborhood-type edge ownership, and four explicit
Lovász-sized sources with isolated reservoir endpoints. It also checks
selected inequalities for the explicit sampling constants.
It performs no large enumeration and is not a proof of the universal or
asymptotic statements. The Win and CFS inputs were checked against the
cited local sources. The unchanged `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
