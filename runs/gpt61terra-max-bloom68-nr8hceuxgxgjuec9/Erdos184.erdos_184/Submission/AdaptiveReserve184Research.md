# Adaptive sparse reserves: a joint odd-reserve obstruction and random-tree failure

## Status

This note does **not** prove or disprove Erdős 184.  It gives unconditional
counterexamples to several concrete **strengthenings** of the proposed joint
reservoir construction.  In particular, the obstruction in Sections 2–4
quantifies over **every** all-odd reserve and **every** compatible choice of
source paths and cycles; it is not merely a bad prescribed path partition or
a bad fixed tree.  It persists in a 2-connected family with `Theta(n^2)`
edges, even though that family has an all-odd spanning tree and an explicit
optimal cycle decomposition with a different sparse reserve.  A many-block
variant forces **linearly many even-degree vertices in every compatible
reserve**, not merely one exception.  Thus these are **not** counterexamples
to the unrestricted conjecture or to arbitrary sparse reserves.  Section 6
separately analyzes uniform random spanning trees.

The general odd-reserve graph obstruction in Section 2 and the concrete
12-vertex example, including its two-edge escape certificate, are also
kernel-checked in `AdaptiveReserve184ResearchGraph.lean` and
`AdaptiveReserve184ResearchConcrete.lean`.  They concern actual simple paths,
cycles, and edge-disjoint links, not just their numerical shadows.
`AdaptiveReserve184Research.lean` separately checks the arithmetic, and
`AdaptiveReserve184ResearchBase.lean` checks the finite graph data.  The
two-sum, dense-family, and random-tree arguments are paper proofs; neither they
nor the unrestricted conjecture are Lean-formalized.  The Python verifier
checks explicit partitions and finite instances using only the standard library.
No literature-wide claim of priority is made.  `Submission/Spec.lean` was not
edited.

The requested prior files were read.  In particular,
`ForestTransversal184Research.md` explains the fixed-forest and matroid
transversal conditions; `EndpointBalance184.lean` proves logarithmic-load
reselection and a linear-cost repacking of the erased graph, **not** the
closing of the retained paths; and `PathInterlacing184Research.md` explicitly
allows link/source intersections and warns against independently repairing
fixed path components.  The constructions below address the additional
freedom to choose the reserve and paths together, but only for the clearly
identified restricted strategies.

## 1. The exact closing accounting and its scope

All graphs are finite and simple.  Paths and cycles are simple and nonempty,
and a partition is an **edge partition**.  Let `R subset E(G)`, put
`H=G-R`, and suppose `H` is partitioned into `c` cycles and paths
`P_1,...,P_p`.  For each `P_i` suppose there is a simple path `Q_i` in `R`
with the same two endpoints, and suppose the `Q_i` are pairwise edge-disjoint.
The paths may share vertices with each other, and `Q_i` may meet `P_i` or any
other source path internally.

**Closing lemma.** These data give a cycle/single-edge partition of `G`
with at most

\[
 c+|R|                                                        \tag{1}
\]

pieces.  If `G` is even, the partition can be chosen cycle-only.

**Proof.** The union of the two edge-disjoint paths `P_i,Q_i` is even.
In any simple-cycle partition of that union, each cycle uses a `Q_i` edge,
since `P_i` alone contains no cycle.  Hence it costs at most `|Q_i|` cycles.
Perform this for every `i`, retain the `c` old cycles, and take unused `R`
edges as singles; (1) follows.  In an even `G`, the unused part of `R` is
also even, so partition it into cycles instead.  Internal vertex intersections
never cause an edge to be counted twice. ∎

This sufficient condition is itself equivalent in strength to the original
linear conjecture when asserted universally with fixed linear constants.
Indeed, if every `G` has a cycle/edge partition of at most `Cn` pieces, put
one edge of each cycle and every singleton edge in `R`.  Each cycle becomes a
source path linked by its chosen edge, and `|R|` and the number of source
paths are at most `Cn`.  The converse is (1).  This is an equivalence of
existence statements, **not** a construction from Lovász's theorem.  The
results below disprove particular additional requirements on `R`, not this
unrestricted equivalence.

For an even `G`, making `H` odd at **every** vertex is equivalent to making
`R` odd at every vertex.  This is stronger than requiring the nonisolated
vertices of `H` to be odd; allowing isolated or even-degree vertices can be
essential.

## 2. A universal obstruction to all-odd joint reserves

Write `d_X(v)` for degree in edge set `X`, and let `g>=3`.  Say `G` has
girth at least `g` when every simple cycle has at least `g` edges.

**Odd-reserve counting theorem.** Let `G` be even, have `n` vertices,
maximum degree at most 4, girth at least `g`, and `m` edges.  If

\[
                         2m<gn,                               \tag{2}
\]

then there is **no** reserve `R` with odd degree at every vertex and no
path/cycle partition of `G-R` whose path endpoints have pairwise
edge-disjoint links in `R`.  There is no bound on `|R|`, on the number of
source cycles, or on the number of source paths in this assertion.  The
reserve need not be a forest.

**Proof.** Suppose such data exist.  At a vertex `v`, let `s(v)` be the
number of source paths ending there.  Source cycles contribute even degree,
so `s(v) = d_H(v) (mod 2) = 1 (mod 2)`.  Distinct source-path endpoints
use distinct `H` edges, and their links use distinct `R` edges at `v`.
Therefore

\[
  1\le s(v)\le\min\{d_H(v),d_R(v)\}=1.
\]

The last equality holds because the two positive odd degrees sum to at most
4.  Thus `s(v)=1` at every vertex and `2p=n`.

Each `P_i union Q_i` is a nonempty even graph, so it contains a simple cycle
and uses at least `g` edges.  These unions are pairwise edge-disjoint, even
when they share vertices.  Consequently `m>=g p=gn/2`, contradicting (2). ∎

For example, every triangle-free even graph of maximum degree at most 4
with `m<2n` satisfies (2) for `g=4`.  Every even graph with at least one
vertex, maximum degree at most 4, and girth at least 5 satisfies (2)
automatically.  This is a joint obstruction: neither changing `R` inside the
all-odd class, allowing arbitrary source repacking, nor permitting internal
link intersections can help.
The unrestricted problem still allows `R` with even or zero degrees.

### A 2-connected example with *both* chosen sides connected

Let `A={a_0,...,a_5}`, `B={b_0,...,b_5}`, and indices on `A` be modulo 6.
Let `H_0` be the six-cycle on `A` plus the six pendants `a_i b_i`.  Let
`T_0` be the five-edge path `b_0 b_1 ... b_5` plus the six edges `a_i b_f(i)`,
where

\[
              (f(0),...,f(5))=(2,4,0,1,0,3).
\]

Put `G_0=H_0 union T_0`.  The two edge sets are disjoint.  `H_0` is
connected and all its degrees are odd.  `T_0` is an all-odd spanning tree:
the `a_i` and `b_5` have tree degree 1, and the other five `b_i` have tree
degree 3.  The even graph `G_0` has `n=12`, `m=23`, eleven degree-4 vertices,
and one degree-2 vertex.

It is 2-connected: after deleting an `a_i`, the remaining `A`-path and all
`B` vertices are connected through the intact `B`-path; after deleting a
`b_i`, the `A`-cycle and every other `b_j` remain connected via pendants.
It is triangle-free: the `A`-neighbors of each `b_j` are independent on the
`A`-cycle, and the two `B`-neighbors of any `a_i` are nonconsecutive on the
`B`-path.  Thus (2) applies, and **no** all-odd reserve `R`, not just `T_0`,
can be routed, irrespective of how `G_0-R` is partitioned.

For `T_0` the Lovász-tight source partition is visible explicitly:

```text
b0-a0-a1-b1,  b2-a2-a3-b3,  b4-a4-a5-b5,
a1-a2,        a3-a4,        a5-a0.
```

Its six paths use every vertex exactly once as an endpoint.  The theorem
says that no other partition and no different all-odd `R` can close them
all either.  In particular, connectedness of both independently chosen sides
and the all-odd Lovász conclusion do not imply compatibility.

This is not a graph obstruction.  With `a_i=i` and `b_i=6+i`, the two cycles

```text
(0,6,4,10,11,5,9,3,7,1,2,8)
(0,1,10,9,8,7,6,2,3,4,5)
```

partition `G_0`.  Reserve `06` and `01`; their union is a two-edge star,
the two complementary paths are linked by those individual reserve edges,
and two cycles are optimal because some vertex has degree 4.  Here the
reserve and the residual are **not** all-odd.

## 3. Colored cycles and an even-order two-sum

The next lemma isolates the precise property preserved by a two-sum.  Color
`R` red and `H=G-R` blue.  Call a simple cycle **good** if its circular color
word has at most one red run, equivalently at most two color transitions.
All-red and all-blue cycles are good.

**Colored-cycle equivalence.** For even `G`, a path/cycle partition of `H`
with pairwise edge-disjoint red links exists, with no bound on the number of
pieces, if and only if `G` has a simple-cycle partition into good cycles.

**Proof.** Given a source path and its link, orient both from their common
start to their common finish.  Take the first subsequent vertex of the source
path that lies on the remaining link.  The two initial subpaths have disjoint
interiors and form a simple cycle.  Remove those subpaths and repeat.  Every
resulting cycle has a single contiguous link segment.  Retain old blue cycles;
the unused red graph is even and can be partitioned into red-only cycles.

Conversely, on each mixed good cycle, its blue edges are one nontrivial
simple path and its red edges are one nontrivial simple path with the same
endpoints.  Use the blue part as a source and the red part as its link.
All-blue cycles are old source cycles; all-red cycles remain unused in `R`.
All edges and links are disjoint. ∎

Let `G_1,G_2` be vertex-disjoint even graphs with edges `e_1=ab` and
`e_2=st`.  Their **two-sum** here deletes `ab,st` and adds `as,bt`.  It is
simple and even.  If the original graphs are 2-connected, so is the two-sum:
after deleting a vertex, each component of either punctured block contains
one of its two terminals and is connected to the other block by a surviving
interface edge.

**Two-sum preservation theorem.** Suppose `|V(G_1)|` is even and `G_1`
has no routable all-odd reserve, even with arbitrarily many source pieces.
Then its two-sum with any even `G_2` also has no routable all-odd reserve.
This conclusion does not depend on the number of reserve edges.

**Proof.** Assume a global reserve `R` has odd degree everywhere.  Summing
its degrees on `V(G_1)` shows that the number of red edges among `as,bt` is
even.  Thus these two interface edges have the same color `z`.  Give `G_1`
the restricted coloring, with the virtual edge `ab` colored `z`.  At `a,b`
this replaces one interface edge by one virtual edge, so the restricted red
degrees are all odd.

By the colored-cycle equivalence, a successful global certificate gives a
good cycle partition.  Every simple cycle crosses the two-edge cut either
zero times or twice.  Exactly one partition cycle uses both interface edges;
replace its entire outside-block segment by `ab`.  The projected cycles
partition `G_1`.  The compressed circular color interval starts and ends in
color `z`, so replacing it by the single color `z` cannot increase the number
of color transitions.  Thus every projected cycle is good, contradicting the
hypothesis on `G_1` by the same equivalence. ∎

We also use the following exact, unrestricted cycle identity.  For even
blocks and edges as above, let `tau_circ` be the minimum number of simple
cycles in an edge partition.  Then

\[
 \tau_{\circ}(G_1\oplus_2G_2)
  =\tau_{\circ}(G_1)+\tau_{\circ}(G_2)-1.                    \tag{3}
\]

To prove the upper bound, splice the two cycles containing the removed edges;
the two remaining paths and the interface edges form one simple cycle.  For
the lower bound, project the unique crossing cycle of any partition to each
block, as above.  The projected cycle counts sum to one more than the original
count.  This identity is independent of the red/blue obstruction.

## 4. A dense, 2-connected infinite joint obstruction with an optimal escape

Fix `k>=3`.  Apply the preceding two-sum to `G_0` at the tree edge
`a_0 b_2` (`08` in the numerical labels) and the following even graph `B_k`.
Let its vertices be

\[
 c_0,\ldots,c_{k-1},d_0,\ldots,d_{k-1},
\]

with indices modulo `k`, and let

\[
 B_k=K_{2k}-\{c_i d_{i+1}:0\le i<k\},\qquad e_2=c_0c_1.
\]

Thus `B_k` is `(2k-2)`-regular and 2-connected.  Delete `08,c_0c_1` and add
`0c_0,8c_1`; call the result `G_k`.  It has

\[
 |V(G_k)|=12+2k,\qquad |E(G_k)|=23+2k(k-1),                 \tag{4}
\]

is even and 2-connected, and has `Theta(n^2)` edges.  By the two-sum theorem,
**no all-odd reserve of any size is compatible with any source partition**
of `G_k`.  This is an obstruction to an all-odd residual on the entire
vertex set, not to a general sparse reserve.

The all-odd class is nonempty even under the stringent requirement that the
reserve be a spanning tree.  In `B_k` take the odd unicyclic graph `D`
consisting of the cycle `c_0 c_1 ... c_{k-1} c_0` and the spokes `c_i d_i`.
All these edges belong to `B_k`, and `c_0c_1` is on its unique cycle.  Set

\[
 R_{\rm odd}=(T_0-\{08\})\cup(D-\{c_0c_1\})
              \cup\{0c_0,8c_1\}.                              \tag{5}
\]

`T_0-08` has two components and `D-c_0c_1` is a tree; the two new edges
join both components to it.  Hence (5) is a spanning tree.  Replacing the
removed edge by an interface edge preserves the original odd reserve degree
at each of the four terminals, so every degree in `R_odd` is odd.  Since
`G_k` is even, `G_k-R_odd` is odd at all `12+2k` vertices.  Lovász therefore
provides exactly `(12+2k)/2` source paths, with every vertex an endpoint
once and no source cycles; nevertheless no such paths, and in fact no path
partition at all, can be linked through **any** all-odd reserve.

### Explicit optimal compatible reserve after dropping the odd restriction

The graph `B_k=K_{2k}-M` has a partition into `k-1` Hamilton cycles for any
perfect matching `M`.  One construction is as follows.  Relabel the vertices
as `{infinity} union Z_q`, `q=2k-1`, so that `M=F_0`, where

\[
 F_t=\{\{\infty,t\}\}\cup
     \{\{t+i,t-i\}:1\le i\le k-1\}\quad(t\in\mathbb Z_q).
\]

The `F_t` are disjoint perfect matchings partitioning `K_{2k}`: a finite edge
`xy` occurs at the unique `t=(x+y)/2`.  Every `F_t union F_{t+1}` is one
Hamilton cycle.  Indeed, on finite vertices alternating its two reflections
translates by 2; since `q` is odd, a component avoiding `infinity` would
contain all residues, impossible.  Pair `F_1,F_2`, `F_3,F_4`, and so on.

Let `L` be the unique one of these Hamilton cycles containing `c_0c_1`.
Splice `L` with the first displayed cycle of `G_0` through the two interface
edges.  Keep the second `G_0` cycle and the other `k-2` Hamilton cycles.
This gives exactly `k` simple cycles partitioning `G_k`.  By (3), this is
optimal: `tau_circ(G_0)=2` and `tau_circ(B_k)=k-1` by the degree bound and
the displayed Hamilton decomposition.  For an even graph the optimum with
cycles **and singleton edges** is the same, because the singleton-edge graph
is even and can be replaced by cycles without increasing the piece count.

Reserve `01` from the second base cycle, `0c_0` from the spliced cycle, and
one edge incident with `c_0` from each other Hamilton cycle.  The resulting
`k` edges form a bistar forest.  Each of the `k` cycles contains exactly one
of them, so deleting those edges gives `k<=|V(G_k)|/2` source paths, each
linked by its own one-edge reserve path.  This is a fully explicit joint
`O(n)` certificate and optimal partition for the family, using the freedom
that the all-odd strategy forbids.

### Linearly many even-degree vertices are unavoidable

The obstruction can be made quantitative, without losing 2-connectedness,
global density, an all-odd spanning tree, or an optimal sparse certificate.
Let `t>=2`, put `k=t+1`, and start with the same core
`B_k=K_{2k}-\{c_i d_{i+1}\}`.  For every `0<=i<t`, take a vertex-disjoint
copy of `G_0`, delete its edge `a_0 b_2`, delete the core edge `c_i d_i`,
and add the two edges `a_0 c_i,b_2 d_i`.  These core edges are present and
pairwise vertex-disjoint.  Let the resulting graph be `F_t`.  Repeated
2-sums show that it is even and 2-connected, with

\[
 |V(F_t)|=14t+2,\qquad |E(F_t)|=2t^2+25t=\Theta(n^2).        \tag{5a}
\]

**Linear-exception theorem.** For every reserve `R`, of **any** size, if
`F_t-R` has a path/cycle partition with pairwise edge-disjoint links in `R`,
then at least `t=(n-2)/14` vertices have even reserve degree.  They can be
chosen one in each copy of `G_0`.

**Proof.** Each copy of `G_0-08` has exactly the two displayed interface
edges.  If all twelve of its vertices had odd global reserve degree, summing
those degrees would force its two interface edges to have the same color.
Project the global good-cycle partition to this block, replacing the outside
segment of its unique crossing cycle by `08` in that color.  As in Section 3,
the projected red degrees are all odd and all projected cycles are good,
contradicting the base obstruction.  The blocks are vertex-disjoint, so each
contributes a distinct even-degree vertex. ∎

Since `F_t` is even, these vertices also have even residual degree; some
could be **isolated**.  Consequently this rules out a residual odd at all
but `o(n)` vertices, but does **not** rule out a residual whose nonisolated
vertices alone are all odd.  If one starts from any all-odd reserve `R_0`,
each edge in the symmetric difference `R △ R_0` changes the parity of at most
two vertices; therefore every successful `R` obeys

\[
 |R\triangle R_0|\ge t/2=(n-2)/28.                            \tag{5b}
\]

This is a linear repair-distance lower bound even with completely adaptive
source paths and without a forest requirement on the repaired reserve.  It
still permits the `O(n)` modifications and exceptions allowed by a general
linear-reservoir method.

The initial all-odd class is again nonempty.  In the core take the path

```text
c_t,c_0,c_1,...,c_{t-1},d_0,d_1,...,d_t.
```

For `t>=2` all its edges survive the matching deletion and the removal of
`c_i d_i`.  Combine it with `T_0-08` in each block and all `2t` interface
edges.  Each of the two components of a block forest attaches once to the
core path, so the result is a spanning tree.  Its core internal vertices
`c_i,d_i` for `i<t` have degree 3, its two core endpoints have degree 1, and
each block vertex retains its original odd `T_0` degree.  Thus it is an
all-odd spanning tree, to which the Lovász all-odd path theorem applies.

Nevertheless `F_t` has an explicit **optimal** `2t`-cycle partition and a
compatible `2t`-edge forest reserve.  Decompose `B_k` into its `t` Hamilton
cycles as above.  Replace each selected edge `c_i d_i` by the corresponding
interface edges and the `a_0`–`b_2` path obtained by deleting `08` from the
first displayed cycle of `G_0`.  Each expanded core cycle is simple, even
if it receives several detours, because the blocks are disjoint.  Keep the
second base cycle in each block.  This gives `2t` cycles.

For the matching lower bound, any cycle partition has exactly one cycle
crossing the two-edge cut of each block.  At `a_0` that cycle uses one
interface edge and one of the three remaining block edges; the other two
edges at `a_0` require a separate cycle lying entirely in that block.  These
give `t` distinct local cycles.  The core vertex `c_t` has degree `2t`, so
another `t` cycles contain it, none of them local.  Thus `2t` is optimal.
Choose one edge incident to `c_t` on each expanded core cycle, and the edge
`a_0a_1` on each local base cycle.  The chosen edges form a forest, one per
cycle; deleting them gives `2t` source paths with one-edge links.  Hence the
quantitative parity obstruction coexists with a concrete optimal joint
construction and is not an Erdős–Gallai counterexample.

## 5. Component-cut capacity is not sufficient

For arbitrary `G,R`, put `H=G-R`.  For `S subset V`, let

\[
 t_H(S)=\#\{\text{components }K\text{ of }H:
                  |E(K)\cap\delta_H(S)|\text{ is odd}\}.
\]

Any source path/cycle partition with edge-disjoint links necessarily satisfies

\[
                       t_H(S)\le |\delta_R(S)|                 \tag{6}
\]

for every `S`.  In an odd-crossing source component, endpoint parity forces
at least one source path whose endpoints are separated by `S`; its link must
use a reserve cut edge.  Different components give different paths, and the
link edges cannot be reused.  The source may contain cycles, and link/source
vertex intersections are allowed.

Condition (6) can hold for *all* cuts and still be useless.  In the base
example above, both `H_0` and `T_0` are connected, so `t_H(S)<=1` and every
nontrivial cut of `T_0` has capacity at least 1.  Nevertheless the odd-reserve
counting theorem rules out every path partition and linkage.  Thus checking
component parities, ordinary cut capacity, or independent existence of two
odd path decompositions does not establish the desired joint choice.

A second, small example has **both sides trees**, with a direct matching
proof.  On vertices `0,...,9` let

```text
T = {03,15,16,17,25,34,36,58,69}
H = {05,12,24,29,39,47,48,56,59}.
```

Both are edge-disjoint spanning trees with all degrees odd; their union is a
2-connected even graph.  Both connectedness and (6) hold.  Yet no partition
of `H` into paths admits disjoint `T`-links, even if more than five paths are
allowed.  To see this, every endpoint load is odd and at most the minimum of
its two degrees.  That minimum is 1 except at vertex 5, where it is 3.  Thus
the load at 5 is either 1 or 3.

* If the load is 1, the ten endpoints form a perfect matching `M`.  Every
  fundamental cut of either tree must be crossed by exactly one pair of
  `M`.  The two `T`-cut triples `{0,3,4}`, `{2,5,8}` and two `H`-cut triples
  `{0,5,6}`, `{4,7,8}` each contain exactly one matching edge.  Their union
  is the eight vertices other than 1 and 9, and any two triples intersect in
  at most one vertex.  The four required edges are distinct and cover those
  eight vertices, forcing `19` and one of the two matchings
  ```text
  {03,28,56,47,19}   or   {34,25,06,78,19}.
  ```
  The first crosses the `T-16` cut `{1,2,5,7,8}` three times; the second
  crosses the `H-29` cut `{1,2,4,7,8}` three times.  Both are impossible.
* If the load at 5 is 3, all three incident edges of **each** tree terminate
  paths there, so no source or link passes through 5.  The `T` leaves 2,8
  force endpoint pairs `25,85`, while the `H` leaves 0,6 force `05,65`.
  Four distinct pairs cannot use only three occurrences of 5.

This example is again not an unrestricted obstruction: the following three
cycles partition the graph, which is optimal by `d_G(5)=6`:

```text
(0,3,4,2,1,5)  (1,6,3,9,2,5,8,4,7)  (5,6,9).
```

The representatives `03,16,56` form a forest and give a compatible
three-path reserve certificate.

## 6. Uniform random spanning trees fail exponentially often

This section does not impose all-odd degrees on the reserve.  It shows that
choosing a uniform random spanning tree first can fail even when the path
partition is chosen *afterwards* and is completely unrestricted.

Let `r>=2`, `q=2r-1`, and let `Theta_r` consist of the edge `xy` and the
`q` internally disjoint length-three branches

\[
 x-u_i-v_i-y\qquad(1\le i\le q).
\]

It is even, with `n=4r`.  A spanning tree contains exactly one whole `x-y`
branch, and deletes exactly one edge of every other branch.  If `k` of the
broken long branches lose their middle edge `u_i v_i`, then the residual
has `k` isolated-edge components.  Every one crosses every fundamental tree
cut along the intact branch; each forces one linked path.  Hence `k>=2`
already makes routing impossible for **any** residual partition.  In fact
the exact count is

\[
 \Pr_{T\text{ uniform}}(T\text{ routable})=
 \frac{2^{q-2}(q^2+2q+4)}{3^{q-1}(q+3)}
       =O\bigl(q(2/3)^q\bigr).                               \tag{7}
\]

Here “routable” permits any source paths and cycles; the residual happens to
be a forest.  For (7), distinguish the intact branch.

* If `xy` is intact, every residual edge crosses its tree cut.  The residual
  is the union of an `x`-star, a `y`-star, and `k` isolated middle edges.
  If the star sizes are `a,b`, (6) requires
  `k+(a mod 2)+(b mod 2)<=1`.  This is also sufficient: pair star arms at
  each center and use the intact edge for the unique remaining cross-route.
  Since `q` is odd, the number of good trees is
  `2^q+q 2^(q-2)`.
* If one of the `q` long branches is intact, `xy` is a residual edge and
  joins the two stars.  The component-cut count is
  `k+((q-k) mod 2)`, which is at most 1 exactly when `k<=1`.  It is
  sufficient: pair arms at each center, and use `xy` as a singleton, with
  one arm, or with one arm at each end according to the star parities.
  Each link then uses branch-specific tree segments, and at most one uses
  the intact branch.  There are `2^(q-2)(q+1)` good trees per intact long
  branch.

There are `3^q+q3^(q-1)=3^(q-1)(q+3)` spanning trees, giving (7).

### Dense version and a linear repair-distance barrier

Attach `K_{2r+1}` to `Theta_r` at `x` only.  The resulting even graph has

\[
 n=6r,\qquad m=2r^2+7r-2=\Theta(n^2).                       \tag{8}
\]

Uniform spanning trees factor independently across the one-vertex sum.
The isolated middle-gap source components in the theta part remain isolated
in the full residual.  Conditional on the intact branch, their number `k` is
binomial with `q` or `q-1` trials and success probability `1/3`.  Therefore,
without assuming a prescribed source decomposition,

\[
 \Pr(T\text{ routable})
 \le \Pr(k\le1)
 \le r(2/3)^{2r-2}.                                          \tag{9}
\]

The graph has a cut vertex; global edge density here is **not** a
minimum-degree or expansion hypothesis.  It nevertheless shows that a
uniform random spanning-tree reserve is not a universal dense-graph method.

The cut obstruction also survives small *adaptive changes* to the sampled
reserve.  For fixed `G,S`, define the deficiency
`D(R,S)=t_{G-R}(S)-|delta_R(S)|`.  Changing one edge of `R` changes `D` by
at most 2 in absolute value.  Indeed, moving an edge to `H` either stays in
one component or merges two.  For a noncrossing edge the odd-component count
can change by at most 2; for a crossing edge it changes by at most 1 while
cut capacity changes by 1.  Reversing the move proves the same bound for an
edge removed from `H`.

Take `S` to be either side of an edge on the sampled intact theta branch.
Initially `|delta_T(S)|=1` and `t_{G-T}(S)>=k`.  If another reserve `R'` is
routable, (6) and the Lipschitz bound give

\[
                 |R'\triangle T|\ge (k-1)/2.                 \tag{10}
\]

Chernoff's bound gives `k >= (q-1)/6` with probability at least
`1-exp(-(q-1)/24)`, so with that probability **every** successful `R'`
requires at least

\[
             (r-4)/6 = n/36-2/3                               \tag{11}
\]

edge additions/deletions.  The bound applies even if `R'` is not a forest
and all source paths are reorganized globally.  Linear-size changes are
allowed by the intended `O(n)` method, so (11) does not rule it out.

There is an explicit good tree and an optimal linear partition.  In the
theta part keep `xy` and delete all `x u_i` from the tree; the residual is
an `x`-star.  Pair its arms into `r-1` two-edge paths and one single-edge
path.  In the clique reserve the star at `x`; deleting it from a Walecki
Hamilton decomposition of `K_{2r+1}` leaves `r` paths whose star links are
disjoint.  Together these are `2r=n/3` source paths and yield `2r` cycles.
The tree is spanning and `d_G(x)=4r`, so `2r` is the exact cycle/edge
optimum.  Thus (9)–(11) are barriers to a **sampling/repair strategy**, not
a superlinear lower bound for the graph.

## 7. Checks, formalization, and the remaining gap

Run, from `/workspace/leanproject`,

```text
python3 -m py_compile Submission/AdaptiveReserve184ResearchVerify.py
python3 Submission/AdaptiveReserve184ResearchVerify.py --full
lake env lean Submission/AdaptiveReserve184Research.lean
lake env lean Submission/AdaptiveReserve184ResearchGraph.lean
lake env lean Submission/AdaptiveReserve184ResearchBase.lean
lake build Submission.AdaptiveReserve184ResearchConcrete
sha256sum Submission/Spec.lean
```

The verifier checks the actual source, reserve, link, and output edge sets,
including splitting internally intersecting source/link paths.  Its main
finite checks include:

* an explicit interlaced source/link pair and all 12,393 edge-disjoint pairs
  of simple paths with fixed common endpoints on up to seven labeled vertices;
  8,394 of these pairs encounter shared internal vertices in different orders;
* all 4,096 all-odd reserve edge sets of `G_0`; among them 244 are spanning
  trees and 96 of those have connected complements.  The full run also
  independently scans all `2^23` edge subsets by Gray code;
* the dense two-sums for `k=3,4,6,10,20`, including the all-odd spanning
  tree, the bistar certificate and exact `k`-cycle construction; all 262,144
  all-odd edge colorings for `k=3` project to the 4,096 base colorings, with
  64 lifts each;
* the many-block family for `t=2,3,5,10,20`, including all-odd spanning
  trees, 2-connectedness, the `2t`-cycle partitions, the `2t`-edge forest
  certificates, and at least one even reserve vertex in every block; all
  8,192 odd local block colorings at `t=2` also project correctly with
  independently colored outside edges;
* 66,556 binary-word compression cases; the two-tree example, its 81
  routable endpoint matchings in each tree with empty intersection, all 1,024
  component-cut tests, an independent exact path/link-cover dynamic program,
  and its alternative optimal three-cycle partition;
* the exact theta counts for `r=2,3,4,5`; the independent exact path/link
  dynamic program for every tree at `r<=3` (and at `r=4` with `--full`);
  20,000 deterministic deficiency-Lipschitz checks; and the dense-theta
  optimal reserve constructions for `r=2,3,5,10,20`.

The paper proofs, not these finite enumerations, establish the infinite
constructions and amplifications.  All four Lean files compile without
`sorryAx` in the printed axioms:

* `AdaptiveReserve184Research.lean` checks the abstract endpoint/girth arithmetic.
* `AdaptiveReserve184ResearchBase.lean` checks the finite graph data, including
  a breadth-first reachability certificate after each vertex deletion.
* `AdaptiveReserve184ResearchGraph.lean` proves the **full general** Section 2
  obstruction, `no_odd_reserve_path_cycle_partition`, for actual Mathlib
  simple paths, cycles, and edge-disjoint links.  It derives endpoint parity,
  edge capacities, and the girth charge from those data; paths may share
  vertices.  It assumes precisely the displayed graph hypotheses, not an
  unproved endpoint-counting or girth-charge axiom.
* `AdaptiveReserve184ResearchConcrete.lean` instantiates this theorem on the
  12-vertex graph, proves its 2-connectivity and an all-odd spanning tree with
  connected all-odd complement, and checks the alternative two-edge reserve,
  its two source paths and links, and the resulting two-cycle partition.
  The escape reserve has even degree 2 at vertex 0.

The colored-cycle equivalence, the two-sum and dense-family arguments, the
random-tree analysis, and the unrestricted conjecture are not Lean-formalized
here; the first three have paper proofs above.  In particular, formalizing the
all-odd obstruction does not close the universal gap.

The remaining universal gap is still to choose an `O(n)`-edge reserve and
a compatible source partition for **every** graph, or otherwise prove a
universal `O(n)` cycle/edge partition or a superlinear unrestricted
counterexample.  The obstruction does not apply when the reserve has even or
zero degrees at some vertices; the explicit bistar escape demonstrates that
this freedom can be decisive.  No universal adaptive construction, no
superlinear unrestricted lower bound, and no resolution of Erdős 184 is
claimed here.

`Submission/Spec.lean` SHA-256 at verification:
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
