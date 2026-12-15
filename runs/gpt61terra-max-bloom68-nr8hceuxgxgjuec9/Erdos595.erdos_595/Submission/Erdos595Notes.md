# Erdős 595: verified reductions and obstructions

No construction or disproof of the main conjecture is obtained here.  Put
`c = 2^aleph_0` and call a graph **good** if its edges are the union of
countably many triangle-free graphs.  Lean proofs of the central statements
below are in `Submission/Erdos595Partial.lean`; their axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`, not `sorryAx`.

## Edge labels and cuts

A graph is good if and only if there is a map from its edges to `N` with no
monochromatic triangle.  In one direction take the least index of a covering
subgraph containing each edge; in the other take the color classes.  Thus the
original cover can always be made a disjoint edge partition.  The Lean theorem
`countable_union_iff_edge_labeling` uses a labeling of all unordered vertex
pairs, whose values on nonedges are irrelevant.

If `f : V -> {0,1}^N`, define the `n`th cut by retaining exactly the edges
`xy` with `f(x)(n) != f(y)(n)`.  Each cut is bipartite, and the cuts cover all
edges whose endpoints have different `f`-values.  Hence a proper vertex
coloring with at most `c` colors implies goodness.  Conversely, if countably
many bipartite subgraphs cover the edges, choose a two-coloring of each and
combine their bits; this is a proper vertex coloring by binary sequences.
Therefore a graph is a countable union of bipartite subgraphs **iff** its
vertex chromatic number is at most `c`.  In particular **every** graph with at
most `c` vertices is good; any counterexample to 595 must have both vertex
cardinality and vertex chromatic number strictly greater than `c`.

More generally, if every `f`-fiber induces a triangle-free graph, add one
triangle-free graph containing all edges internal to fibers to the bit cuts.
This also applies when all fibers are good, as shown next.

## Continuum-completeness of the good-vertex-set ideal

**Proposition.** If `V = union_{i in I} A_i`, `|I| <= c`, and every induced
subgraph `G[A_i]` is good, then `G` is good.  The `A_i` need not be disjoint.
No clique-freeness hypothesis on `G` is needed.

**Proof.** Choose an index `i(v)` with `v in A_{i(v)}` and put
`B_i = {v : i(v)=i}`.  Encode `I` injectively by binary sequences.  For each
`i,n`, choose the `n`th triangle-free edge set covering `G[A_i]`, and restrict
it to `B_i`.  Union over **all** `i` at fixed `n` to obtain `F_n`; it is
triangle-free because the `B_i` are disjoint and every `F_n` edge lies inside
one `B_i`.  These `F_n` cover the within-block edges.  Countably many binary
cuts cover all remaining edges.  QED.

In particular the subsets `A` for which `G[A]` is good form a downward-closed
ideal closed under unions of at most `c` members.  Equivalently, for every
partition of a non-good graph into at most `c` parts, one part induces a
non-good graph.  The corresponding formal results are
`countable_union_of_decomposable_fibres`,
`countable_union_of_small_vertex_cover`, and `exists_nondecomposable_fibre`.

**Minimal-cardinal consequence.** If any K4-free counterexample exists, let
`kappa` be the least size of one.  Then `kappa > c` and
`cf(kappa) > c`.  Otherwise, a cofinal sequence of length at most `c` writes
its vertices as the union of at most `c` sets of size below `kappa`; their
induced graphs are K4-free and hence good by minimality.  The proposition
then makes the whole graph good.  This is only asserted for a *least-size*
witness, not for every witness.

There is also closure under an **arbitrary** disjoint union of graphs: choose
one countable cover for each component and synchronize the indices; there are
no edges across components.  Consequently, if `G` is non-good and `S` induces
a good subgraph, then some component of `G - S` is non-good: otherwise the
internal parts are good and the crossing edges form one bipartite graph.  In
particular this applies whenever `|S| <= c`.

A further necessary condition follows.  In any non-good `G`, the induced
subgraph on the vertices of degree strictly greater than `c` is non-good:
the remaining vertices have degree at most `c`, so each of their connected
components has size at most `c` (finite-distance breadth-first search), hence
is good; synchronize their covers and apply the preceding paragraph.  Thus
there are more than `c` vertices of degree greater than `c`.  For a least-size
K4-free witness of size `kappa`, the same argument with any infinite
`mu < kappa` shows that the set of vertices of degree greater than `mu`
itself induces a counterexample and has size `kappa`: low-degree components
have size at most `mu` and are good by minimality.

## Small dominating sets cannot work

If a K4-free graph has a dominating set `D` of size at most `c`, then it is
good, regardless of its total size.  Indeed, every neighborhood `N(d)` is
triangle-free: three mutually adjacent neighbors together with `d` make a K4.
The vertex set is covered by `D` and these at most `c` neighborhoods;
`G[D]` is good by the cardinal bound, and the preceding proposition applies.
Thus every dominating set of a K4-free counterexample has size greater than
`c`.  In particular each maximal independent set, which is dominating, is
larger than `c`.  Lean proves the result in arbitrary universes as
`countable_union_of_small_dominating_set` and `continuum_lt_dominating_card`.

## Why high chromatic number does not suffice

For any infinite cardinal `lambda`, let `kappa > 2^lambda` and form the shift
graph `S_kappa` whose vertices are pairs `(a,b)` with `a < b < kappa`, and
whose edges join `(a,b)` to `(b,d)` for `a < b < d`.  The graph is
triangle-free.  Its chromatic number exceeds `lambda`: for a supposed coloring
`p` by `lambda` colors, the sets

`T_b = {p(a,b) : a < b}`

are distinct.  If `a < b`, then `p(a,b)` is in `T_b` but cannot be in `T_a`,
because `(a,b)` is adjacent to every `(x,a)`.  Hence `b -> T_b` would inject
`kappa` into the power set of `lambda`.

Add one apex joined to every vertex of `S_kappa`.  The result is K4-free,
connected, and has chromatic number greater than `lambda`.  Its edges split
into the triangle-free base `S_kappa` and the apex star, so it is good with
just two edge colors.  Taking `kappa` to be an infinite initial ordinal, every
vertex has a base neighbor, and every edge of the cone even lies in a
triangle.  Thus arbitrarily large chromatic number plus plentiful triangles is
still insufficient.  This example also illustrates the small-domination
obstruction.

By the finite edge-Folkman theorem cited in the specification, for every
positive integer `n` there is a finite K4-free graph `F_n` such that every
`n`-edge-coloring has a monochromatic triangle.  Their disjoint union has the
finite Ramsey property for every `n`, yet is good: it has countably many
edges and each edge may receive its own color.  Thus the finite theorem cannot
be passed to countably many colors by a naive compactness or disjoint-union
argument.

## Ramsey and hypergraph viewpoints

For the complete graph on `c` vertices, first-differing-bit edge coloring has
no monochromatic triangle.  In contrast, the Erdős–Rado relation
`(2^aleph_0)^+ -> (aleph_1)^2_{aleph_0}` forces one on the complete graph
of the next cardinal.  But applying the same relation to a K4-free graph after
assigning a special color to nonedges can return only an uncountable
independent set: a homogeneous set of four or more vertices cannot use an
edge color.  The missing-edge color is the obstruction to this naive use of
infinite Ramsey theory.

Finally, form the 3-uniform hypergraph whose vertices are the edges of `G` and
whose hyperedges are the triples forming triangles of `G`.  It is linear:
two distinct triangles share at most one edge.  It has a Berge 3-cycle
(three hyperedges with three distinct pairwise intersection vertices) **iff**
`G` contains a K4.  For the forward direction, let the first triangle be
`abc`, and suppose the other two share `ab` and `ac` with it.  Their third
vertices must coincide in order for them to share a further edge, giving a
K4.  The converse uses three faces of any K4.  The problem asks whether one
of these specially representable, linear, Berge-triangle-free hypergraphs can
have weak chromatic number exceeding `aleph_0`; arbitrary linear hypergraphs
cannot simply be substituted without proving such a representation.
