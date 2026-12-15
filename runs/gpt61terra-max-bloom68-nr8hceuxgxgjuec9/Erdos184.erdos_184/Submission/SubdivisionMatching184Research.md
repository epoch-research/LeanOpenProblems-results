# Cycle-optimum-preserving matching reduction (Erdős 184)

## Status

This is a paper-level reduction, **not a proof or counterexample** to the
conjecture. `Submission/Spec.lean` is unchanged. It sharpens the reduction to
an odd graph plus a perfect matching: the reduced graph can be 2-connected,
with one endpoint of every matching edge of degree two, and has *exactly* the
same unrestricted cycle optimum as its original core. The reduction therefore
cannot hide the original hard instance in the cost of projecting a partition.

## Subdivision lemma

Let `B` be a finite simple even graph without isolated vertices. For each
vertex `v` select an incident edge `e(v)`, arbitrarily and independently.
If `e=uv`, replace it by a path: subdivide it once near `u` if `e(u)=e`, and
once near `v` if `e(v)=e`. Thus each old edge is subdivided zero, one, or two
times. Call the resulting simple graph `H`; let `x_v` be the new vertex near
`v`, and let

    M = { v x_v : v in V(B) }.

Then:

1. `|V(H)|=2|V(B)|` and `|E(H)|=|E(B)|+|V(B)|`. The graph `H` is even;
   the old degrees are unchanged and every `x_v` has degree two.
2. `M` is a perfect matching. `Q=H-M` has odd degree at **every** vertex:
   the old degree is `deg_B(v)-1` and each `x_v` has degree one. Because all
   degrees of `Q` are odd, the Lovász path/cycle theorem forces a partition
   of `E(Q)` into exactly `|V(H)|/2` simple paths, with every vertex an
   endpoint of exactly one path and with no cycle pieces.
3. Contracting `M` recovers `B`, with the edges of `Q` in one-to-one
   correspondence with `E(B)`. More strongly, subdivision gives a bijection
   between the simple cycles of `B` and those of `H`, and between their
   edge-disjoint cycle partitions. Indeed, any cycle meeting one edge of a
   replacement path must traverse that whole path, since its interior
   vertices have degree two. Thus

       tau_cycle(H) = tau_cycle(B)                                      (1)

   for the **unrestricted** minimum numbers of simple cycles. This is exact:
   there is no extra term for repeated vertices, no need to preserve the
   Lovász paths, and no restriction on how the output is obtained.
4. If `B` is 2-connected, `H` is 2-connected: subdivision of edges of a
   2-connected graph preserves 2-connectivity.

Even if cycle/edge partitions rather than cycle-only partitions are allowed,
the minima agree on each even graph: its singleton-edge subgraph is even,
and can be decomposed into at most as many cycles as it has edges.

## Equivalence in the highly restricted class

The linear cycle bound for graphs `H` constructed above from **2-connected
simple even** `B`, equipped with the displayed `M` and odd residual `Q`, is
equivalent to Erdős 184.

For the nontrivial direction, an even graph's edges partition into its
2-connected blocks; each edge lies on a simple cycle, and every simple cycle
lies within one block, so each nontrivial block is itself even. In a connected
component, the block incidence tree gives

    sum_B (|V(B)|-1) = |V(component)|-1.

Every such block has at least three vertices, hence
`sum_B |V(B)| <= 3/2 (|V(component)|-1)`. If the restricted matching graphs
have `tau_cycle(H) <= C |V(H)|`, (1) gives an at-most `3Cn` cycle bound for
all even `n`-vertex graphs. Finally, delete a forest `T`-join with at most
`n-1` edges to make any graph even, and leave those deleted edges as
singletons. The converse is immediate from the original conjecture. Isolated
vertices and empty components cause no difficulty.

In particular, a sequence of genuinely superlinear unrestricted optima in
this restricted class would disprove the conjecture. Conversely, any
superlinear family of even graphs yields such a family in the class: select
blocks with unbounded optimum/order ratio and then subdivide; their ratio
falls by exactly a factor of two. No such family is constructed here.

## The global switching gap

Take any graph in the preceding class, the prescribed matching `M`, and any
Lovász path partition of `Q`. Pairing the endpoint matching of those paths
with `M` yields abstract alternating cycles and therefore closed lifted
trails, but a trail can visit a graph vertex many times. The still-unproved
assertion is that one can **repartition all edges simultaneously**, allowing
arbitrary changes of the given paths, into `O(|V(H)|)` simple cycles. This
assertion, even under all the additional restrictions in the lemma, is
already equivalent to the target; merely producing another set of closed
trails or charging repairs independently to the abstract cycles does not
prove it.

The unrestricted 2-connected examples in `OddEndpoint184Research.md` show
that independent abstract-cycle repair can be quadratic although a linear
global solution exists. The exact subdivision reduction supplies a different
warning: even degree-2 matching partners and an exact, lossless contraction
of every output cycle do not remove the unknown global repacking difficulty.

## Finite checks

`python3 -B Submission/SubdivisionMatching184Verify.py` enumerates all even
labelled graphs on at most six vertices, tests each 2-connected instance with
a deterministic selection of incident edges, explicitly enumerates both cycle
sets, and checks the asserted bijection, parity, matching, graph contraction,
and 2-connectivity. It also checks the chosen subdivisions of examples where
both endpoints select the same old edge. These finite tests are not a proof
of the conjecture or of an asymptotic bound; the proof above establishes the
reduction.

An independent finite exact-cover search is available as
`python3 -B Submission/MatchingCoverage184Verify.py 8 0`. It enumerates all
2,097,152 even labelled graphs on eight vertices via the cycle space; among
those it tests all 127,748 2-connected ones containing one fixed perfect
matching. It found a cycle partition with every cycle meeting that matching
in every case. Vertex relabelling covers every matching on eight vertices.
This finite observation does not establish the corresponding statement in
larger graphs or circumvent the global gap.
