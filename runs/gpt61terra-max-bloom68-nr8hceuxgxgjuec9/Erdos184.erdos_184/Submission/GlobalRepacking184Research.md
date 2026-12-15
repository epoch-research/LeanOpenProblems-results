# Erdős 184: global repacking, odd endpoints, and further unrestricted barriers

## Status

**No universal `O(n)` cycle/edge partition and no family with unrestricted
`tau(G)/|V(G)|` unbounded is proved here.** `Submission/Spec.lean` was not
edited, and the arguments in this note are paper arguments, not Lean proofs.
Finite, non-exhaustive construction checks are in
`GlobalRepacking184Verify.py`. They do not prove the infinite assertions or
optimize `tau`.

This is an independent attempt using Lovász paths, odd-degree residuals,
matching closures, and Euler tours. Some intermediate lemmas are elementary;
no priority is claimed for them. The results and their scope are:

* Every graph has a path partition with endpoint load exactly 1 at each odd
  vertex and either 0 or 2 at each even vertex. Every even graph with `s`
  nonisolated vertices has a path partition into **exactly `s` paths** with
  endpoint load 2 at every such vertex. This canonical parity pattern does
  not by itself give a linear cycle partition.
* The original problem is equivalent to the linear cycle problem on the
  restricted even graphs that are the union of `p` simple paths and a
  `p`-edge matching, with degree-2 private path endpoints and at most half
  their vertices used as input pieces. Projection from this restricted class
  costs up to an additional `p` cycles; omitting that cost is invalid.
* A private-4-cycle construction shows that **for every perfect matching**,
  even unrestricted repacking cannot make every output piece meet that
  matching. These graphs are connected and bridgeless if the core is, but
  have cut vertices. Separately, a 2-connected Hamiltonian construction has
  exactly two perfect matchings, neither of which contains any core edge;
  this second statement does **not** rule out cycles mixing core and reserve.
* Even deleting just two independent degree-2 vertices can increase the
  unrestricted optimum by `Theta(n)` in 2-connected even graphs. A natural
  weaker `O(n)` deletion-stability statement, even for a very special
  reserve, is **equivalent** to the entire original conjecture.
* An explicit even, 2-connected prime-field overlay has Lovász-sized input,
  endpoint load exactly 2, and `Theta(n^2)` exact cost if the abstract endpoint
  components are repaired independently. Nevertheless the unrestricted
  optimum is `O(n)`, by the cited linear-minimum-degree theorem. Thus it is
  emphatically **not** a counterexample.
* An explicit Euler tour of `K_N` has `(N^2-1)/8` protected consecutive
  triangles. Every cycle/singleton partition changes that many transitions of
  this fixed tour, even though the unrestricted optimum is `(N-1)/2`. This
  is a transition/starting-tour obstruction, not an unrestricted lower bound.

The unresolved step is to repack all path components simultaneously, or to
find another mechanism selecting a global cycle partition or forest
transversal. Merely pairing endpoints, deleting a linear reserve, choosing a
perfect matching, or repairing each endpoint component separately does not
supply that step.

## 1. Preliminaries and endpoint balancing

For a finite simple graph, let `tau(G)` be the minimum number of simple
cycles and singleton edges in an **edge partition**. In an even graph, the
singleton edges in any partition have even degree at every vertex, so they
can be decomposed into simple cycles without increasing the number of pieces.
Also, deleting a parity-correcting forest of at most `n-1` edges from an
arbitrary `n`-vertex graph leaves an even graph. Thus a universal linear
cycle bound on even graphs is equivalent, up to constants, to the original
cycle/edge statement.

We use Lovász's theorem that an `N`-vertex graph has an edge partition into
at most `N/2` simple paths and cycles. If every vertex is odd, the total
number of path-end occurrences is at least `N`, forcing exactly `N/2` paths,
no cycles, and exactly one endpoint at every vertex. A source for both the
Lovász theorem and the linear-minimum-degree theorem used later is
`/corpus/src/1310.0632/1310.0632.tex`, Theorems `Lovaszlem` and `EGlargemin`.

**Balancing lemma.** Every graph `G` with `n` vertices has an edge partition
into at most `n` simple paths such that every odd vertex has endpoint load
exactly 1 and every even vertex has endpoint load 0 or 2.

**Proof.** Attach a private leaf to every even-degree vertex of `G`; write
`e` for their number. The augmented graph has `n+e` odd vertices. Apply the
all-odd consequence of Lovász. Now delete all private leaf edges. If such an
edge was a singleton path, that path vanishes and its old neighbor has load
0. Otherwise the leaf was the endpoint of a longer path; deleting the leaf
edge gives its old neighbor one new endpoint, in addition to its one endpoint
in a different path. The old neighbor cannot already be an endpoint of that
same longer path, by simplicity. Originally odd vertices retain their one
endpoint. All remaining pieces are simple paths and there are at most
`(n+e)/2 <= n`. ∎

**Even specialization.** If `G` is even, let `s` be the number of nonisolated
vertices. Start with the balancing lemma. Whenever a nonisolated vertex of
load 0 occurs internally on a path, split that path there. Its load becomes
2 and all other endpoint loads are unchanged. At the end every nonisolated
vertex has load 2, so there are exactly `s` paths. Contracting each path to
an abstract endpoint edge yields a 2-regular multigraph on those vertices,
a union of abstract cycles, including parallel 2-cycles. This says nothing
about how often their lifted paths intersect in the original graph.

## 2. Private endpoints plus a matching: an equivalent special case

Start with an even `n`-vertex graph and a Lovász partition with `p` paths and
`c` cycles, where `p+c<=n/2`. Set the cycles aside. The union of the paths
is even, so the number of path-end occurrences at each original vertex is
even. Detach each occurrence to its own new private endpoint; pair the
private endpoints associated with the same original vertex into a matching
`M`. Let `H` be the union of the detached paths and `M`.

The graph `H` is simple and even and has `N=n+2p<=2n` vertices, including
possible isolates. Different nonmatching edges project to different original
edges, and a matching edge projects to a single vertex, so no parallel edge
is created. Each private endpoint has degree 2 and belongs to exactly one
path and one matching edge. A path's two endpoints cannot be joined by `M`,
because its original endpoints are distinct. The abstract endpoint
graph is a union of alternating path/matching cycles. Counting each matching
edge as a one-edge path gives `2p<=N/2` input pieces.

Crucially,

\[
                  \tau(G)\le c+\tau(H)+p.                       \tag{1}
\]

To prove this, choose a simple-cycle partition of the even graph `H`.
Project a cycle by collapsing its matching edges and identifying every
private endpoint with its original vertex. Every private endpoint used by
the cycle brings its matching edge along, because its degree is 2. If the
cycle uses `r` matching edges, the projected nonmatching edges form a closed
trail, with all original edges distinct. For each original vertex, the
cycle contains at most one original copy, plus one occurrence for each
contracted matching edge associated with that vertex. Hence there are at
most `r` new identifications in total; splitting at repeated vertices yields
at most `r+1` simple cycles. A cycle cannot consist solely of matching
edges. Summing over all output cycles charges at most `|M|=p` extra pieces.
The nonmatching edges project bijectively onto the original path edges, and
adding the `c` old cycles proves (1).

Consequently a linear bound on this restricted class implies a linear bound
for all even graphs, and the converse is immediate. A hypothetical family
with unrestricted `tau(G)/n` unbounded would transfer to this restricted
class, since (1) loses at most `n/2` pieces and at most doubles the order.
This is an exact reduction, not a solution of the restricted class.

The additive allowance in (1) is real. Take the paths `(a,x,b)`, `(b,a,c)`,
`(c,y,a)` and one isolated vertex. The original graph is two triangles
sharing `a`, while the detached nonisolated graph is one 9-cycle. Projecting
that one cycle yields the two triangles, not one simple cycle.

## 3. Odd residuals and a perfect-matching obstruction

Let `G` be any even graph on `n` vertices. For every original vertex `v`,
attach a private 4-cycle `v-a_v-b_v-c_v-v`. Call the result `H`; it has
`4n` vertices and is even.

Every perfect matching of `H` must use an edge from the odd private set
`{a_v,b_v,c_v}` to its only outside neighbor `v`. Thus every original vertex
is matched into its own petal, and **every** perfect matching avoids every
original edge of `G`. Perfect matchings do exist: use `v-a_v` and `b_v-c_v`
in every petal.

Every simple cycle of `H` is either wholly in `G` or wholly in one petal,
because each petal meets the rest of the graph in a single vertex. Therefore
for every perfect matching and every unrestricted cycle/edge partition, the
pieces covering the core avoid the matching; at least `tau(G)` such pieces
are required. In fact

\[
                    \tau(H)=\tau(G)+n,                            \tag{2}
\]

and the minimum possible number of matching-avoiding pieces is exactly
`tau(G)`. On the other hand `H-M` is odd at every vertex, so its Lovász
partition has exactly `|V(H)|/2` paths, each vertex an endpoint once. Hence
choosing a perfect matching and globally repacking the odd paths cannot in
general make every output piece meet the matching, even if the matching is
chosen optimally. For connected bridgeless `G`, `H` is connected and
bridgeless, but it does have cut vertices.

For example, take `G=K_{2k+1}`. By Walecki and the degree lower bound,
`tau(G)=k`; (2) gives `|V(H)|=8k+4`, `tau(H)=3k+1`, and at least `k`
matching-avoiding pieces for **every** perfect matching and **every**
partition. This is only a linear lower bound. The same equality also shows
that the conjecture restricted to even graphs having a perfect matching is
equivalent to the general even-graph case.

There is a useful 2-connected variant of the matching **selection**
obstruction. Given any even core `G` on `n>=3` labelled vertices
`v_0,...,v_{n-1}`, add, for each `i`, a private 4-edge path

```text
v_i -- a_i -- b_i -- c_i -- v_{i+1}       (indices mod n).
```

These paths form a spanning simple cycle `R`, so the resulting even graph
`H'` is Hamiltonian and 2-connected. In any perfect matching, each of the
`n` disjoint odd private triples has at least one edge to the `n` original
vertices. All original vertices are therefore consumed by those `n`
crossing edges, and no core edge can be matched. Every perfect matching lies
in `R`, so there are **exactly two**. Here `tau(H')<=tau(G)+1`, but cycles
may mix core and reserve: unlike the petal construction, this does not prove
that an output piece must avoid the matching or transfer a lower bound on
`tau(G)`.

## 4. Deleting an even reserve: an actual optimum jump and an equivalence

Use the following `K_4`-block graph, the common-endpoint version of the
`J_k` construction in `PathInterlacing184Research.md` Section 3. For `k>=1`
let `A_j,B_j,C_j,D_j` be the vertices of block `j` and take two paths with
the same ends `a,b`:

```text
P = a, A_1 B_1 C_1 D_1, ..., A_k B_k C_k D_k, b
Q = a, B_1 D_1 A_1 C_1, ..., B_k D_k A_k C_k, b.
```

Their union `G_k` is even and 2-connected, has `4k+2` vertices, and has
`tau(G_k)=k+1`. For the upper bound, take each 4-cycle `A_j B_j D_j C_j`
and the outer Hamilton cycle through the two remaining internal edges in
each block. For the lower bound, there are `k+1` consecutive two-edge cuts.
Each is used by exactly one output cycle, and each such cycle is responsible
for an interval of cuts. If `z` cycles are responsible for the cuts, then
exactly `k+1-z` blocks have the same responsible cycle on both sides. At
such a block it uses all four boundary edges, and therefore just a matching
of two `K_4` edges; the remaining four internal edges force one additional
cycle confined to that block. These cycles are distinct, giving at least
`k+1` in total. It suffices to consider cycles only, since `G_k` is even.

Now add independent vertices `x,y`, each adjacent to both `a,b`. The four
new edges form one 4-cycle. The resulting even 2-connected `H_k` has the two
cycles `P + (b,x,a)` and `Q + (b,y,a)`, and it cannot have one cycle because
`a` has degree 4. Hence

\[
 \tau(H_k)=2,\quad \tau(H_k-\{x,y\})=k+1,\quad |V(H_k)|=4k+4.  \tag{3}
\]

This is an **unrestricted** optimum gap of `k-1=Theta(|V(H_k)|)` after
removing just two vertices, or four edges forming one even cycle. It rules
out any stability cost depending only on the number of deleted edges or
vertices. It does not rule out the still-missing `O(n)` stability estimate.

Indeed, even the following special `O(n)` stability assertion is equivalent
to the full conjecture: for every even `H` with an independent set `U` of
degree-2 vertices, with `H-U` also even, and with a cycle partition of `H`
into at most `|V(H)|/2` cycles in which every cycle contains at most one
vertex of `U`,

\[
                \tau(H-U)\le \tau(H)+C|V(H)|                      \tag{4}
\]

for a universal constant `C`. If the conjecture holds, (4) follows directly
by applying it to `H-U`. Conversely, take a Lovász partition of an arbitrary
even `G` into `p` paths and `c` cycles. For each path, add a private new
vertex joined to its two endpoints, closing that path to a simple cycle.
The endpoint loads in the path union are even, so the augmented graph `H`
is even. Here `U` is independent of degree 2, `|V(H)|=n+p<=3n/2`, and
`H` has the explicit `p+c<=n/2` cycle partition. Applying (4) proves a
linear bound for `G=H-U`. The reserve itself has only `2p<=n` edges and is
an even subgraph. Thus proving (4) is exactly the missing global
amortization, not a free deletion lemma.

## 5. Endpoint load 2: a quadratic independent-repair trap with linear tau

This example gives a direct load-2 variant of the independent-component
barrier. Let `q=4k+3>=397` be prime, and put

\[
 I=\{\lfloor q/8\rfloor+1,\ldots,\lfloor(q-1)/6\rfloor\},\quad t=|I|.
\]

The core is `F_q^*`, and for each `i` in `I` add private endpoints
`a_i,b_i`. Take two copies of the block paths of Section 4 with

```text
A_j=(4j+1)i, B_j=(4j+2)i, C_j=(4j+3)i, D_j=(4j+4)i
```

for `j=0,...,k-1`, with all arithmetic modulo `q`. Thus both paths have
internal vertex set `F_q` minus `{0,-i,-2i}`. Call their union a layer.

The three positive difference sets `I,2I,3I` are pairwise disjoint and lie
below `q/2`. A core edge of a `P` path has difference `±i`; a core edge of
a `Q` path has difference `±2i` or `±3i`. Terminal edges are private.
Consequently different layers, and the two paths inside each layer, are
edge-disjoint. The graph `G` has

\[
 n=q-1+2t,\qquad 2t\le n/2,\qquad t\sim q/24,
\]

and is even. Its displayed partition consists of `2t` simple paths, each
private endpoint has load 2, all other endpoint loads are 0, and the
abstract endpoint multigraph is `t` disjoint parallel 2-cycles. Each layer
is 2-connected. All layers share at least `q-1-2t` core vertices; hence the
overlay is 2-connected for these `q`.

By Section 4, an optimal cycle/edge partition of a single layer costs
`k+1`; therefore repairing the `t` lifts independently costs exactly

\[
                  t(k+1)=\Theta(q^2)=\Theta(n^2).                 \tag{5}
\]

This exact cost permits arbitrary repacking **inside each layer** but does
not permit exchanges of edges between layers.

In contrast, the unrestricted `tau(G)` is `O(n)`. Remove the `4t` edges
incident to the private endpoints, temporarily keeping them as singletons.
A nonzero core vertex is internal in both paths of all but at most two
layers, and hence originally has degree at least `4t-8`. The four possible
terminal neighbors of layer `i` are `i,2i,-3i,-4i`; each multiplier is
injective in `i`, so removing terminal edges reduces any one core degree by
at most 4. The remaining graph on `q-1` core vertices has minimum degree at
least `4t-12 >= (q-1)/8` for `q>=397`. The Conlon--Fox--Sudakov
linear-minimum-degree theorem, Theorem `EGlargemin` in the cited corpus
source, gives an `O(q)` cycle/edge partition of that core. Restore the `4t`
singletons. Since the full `G` is even, its singleton subgraph can then be
replaced by cycles without increasing the piece count. Thus `tau(G)=O(n)`
unrestricted. There are infinitely many primes `q=3 mod 4`.

This proof of the linear escape uses an existing theorem; it is not an
explicit nonlocal switch and is not a general resolution of the problem.

## 6. A complete-graph tour with quadratically many mandatory changes

Let `r>=2`, take `|S|=2r`, `|T|=2r-1`, and `N=4r-1`. Factor `K_S` into
`2r-1` perfect matchings, indexed by the vertices of `T`. For example, with
`S={infinity} union Z_(2r-1)`, the factor indexed by `i` consists of
`{infinity,i}` and the pairs `{i+j,i-j}` for `1<=j<=r-1`.

Start with an Euler tour of `K_T`. On the first visit to `t_i` insert, one
after another, the `r` consecutive closed triangles `t_i-x-y-t_i` for the
matching edges `xy` in factor `i`. The result is an Euler tour `W` of
`K_N`: the base tour covers `T-T` edges, and the triangles cover every
`S-S` edge once and every `T-S` edge once. There are

\[
                r(2r-1)=(N^2-1)/8                                \tag{6}
\]

disjoint consecutive triangle subwalks.

For an arbitrary cycle/singleton edge partition, a transition of `W` is
**broken** when its two adjacent tour edges belong to different pieces. For
one protected triangle, either its three edges belong to multiple pieces,
in which case one of its two internal transitions is broken, or they all
belong to one piece. In the latter case that piece must be exactly the
triangle, so the transition immediately before the triangle is broken. The
three transition positions assigned to different protected triangles are
disjoint. Thus every unrestricted partition breaks at least (6) transitions.
In particular, a partition into contiguous tour segments has at least (6)
pieces.

Nevertheless `tau(K_N)=(N-1)/2`: Walecki gives that many Hamilton cycles,
and the degree at a vertex gives the lower bound even allowing singletons.
Consequently an unrestricted optimal solution can have only `O(N)` pieces
but must change `Omega(N^2)` transitions of this prescribed tour. This
makes no claim that every tour is bad or that unrestricted `tau` is large.

## 7. Verification and remaining gap

Run `python3 Submission/GlobalRepacking184Verify.py` from the project root.
The deterministic script checks several prime overlays, local explicit
block-cycle partitions, biconnectivity, endpoint loads and degree bounds;
the small reserve-deletion examples; the Euler tours and Walecki
partitions; and the matching constructions. It performs no exhaustive cycle
search. The infinite lower bounds and equivalences rely on the arguments
above, not on the finite checks.

The decisive missing assertion is a **simultaneous** method that, for
arbitrary even graphs and arbitrary interactions among Lovász paths,
produces only `O(n)` simple cycles, or an unrestricted superlinear lower
bound. Neither a low-cost fixed-path certificate nor a quadratic cost for a
prescribed tour or prescribed endpoint components establishes either. The
forest-transversal equivalences and additional obstructions are detailed in
`ForestTransversal184Research.md` and `PathInterlacing184Research.md`.
