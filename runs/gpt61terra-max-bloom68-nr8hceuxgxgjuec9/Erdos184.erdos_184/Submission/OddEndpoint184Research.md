# Odd colors, perfect endpoints, and simultaneous repacking (Erdős 184)

## Status and main conclusions

**The universal `O(n)` cycle/edge partition in `Spec.lean` is not proved.**
The observations and counterexamples below are paper-level arguments, not
Lean proofs. `Spec.lean` has not been changed. In particular, no graph below
is claimed to disprove Erdős–Gallai; the two explicit families actually have
linear-size unrestricted cycle partitions.

The extra color condition is substantially stronger than merely having
bounded endpoint load: every vertex used anywhere by a color must be the
endpoint of exactly one path of that color. The old quadratic example in
`GlobalRepacking184Research.md` did **not**, as presented there, meet that
support condition. The construction in §3 completes that example explicitly:

* `G_q` is simple, even and **2-connected**. It has two odd colors; each
  vertex is an endpoint of exactly one simple path of each color. Each color
  has `N/2` paths, and the two endpoint matchings are **identical**.
* The endpoint multigraph therefore consists only of doubled pairs and has
  a unique endpoint pairing at each vertex. Nevertheless, repairing the
  lifted pairs independently requires exactly `Theta(N^2)` cycles or edges,
  while an unrestricted `O(N)` cycle partition exists by the established
  linear-minimum-degree theorem.
* This is more than a restriction on the eventual partition: after **any**
  independent cycle repair, **any** sequence of elementary local pairing
  switches leading to `O(N)` simple cycles requires `Omega(N^2)` switches,
  even if it may mix all colors and pairs and pass through nonsimple closed
  trails. This does not rule out a fast simultaneous procedure started
  directly from the original paths, before independent repair.

There is also an obstruction that quantifies over **every unrestricted
output partition**, not just independently repaired ones (§4). In a connected
2-odd-color family, for every choice of the red perfect matching and for
all cycle/edge partitions, `Omega(N)` pieces must contain no red edge.
Therefore the invariant "charge every output piece to an edge of a chosen
red endpoint matching" is false. The graph has cut vertices; the preceding
quadratic example separately has 2-connectivity. Allowing `O(N)` uncharged
pieces is not ruled out. A related explicit quadratic-cycle partition shows
that bounding the total number of red/blue transitions alone does not bound
the number of output cycles, although a linear partition of the same graph
exists.

Finally, the full conjecture is equivalent to the linear cycle bound even
for the special two-color systems in which red is a perfect matching and blue
is all-odd (§4). Thus merely restating the target as arbitrary simultaneous
switching in such systems does not supply the missing theorem.

## 1. What the known inputs actually imply

For an odd edge coloring, write `S_i` for the vertices incident with color
`i`. Lovász's path/cycle theorem applied to the color-`i` subgraph
on `S_i` yields precisely `|S_i|/2` paths, no cycles, and exactly one path
endpoint at each vertex of `S_i`: all vertices are odd, so they need at
least `|S_i|` path ends, whereas there are at most `|S_i|/2` pieces. Each
such path is simple. Isolated vertices of that color are omitted. See
`/corpus/src/1310.0632/1310.0632.tex:10-14`.

In an even graph, the number `c(v)` of colors appearing at a nonisolated
vertex is positive and even. With six odd colors, it is 2, 4, or 6 and the
whole family has

```
number of paths = (1/2) sum_v c(v) <= 3n.
```

For the simple graphs of `Spec.lean`, the source is stronger: four odd
colors suffice, and in each connected component one color has at most two
edges (`/corpus/src/2109.04099/subdivisions_of_odd_graphs.tex:52-59,85-95`).
The exceptional Shannon triangles there have parallel edges, so are not
simple. Consequently, for a **connected even simple graph with at least one
edge** on `n` vertices there is such a four-colored path partition with

```
c(v) in {2,4},     number of paths = n + |{v : c(v)=4}| <= n+4.
```

Indeed, any 4-color vertex is incident to one of the at most two edges of
the small fourth color. Thus endpoint load is exactly 2 except at at most
four vertices. Components can be treated separately. This is a real
strengthening of the six-color counting, not a cycle partition.

Pair the endpoint occurrences at each vertex. Together with the original
internal path transitions these pairings produce at most the number of paths
edge-disjoint **closed trails**. The trail follows whole paths, but can visit
a graph vertex many times. Decomposing each trail into simple cycles may
increase the count dramatically. In particular, an abstract two-edge cycle
of endpoint matchings is not necessarily a simple cycle after the paths are
lifted.

## 2. A hard two-path block

For `k>=1`, take distinct vertices `a,b`, and, for each `j=0,...,k-1`,
four vertices `A_j,B_j,C_j,D_j`. Let

```
P = a, A_0 B_0 C_0 D_0, ..., A_{k-1} B_{k-1} C_{k-1} D_{k-1}, b
Q = a, B_0 D_0 A_0 C_0, ..., B_{k-1} D_{k-1} A_{k-1} C_{k-1}, b.
```

The paths have disjoint edge sets. Each block induces `K_4`, consecutive
blocks have two linking edges, and the ends attach with two edges each.
Call this even graph `L_k`. It is 2-connected: after any vertex deletion,
each surviving `K_4` block is connected, and at least one of the two links
at each interface remains.

Its minimum number of simple cycles is exactly `k+1`, even allowing an
unrestricted edge partition within `L_k`. The upper bound uses the `k`
4-cycles `A_j B_j D_j C_j A_j` and the outer cycle made from the two
remaining edges `A_j D_j`, `B_j C_j` in every block and all linking and
terminal edges.

For the lower bound, each of the `k+1` consecutive 2-edge cuts is used by
exactly one output cycle. A particular cycle is responsible for an interval
of such cuts. If `z` different cycles are responsible, then `k+1-z` blocks
have the same responsible cycle on both sides. In each such block that cycle
uses all four boundary edges and hence a perfect matching of the four
internal vertices. The four remaining `K_4` edges form a 4-cycle, and no
unused boundary edge is available to leave the block, so an additional
cycle confined to that block is forced. This gives at least
`z+(k+1-z)=k+1` cycles.

The same lower bound holds for cycles **and singleton edges**: in an even
graph the singleton edges form an even graph, which can be partitioned into
simple cycles without increasing the number of pieces. This argument and the
original hard overlay are also in `GlobalRepacking184Research.md`, §§4–5.

## 3. Two globally odd colors and quadratic independent repair

### 3.1 Explicit construction

Let `q=4k+3>=397` be prime. Work modulo `q` on the core `F_q^*`, whose
representatives are `1,...,q-1`. Put

```
I = { floor(q/8)+1, ..., floor((q-1)/6) },   t=|I|.
```

For each `i in I`, add distinct private terminals `a_i,b_i` and take the
block paths `P_i,Q_i` of §2 with

```
A_j=(4j+1)i,  B_j=(4j+2)i,  C_j=(4j+3)i,  D_j=(4j+4)i  (mod q).
```

Color all edges of `P_i` red and all edges of `Q_i` blue. The internal
vertices of either path are exactly `F_q^* \ {-i,-2i}`. Call their union
the hard pair `i`.

Complete the coloring with the following triangles, with **no new
vertices**. For every odd integer `u` in `{1,3,...,q-2}` set

```
v = u+1,       w = (u+3) mod q,
red path = (u,v),      blue path = (u,w,v).
```

All three vertices are nonzero and distinct: `w=0` would require the even
integer `u=q-3`. Regard these two paths as one auxiliary pair.

All described edges are pairwise distinct. The positive cyclic differences
of hard-pair core edges belong to the pairwise-disjoint sets `I,2I,3I`, all
strictly below `q/2`; the `P_i` edges have difference `i` and the `Q_i`
edges have difference `2i` or `3i`. Different terminal edges have private
endpoints. The auxiliary triangle edges have differences 1, 2 and 3, not in
`I union 2I union 3I`. Within a fixed auxiliary difference the starts are
distinct, and a reversed collision would require `2d=0 mod q` for `d=1,2,3`,
which is impossible. Hence this is a finite simple graph.

Let `N=q-1+2t`. Every core vertex is the endpoint of exactly one auxiliary
red path and one auxiliary blue path; occurrences inside other same-color
paths add degree two. Each private terminal is the endpoint of `P_i` and
`Q_i`. Thus **each color has odd degree at every vertex**, each color's
displayed paths have precisely one endpoint at every vertex, and each has
exactly `N/2` paths. The red and blue endpoint matchings both equal

```
{ {a_i,b_i} : i in I } union { {u,u+1} : u odd, 1<=u<=q-2 }.
```

Hence the abstract endpoint multigraph is a disjoint union of doubled
matching edges. The resulting graph is even.

It is also 2-connected. Each hard pair is a 2-connected copy of `L_k`.
Any two such copies share at least `q-5` core vertices. A core vertex is
omitted by at most two hard pairs (the equations `x=-i` and `x=-2i` each
have at most one solution), and `t>=3` here, so all core vertices belong to
the union. Uniting 2-connected graphs along at least two common vertices
preserves 2-connectivity; adding the auxiliary core edges preserves it too.

### 3.2 The cost of treating endpoint pairs separately

A *pair-contained partition* is a partition into cycles or singleton edges
each contained in the union of the red and blue paths for one abstract
matched endpoint pair. This permits arbitrary rearrangement **within** that
union, not merely a particular splitting of its original walk.

For each hard pair the exact cost is `k+1` by §2. Each auxiliary pair is a
triangle, with exact cost one. Hence the exact pair-contained optimum is

```
Q_q = t(k+1) + (q-1)/2
    = t(q+1)/4 + (q-1)/2
    = q^2/96 + O(q) = Theta(N^2).                 (1)
```

There are infinitely many primes `q=3 mod 4`. This proves a quadratic
independent-repair trap **inside the full odd-color support and matching
hypotheses**, not just for ordinary bounded-load paths. The direct lift of
one hard doubled matching edge is the concatenation of `P_i` with the
reverse of `Q_i`, a closed trail that repeats every internal core vertex.
It is not a simple cycle.

### 3.3 Unrestricted escape is linear

Delete the `4t` edges incident with private terminals, retaining all core
edges including the auxiliary triangles. Each core vertex is internal in
both paths in all but at most two hard pairs, so its original hard-pair
degree is at least `4t-8`. Deleting terminal edges reduces that by at most
four: their core endpoints are `i,2i,-3i,-4i`, and each multiplier is
injective in `i`. Thus the core has minimum degree at least `4t-12`, which
is at least `(q-1)/8` for `q>=397` (using `t>=q/24-7/6`).

The Conlon–Fox–Sudakov linear-minimum-degree theorem, stated at
`/corpus/src/1310.0632/1310.0632.tex:41-45`, gives an `O(q)` partition of
this core into cycles and single edges. Add the `4t=O(q)` terminal edges as
singletons. Since the full graph is even, all singleton edges together form
an even subgraph; replace them by edge-disjoint simple cycles, without
increasing the number of pieces. Therefore

```
tau(G_q) = O(q) = O(N),                            (2)
```

where `tau` is the unrestricted optimum. The theorem supplies existence,
not an explicit uniform switching algorithm. The finite verifier also builds
concrete globally mixed partitions for some small `q`, but does not prove
(2) for all `q`.

### 3.4 A quantified obstruction to “independently split, then switch O(N) times”

A *transition system* pairs the incident edges at each vertex. It partitions
the edges into closed trails, potentially nonsimple. A local switch chooses
two pairs `(e1,e2),(e3,e4)` at one vertex and replaces them by either of
the other two pairings. It changes the number of closed-trail components by
at most one: it either merges two components, splits one, or preserves the
number.

Start with **any** independently repaired simple-cycle partition as in
§3.2, so its transition system has at least `Q_q` components. For any fixed
constant `C`, any sequence of these local switches resulting in at most
`C N` simple cycles must have length at least

```
Q_q - C N = Omega(N^2).                            (3)
```

There is no restriction on the intermediate switches, on which pairs/colors
are mixed, or on intermediate trails being simple. This is an unrestricted
lower bound on *that switch invariant from that starting state*. It is not
an unrestricted lower bound on `tau`, and it does not count switches from
the original `N/2` closed trails before they were independently split.

## 4. An all-partitions obstruction and an exact reduction

Let `G` be any even simple graph on `n` vertices. Attach a private 4-cycle

```
v -- a_v -- b_v -- c_v -- v
```

to every original vertex `v`; call the result `H`. Then `H` is even, simple
and has `4n` vertices. Every perfect matching `M` of `H` avoids **all** core
edges: the private 3-set `{a_v,b_v,c_v}` has odd size and only one outside
neighbor, so it must use a matching edge to `v`; this consumes every core
vertex. Perfect matchings do exist, e.g. `v a_v` and `b_v c_v` for each `v`.

Color `M` red and `H-M` blue. Red is a perfect matching; blue has odd degree
at every vertex. Red is already a family of one-edge paths, and Lovász
gives a blue path family with one endpoint at every vertex. Thus this is a
two-color perfect-endpoint system at **every** vertex, for every choice of
`M`. A simple cycle is contained either in the core or in one petal because
the petal meets the rest of the graph at only `v`. The same containment is
trivial for a singleton edge. Consequently, for every `M` and every
unrestricted cycle/edge partition, every piece that covers a core edge is
blue-only. In fact

```
tau(H) = tau(G) + n.                               (4)
```

The upper bound adds the `n` petal cycles to an optimal core partition; the
lower bound follows from the block containment and the nonempty edge set of
each petal.

For the explicit core `G=K_{2r+1}`, Walecki gives `tau(G)=r`, and the
single-vertex degree bound gives the matching lower bound, even allowing
singleton edges. Explicitly, on vertices `infinity` and `Z/(2r)`, the `r`
Hamilton cycles are `infinity, j, j-1, j+1, ..., j-(r-1), j+(r-1), j-r,
infinity` for `0<=j<r` (the paired terms use `1<=s<r`; indices are modulo
`2r`). Hence `N=4(2r+1)`, `tau(H)=3r+1`, and **every** partition
has at least `r=Theta(N)` pieces avoiding the red perfect matching, for
**every** perfect matching and every possible blue Lovász path choice.
This disproves the proposed invariant that every output cycle/piece can be
charged to a red matching edge, even if arbitrary global repacking is allowed.
It does not refute an argument allowing a linear number of exceptions.

Moreover, a universal linear cycle-partition theorem for just these two-color
systems is **equivalent** to Erdős–Gallai. The forward implication uses (4)
and `|V(H)|=4n` for arbitrary even `G`. An arbitrary simple graph reduces to
an even subgraph plus at most `n-1` edges: greedily remove simple cycles
until the residual graph is a forest. The reverse implication is immediate,
and for even graphs the singleton-edge subgraph can be decomposed into
cycles without increasing the piece count. The reduction may introduce cut
vertices; it does not assert the equivalent subclass is 2-connected.

Even unlimited switching alone does not add a theorem: all transition
pairings at a vertex can be transformed into any other pairing by local
switches. Therefore, if nonsimple intermediate trails are allowed, any
simple cycle partition of the original even graph is reachable from the
initial path transition system. Proving that a reachable final system has
only `O(n)` simple cycles is precisely the missing global assertion.

## 5. Few color transitions do not control the cycle count

In the preceding family, `M` is a matching. In **every** cycle-only
partition, every red edge has a blue neighbor at each end, so the total
number of red/blue transitions is exactly `2|M|=N`. Nonetheless there are
explicit partitions with quadratically many cycles.

Take `m=3^d`, identify the core `K_m` with the vector space `F_3^d`, and
partition its edges into the `m(m-1)/6` affine lines of three points. Every
pair lies in the unique line `{x,y,-x-y}`, so these are edge-disjoint blue
triangles. Add the `m` alternating-color petal 4-cycles. This gives

```
N = 4m,  cycles = m(m-1)/6 + m = Theta(N^2),
red/blue transitions = 4m = N.
```

On the same graph, Walecki's Hamilton cycle decomposition of the core plus
the petals uses only `(m-1)/2+m=O(N)` cycles. Thus the statement “a cycle
partition with `O(n)` color transitions must have `O(n)` cycles” is false,
but the bad partition is not an obstruction to choosing a better one.

## 6. Verification and limits

Run from the project root:

```
python3 -B Submission/OddEndpoint184Verify.py
```

The verifier exhaustively enumerates cycles and solves exact cover for the
block graphs `k=1,2,3,4`; verifies all edges, colors, endpoint matchings,
2-connectivity and stated bounds for prime overlays `q=31,43,67,103,199,419,1019`;
constructs actual globally mixed simple-cycle partitions for several of
those `q`; exhaustively checks all perfect matchings and simple cycles of
small petal graphs; checks all local-switch choices on `K_5`; and verifies
finite affine triangle decompositions. For example, `q=199` has `N=216`,
independent optimum 549, and the verifier explicitly finds 35 unrestricted
cycles; at `q=419` the independent optimum is 1994 on 452 vertices versus
53 explicitly found cycles, requiring at least 1941 local switches after
independent repair; at `q=1019` it is 11219 on 1102 vertices versus 135
explicitly found cycles. These checks do not establish asymptotics or optimize
the unrestricted partition; the infinite statements use the proofs above and
the cited theorem.

No general mechanism bounding the cost of simultaneously switching the
original colored paths is proved, nor is an unrestricted superlinear lower
bound on `tau`. `Spec.lean` remains unchanged; its SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
