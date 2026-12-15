# Forest transversals, odd-path routing, and fixed-tree obstructions

## Status

No universal `O(n)` cycle/edge partition, `n-1` cycle bound, or superlinear
lower bound for the **unrestricted** problem is proved here. The sharp
matroid conditions below are proved, as are the sparse-graph corollary, the
conditional equivalences, and several explicit infinite obstruction families. The
quadratic obstruction concerns **frozen input paths plus singleton deletions**;
the same graphs have optimal linear Hamilton-cycle partitions. The arguments
are paper proofs, not Lean proofs. `Spec.lean` was not edited.

All graphs below are finite and simple, cycles and paths are simple and
nonempty, and decompositions are edge partitions. `c(G)` counts components
including isolated vertices, and `r_G(F)=n-c(V,F)` is graphic-matroid rank. An
*even* graph has all degrees even. An even graph has a cycle partition by
repeatedly removing cycles.

The main conclusions are:

* A prescribed cycle partition has a one-forest transversal **exactly** when
  its cycle-support hypergraph is a hyperforest; there is also an exact
  formula for the smallest number of forests and for a maximum partial
  transversal. A global `k <= n-1` piece count is insufficient, even if
  `k=n-1` and the graph is connected.
* Universally, the one-forest assertion is **equivalent** to the unproved
  bound `tau_circ(G) <= n-c(G)` for even graphs. A constant number of forests
  is equivalent, up to constants, to Erdős–Gallai itself. On the positive
  side, the known CFS bound implies an `O(log log(n+4))`-forest transversal
  for **every minimum** cycle partition; and every partition in a graph of
  arboricity at most 3 has a one-forest transversal.
* For a fixed forest `T`, routing is equivalent to partitioning into cycles
  each meeting `T` in one nonempty connected path. Endpoint parity makes
  every tree-cut demand **odd**, not one. A six-vertex connected even graph
  already has an all-odd spanning tree and a perfect-matching residual for
  which the unique Lovász path decomposition has congestion 3 and cannot be
  routed. Congestion is unbounded in an explicit family.
* There is an all-odd residual on `n-2` vertices with a Lovász-tight path
  partition for which preserving **any number of subpaths of the original
  paths** and paying for the rest as singleton edges forces exactly
  `n²/8-n/2` singletons. An explicit global repacking routes the same tree
  for every graph in the family; another partition gives the optimal `n/4`
  Hamilton cycles with a star transversal. Thus the missing step must really
  allow global switching/repacking, not just better endpoint parity.

## 1. Literature in `/corpus`

* Lovász's path-and-cycle theorem is stated in Conlon–Fox–Sudakov (CFS),
  `/corpus/src/1310.0632/1310.0632.tex:10-14`, and in Girão–Granet–Kühn–Osthus,
  `/corpus/src/1911.05501/Introduction.tex:15-22`. If all `s` vertices have
  odd degree, at least `s/2` path pieces are forced by endpoint parity, so
  the bound gives exactly `s/2` paths, no cycle pieces, and each vertex is an
  endpoint once.
* CFS `:18-29` distinguishes the conjectured linear **partition** from
  Pyber's `n-1` **cover**, and proves an `O(n log log n)` partition bound.
  Girão et al. `:44-47,61-67` state Hajós's sharper
  `floor((n-1)/2)` cycle conjecture and the equivalence of Erdős–Gallai with
  the even-graph linear cycle problem. These sources do not establish a
  universal linear partition. The local corpus predates the 2022 paper cited
  in `Spec.lean`; no claim about subsequent global literature is made.
* The Rado calculation can be obtained from Edmonds' matroid-intersection
  min–max theorem, stated in `/corpus/src/2012.13899/2012.13899.tex:45-51`.
  Baiou–Barahona, `/corpus/src/2111.05699/arxiv.tex:144-150,188-193,583-591`,
  give the hyperforest condition, its rank formula, and hypergraph arboricity;
  they credit Lorea and Frank et al. Matroid union is also stated in
  `/corpus/src/1302.3811/1302.3811.tex:47-54`.
* Walecki's Hamilton decompositions of complete graphs are noted in
  `/corpus/src/1911.05501/Introduction.tex:14`; the constructions below
  additionally give the needed round-robin factors explicitly.

## 2. Exact Rado characterization and its consequences

Let `C=(C_1,...,C_k)` be a labelled edge-disjoint simple-cycle family. Put
`U_I=union_{i in I} E(C_i)` and
`N(S)=#{i: V(C_i) subset S}`. With `nu(C)` the maximum number of cycles from
which one can select distinct edges forming a forest, Rado's theorem gives

\[
\boxed{\nu(C)=\min_{I\subseteq[k]}\bigl(k-|I|+r_G(U_I)\bigr).} \tag{1}
\]

Thus all `k` representatives exist iff `|I| <= r_G(U_I)` for every `I`.
Because each cycle is connected, this is equivalent to the **local** test

\[
\boxed{N(S)\le |S|-1\quad\text{for every nonempty }S\subseteq V.} \tag{2}
\]

For necessity, selected edges of cycles contained in `S` form a forest on
`S`. For sufficiency, apply (2) separately to the nontrivial connected
components of `U_I` and sum their ranks. Formula (1) is matroid intersection
between the graphic matroid and the partition matroid allowing at most one
edge from each `E(C_i)`.

The labelled supports `V(C_i)` form a (multi-)hypergraph whose independent
sets are precisely those of (2), the **hypergraphic matroid**. For any integer
`a>=1`, the cycles admit one representative each whose union partitions into
`a` forests if and only if

\[
 N(S)\le a(|S|-1)\quad\text{for every nonempty }S. \tag{3}
\]

Condition (3) is equivalent to `|I|<=a r_G(U_I)` for every `I`: use the
components of `U_I` in one direction, and take all cycles contained in `S`
in the other. For any label set `J`, (1) applied to `J` gives

\[
 a r_{\mathcal H}(J)=\min_{I\subseteq J}
   a\bigl(|J\setminus I|+r_G(U_I)\bigr)\ge |J|.
\]

Matroid union therefore partitions the labels into `a` hyperforests; apply
(2) to each. Conversely, restrict the `a` representative forests to `S`.
Consequently, for `k>0`, the exact minimum is

\[
 a(C)=\max_{|S|\ge2}\left\lceil\frac{N(S)}{|S|-1}\right\rceil
     =\max_{\varnothing\ne I\subseteq[k]}
       \left\lceil\frac{|I|}{r_G(U_I)}\right\rceil. \tag{4}
\]

Set `a(C)=0` for the empty family. The hypergraphic rank formula also makes
the *deficit* explicit: with `P` ranging over partitions of `V`,

\[
 k-\nu(C)=\max_P\sum_{B\in P}\bigl(N(B)-(|B|-1)\bigr). \tag{5}
\]

Here a cycle is counted inside a block only when all its vertices lie there;
singletons contribute zero. Equivalently, derive (5) from (1): for one
inequality take `P` to be the components of `U_I`; for the other take `I` to
be all cycles contained in blocks of a given `P`. The cited hypergraphic
algorithms make these fixed-family tests polynomial-time. They do not find
the needed cycle partition of an arbitrary even graph.

### Hereditary optimality: what the method would prove

Let `tau_circ(H)` be the minimum number of cycles in an even graph `H`, and
let `C` be a minimum cycle partition of `G`. For **every** subfamily `I`,

\[
 |I|=\tau_{\circ}((V,U_I)). \tag{6}
\]

Otherwise, replace just `I` by a smaller partition of its even edge union.
Therefore, if every even `H` has `tau_circ(H) <= a(|V(H)|-c(H))`, then
(1)–(4) show that **every** minimum partition of every even `G` has an
`a`-forest transversal. The converse follows from forest rank. In particular:

* The universal one-forest assertion is equivalent to the universal
  `tau_circ(H) <= |V(H)|-c(H)` assertion. It is not obtained merely by
  applying Rado to an arbitrary `n-1`-cycle partition.
* The existence of **some fixed** integer `a` for all even graphs is
  equivalent to Erdős–Gallai. To see the nontrivial direction from the
  conjecture, convert singleton edges in a partition of an even graph into
  cycles: the singleton-edge subgraph is even. Apply the linear bound
  componentwise and use `v <= 3(v-1)/2` for each nontrivial even component.
  Conversely, for an arbitrary graph delete its odd-vertex `T`-join inside a
  spanning forest (at most `n-c(G)` edges), use `a` forests on the even
  remainder, and retain the deleted edges as singletons.
* Applying the established CFS `O(s log log(s+4))` bound to the even graphs
  in (6), and using their component sizes at least 3, yields the universal
  `a(C)=O(log log(n+4))` for every minimum cycle partition. This is an
  enrichment of the known log-log bound, **not** a constant-forest proof.

A concrete sufficient condition needs no optimality: if `G` has arboricity
`b` and girth at least `g`, then for every edge-disjoint cycle family,
`g N(S) <= e(G[S]) <= b(|S|-1)`. Hence (3) gives
`a(C) <= ceil(b/g)`. In particular every cycle partition of a simple graph
with arboricity at most 3, including every planar graph, has a one-forest
transversal. More generally, `N(S)<=binom(|S|,2)/3` and `N(S)<=k` imply the
universal bound

\[
 a(C)\le\left\lceil\frac{1+\sqrt{1+24k}}{12}\right\rceil\quad(k>0). \tag{7}
\]

### The global count does not imply Rado

The seven Fano triples

```
012  034  056  135  146  236  245
```

partition `K_7` into triangles. Add a triangle `078`. The graph is connected
and even, with `n=9` and eight displayed cycles, exactly `n-1`. But `S=0..6`
contains seven cycles and has graphic rank 6, so no one-forest transversal
exists for this partition; (1) gives `nu=7`. Repartition `K_7` into three
Hamilton cycles and keep `078`: all four cycles contain 0 and admit a star
transversal. Thus neither this example nor (2) is a graph obstruction.

The failure can be unbounded even with the global count exactly `n-1`. Let
`q=3^d`, `d>=2`, and partition `K_q` into the affine Steiner triples
`{x,x+h,x+2h}` in `F_3^d`. There are `k0=q(q-1)/6` triples. Attach
`t=k0-(q-1)` disjoint new triangles at vertex 0. The resulting even graph has
`n=q+2t` vertices and `k0+t=n-1` displayed cycles. For this partition,

\[
 a(C)=\lceil q/6\rceil=\Theta(\sqrt n).
\]

The lower bound uses the `q`-vertex core. For the upper bound, pair
uniqueness gives `N_core(S)<=|S|(|S|-1)/6`, and each complete petal adds one
cycle and two new vertices; the maximum density is exactly `q/6`. By Walecki,
repartition the core into `(q-1)/2` Hamilton cycles and keep the petals. All
these cycles contain 0, so they have a star transversal and total
`(n-1)/2` cycles.

## 3. Fixed-forest routing and the precise odd-matching gap

For an even `G` and any acyclic spanning **subgraph** `T` (isolated vertices
allowed), the following are equivalent:

1. `G-T` is partitioned into simple paths `P_i`, each pair of whose endpoints
   lies in one component of `T`, and their unique `T`-paths `Q_i` are
   pairwise edge-disjoint.
2. `G` has a simple-cycle partition in which each cycle's intersection with
   `T` is a nonempty connected path.

For (1) to (2), let `e` be any `T` edge and let `S` be one of the two
parts obtained by deleting `e` from its own `T` component. The number of
endpoint pairs separated by `S` is congruent to
`|delta_{G-T}(S)| = 1 (mod 2)`, because `G` is even. It is therefore at
least 1, and at most 1 by disjointness: **every** `T` edge is used exactly
once. Each union `P_i union Q_i` is even. It may not be one simple cycle:
repeatedly take the first vertex of the remaining `P_i` that also lies on
its remaining `Q_i`, and remove the two initial subpaths. This partitions the
union into simple cycles, each with a nonempty connected `T` part. The reverse
implication removes that part from each cycle.

In particular, a cycle partition with one selected forest edge per cycle
gives the path-routing condition by taking `T` to be **exactly** those edges
and adding isolated vertices. Conversely routing gives a transversal by selecting one `T` edge from
each resulting simple cycle. The cycle count is at most `|T|<=n-c(G)`;
it need not be at most the original number of paths. For example, the two
paths `(0,1,2,3,4)` and `(0,5,2,6,4)` form two 4-cycles, not one cycle.

If `G-T` is odd on its nonisolated vertex set `A`, then `A` is the odd-degree
set of `T`. Lovász provides a nonempty set `M_H` of endpoint perfect
matchings on `A`. Independently, pairing incident tree edges at each vertex,
leaving one unpaired precisely at odd vertices, partitions `T` into simple
paths and produces a nonempty set `M_T` of routable matchings on `A`.
For a **connected** `T`, a given matching is in `M_T` exactly when every
fundamental `T` cut is crossed once. Parity guarantees each load is odd, but
not that it is 1. The desired odd-path argument needs

\[
                         M_H\cap M_T\ne\varnothing, \tag{8}
\]

possibly after changing `T` and/or globally switching the paths. The two
separate existence theorems do not imply (8). For a forest with several
components the matching must also pair vertices inside the same component.

The universal-vertex case is special: if an even graph has a universal vertex
`v`, then `n` is odd, `T` can be the star at `v`, and `G-v` is odd on all
`n-1` leaves. Lovász gives `(n-1)/2` paths with every leaf an endpoint once.
Every such matching routes edge-disjointly through the star, and `v` is
absent from the paths, giving `(n-1)/2` simple cycles and a star
transversal. This argument does not extend to an arbitrary tree merely by
endpoint parity.

A further warning: if one insists that `G-T` be odd at **every** vertex,
then for `G=C_{2m}` every possible `T` is a perfect matching, and `G-T` is
the other perfect matching. All its path endpoints lie in different
components of `T`, so none can be routed. This does not rule out an odd
residual *with isolated vertices*: choosing `T=C_{2m}-e` leaves the one-edge
path `e`.

## 4. Two obstructions to fixing or naively extending `T`

### A six-vertex bad spanning tree, and unbounded congestion

Let the four internally disjoint `x-y` branches be `xy`, `x-a-y`, `x-b-y`,
and `x-c-d-y`. Their union is even. The spanning tree

\[
 T=\{xy,ay,xb,xc,dy\}
\]

has all degrees odd, while `G-T={xa,yb,cd}` is a perfect matching. Every
Lovász decomposition of the residual is forced to use these three one-edge
paths; their unique `T`-paths all use `xy`. Thus the parity condition and
unique endpoint property hold, but the cut load is 3 and both fixed-forest
routing conditions of Section 3 fail for this `T`. More generally, if `G-T`
is a perfect matching on all `n>0` vertices of a simple graph, routing is
impossible for **any** forest `T`:
each of its `n/2` forced paths needs a `T`-path of length at least 2, but
`|T|<=n-1`. The graph itself is not an obstruction: take
`T'=G-{xa,xb,xc}`. Its residual is the 3-edge star at `x`; paths `a-x-b` and
`x-c` route disjointly through `T'` and give two cycles.

For an arbitrary `r>=2`, use `2r` branches: `xy`, the two length-2 branches
through `a,b`, and `2r-3` length-3 branches `x-c_j-d_j-y`. The graph has
`n=4r-2` vertices. Let `T_bad` contain `xy,ay,xb,xc_j,yd_j`. It is an
all-odd spanning tree and the complement is the perfect matching
`{xa,yb,c_jd_j}`. Its forced route load on `xy` is `2r-1=n/2`. In contrast,
let `T_good` be `G` minus the first edge at `x` of every non-direct branch. The
residual is a star with `2r-1` edges; pair its arms into `r-1` two-edge paths
and one singleton path. Their tree routes are disjoint, giving `r` simple
cycles with a star transversal. Thus the bad congestion is linear but the
actual cycle optimum is exactly `r`: every cycle uses exactly two branches.

### Does “spanning forest” mean maximal?

The equivalence in Section 3 is exact if spanning means “same vertex set,”
not necessarily maximal. If it means a maximal forest of `G`, the immediate
extension of the selected forest is **not justified**. The six-vertex bad
tree extends the transversal `{xy,ay}` of cycles `(x,y,d,c)` and `(x,a,y,b)`,
but fails even when all cycles may be reselected. More strongly, there need
not be **any** maximal tree preserving the prescribed cycle partition:

* Take the first six Fano triangles displayed above, on `S={0,...,6}`, and
  add `C=(0,7,1,8,2,9)`. The six core representatives
  `01,03,56,35,14,23` form a tree on `S`; adding `07` gives a transversal
  forest for all seven cycles.
* A spanning tree meeting all six core triangles has at least six internal
  `S` edges, hence those edges already connect all of `S`. To span 7,8,9,
  its intersection with `C` must touch all three. If that intersection is
  connected, it also contains at least two of `0,1,2`, making a cycle with
  the core tree. Impossible.

This is only a **prescribed-family** obstruction: the same graph has the
four-cycle partition

```
(0,1,3,2,6)  (0,2,1,6,4,3,5)  (0,3,6,5,1,4)  (0,7,1,8,2,9)
```

and a good maximal spanning tree with edges
`02,13,14,15,17,18,28,29,56`. We do **not** claim that existential equivalence
with maximal spanning forests is false; it requires an additional global
repartition/extension lemma not supplied here.

## 5. Exact quadratic barrier to frozen-path singleton repair

Let `p>=2`, `q=2p-1`, and let `A={a_*} union {a_i:i in Z_q}` and similarly
`B`. Take two complete graphs `K_{2p}` on `A,B` and the matching
`a_*b_*` plus `a_i b_i` for all `i`. This graph `G=K_{2p} square K_2` has
`n=4p` vertices and degree `2p`. Let `T` be the two stars at `a_*,b_*` plus
the central edge `a_*b_*`. Then `H=G-T` consists of the two `K_q` on the
leaves and their matching; its `2q=n-2` nonisolated vertices all have odd
degree.

Define `w_0=0`, `w_j=sum_{h=1}^j (-1)^{h+1}h` for `1<=j<=p-1`, and
`z=w_{p-1}` modulo `q`. The `w_j` are distinct and `gcd(z,q)=1`: if
`p-1=2s` then `z=-s,q=4s+1`, and if `p-1=2s-1` then `z=s,q=4s-1`.
For every `t in Z_q`, let

\[
 P_t=(a_{t+w_0},\ldots,a_{t+w_{p-1}},
      b_{t+z+w_0},\ldots,b_{t+z+w_{p-1}}). \tag{9}
\]

The middle step is the matching edge `a_{t+z}b_{t+z}`. The consecutive
absolute differences in each side are `1,...,p-1`; translating them gives
every edge of each `K_q` once. The middle edges cover the matching. Hence the
`q` paths edge-partition `H`, all have length `q`, and their endpoints are
`a_t,b_{t+2z}`, each active vertex occurring once. This is a Lovász-tight
partition. All `q` unique tree routes use `a_*b_*`.

Now impose the following *frozen* repair rule: retain any collection of
edge-disjoint contiguous subpaths of the original `P_t`, close each with a
pairwise edge-disjoint path in this fixed `T`, and make every other `H` edge
a singleton. Any number of fragments per original path is allowed, but
fragments from different original paths cannot be spliced together.

A retained cross-side fragment uses the central tree edge, so there is at
most one and it has at most `q` edges. Every other retained fragment lies
wholly on one side and has at most `p-1` edges. Its tree route uses two
leaf-edges. There are at most `floor(q/2)=p-1` such fragments per side.
Since `|E(H)|=q²`, at least

\[
 q^2-\{q+2(p-1)^2\}=\boxed{2p(p-1)=n^2/8-n/2} \tag{10}
\]

`H` edges must be singletons. This lower bound is attained: keep `P_0`;
the endpoint pairs of full `A`-side subpaths form one `q`-cycle because
`gcd(z,q)=1`. Delete vertex `a_0` and choose a perfect matching of the
remaining path. Do the same on `B`, deleting `b_{2z}`. Keep the corresponding
`p-1` side subpaths on each side. Their routes and that of `P_0` partition
`T`; all retained cycles are simple since the two star centers are absent
from `H`.

There is also a one-switch barrier. Each side-half of each original path has
`p` vertices among `q=2p-1` vertices, so the two `A` halves and also the two
`B` halves of any two original paths intersect. A single tail exchange at a
common `A` vertex that changes two cross-side endpoint pairs into one `A-A`
and one `B-B` pair makes the new `B-B` walk contain both entire `B` halves;
it repeats a vertex. The symmetric argument applies to a junction in `B`.
Thus no one-junction, two-path switch can directly reduce the cut load while
keeping both new paths simple. This does not exclude multi-junction switches.

In fact, **the same bistar `T` is routable for every `p`**, by a global
repacking. Label each clique by `{infinity} union Z_q`, with `infinity` its
star center. For `t in Z_q`, define the perfect matching

\[
 F_t=\bigl\{\{\infty,t\}\bigr\}\cup
     \bigl\{\{t+i,t-i\}:1\le i\le p-1\bigr\}.
\]

The `F_t` partition the clique edges: a finite edge `uv` has unique factor
`t=(u+v)/2` modulo odd `q`. Furthermore `F_t union F_{t+1}` is a Hamilton
cycle: its alternating vertex sequence is
`infinity,t,t+2,t-2,...,t+2(p-1),t-2(p-1),infinity`, which visits every
residue because 2 is invertible modulo `q`. Hence `K_{2p}-F_t` decomposes
into `p-1` Hamilton cycles by pairing the remaining factors consecutively in
cyclic order.

Use these `p-1` clique cycles in `A` with `F_0` removed, and similarly in
`B` with `F_1` removed. The remaining edges, namely `F_0` in `A`, `F_1` in
`B`, and all the matching rungs, form one Hamilton cycle: contracting rungs
gives the Hamilton cycle `F_0 union F_1`, whose alternating edges lift
through the two sides. The `2p-1=q` cycles partition `G`. Each pure clique
cycle meets `T` in the two star edges at its center, and the mixed cycle meets
`T` exactly in `a_0-a_*-b_*-b_1`. Removing these tree paths gives `q` simple
paths partitioning `H`, with exactly one cross-side endpoint pair, all other
pairs on one side, each leaf used once, and pairwise edge-disjoint `T` routes.
This proves (8) for this entire family, not for arbitrary even graphs. It is
a global reassembly, not a claimed sequence of valid one-junction switches.

Nevertheless the **unrestricted optimum is exactly `p=n/4` cycles**. Delete
one vertex from a Walecki Hamilton-cycle decomposition of `K_{2p+1}`. This
partitions `K_{2p}` into `p` Hamilton paths with every vertex an endpoint
once. Lift each path through the two clique copies and close it with the two
matching edges at its ends. The resulting `p` edge-disjoint Hamilton cycles
partition `G`; all contain `a_*`, so representatives may be chosen in a
star. Degree `2p` proves the corresponding lower bound of `p` cycles. Thus (10)
is **not** a superlinear Erdős–Gallai obstruction.

For a separate small certificate at `p=2`, label `A=(0,1,2,3)`,
`B=(4,5,6,7)`, with centers 0 and 4. The three paths `(1,2)`,
`(3,1,5,6,7)`, `(5,7,3,2,6)` partition `H`, use every active vertex once as an
endpoint, and have disjoint `T` routes. The verifier also checks an independent
`p=3` certificate.

## 6. Reproduction and remaining step

Run

```
python3 /workspace/leanproject/Submission/ForestTransversal184ResearchVerify.py
```

The script uses `networkx` and OR-Tools and checks:

* all 30 unlabeled even graphs on one to six vertices and all 152 of their
  cycle partitions, checking the maximum-partial and deficit formulas (1),
  (5), the two expressions in (4), and (2)/(3) by direct representative
  search; the Fano example also tests nonzero deficit;
* all 982 spanning trees of the 14 connected even nontrivial atlas graphs
  through six vertices, comparing independently enumerated route-path covers
  with `T`-connected cycle covers. There are no failures through five
  vertices and exactly 8 bad trees on six vertices;
* the Fano deficit and alternative star, affine examples `q=9,27,81`, four
  theta sizes, the tight-core obstruction (including a CP-SAT infeasibility
  check) and its explicit good repartition. For the 12 affine core triangles
  on nine vertices, independent CP-SAT representatives verify maximum partial
  size 8, deficit 4, and sufficiency of two forests;
* the frozen construction for `p=2,3,4,6,10,16`, including an independent
  CP-SAT optimum for `p<=4`, exact attaining fragments, the round-robin
  same-tree routing construction, and the optimal `p`-Hamilton-cycle
  star-transversal partition; two small independent path certificates are
  also checked.

These finite checks support, but do not replace, the proofs above. A concrete
sufficient missing lemma would say that every cycle partition of every even
`H` with more than `a(|V(H)|-c(H))` cycles admits an edge-preserving global
repartition into fewer cycles, for one absolute `a`. For unrestricted global
repartitions this is already equivalent to the constant-forest/Erdős–Gallai
target, but it gives no prescribed local switch. For the routing route, the
corresponding unresolved task is to find a forest and compatible endpoint
matching, or globally reorganize the obstructed paths, while controlling all
costs. No such universal compression, intersection theorem (8), maximal-tree
extension theorem, or superlinear unrestricted obstruction is proved here.
