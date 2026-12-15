# Color hubs and Erdős 184: exact gap and explicit obstructions

## Verdict and scope

The color-hub proposal does **not** give a complete reduction as stated.  In the low-degree range it gives a linear cycle/edge partition of the bipartite graph, but its cycles need not respect the original matchings.  This note gives two unconditional, quantitative obstructions:

* An explicit infinite family of even regular graphs for which **every** proper coloring with at most `d+1` colors has no directly projectable hub cycle, although the hub graph has a cycle-only `O(n)` partition and the original graph has a cycle-only `<n/2` partition.  This defeats changing the coloring or choosing a different simple-cycle partition if individual hub cycles are to project directly.
* A concrete `n/2`-cycle hub partition of a hypercube such that replacing **all** hub pairings by the original matchings, while retaining the original-vertex pairings, yields `n(d-1)/8 = Theta(n log n)` simple cycles.  It also needs `Omega(nd)` elementary hub-pair switches.  A different `n/2`-cycle hub partition of the **same** cube can be repaired in `O(n)` switches to `n/4` cycles.  Thus the bad example is not an obstruction to every possible choice or to unlimited global repacking.

Both families satisfy `d <= n/polylog(n)` for any fixed power of the logarithm, eventually.  Neither is a counterexample to Erdős 184.  Unlimited switching is not ruled out: its existence with a linear final count is exactly an additional decomposition theorem for the original graphs.  This note is a paper-level analysis, not a Lean proof.  `Submission/Spec.lean` is not edited.

## 1. The exact compatibility issue

Let `G` be a finite simple even-degree graph on `n` vertices, of maximum degree `d`.  Properly color its edges with `c <= d+1` colors.  For color `i`, its edges form a matching `M_i`.  Make a hub `h_i` and connect it to each vertex covered by `M_i`.  The resulting simple bipartite graph `B` has `n+c` vertices, at most `d+1` on the hub side, and `2|E(G)|` edges.  It is even: `deg_B(v)=deg_G(v)` and `deg_B(h_i)=2|M_i|`.

The given bound `tau(B) <= C(n+c F(c))`, for a fixed polylogarithm `F`, makes `tau(B)=O(n)` when `d F(d+1)=O(n)`.  In particular a suitable `d <= n/polylog(n)` range suffices.  Because `B` is even, any singleton edges of such a partition form an even subgraph; replace them by cycles without increasing the piece count.  Thus parity really does give an `O(n)` **cycle-only** partition of `B` in this range.

However `M_i` is extra data: it prescribes a perfect matching `P_i` of the neighbors of `h_i`.  Call a simple `B` cycle compatible when the two edges it uses at every visited hub are paired by `P_i`.  Contracting the two-edge segments through the hubs gives a simple `G` cycle in which every color occurs once.  Conversely every rainbow simple `G` cycle lifts to such a `B` cycle.  The relevant equivalence is therefore

```
compatible simple B cycle  <-->  rainbow simple G cycle.
```

A general `G` cycle can repeat colors; its lift is then a closed edge-simple **trail**, not a simple cycle of `B`.  Equivalently, a `B` cycle partition chooses its own hub matchings `Q_i`, generally different from the prescribed `P_i`.  For a fixed proper coloring, the minimum number of pieces in a compatible `B` partition is exactly the minimum of `c_0+2s` over partitions of `G` into `c_0` rainbow cycles and `s` single edges.  In particular, the audited bound for *unrestricted* `B` partitions does not establish this fixed-matching bound.

For even `G`, one may globally change each `Q_i` to `P_i` while keeping the transition pairing at each original vertex.  The resulting edge-disjoint closed trails in `B` contract to edge-disjoint closed trails of `G`, and splitting at repeated original vertices gives simple `G` cycles.  This establishes existence of a partition, but by itself gives no `O(n)` bound on its number of cycles.  Section 3 exhibits an explicit superlinear outcome even when the projected trails already happen to be simple.

## 2. An all-colorings obstruction, with an explicit family

Let `d=2r >= 4` and `L=d+1`.  We construct a finite `d`-regular graph `G` of girth at least `L+1=d+2` and even order `n`, with `n` much larger than any fixed power of `d`.

**Finite word construction.**  Let `Omega` consist of all reduced words of length at most `L` on the alphabet `a_1^{+/-1},...,a_r^{+/-1}`.  For each `i`, partially map `w` to the reduced word `a_i w` whenever the result is in `Omega`.  This partial map is injective.  Complete it to a permutation `p_i` of `Omega` by matching the unused domain and image points in a fixed lexicographic order.  The inverse `p_i^{-1}` similarly agrees with left multiplication by `a_i^{-1}` whenever the result remains in `Omega`.

Let `Gamma=<p_1,...,p_r>` and let `X` be the Cayley graph of `Gamma` with generators `p_i^{+/-1}`.  Every nonempty reduced word of length at most `L`, applied to the empty word (rightmost letter first), produces that word: all intermediate suffixes have length at most `L`.  It is therefore not the identity permutation.  In particular the generators and their inverses are distinct and nonidentity, so `X` is simple and `d`-regular.  A simple cycle of length at most `L` would give a nonempty reduced identity word, impossible.  All of `Omega` is in the orbit of the empty word, so

```
|Gamma| >= |Omega| = 1 + d * sum_{j=0}^{L-1} (d-1)^j.
```

Take `G` to be two disjoint copies of `X`.  It has even order `n=2|Gamma|`, even degree `d`, girth at least `d+2`, and `n >= 2|Omega|`.  For every fixed `a`, this lower bound gives `d (log(2n))^a = o(n)`; also `d F(d+1)=o(n)` for every fixed polylogarithm `F`.

**No direct projection for any coloring.**  For any proper coloring with at most `d+1` colors, a compatible simple `B` cycle would project to a rainbow `G` cycle with at most `d+1` edges, contradicting the girth.  Thus there are no compatible `B` cycles, regardless of the chosen coloring and regardless of the chosen partition of `B`.  A partition using only compatible simple `B` cycles and single edges is forced to use all `nd=2|E(G)|` incidence edges as singletons; the corresponding all-singleton partition of `G` costs `nd/2` pieces.

The obstruction is not a lower bound for `tau(G)`: greedily remove simple cycles from `G`.  The remainder is both even and a forest, hence empty, and every removed cycle has at least `d+2` edges.  Thus

```
tau(G) <= |E(G)|/(d+2) = nd/[2(d+2)] < n/2.
```

It is also not caused by an insufficiently good partition of `B`.  In fact, independently of the audited bound, **every** proper coloring of `G` with `c<=d+1` colors has a `B` partition into at most `n/2 + d(d-1)(d+1) = O(n)` cycles and edges.  If `c=d`, every original vertex has all colors.  If `c=d+1`, group original vertices according to the one missing color; within each group all neighborhoods of the hubs are identical and have size `d`.  Split each group into blocks of `d` vertices, leaving fewer than `d` vertices per group.  Each full block induces `K_{d,d}`.  With block vertices `v_x` and hubs `h_j` indexed modulo `d`, its `d/2` Hamilton cycles have edges

```
{ h_j v_{j+2i}, h_j v_{j+2i+1} : j in Z/dZ },  i=0,...,d/2-1.
```

They are edge-disjoint, and the leftovers contain fewer than `d(d-1)(d+1)` edges total.  Use those edges as singletons.  As `B` is even, their union is even and can be further partitioned into cycles without increasing the count.  Since `n >> d^3`, this is a cycle-only `<n` partition for large `d`.

Even more explicitly, if a construction must process each original `B` cycle independently, the original `G` edges whose **two** incidences lie in any one `B` cycle have at most one edge of each color, hence form a forest here.  Edges whose incidences lie in different `B` pieces require cross-piece repair even to be recognized as complete original edges.  Some genuinely global mixing is essential; this does not rule out a successful global algorithm.

## 3. Re-pairing hubs can create superlinearly many cycles

Let `d=2^t >= 4` and `G=Q_d`, with the standard coordinate coloring `0,...,d-1`.  Then `n=2^d`, every vertex has degree `d`, and `B=K_{n,d}`.  Every closed cube walk uses each coordinate an even number of times, so no simple `G` cycle is rainbow.  Thus no compatible simple `B` cycle exists for this coloring.  The graph is nevertheless easily linearly decomposable, as the good control below shows.

### A specific bad `n/2`-cycle partition

Identify a cube vertex with an integer in `[0,n)`.  Partition these integers into consecutive blocks of size `d`, and write each as `bd+x`, `x in Z/dZ`.  In each `K_{d,d}` block take the `d/2` Hamilton cycles displayed in Section 2.  This is a cycle-only partition of `B` with exactly `n/2` pieces.

At each original vertex, record which two color incidences are paired by its `B` cycle.  The resulting vertex transition system depends only on the low bit `x mod 2`:

* low bit 0: `(0,d-1), (1,2), (3,4), ..., (d-3,d-2)`;
* low bit 1: `(0,1), (2,3), (4,5), ..., (d-2,d-1)`.

At hub 0 the partition's pairing is the actual coordinate-0 matching.  At every hub `j>=1`, each partition pair joins opposite low bits, while a true coordinate-`j` pair preserves the low bit.  Hence **none** of the `n/2` hub pairs at `j>=1` is correct.  There are `n(d-1)/2` wrong pairs in total.  An elementary switch replacing two hub pairs can fix at most two, so at least `n(d-1)/4` such switches are needed to impose all prescribed hub matchings.  Switching only original vertices cannot alter any hub pairing.

Now impose every true hub matching, without changing the recorded original-vertex transitions.  In each low-bit class, every nonzero direction pair gives `n/8` cube squares, and there are `(d-2)/2` such pairs in each class: altogether `n(d-2)/8` squares.  The remaining transitions involve directions `0`, `1` and `d-1`; from a low-bit-0 vertex their successive labels are `0,1,0,d-1,0,1,0,d-1`.  These are simple 8-cycles, giving `n/8` in total.  All projected circuits are already simple, and the count is exactly

```
n(d-2)/8 + n/8 = n(d-1)/8 = Theta(n log n),
```

versus `n/2` original `B` cycles.  Therefore merely invoking evenness, changing the hub transitions, and retaining the vertex transitions cannot bound the result by a constant times the `B` piece count.  In the transition-system model, this also rules out a repair that changes hub pairings only by `O(n)` elementary switches and otherwise makes uncovered original edges singletons: `Omega(nd)` prescribed hub pairs remain unavailable to cycle traversals.  This does not rule out batch changes, many switches, or additional global vertex repacking.

### A good partition of the same `B`

The choice of the `B` partition matters.  Let `A` be the even-parity cube vertices.  For each `x in A`, take the path starting at `x` and flipping coordinates `0,1,...,d-2` once in that order.  The paths have `d` distinct vertices, and for each `j<d-1` they use every coordinate-`j` edge exactly once.  Lift each path and close it through the remaining hub `h_{d-1}`.  The starts run through all even vertices and the ends through all odd vertices, so these are exactly `n/2` edge-disjoint simple `B` cycles covering `B`.

All hub transitions except those at `h_{d-1}` now agree with the prescribed cube matchings.  The latter are repaired by `n/4` two-pair switches, pairing paths starting at `x` and `x xor (1,...,1)`.  Their union, plus the two matching edges, is a simple `2d`-cycle.  The result is a full partition of `G` into exactly `n/4` cycles.  Thus the bad partition proves failure of a natural fixed-input repair, not failure of the desired existential statement.

## 4. What an unrestricted repair lemma would still have to prove

A cycle partition of even `B` gives a perfect pairing of incidences at every vertex.  Any perfect matching of incidences can be changed into any other by finitely many two-pair switches.  Allowing intermediate closed trails and not charging for the number of switches, after imposing the prescribed `P_i` at hubs, unrestricted original-vertex switching can realize **any** cycle-only partition of `G`: take the pairings induced by that partition.  Conversely, a successful switched system with at most `Cn` simple projected cycles is already a `Cn` cycle partition of `G`.

Consequently, after the audited theorem supplies some cheap `B` partition, the statement that *unrestricted* switches can produce `O(n)` projected cycles is equivalent to the desired `O(n)` decomposition for the stated class of even `G`; it is not a consequence of parity alone.  This is particularly transparent for any `d`-regular class-1 graph: every vertex sees every color, and `B=K_{n,d}` is independent of which perfect matchings define `G`.  When `d` divides `n` and `d` is even, the block formula gives the same explicit `n/2`-cycle `B` partition for all such graphs.  The prescribed hub pairings contain the entire original graph, and all graph-specific work lies in controlling the repair.

## 5. Other constructions and actual target

* **Subdivision.**  Give every original edge its own degree-two hub.  Contracting simple subdivision cycles now really does give simple `G` cycles; singleton halves occur in pairs.  Indeed `tau(G) <= tau(S(G)) <= 2 tau(G)`.  But `S(G)` has `n+|E(G)|` vertices, and the given bipartite estimate is not `O(n)` when `|E(G)|/n` grows.  If `|E(G)|=O(n)`, the original graph was already linearly decomposable by singletons.
* **Bipartite double cover.**  It has two sides of size `n`, so the supplied unbalanced estimate alone is only `O(n F(n))`.  Moreover a simple lift cycle need not project edge-injectively: the double cover of a triangle is a 6-cycle that projects to the triangle twice.  Projection/splitting needs an additional argument.
* **A genuine positive special class.**  If `G` has a vertex cover of size `k`, the audited bound and the elementary `O(k log(2k))` cycle/edge partition bound on `G[U]` give `tau(G) <= C'(n+k max{F(k),log(2k)})`.  Split into `G[U]` and the bipartite edges from `U` to its complement.  Thus the bound is linear when the displayed additive term is `O(n)`.  This is a vertex-cover assumption, not a consequence of `Delta(G)<=n/polylog n`; for example the `d`-cube has minimum vertex cover `n/2`.
* **The specification is for all simple graphs.**  A uniform `Cn` bound for all even-degree graphs would imply the full target: greedily remove cycles from an arbitrary `H` until a forest `F` remains, so `H-F` is even and `|E(F)|<=n-1`; decompose `H-F` and make the forest edges singletons.  Maximum degree does not increase, so a theorem only in the proposed low-degree range yields that range for arbitrary graphs, but does not itself handle the remaining high-degree graphs.  The unrestricted even reduction is also proved conditionally in `Submission/EvenReduction184.lean`; it does not prove the missing uniform bound.

## Verification and integrity

`python3 -B Submission/ColorHub184Verify.py` verifies literal `B` incidence partitions, prescribed-pair mismatches, and the claimed projected cycle lengths for cube dimensions 4, 8 and 16; it also checks the missing-color block construction for `d+1`-colored regular examples at degrees 4, 6 and 8.  It checks the finite free-word action for `(r,L)=(2,5),(3,7)`.  The all-dimension statements follow from the proofs above, not finite testing.  Final SHA-256 of `Submission/Spec.lean`: `c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
