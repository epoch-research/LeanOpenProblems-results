# Endpoint reselection: one saturated core, global repacking, and an exact obstruction

## Status and scope

There is a **positive endpoint-balancing theorem** for arbitrary prescribed
edge-disjoint paths. It allows an original path to disappear and allows the
erased edges of *different* paths to be repacked together. The elementary
version gives endpoint load `O(log n)` and at most `O(n)` new cycles and
single edges. Using the Conlon--Fox--Sudakov (CFS) cycle/edge partition bound
improves the load to `O(log log n)` at the same linear cost. The proof uses
one irreversible saturated core, so there is no accumulation of separately
charged cores across levels.

There is also a side-`A` version, with polylogarithmic load and linear cost,
using the **audited unbalanced bipartite bound** from
`RainbowRounding184Research.md` and `RainbowRounding184Audit.md`. This
version needs the freedom to globally repack erased edges, and it applies to
the side-restricted situation in Section 5 of
`BipartitePairingResearch.md`. The latter note's quadratic-loglog bipartite
bound predates the stronger separately audited bound used here.

Conversely, Section 5 below gives an **exact, side-unrestricted** obstruction
to singleton-only trimming of the prescribed paths. It is a full Lovasz-sized
path partition, including isolated padding, and the optimum number of erased
singleton edges is calculated. It is **not** a counterexample to the theorem
above or to Erdos 184: global repacking of the same deleted edges is linear.

The additional reservoir consequences are conditional on the cited audited
bipartite paper theorem and its cited inputs; the elementary endpoint theorem
and the obstruction are independent of that theorem. These are mathematical
proofs, not Lean formalizations. No `Spec` file was changed, and the results
do **not** prove or disprove the original cycle-and-edge conjecture: the
remaining balanced paths still need to be closed.

## 1. Conventions and inputs

All graphs are finite and simple. Paths are simple and have at least one
edge; cycles are simple. A path endpoint is an occurrence, and the endpoint
load at a vertex is the number of retained paths ending there. An erased path
may have no surviving subpath. All costs below are numbers of pieces in an
**edge partition**, not an overlapping cover; different pieces may share
vertices. Write `tau(H)` for the minimum number of simple cycles and single
edges partitioning `E(H)`.

Let `T(k)` be the maximum `tau(H)` over simple graphs with at most `k`
vertices, and `T(0)=0`. Two actual partition bounds are available:

* Elementarily, for `k>=1`,
  \[
       T(k)\le k\bigl(1+\lceil\log_2 k\rceil\bigr).              \tag{1}
  \]
  To see this, if a `k`-vertex graph has `m>k` edges, repeatedly delete
  vertices of current degree `<m/k`. Not all vertices can be deleted, since
  their deletion degrees would sum to less than `m`. A longest path in the
  remaining graph gives a cycle of length at least `delta+1>m/k`. Removing
  such cycles, each dyadic range `2^j k < m <= 2^(j+1) k` costs at most `k`
  cycles. Since initially `m<k^2`, there are at most `ceil(log_2 k)` ranges;
  the final at-most-`k` edges are singletons. A one-ended maximal path, rather
  than a longest path, also finds the stated cycle after the peeling.
* Put
  \[
       L(k)=1+\log_2\!\log_2(2k+2)\quad(k\ge0).
  \]
  CFS, *Cycle packing*, arXiv:1310.0632, gives an absolute `C_CFS` with
  \[
       T(k)\le C_{\rm CFS}\,kL(k).                              \tag{2}
  \]
  See `/corpus/src/1310.0632/1310.0632.tex:25-30`; the harmless small-degree
  adjustment is included in `L`.

For the side-restricted and reservoir results only, define
\[
 F(k)=[\log_2(2k)]^5[\ln(2\log_2(2k))]^6\quad(k\ge2),\qquad
 F(0)=F(1)=1.
\]
The audited bipartite result supplies an absolute `C_b` such that every
simple bipartite graph with sides of sizes `k,b` obeys
\[
       \tau(H)\le C_b\{b+kF(k)\}.                              \tag{3}
\]
Either side may be designated the `k`-side. It is a partition theorem, and
its non-elementary inputs and audit are explicitly documented in the two
notes named above. In particular, (3) is not a Lean-checked input and is not
the conjectural `O(k+b)` bound for balanced bipartite graphs. `F` is
nondecreasing, and `F(k)>=log_2(2k)` for `k>=1`.

A consequence needed later is the **hereditary vertex-cover bound**: if `R`
has at most `N` vertices and has a vertex cover of size `s`, then
\[
       \tau(R)\le C_0\{N+sF(s)\}                                \tag{4}
\]
for an absolute `C_0`. Split `R` into `R[S]` and the bipartite edges between
`S` and its complement; use (1) for the former and (3) for the latter. This
also holds after arbitrary edge deletions. It does **not** assume that `tau`
is monotone under edge deletion.

## 2. One-pass saturated-core lemma

Let `P_1,...,P_p` be any ordered family of edge-disjoint nontrivial simple
paths in a finite simple graph `G`, and let `r>=1` be an integer. Start every
vertex with load zero.
Process the paths in order. For the current path, call a vertex **available**
if its current load is less than `r`.

* If the path has at least two available vertices, retain its subpath from
  the first to the last available vertex, and increase the load at each of
  those two distinct endpoints by one. These decisions are never revisited.
* If it has at most one available vertex, erase the entire path.

Let `q<=p` paths be retained. Let `S` be the set of vertices whose final
load is exactly `r`, and let `D` be the graph of all erased edges. Then
\[
 \boxed{r|S|\le2q\le2p,\qquad
        E(D)=E(H)\mathbin{\dot\cup}X,\quad
        H\subseteq G[S],\quad |X|\le2p.}                       \tag{5}
\]
Here `X` consists precisely of erased edges crossing from `S` to its
complement; there are **no** erased edges with both endpoints outside `S`.
The load of every retained endpoint is at most `r`.

**Proof.** The load only increases, and every accepted path contributes two
distinct endpoint occurrences permanently. Thus each final saturated vertex
has `r` such occurrences and `r|S|<=2q`.

When a path is retained, every vertex strictly before its first selected
endpoint and every vertex strictly after its last selected endpoint was
already saturated at that moment, hence belongs to the final `S`. Its erased
prefix and suffix therefore contribute only `S`-internal edges, except
possibly the single edge incident to each selected endpoint. There are at
most two crossing edges.

When a path is erased entirely, at most one of its vertices was available.
All its other vertices were already saturated and lie in the final `S`.
Consequently it has no edge with both endpoints outside `S`, and at most
two crossing edges, because the path is simple. Sum over paths. No earlier
accepted path is ever shortened again, so neither the saturation charge nor
the crossing-edge estimate is lost in a later round. The retained subpaths,
`H`, and `X` have pairwise disjoint edge sets. ∎

In particular,
\[
 \boxed{\tau(D)\le 2p+T\!\left(\left\lfloor\frac{2p}{r}\right\rfloor\right).}                                                   \tag{6}
\]
This does **not** bound the number of erased edges: `H` can be dense. Its
cycles may mix erased edges from arbitrarily many different original paths.

**Nonuniform quotas.** The same proof works if each eligible vertex `v` has
an individual integer quota `b(v)>=1`, availability means current load
`<b(v)`, and `S` is the set at quota. Then
`sum_{v in S} b(v)<=2q`; in the unrestricted case the same `2p` crossing
bound holds. Thus `|S|<=2q/r` whenever all quotas are at least `r`.

## 3. Exact endpoint-balancing consequences

### Elementary logarithmic theorem

For `p>=1`, put
\[
       r_p=1+\left\lceil\log_2(2p)\right\rceil.               \tag{7}
\]
Then the algorithm above retains at most one contiguous nontrivial subpath
of each original path, has maximum endpoint load at most `r_p`, and the
erased edges have a cycle/singleton partition using **at most `4p` pieces**.

Indeed, with `k=floor(2p/r_p)`, (1) and `k<=2p` give
`T(k)<=k r_p<=2p`; insert this in (6). The case `k=0` is immediate. The
case `p=0` has no erased edges and needs no threshold. The bound is uniform
in the vertex count and in the order of the paths.

If the original partition has `c` cycles and `p` paths with `c+p<=n/2`,
leave those `c` cycles untouched. The result has

* at most `p` retained paths, load at most `r_p=O(log(n+2))`;
* the original cycles plus at most `4p` new cycles/singles, hence at most
  `c+4p<=2n` designated nonpath pieces; and
* at most `c+p<=n/2` original cycles plus retained paths.

A retained one-edge path is counted as a path in this bookkeeping. In
particular the total number of pieces, including retained paths, is at most
`5n/2`. This statement requires no audited bipartite bound and no CFS
theorem; Lovasz is needed only to guarantee an initial partition.

### CFS log-log refinement

For `p>=1`, instead choose
\[
       r_p^{\rm CFS}=\lceil L(2p)\rceil=O(\log\log(p+3)).       \tag{8}
\]
Since `k<=2p/r_p^CFS` and `L(k)<=L(2p)<=r_p^CFS`, (2) and (6) give
\[
       \boxed{\tau(D)\le (2+2C_{\rm CFS})p.}                   \tag{9}
\]
The same estimate holds for any integer `r>=L(2p)`. Thus any Lovasz partition
into at most `n/2` paths and cycles can be
reselected to endpoint load `O(log log(n+3))`, preserving at most one
subpath per original path and paying `O(n)` cycles/singles. The only
non-elementary input for this refinement is the established CFS partition
bound (2). The theorem makes no promise that every original path survives.

## 4. Forcing endpoints into one side or an eligible set

Let `A` be any set of eligible vertices and put `B=V\A`. Run the same
one-pass algorithm, but only vertices of `A` are available; all final retained
endpoints lie in `A`. Let `S subset A` be the final saturated set. Again
`r|S|<=2q<=2p`. There is an edge-disjoint splitting
\[
 E(D)=E(D[B])\mathbin{\dot\cup}X\mathbin{\dot\cup}E(H),\qquad
 |X|\le2p,\quad S\text{ is a vertex cover of }H.               \tag{10}
\]

For a retained path, every eligible vertex before its first chosen endpoint
and after its last chosen endpoint is already in `S`. After excluding `B-B`
edges, at most one edge at each chosen endpoint can avoid `S`. For a deleted
path, at most one eligible vertex is not yet saturated; after excluding
`B-B` edges, at most the two path edges incident to that vertex can avoid
`S`. This proves (10), including paths that contain no eligible vertex.
Consequently, with
`k_r=min(|A|,floor(2p/r))`, (4) yields the exact structural estimate
\[
 \boxed{\tau(D)\le 2p+\tau(D[B])
       +C_0\{n+k_rF(k_r)\}.}                                    \tag{11}
\]
The `B-B` term is the **actual erased subgraph**, not `tau(G[B])`: arbitrary
edge deletions need not decrease `tau`. It is always bounded by
\[
 \tau(D[B])\le\min\{|E(G[B])|,\ C_{\rm CFS}|B|L(|B|)\}.       \tag{12}
\]

For `p>=1`, take `r=ceil(F(2p))`. Then `k_r F(k_r)<=2p`, so (11)--(12)
provide load `O((log p)^5(log log p)^6)` and cost
`O(n+p+min{|E(G[B])|, |B|L(|B|)})`. For example this is `O(n+p)` if `B` is
independent, or if `G[B]` has `O(n)` edges, or if `|B|L(|B|)=O(n)`.

### Bipartite strengthening

If the original graph is bipartite with sides `A,B`, then `D[B]` is empty
and `H` in (10) has sides `S,B`. Applying (3) directly gives the sharper
\[
 \boxed{\tau(D)\le2p+C_b\{\,|B|+k_rF(k_r)\,\}.}               \tag{13}
\]
For `r=ceil(F(2p))`, the new cycle/singleton cost is at most
`2p+C_b(|B|+2p)`. Thus a bipartite Lovasz partition can be reselected so
**both endpoints lie in `A`**, have polylogarithmic load, and the new
cycle/edge cost is `O(n)`. Any number of paths with at most one currently
available eligible vertex may disappear; even a path with many eligible but
saturated vertices may be erased. The previous side-`A` lower bound in
`BipartitePairingResearch.md:567-599` remains correct for **singleton-only**
trimming; (13) resolves it once global repacking is permitted.

For a direct comparison, in that example take `M=k^3`, `p=M/2`, and the
original desired cap `r=M/k=k^2`. Equation (13) has `k_r<=k` and gives
`tau(D)<=M+C_b(M+kF(k))=O(M)`, while singleton-only side-`A` trimming
requires at least `Mk/8` erased edges. The original `M` singletons can simply
remain set aside. This uses global repacking, not the incorrect unrestricted
interpretation of the old example.

## 5. Exact side-unrestricted singleton-only obstruction

Let `a>=3` be odd, put
\[
 s=a^2,\qquad m=(s-1)/2,\qquad p=am,\qquad n=2p=a(a^2-1).
\]
Take `S` of size `s` and the `m` Walecki Hamilton cycles of `K_s`. Split
**each** cycle at every `a`-th vertex into `a` edge-disjoint simple paths of
exactly `a` edges. Attach a distinct new leaf `x_i` to one end of each of
the resulting `p` core paths. The new path `P_i` has `a+1` edges. Add
`p-s` isolated vertices. Thus the `P_i` are an edge partition of a simple
`n`-vertex graph, and their number is exactly `n/2`.

For every integer `1<=r<=(a-1)/2`, if retained pieces must be subpaths of
the individual prescribed paths and every other edge is a singleton, then
**even if several subpaths per original path are allowed**, the exact minimum
number of singletons needed for endpoint load at most `r` is
\[
 \boxed{D_{\min}=(p-rs)(a+1).}                                 \tag{14}
\]

**Lower bound.** Each nontrivial subpath of `P_i` has an endpoint in `S`,
since its only vertex outside `S` is the leaf `x_i`. At most `rs` retained
subpaths, and hence at most `rs` original paths with any retained edge, can
be charged to the available endpoint occurrences in `S`. At least `p-rs`
original paths are completely erased, each costing `a+1` singletons.

**Matching construction.** It remains to check that the original core
endpoints occur at least `r` times at every vertex of `S`. Use the standard
explicit Walecki cycles on `infinity` and `Z/(2m)`:
\[
 C_i=(\infty,i,i-1,i+1,\ldots,i-(m-1),i+(m-1),i-m),
 \quad 0\le i<m,
\]
with finite entries modulo `2m`. These cycles partition `K_s`: their edges at
`infinity` are disjoint, and their finite edges have sums `2i-1` (a perfect
matching) or `2i` (a matching missing the two fixed points), modulo `2m`.
As `i` varies, every odd and every even sum appears exactly once. Index a
cycle from `c_i(0)=infinity`. Its finite position `h` is `i+(h-1)/2` for odd `h` and
`i-h/2` for even `h`. The split vertices are positions `ja`, `0<=j<a`.
For `1<=j<a`, positions `ja` and `(a-j)a=s-ja` have opposite parity and
their offsets differ by `m`. As `i` runs from `0` to `m-1`, those two
positions together visit every finite vertex exactly once. There are
`(a-1)/2` such pairs. Therefore each finite core vertex is the core endpoint
of exactly `(a-1)/2` of the `P_i`, and `infinity` is the core endpoint of
exactly `m` of them. Select `r` complete original paths for each core
endpoint and erase all the others. All outside leaves are distinct, so the
maximum load is `r`, and the lower bound is attained. ∎

For exact computation at other small caps, any retained subpaths of one
`P_i` can be replaced by the prefix from its unique leaf through the furthest
retained vertex. This keeps at least as many edges, adds only that unique leaf
as an endpoint, and does not increase load at any core vertex: the furthest
vertex was already an endpoint of the last retained subpath. Thus optimizing
the number of retained edges is a weighted bipartite `b`-matching between
paths and their core vertices, with capacity `r` at each core vertex. The
finite verifier solves this matching independently of the counting argument.

Because `n~a^3`, for any endpoint cap `r(n)=polylog(n)` the condition in
(14) holds eventually and `r=o(a)`. Hence `D_min=Theta(p a)=Theta(n^(4/3))`,
which is superlinear. Requiring every original path to retain at least one
edge is impossible whenever `p>rs`, regardless of how many singleton edges
are allowed.

The graph itself has the exact linear optimum
\[
       \boxed{\tau(G)=p+m=p+(a^2-1)/2.}                          \tag{15}
\]
Every leaf edge is forced to be a singleton, and `K_s` requires at least
`binom(s,2)/s=m` further pieces; its Walecki cycles attain this. More
strongly, retain the `rs` complete paths from the construction above. The
core edges erased from the other paths form some subgraph of `K_s`; globally
repack them using (1), and make the `p-rs` erased leaf edges singletons.
The new cost is at most
\[
       p-rs+s\bigl(1+\lceil\log_2s\rceil\bigr)=O(p),           \tag{16}
\]
although the number of erased edges is `(p-rs)(a+1)`. This explicitly
explains why the candidate obstructs per-path singleton repair but not the
reselection theorem.

## 6. Reservoir consequences

These applications use (3)--(4) as well as the CFS refinement; they do not
assert that an arbitrary graph contains the required reservoir.

### Unrestricted endpoints and a log-log universal reservoir

Let `G` have `N>=2` vertices, `U subset V(G)`, `u=|U|`, and put
`r=ceil(L(N))`. Suppose every two distinct vertices outside `U` have at least
`2r-1` common neighbors in `U`. Then
\[
 \boxed{\tau(G)\le C\{N+uF(u)\}}                                \tag{17}
\]
for an absolute `C`.

Apply Lovasz to `G[V\U]`, and then (9) with capacity `r`; this is valid
because `2p<=N` and `L` is nondecreasing. For each retained path with
endpoints `x!=y`, at most `r-1` of the common neighbors are blocked by
previously used `x`-to-`U` edges, and at most `r-1` by used `y`-to-`U`
edges. At least one of the `2r-1` candidates remains. Adding its two edges
closes the path to **one simple cycle**: the original path avoids `U`.
All closures and all old pieces are edge-disjoint. The still-unused edges
of `G` touch `U`; apply the hereditary bound (4) after the routing deletions.
This proves (17). If `uF(u)=O(N)`, the partition is linear. More generally,
assign each outside vertex an integer quota `b(x)>=ceil(L(N))` and require
at least `b(x)+b(y)-1` common neighbors in `U` for each distinct pair
`x,y`. The nonuniform version of (5) still gives the same core bound and
`O(N)` erased-edge cost, while at most `b(x)-1` and `b(y)-1` candidates are
blocked at the two endpoints. Hence (17) remains valid with these nonuniform
quotas.

In particular, for every sufficiently large `m`, adjoin
`u=2ceil(L(2m))=O(log log m)` new independent universal vertices to an
arbitrary `m`-vertex graph. Then `u<=m`, the common-neighbor condition
holds, and `uF(u)=o(m)`, so the augmented graph has an `O(m)` cycle/edge
partition. This strengthens the `Theta(sqrt(m))` sufficient helper scale in
`GlobalPathRouter184Research.md:188-198`. Deleting those helpers from the
cycles generally leaves paths, not cycles, and does not solve Erdos 184.

### One-side bipartite reservoirs

Let `G=(A,B)` be bipartite on `N>=2` vertices, `U subset B`, and
`r=ceil(F(N))`. If every two distinct vertices of `A` have at least `2r-1`
common neighbors in `U`, then
\[
 \boxed{\tau(G)\le C\{N+|U|F(|U|)\}.}                            \tag{18}
\]
Use (13) on `G[A union (B\U)]`, with the larger capacity `r>=F(2p)`, so its
erased edges cost `O(N)` and every retained path has two distinct endpoints
in `A`. Close these paths via unused common neighbors in `U` as above. The
unused reservoir edges form a subgraph of `A x U`; (3), with `U` as its
small side, partitions them at cost `O(|A|+|U|F(|U|))`. In particular the
condition `|U|F(|U|)=O(N)` gives a linear partition, with **no** minimum
degree assumption on the reservoir.

There is also a version that allows `U` to be large. Suppose `|A|>=2`, every
`b in U` has at least `beta |A|` neighbors in `A`, every distinct pair in
`A` has at least `gamma |U|` common neighbors in `U`, where fixed
`beta,gamma>0`, and
\[
       \gamma|U|\ge 2\lceil F(N)\rceil-1.                       \tag{19}
\]
Then
\[
       \boxed{\tau(G)\le C_{\beta,\gamma}N.}                     \tag{20}
\]
Indeed, route as above, using at most `N` reservoir edges. The original
reservoir has minimum degrees at least `gamma |U|` on `A` and `beta |A|` on
`U`. The robust unbalanced minimum-degree lemma (6) of
`BipartitePairingResearch.md:450-487` partitions the residue after **any**
`f` deletions in `O_{beta,gamma}(|A|+|U|+f)` pieces. Here `f<=N`. If
`|A|<=1`, the whole graph is a star or empty and is trivial. Thus (20)
upgrades the earlier `O(N+N^2/(gamma |U|))` reservoir estimate once the
common-neighbor supply reaches the displayed polylogarithmic threshold,
including many `|U|=o(N)` cases.

A further eligible-set variant follows from (11)--(12): if `A subset V\U`
has the common-neighbor condition with `r=ceil(F(N))` and
`B=V\(U union A)`, then
\[
 \tau(G)\le C\{N+uF(u)+\min(|E(G[B])|,\ |B|L(|B|))\}.         \tag{21}
\]
The implicit constant absorbs the CFS constant. Thus a large set of vertices
with no usable reservoir neighbors is permissible when its induced erased
subgraph is uniformly cheap, for example when `G[B]` has `O(N)` edges.

## 7. Why the fixed-order constant-load strengthening is as hard as 184

Fix an integer `r>=1`. Consider the statement `P_r`: there is a constant
`C_r` such that **for every ordered** edge-disjoint path family with
`p<=n/2`, the particular one-pass algorithm of Section 2 with capacity `r`
produces an erased graph `D` with `tau(D)<=C_r p`. Then `P_r` is equivalent
to the full Erdos--Gallai cycle/edge partition conjecture.

If the conjecture holds with `tau(H)<=C|V(H)|`, (5) gives
`tau(D)<=2p+C|S|<= (2+2C/r)p`, proving `P_r`.

Conversely, let `H` be an arbitrary `s`-vertex graph. Lovasz gives at most
`s/2` paths and cycles; splitting each cycle into a path and one single-edge
path gives at most `s` nontrivial paths partitioning `H`. Add `r` fresh
leaves at each core vertex and list those `rs` leaf edges first as one-edge
paths; list the at-most-`s` paths of `H` afterwards. The first `rs` paths are
all accepted and saturate every core vertex. All later paths are entirely
erased, so `D=H` exactly. Here `p<= (r+1)s`; add isolated vertices until
`n=2p` (there are already `(r+1)s<=2p` vertices). `P_r` would therefore give
`tau(H)<=C_r(r+1)s`, the full conjecture.

This equivalence concerns the **specific algorithm with adversarial input
order**. It does not show that an existential constant-load reselection
strategy is equivalent to the conjecture, and it does not rule out another
algorithm or a favorable order. It explains why replacing (2) by a universal
linear bound for this algorithm's arbitrary saturated core is not a free
improvement.

## 8. Finite verification and integrity

Run

```
python3 Submission/EndpointRebalancing184Verify.py
```

The standard-library verifier:

* constructs and checks the elementary cycle/singleton partition for all
  33,868 labeled graphs on `0..6` vertices;
* checks 463,119 capacity instances of 154,373 ordered edge-disjoint path
  families on at most five vertices, including 162,054 instances with at
  least one erased path; path reversal is identified because it leaves the
  selected subpath and both loads unchanged;
* checks 582,408 eligible-set instances, including nonempty `B-B` residues,
  exceptional edges, and 15,768 bipartite instances, plus 67,563 cases with
  nonuniform quotas and possibly ineligible vertices;
* tests 600 random larger families and 3,294 fixed-order arbitrary-core
  instances; the latter use an exact path-partition dynamic program;
* checks the Walecki construction through `a=15`, its exact endpoint counts,
  the lower bound, and explicit global repackings; exact min-cost flow and an
  independent small dynamic program check representative shortening optima;
* verifies concrete earlier side-`A` examples and actual simple, edge-disjoint
  routed cycle/edge partitions through reservoirs of size `2r-1`, both for
  unrestricted paths and for those side-`A` examples with bipartite helpers.

These computations check finite cases and edge accounting, not the infinite
claims or the cited external theorems. In one representative unrestricted
example, `a=15`, `n=3360`, `p=1680`, and the CFS threshold is `r=5`.
Singleton-only repair requires exactly `8880` deleted edges; the explicit
global repacking of those same edges uses `896` pieces. At `r=1`, the
corresponding figures are `23280` and `1846`. The infinite assertions are
proved above.

Initial and final SHA-256 of `Submission/Spec.lean`:
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
