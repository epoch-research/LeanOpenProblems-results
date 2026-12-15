# Globally balanced Lovász-path routing through a cheap reservoir

## Status and the proved results

This note does **not** settle `Submission/Spec.lean`, either by proving a
universal linear bound or by producing a superlinear lower bound. It gives a
new, checked routing argument and consequences for two classes, and an
explicit obstruction to extending that argument by preserving the prescribed
Lovász paths. The arguments are paper proofs, **not Lean proofs**. `Spec.lean`
was not changed.

Let `tau(G)` be the minimum number of simple cycles and singleton edges in an
edge **partition** of the finite simple graph `G`, and put `n=|V(G)|`. For
`t>=2` define

\[
 F(t)= [\log_2(2t)]^5[\ln(2\log_2(2t))]^6,
 \qquad F(0)=F(1)=1.
\]

We use the all-bipartite theorem proved in
`RainbowRounding184Research.md` and independently audited in
`RainbowRounding184Audit.md`. In particular, the proof here is conditional on
that paper theorem and its cited inputs, Pyber's covering theorem and the
permutation local lemma. We also use Lovász's theorem that every `v`-vertex
simple graph has an edge partition into at most `v/2` paths and cycles. No
cycle cover is treated as a partition.

The main conclusions are:

1. A **bounded-congestion routing lemma** closes an arbitrary Lovász-sized
   family of paths through a vertex reservoir as *actual simple, edge-disjoint
   cycles*. It works even when the original paths overlap at vertices, and it
   has no multiplicative cost in the connector length. The lemma uses global
   load caps on both attachments and internal reservoir vertices.
2. Let `B_s` be the graph on `V(G)` whose edges are the pairs with fewer than
   `s` common neighbors in `G`, and let `r=ceil(sqrt(n))`. There is an
   absolute constant `C` such that, whenever `s>0` and
   `Delta(B_s)<=r`,
   \[
       \boxed{\tau(G)\le C\left(n+{nrF(n)\over s}\right).} \tag{1}
   \]
   In particular, if `s>=32rF(n)`, then `tau(G)=O(n)`. The exceptional
   pairs need not have a small vertex cover: an example below has a matching
   of `Theta(n)` zero-codegree pairs, while all other pairs have large
   codegree. An individual two-edge closure is impossible for every bad pair;
   the global router uses longer actual connectors.
3. For `n>=2`, write
   \[
     h(G)=\min_{1\le |S|\le n/2}{e(S,V\setminus S)\over |S|}.
   \]
   There is an absolute `C` such that
   \[
       \boxed{h(G)\ge 32n^{4/5}F(n)^{2/5}\quad\Longrightarrow\quad
                    \tau(G)\le Cn.} \tag{2}
   \]
   Thus, for every fixed `epsilon>0`, expansion at least
   `n^(4/5+epsilon)` gives a linear bound for all sufficiently large `n`.
   The proof samples one small vertex reservoir, obtains robust short
   connectors from two *simultaneously grown* expansion layers, and applies
   the balanced router. Compared with the `n^(8/9)` expansion condition in
   `RainbowRounding184Audit.md`, the exponent is strictly smaller
   asymptotically. This remains a restricted theorem, not a sparse-expansion
   decomposition of an arbitrary graph.
4. A clique reservoir of size `o(sqrt(n))` can be cheap and adjacent to every
   path endpoint, yet fail to close a Lovász partition. In an explicit
   `n=2t^3+t` family, all paths are Hamiltonian, their endpoints are distinct,
   and every endpoint has `t/2` reservoir neighbors. Nevertheless **every**
   cycle/edge partition must break at least `(t^3-t^2/4)/2` of those original
   paths. The graph itself has a partition into fewer than `5n/2` pieces.
   This is a lower bound on *preservation of a prescribed path family*, not a
   superlinear lower bound on `tau(G)`.

## 1. The hereditary reservoir bound and endpoint trimming

The audited bipartite theorem gives, for an absolute constant `C_b`,

\[
 \tau(B)\le C_b\{N+tF(t)\}
\]

for every simple bipartite graph with parts of sizes `t,N`, with the
`0,1` cases trivial. If an `n`-vertex graph `R` has a vertex cover `U` of
size `t`, split its edges into those between `U` and `V\U` and those inside
`U`. The former obey the bipartite bound and the latter admit the elementary
`O(t log(2t))` longest-cycle partition. Hence, for another absolute `C_0`,

\[
 \boxed{\tau(R)\le C_0\{n+tF(t)\}.} \tag{3}
\]

The same statement holds after **any edge deletions**, since `U` remains a
vertex cover. In particular, `tF(t)<=n` makes the unused reservoir cost
`O(n)`, regardless of which reservoir edges were used for routing.

We also use the following version of the endpoint-trimming lemma. If a graph
has an edge partition into `c` cycles and `p` nontrivial paths, and
`r=ceil(sqrt(n))`, then it has a partition into the same cycles, at most `p`
subpaths, and at most `2p` additional singleton edges, with every vertex an
endpoint of at most `r` remaining paths. To see this, if `v` has more than
`r` path ends, their first neighbors are distinct because the paths are
edge-disjoint. If one path has length 1, make its edge a singleton. Otherwise,
if all those neighbors already have at least `r` ends, the total number of
ends is at least `(r+1)^2>n>=2p`, a contradiction. Trim a first edge to a
nonfull neighbor. The sum of endpoint excesses above `r` strictly decreases,
so at most `2p` trims are made. Applying Lovász to `G[V\U]` therefore gives

\[
       c+p\le n/2,\qquad z\le n,\qquad d\le r,               \tag{4}
\]

where `z` is the number of trimmed singletons and `d` is the maximum endpoint
load. A path that disappears on trimming is counted only by its singleton.

## 2. The global bounded-congestion path router

Let `U` be a vertex set, `R=G[U]`, and suppose the edges of `G[V\U]` are
partitioned into `c` cycles, `p` nontrivial simple paths, and `z` singleton
edges. Let the maximum number of these path ends at any outside vertex be
`d`. Fix positive integers `L,H,ell`, and define

\[
 \Delta=L+2H,\qquad w=\left\lfloor{(\ell-1)p\over H}\right\rfloor.
\]

**Router lemma.** Assume:

* each outside path endpoint has at least `D` neighbors in `U`, where
  \[
        D>d-1+\left\lfloor{2p\over L}\right\rfloor;             \tag{5}
  \]
* for all distinct `a,b in U`, every `F subset E(R)` with
  `Delta(F)<=Delta`, and every `W subset U` with `|W|<=w`, the graph `R-F`
  has a simple `a`–`b` path of at most `ell` edges whose **internal** vertices
  avoid `W`. Endpoints may belong to `W`.

Then the paths can all be closed, separately, into edge-disjoint simple
cycles, using only unused edges touching `U`. Consequently

\[
       \boxed{\tau(G)\le c+p+z+C_0\{n+|U|F(|U|)\}.}           \tag{6}
\]

**Proof.** First assign a neighbor in `U` to each path-end occurrence, one
occurrence at a time. Give every `u in U` capacity `L`. At a current outside
endpoint `x`, at most `d-1` of its neighbors have already been used by an
`x`-to-`U` attachment edge. At most `floor(2p/L)` reservoir vertices have
full capacity. Inequality (5) supplies a fresh neighbor with spare capacity.
Thus all attachment edges are distinct, and each reservoir vertex is
assigned at most `L` path ends.

Route the assigned endpoint pairs sequentially. Maintain the number `h(u)`
of previously selected internal reservoir paths in which `u` was an
**internal vertex**, never allowing it to exceed `H`. If a path has the same
assigned reservoir vertex `a` at both ends, close it with the two distinct
edges `x-a-y`; this uses no edge of `R`. Otherwise let its assigned vertices
be distinct `a,b`. Let `F` be the union of previously used edges of `R`, and
let `W={u:h(u)>=H}`. Each used reservoir edge incident to a vertex is charged
either to an assigned endpoint there or to an internal visit, so
`Delta(F)<=L+2H`. Every earlier connector has at most `ell-1` internal
vertices, so `|W|<=floor((ell-1)p/H)=w`. The hypothesis supplies an
`a`–`b` path in `R-F` whose internal vertices are not full. Add its edges
to `F` and increase the relevant `h` values.

The two outside endpoints of every original path are distinct. Its new
connector has all internal vertices in `U`, so it is internally disjoint from
that original path; their union is a **single simple cycle**. Distinct new
cycles are edge-disjoint by the attachment and core-edge rules. All unused
edges touch `U`, and (3) partitions them after the routing deletions. This
proves (6). In particular, the proof never counts a long connector as many
cycles. ∎

With (4), taking `L=H=r` and `ell=3` gives `Delta=3r` and `w<=r`.
If every outside vertex has `2r` neighbors in `U` and `R` is robust under
these faults, the right side of (6) is `O(n+|U|F(|U|))`.

### A concrete bipartite router, and a direct common-neighbor corollary

Suppose `U=U_0 disjoint-union U_1`, every cross edge between the two parts is
present, and each part has at least `8r+4` vertices. The required robustness
for `Delta=3r,w=r,ell=3` follows directly. For endpoints on the same side,
at least `|U_other|-r-6r>0` common neighbors avoid `W` and the used edges.
For endpoints on opposite sides, use their edge if it is unused; otherwise
choose a first internal vertex avoiding `W`, the at most `3r` used neighbors
of the first endpoint, and the other endpoint. Choose the second internal
vertex avoiding `W`, the at most `3r` used neighbors of each of the first
internal vertex and the second endpoint, and the first endpoint. The stated
part sizes leave a choice. Therefore any graph with such a core, with every
outside vertex adjacent to at least `2r` core vertices, has
`tau(G)=O(n+|U|F(|U|))`. The outside endpoints' core neighborhoods may even be
**disjoint**.

There is also a simpler length-two criterion: if every two outside vertices
have at least `2r` common neighbors in `U`, trim as in (4) and close each path
by an unused common neighbor. At each endpoint fewer than `r` earlier
attachment edges are used, so fewer than `2r` choices are forbidden. The
result again has the bound `O(n+|U|F(|U|))`, with no edges required inside
`U`. In particular, adjoining `Theta(sqrt(m))` independent universal
vertices to an *arbitrary* `m`-vertex graph produces a graph with an `O(m)`
partition. This says nothing by itself about deleting those new vertices:
the closed cycles become long paths, not cycles in the original graph.

## 3. Almost-universal codegree, including many bad pairs

For `s>0` define the bad-pair graph `B_s` by

\[
 xy\in E(B_s)\quad\Longleftrightarrow\quad
 |N_G(x)\cap N_G(y)|<s.
\]

**Theorem.** If `Delta(B_s)<=r=ceil(sqrt(n))`, then (1) holds with an
absolute constant. Thus `s>=32rF(n)` implies `tau(G)=O(n)`.

**Proof.** The finitely many `n<9` are absorbed into the constant. If
`s<16r`, use (3) with `U=V(G)`; the right side of (1) dominates
`n+nF(n)` up to a fixed factor.

Assume `s>=16r`. Each vertex has a good partner, because `n-1>r`, and
therefore has degree at least `s`. Put `q=16r/s<=1`, and include each vertex
independently in `U` with probability `q`. For every vertex, the expected
number of neighbors sampled into `U` is at least `16r`; for every good pair,
the expected number of sampled common neighbors is at least `16r`. Chernoff
bounds and a union bound show that, with positive probability,

\[
 |U|\le 2qn={32nr\over s},\quad
 |N(v)\cap U|\ge8r\ \ (v\in V),\quad
 |N(a)\cap N(b)\cap U|\ge8r\ \ (ab\notin B_s).                 \tag{7}
\]

For example, the total failure probability is at most
`(n^2+n)e^(-2r)+e^(-16r/3)<1`: `n<=r^2`, `r>=3`, and
`(r^4+r^2)e^(-2r)+e^(-16r/3)` decreases for `r>=3` and is below 1 at 3.
Fix such a `U`.

We verify the router's core condition for `R=G[U]`, faults
`Delta(F)<=3r`, `|W|<=r`, and length at most 3. If `a,b` form a good pair,
at most `6r+r` of their at least `8r` common reservoir neighbors are
forbidden by `F` or `W`, so a length-two path exists.

If `a,b` are bad, choose `v in N_R(a)` outside `W`, outside the at most
`3r` `F`-neighbors of `a`, different from `b`, and not a bad partner of `b`.
At most `r+3r+1+r=5r+1` vertices are forbidden, while `a` has at least
`8r` neighbors in `U`. Thus `v` exists and `v,b` is good. Choose a common
neighbor `w` of `v,b` outside `W`, outside the `F`-neighbors of `v` and
`b`, and different from `a`. At most `r+6r+1=7r+1<8r` vertices are
forbidden. The path `a-v-w-b` is simple and avoids the faults internally.
This also works if `a` or `b` is in `W`.

Apply (4) and the router lemma with `L=H=r, ell=3`; (7) gives the attachment
condition and the preceding paragraph gives robustness. Finally
`|U|F(|U|)<=32nrF(n)/s`, because `|U|<=n` and `F` is nondecreasing.
Equation (6) gives (1), including its linear corollary. ∎

### Many zero-codegree pairs that cannot be discarded as a small exception

The bad-pair degree hypothesis is materially different from assuming that
all bad pairs touch a small set. Let `m` tend to infinity, and take a core
`U` of size

\[
 t=\left\lceil\sqrt m\,[\ln(2m)]^{10}\right\rceil=o(m).
\]

Choose subsets `A_1,...,A_m` of `U` so that, for `i!=j`, every one of
`A_i intersect A_j`, `A_i intersect (U\A_j)`,
`(U\A_i) intersect A_j`, and `(U\A_i) intersect (U\A_j)` has size at
least `t/8`. Independent Bernoulli-`1/2` subsets have this property with
positive probability: a fixed intersection is binomial with mean `t/4`, and the union
bound is at most `4 binom(m,2)e^(-t/32)=o(1)`. In particular each `A_i` and
its complement has size at least `t/4`.

Make `U` a clique. Take outside sets `X={x_i}` and `Y={y_i}`, and put
**any** simple bipartite graph between `X` and `Y`. Join `x_i` to exactly
`A_i` and `y_i` to exactly `U\A_i`. The pair `x_i,y_i` has codegree zero:
its two core neighborhoods are disjoint, and its outside neighborhoods lie
in opposite bipartition classes. Every other pair has at least `floor(t/8)`
common neighbors, using the core. Thus `B_floor(t/8)` is exactly a matching
on `2m=Theta(n)` vertices, whose minimum vertex cover has size `m=Theta(n)`.
For large `m`, `t/8>=32ceil(sqrt(n))F(n)`, so the theorem applies, although
no two-edge connector exists for any of the matching pairs. This is a
restricted, linearly decomposable family, not a lower bound on `tau`.

## 4. A random reservoir in an edge expander

We prove (2). The useful feature is that the following robust connector
property is obtained for **every** later bounded-degree fault set, without
union-bounding over those exponentially many fault sets.

### Layered sampling lemma

Let `G` be an `n>=2` vertex graph with edge expansion at least `s>0`, let
`q in (0,1]`, and suppose

\[
                  q^2s^5\ge 10^6 n^4.                            \tag{8}
\]

Put

\[
 r=\lceil\sqrt n\rceil,\quad
 \ell=\left\lceil {16n\over s}\right\rceil,\quad
 H=\lceil\sqrt{n\ell}\rceil,\quad b={qs^2\over4n}.
\]

There exists `U subset V` with `|U|<=2qn` such that every vertex has at
least `qs/2>=2r` neighbors in `U`, and, for every distinct `a,b in U`, every
`F subset E(G[U])` of maximum degree at most `3H`, and every `W subset U`
of at most `H` vertices, `G[U]-F` has an `a`–`b` path of at most `ell`
edges with all internal vertices outside `W`.

**Proof.** Expansion gives `s<=n-1` and `delta(G)>=s`. For each fixed root
`x`, start with `N_1={x} union N_G(x)` and, as long as `|N_i|<3n/4`, set

\[
 M_i=\{z\notin N_i:d(z,N_i)\ge s|N_i|/(2n)\},\qquad
 N_{i+1}=N_i\cup M_i.
\]

Let `a=|N_i|` and `c=n-a`. The contribution to the cut from vertices
outside `N_i union M_i` is at most `sac/(2n)`, which is at most half the
cut lower bound `s min(a,c)`. Hence

\[
 e(N_i,M_i)\ge {s\over2}\min(a,c).                              \tag{9}
\]

If `a<=n/2`, then `|M_i|>=s/2`; if `n/2<=a<3n/4`, then
`|M_i|>=s/8`. Therefore the process reaches a deterministic set `N^*(x)`
of size at least `3n/4` in at most
`K=ceil(n/s)+ceil(2n/s)` additions. Every `z in M_i` has at least
`s^2/(2n)` neighbors in `N_i`, since `|N_i|>=s`. For any two roots,
`|N^*(a) intersect N^*(b)|>=n/2`.

Choose `U` by independent `q`-sampling. There are at most `n^2` root/vertex
layer requirements, `n^2` root-pair intersections, and `n` vertex-degree
requirements. Chernoff bounds give a positive-probability outcome satisfying
simultaneously

\[
\begin{aligned}
 |U|&\le2qn,\\
 |N(v)\cap U|&\ge qs/2 &&(v\in V),\\
 |N(z)\cap N_i\cap U|&\ge b &&(z\in M_i,\text{ every root}),\\
 |N^*(a)\cap N^*(b)\cap U|&\ge qn/4 &&(a\ne b).
\end{aligned}                                                     \tag{10}
\]

For clarity, the corresponding failure probability is at most
`e^(-qn/3)+n e^(-qs/8)+n^2 e^(-qs^2/(16n))+n^2 e^(-qn/16)`. From (8),
`q s^(5/2)>=1000 n^2`; since `s<=n`, each of `qn`, `qs`, and `qs^2/n`
is at least `1000 sqrt(n)`, making this sum less than 1. Also
`ell<=17n/s`, `H<=6n/sqrt(s)`, and (8) yields

\[
 b\ge {250n\over\sqrt{s}}>40H,\qquad qn/4\ge b,\qquad H\ge r.   \tag{11}
\]

Fix such a `U`. Given distinct `a,b in U`, a fault edge set `F` and a
forbidden set `W`, let

\[
 T=W\cup N_F(a)\cup N_F(b)\cup\{a,b\}.
\]

Then `|T|<=H+6H+2<=9H`, so (10)–(11) provide a sampled vertex
`z in N^*(a) intersect N^*(b)` outside `T`. From `z`, descend the layers
of root `a`: if the current vertex lies in `M_i`, choose an earlier neighbor
in `U\T` along an edge outside `F`. The number of forbidden candidates is
at most `|T|+3H<=12H<b`, so this is possible and the layer index strictly
falls. On reaching `N_1(a)`, take the edge to `a`; the penultimate vertex
is outside `N_F(a)`, so this edge is unused. The resulting path has all
internal vertices outside `W`. Do the same toward `b` using the same `z`.
Their union contains an actual simple `a`–`b` path, obtained by deleting
loops from the concatenated walk. Both component paths have length at most
`K+1<=3n/s+3`, so this simple path has length at most
`6n/s+6<=ell`. All its vertices lie in `U`, its edges avoid `F`, and its
internal vertices avoid `W`. This proves the lemma. ∎

### Applying the lemma

Set `s=h(G)` and `q=1/(4F(n))`. Under the hypothesis (2),

\[
 q^2s^5\ge {32^5\over16}n^4=2^{21}n^4>10^6n^4,
\]

so the layered sampling lemma applies. Its `U` obeys
`|U|F(|U|)<=2qnF(n)=n/2`. Apply (4) to `G[V\U]`, and the router lemma with
`L=r` and helper cap `H=ceil(sqrt(n ell))`. The used core-edge graph has
maximum degree at most `r+2H<=3H`; the number of full helper vertices is at
most

\[
 { (\ell-1)p\over H}\le {n\ell\over2H}\le H/2.
\]

The sampled expansion lemma provides the needed connectors. Each closed
path is one simple cycle, even though `ell` grows with `n`. Equation (6) now
gives `tau(G)<=C n` with one absolute `C`. This proves (2).

The expansion theorem is not merely an application of the near-codegree
theorem: for sufficiently large even `n`, `K_(n/2,n/2)` satisfies (2), but
opposite-side vertices have codegree zero, so `Delta(B_s)>=n/2` for every
`s>0`. Its linear decomposition is of course already elementary.

## 5. A capacity obstruction even for a clique reservoir

Let `t>=2` be even, `p=t^3`, and take `2p` outside vertices. The Walecki
Hamilton cycles of `K_(2p+1)`, after deletion of their common extra vertex,
are `p` edge-disjoint Hamilton paths partitioning `K_(2p)`. Their `2p`
endpoints are all distinct. Orient them as `P_i:x_i to y_i`; write
`X={x_i}` and `Y={y_i}`.

Add a clique `U=A disjoint-union B`, with `|A|=|B|=t/2`, and add all edges
of `K_(A,X)` and `K_(B,Y)`, and no other cross edges. Let `n=2p+t`. The
reservoir is a clique, every prescribed path endpoint has `t/2` reservoir
neighbors, and the endpoint load is 1. Also `t=o(sqrt(n))` and
`tF(t)=o(n)`, so the residual-reservoir theorem is cheap.

Nevertheless, if all prescribed paths are kept intact and closed separately,
each connector must have its internal vertices in `U`: every outside vertex
is already on each Hamilton path, and all outside edges are assigned to the
prescribed paths. An `x_i`–`y_i` connector inside `U` must use an `A`–`B`
edge. There are only `t^2/4<p` such edges, so edge-disjoint closure of all
paths is impossible.

In fact many paths must be changed even if arbitrary global cycle exchanges
are allowed. Let `M={x_i y_i:1<=i<=p}`. Every Walecki path contains exactly
one edge of `M`: all paths are translates of one another modulo `2p`, `M`
is translation-invariant, and the paths partition the `p` edges of `M`.
Call `P_i` **intact** if all its edges lie in one cycle of a final
cycle/edge partition. No simple cycle can contain two intact `P_i`: every
internal vertex of one already uses both cycle incidences, while the other
edge-disjoint Hamilton path also uses that vertex.

An intact path either closes through `U`, consuming an `A`–`B` edge, or
closes with its single outside shortcut `x_i y_i`. In the latter case that
shortcut belongs to a *different*, necessarily non-intact original path.
Because each original path contains exactly one edge of `M`, these shortcuts
inject into the broken paths. If `I` and `B` are the numbers intact and
broken, then

\[
       I\le t^2/4+B,\qquad
       \boxed{B\ge {p-t^2/4\over2}=\Omega(n).}                   \tag{12}
\]

This is not a superlinear partition lower bound. Decompose `K_(2p)` and
`K_t` using Walecki cycles and a matching of singletons, and decompose
`K_(t/2,p)` twice using the elementary complete-bipartite construction in
`Original184Research.md`. The resulting actual edge partition has at most

\[
 (2p-1)+(t-1)+2\cdot {3\over2}(p+t/2)
       ={5\over2}n-2
\]

pieces. Thus global **reselection/switching** is necessary for this input,
but the unrestricted optimum is linear.

## 6. The exact remaining gap and verification

The new router needs a small set `U` that dominates the chosen endpoints and
whose induced graph withstands bounded-degree edge faults and a bounded set
of internal-vertex faults. The high-codegree and high-expansion hypotheses
supply such a `U`; no argument here supplies it for an arbitrary graph. A
hypercube `Q_d` has degree `d=log_2 n`, so for large `n` no proper
reservoir can meet the router's `2ceil(sqrt(n))` outside-degree condition.
It also has `Theta(n)` bad codegree partners at every vertex.

The stronger obstruction in `RainbowRounding184Audit.md` concerns actual
closures, not just that sufficient degree condition. Take odd `d` and any
`U` with `uF(u)<=n`, where `u=|U|`. If `u<=sqrt(n)`, at most
`(d+1)sqrt(n)=o(n)` vertices lie in `U` or have a neighbor in `U`. Otherwise,
`F(u)>=(d/2)^5` for large `d`, so `u<=32n/d^5` and again at most
`(d+1)u=o(n)` vertices lie in or next to `U`. Every remaining vertex `z`
has odd degree `d` in `Q_d[V\U]` and no neighbor in `U`. Parity therefore
forces `z` to be an endpoint of a path in **every** path-and-cycle
partition of the outside graph. At least `(n-o(n))/2` paths have such an
endpoint and cannot be closed through `U`. If singleton edges are allowed
and every remaining path is required to close through `U`, parity instead
forces at least `(n-o(n))/2` singletons. This last cost is only linear; it
does not contradict the conjecture.

The hypercube is linearly decomposable by the CFS hereditary sparse-graph
theorem, so it is not a counterexample. Recursively splitting it into
coordinate subcubes and paying every separating matching separately costs
`Theta(n log n)`. Thus a sparse-cut decomposition still needs a **global**
way to combine separator edges or charge the pieces; the present expansion
theorem cannot simply be applied to the leaves and summed.

In particular, no superlinear lower-bound family for unrestricted `tau`, no
universal fixed-fraction clearing lemma, and no universal edge-disjoint
interlacing/reselection theorem for Lovász paths has been proved. The
precise outstanding step is to find a linear-cost global clearing or switching
argument for graphs not admitting the above reservoir certificates, while
handling sparse cuts without paying every scale separately.

Run

```text
python3 /workspace/leanproject/Submission/GlobalPathRouter184Verify.py
```

The finite checker exhausts all 27,475 connected labelled graphs on 2–6
vertices for the layer-growth inequalities; constructs 3,081 actual
fault-avoiding layer routes in a bipartite example; checks the full path
trimming and edge-disjoint routing on two large-core examples, including
saturated helper vertices; verifies a 41-edge zero-codegree matching and the
actual closures; and checks Walecki paths and the reservoir capacity for
`t=2,4,6,8`. For `t<=6` it also materializes complete explicit cycle/edge
partitions of the obstruction graphs, verifies their `(5/2)n-2` cost bound,
and checks the intact-path charging argument. A separate small partition
exercises both kinds of charge: one intact path uses an `A`–`B` edge and
another uses a shortcut from a broken path. The script checks the displayed
large-parameter inequalities in exact integer arithmetic. These finite checks
are not proofs of the infinite theorems or of the audited bipartite input.

`Submission/Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
