# Erdős 184: original-degree heavy cycles, residuals, and switches

## Status and what is proved

This note does **not** prove or disprove the Erdős–Gallai cycle/edge
partition conjecture in `Submission/Spec.lean`. The proofs below are
mathematical proofs, not Lean proofs. The specification is unchanged.
All graphs here are finite and simple; an **even** graph has even degree at
every vertex. Write `tau(G)` for the minimum number of edge-disjoint simple
cycles and singleton edges partitioning `E(G)`.

There are three distinct outcomes.

1. At the natural original-degree threshold **`c=1`**, the proposed
   “pack heavy cycles, then use singleton edges” strategy is false even if
   the packing is chosen optimally: an explicit even `n`-vertex graph has
   `Theta(n^2)` edges in *no* 1-heavy cycle. These edges form one connected
   **nonclique** component after all heavy cycles are removed. The graph
   nevertheless has an explicit optimal `(n-3)/2`-cycle partition. Thus
   this is a counterexample to that fixed-weight strategy, **not** to
   Erdős 184. It does not rule out a smaller fixed threshold.
2. For **every** `0<c<1`, and for original inverse-strength weights as well
   as original inverse-degree weights, an inclusion-maximal, even
   globally-longest-first, `c`-heavy packing can leave an **arbitrary**
   even graph as its exact residual, with only a constant-factor increase
   in vertices. The original graph can be linearly vertex-connected and
   have all degrees and strengths in one dyadic level. This is not an
   every-packing lower bound: a global switch gives the same example an
   optimal full heavy-cycle partition.
3. No superlinear every-packing obstruction is proved here for any fixed
   `0<c<1`, nor for original inverse-strength weights at threshold 1.
   In particular, neither the negative result at `c=1` nor a bad maximal
   packing settles the more flexible, small-threshold/adapted-weight
   strategy. The remaining universal case is open in this work.

`Submission/WeightedPotential184Verify.py` checks actual simple cycles,
original masses with exact rational arithmetic, CP-SAT packing and Hamilton
factorization witnesses, mincuts, and exhaustive small graphs. Details and
limitations are in Section 8. No numerical test is used as a proof of an
infinite statement.

## 1. Potential, retention, and what the potential does not count

For original `G`, put `w(v)=1/d_G(v)` on nonisolated vertices, and

\[
 W_G(C)=\sum_{v\in V(C)}\frac1{d_G(v)},\qquad
 a_{uv}=\frac12\left(\frac1{d_G(u)}+\frac1{d_G(v)}\right).
\]

The `a`-weight of a simple cycle is exactly `W_G(C)`, and the total
original edge weight is `n_+/2`, where `n_+` is the number of nonisolated
vertices. Consequently every edge-disjoint packing of cycles with
`W_G(C)>=c>0` has at most `n_+/(2c)` cycles. Throughout, “heavy” means
**at least** the stated threshold, using the original graph unless a
reweighting is explicitly specified.

Let `H` be the even residual of an inclusion-maximal original-`c`-heavy
packing. Every nontrivial connected component `S` of `H` is
2-edge-connected: a bridge would be a cut of odd cardinality in an even
graph. The Bondy–Fan weighted-cycle theorem, as stated in
`/corpus/src/1911.07778/introduction.tex:50-53`, gives a cycle in `S` of
weight at least

\[
 \frac{2\sum_{e\in E(S)}a_e}{|S|-1}
 =\frac{\sum_{v\in S}d_H(v)/d_G(v)}{|S|-1}.
\]

There is no heavy cycle in `H`, hence

\[
 \sum_{v\in S}\frac{d_H(v)}{d_G(v)}<c(|S|-1),\quad
 \sum_{v:d_G(v)>0}\frac{d_H(v)}{d_G(v)}<c n_+                 \tag{1}
\]

when `n_+>0`; the empty original graph is trivial. In particular, for
`theta>0`, fewer than `c n_+/theta` vertices retain at least a `theta`
fraction of their original degree. This is a useful retention statement,
but neither (1) nor even `o(n)` remaining original mass bounds the number
of remaining edges by `O(n)`; Section 6 gives an explicit example.

For comparison, let `kappa_G(e)` be the original **subgraph edge strength**:
the largest edge-connectivity of a subgraph containing `e`, and set

\[
 \Phi_G(C)=\sum_{e\in C}\frac1{\kappa_G(e)}.
\]

Since `kappa_G(uv)<=min(d_G(u),d_G(v))`, we have `Phi_G(C)>=W_G(C)`.
The inverse-strength budget `sum_e 1/kappa_G(e)<=n-cc(G)`, including
isolated components, is proved in `StrengthEntropySwitchResearch.md`;
thus strength-heavy edge-disjoint cycles also have a linear count. This
budget alone does not force their residual to have few edges.

## 2. An unavoidable quadratic residual at original threshold 1

### Arbitrary-core padding

Let `m` be odd and let `H` be **any** even graph on `m` vertices. Put
`F=K_m-E(H)` and, at each `v in V(H)`, attach

\[
 t_v=1+\frac{d_F(v)}2
\]

private triangles, each meeting everything constructed earlier only at
`v`. This is an integer because `K_m` and `H` are even. Call the resulting
graph `G`. Its number of vertices and degrees are

\[
 n=3m+2|E(F)|,\quad d_G(v)=m+1\ (v\in H),\quad
 d_G(x)=2\ (x\notin H).                                      \tag{2}
\]

Every simple cycle of `G` is either a cycle of `H` or one of the attached
triangles. Indeed, a private triangle can be entered and left only through
its one attachment vertex; a simple cycle cannot use it and also leave it.
Thus every `H`-cycle has weight at most `m/(m+1)<1`, whereas every private
triangle has weight `1+1/(m+1)>1`. **All** 1-heavy cycles are therefore
exactly the private triangles, and every 1-heavy packing leaves every edge
of `H`, regardless of how its cycles are selected or how many are allowed.
For a sparse `H`, (2) may be quadratic in `m`; no linear-size arbitrary-H
embedding is claimed in this construction.

### A single nonclique residual and its exact ordinary optimum

Take odd `m>=7`, let `H=K_m-C_m` where `C_m` is any Hamilton cycle, and
attach **two** private triangles to each core vertex. Then `n=5m`, all
core degrees are `m+1`, all other degrees are 2, and `G` is even. The
core is 2-connected and nonclique. Its degree `m-3` is greater than
`(m-1)/2`: if a vertex were a cut vertex, each of two components after
its removal would have at least `m-3` vertices, which is impossible.
The Hamilton-cycle edges are missing. There are `2m` heavy cycles, namely
the private triangles. Every heavy packing leaves at
least

\[
 |E(H)|=\frac{m(m-3)}2=\frac{n^2}{50}-\frac{3n}{10}           \tag{3}
\]

edges. After the unique maximal heavy packing, the only nontrivial
residual component is the connected nonclique `H`. In particular, for
every constant `C`, (3) exceeds `Cn` for all sufficiently large `m`.
Removing residual **clique components** does not remove any of these
edges. If those edges are required to be singleton pieces, the number of
pieces is quadratic.

Nevertheless the ordinary optimum is exactly linear:

\[
 \boxed{\tau(G)=2m+\frac{m-3}{2}=\frac{n-3}{2}.}               \tag{4}
\]

To see the upper bound, choose a Walecki Hamilton decomposition of `K_m`
containing the prescribed `C_m` (relabel a standard factor); its other
`(m-3)/2` Hamilton cycles partition `H`. Add the `2m` private triangles.
For the lower bound, a simple cycle cannot mix core edges with private
triangle edges or edges of two private triangles, so every private triangle
requires at least one piece. At a fixed core vertex, its `m-3` core edges
require at least `(m-3)/2` further pieces, since one cycle uses at most two
and one singleton at most one. These lower bounds are disjoint. This also
accounts for all of the shared core vertices.

The original strength weights and block-local weights **do** escape this
particular obstruction. For `1<=s<= (m-1)/2`, a core cut of size `s` has
at least `s(m-s)-2s=s(m-s-2)>=m-3` edges; singleton cuts show the
edge-connectivity of `H` is exactly `m-3`. A subgraph using a private
vertex has connectivity at most 2, and a subgraph using only core vertices
has minimum degree at most `m-3`. Thus every core edge has original
strength `m-3` and every private-triangle edge has strength 2. The
Hamilton core factors have strength mass `m/(m-3)>1`, and the triangles
have strength mass `3/2`. Therefore the optimal partition in (4) is
entirely strength-1-heavy. Replacing original degrees by the degrees in
their original vertex blocks gives the same conclusion. This is a
specific repair, not a universal strength-heavy packing theorem.

### Quantitative dependence as `c` approaches 1

For fixed `0<c<1`, let `D_m` be the least even integer strictly larger
than `m/c`, and attach `t=(D_m-m+3)/2` private triangles to every vertex
of the same `H=K_m-C_m`. Then the core degree is `D_m`, every core cycle
has weight `<c`, and every triangle has weight `>1`. The number of
vertices is `n=m(D_m-m+4)`. Since every heavy cycle is a triangle, the
optimal heavy-cycle-plus-singleton partition has exactly
`mt+m(m-3)/2` pieces, so

\[
 \frac{mt+m(m-3)/2}{n}
 =\frac{D_m}{2(D_m-m+4)}\longrightarrow\frac1{2(1-c)}.         \tag{5}
\]

This shows that a universal constant for that strategy, if it exists,
must diverge at least as fast as `1/(1-c)` as `c` approaches 1. For each
**fixed** `c<1`, however, (5) is only a constant times `n`, not the
superlinear obstruction requested for all constants `C`.

For completeness, when `c>1`, sufficiently large odd complete graphs
have every cycle weight at most `n/(n-1)<c`, so there are no heavy cycles
and `Theta(n^2)` singleton edges remain. This trivial case also has a
Walecki ordinary decomposition and says nothing about smaller `c`.

## 3. A safe articulation reset and an explicit two-connected switch

### Resetting per original block is linearly budgeted

Let `B` range over the edge blocks of an even graph `G`, with isolated
vertices omitted. There are no bridge blocks, every `B` has at least
three vertices and is itself even, and each edge and each simple cycle
belongs to exactly one block. For a connected component the block-cut tree
gives

\[
 \sum_B (|V(B)|-1)=n-cc(G),\qquad
 \sum_B |V(B)|\le\tfrac32(n-cc(G)).                            \tag{6}
\]

For example, delete a leaf block inductively, counting its `|B|-1` new
vertices. To see that each block is even, decompose the original even
graph into simple cycles by unrestricted greedy extraction; each such
cycle lies in one block. This argument needs no linear bound.

We may therefore reset to the fixed **block degrees** `1/d_B(v)` and pack
`c`-heavy cycles independently in the original blocks. Their total number
is at most

\[
 \frac1{2c}\sum_B |V(B)|\le\frac{3(n-cc(G))}{4c}.             \tag{7}
\]

The blocks may share articulation vertices; (6) accounts for those
repetitions exactly. This fixes the obstruction in Section 2, but (7)
controls only the selected cycles, not the remaining edges. In particular,
the linearly vertex-connected join examples in Section 4 are a single
block and are unaffected by this initial reset.

### A two-connected graph where a global switch repairs a bad packing

For odd `m=2k+1>=5`, let the core `H` be `K_m` minus the Hamilton cycle of
difference 1 on `Z/mZ`. Add one vertex `z` and four private intermediate
vertices `x_(v,1),...,x_(v,4)` per core vertex `v`; each intermediate is
adjacent to `v` and `z`, and there are no other new edges. Then

\[
 n=5m+1,\quad d_G(v)=m+1,\quad d_G(x)=2,\quad d_G(z)=4m.       \tag{8}
\]

The graph is even and 2-vertex-connected. Deleting `z` leaves the
connected core with pendant intermediates; deleting a core vertex leaves
all other core vertices connected through `z`, and its intermediates still
meet `z`; deleting one intermediate also leaves the graph connected.

A cycle through `z` uses exactly two intermediates, whose reciprocal
weights already sum to 1, so it is 1-heavy. A cycle not using `z` uses no
intermediate, lies in `H`, and has weight at most `m/(m+1)<1`. Thus the
1-heavy cycles are **precisely** the cycles through the shared vertex `z`.
Pair the four intermediates of each `v` into two pairs, and take the
`2m` edge-disjoint 4-cycles `z-x-v-y-z`. This maximal heavy packing
leaves exactly the nonclique core, with `m(m-3)/2=Theta(n^2)` edges.
It uses only one original block, so block reset does not fix this *choice*
of packing.

There is also a full 1-heavy decomposition into the same `2m` cycles,
which is optimal by `d_G(z)=4m`. Here is an explicit global switch.
List the integers `0,...,k` in the graceful order

\[
 0,k,1,k-1,2,k-2,\ldots,
\]

whose successive absolute differences are `k,k-1,...,1`, and delete its
last term. The resulting simple path has one edge of each difference
`k,k-1,...,2`. Its `m` translates modulo `m` partition all core edges:
for each difference `d in {2,...,k}`, the translations cover the `m`
distinct unordered edges of that difference, and distinct differences do
not overlap. The two endpoints are distinct, and across all translates
each core vertex occurs exactly twice as an endpoint.

For each translated path, join its two endpoints to `z` through distinct
private intermediates. At a given core vertex, use different intermediates
for its two endpoint occurrences. These are `m` actual, simple,
edge-disjoint `z`-cycles, not paths in a quotient. Two intermediates remain
at each core vertex; pair them into the remaining `m` 4-cycles. All core
edges, all intermediate edges, and all `z`-edges are covered exactly once.
All cycles contain `z` and hence are 1-heavy. The construction can retain
one of the old 4-cycles per core vertex, but must replace a linear number
of the old cycles to cover the core. It illustrates why shared vertices
and globally coordinated reselection matter.

## 4. An arbitrary residual in a single strength level, and its repair

We use the following published theorem of Csaba, Kühn, Lo, Osthus and
Treglown, *Proof of the 1-factorization and Hamilton Decomposition
Conjectures*, `/corpus/src/1401.4159/1factrevision.tex:174-180`: there is
`n_0` such that every `D`-regular graph on `n>=n_0` vertices with
`D>=floor(n/2)` has a Hamilton decomposition, possibly with one perfect
matching. In our use `n` is odd and `D` is even, so no perfect matching is
possible and the decomposition consists of `D/2` Hamilton cycles.

### Join theorem: a bad and a good packing of exactly the same size

Let `H` be any even graph on an odd number `m>=3` of vertices `A`, let
`b>=3m` be even, and let `B` be disjoint with `|B|=b`. Put

\[
 G=K_b\vee H,\qquad n=m+b,\qquad k=(m-1)/2.                 \tag{9}
\]

The join includes every `A-B` edge. The graph is even: each `a in A` has
degree `b+d_H(a)` and each `x in B` has degree `n-1`. For `n>=n_0`:

* There are `(n-1)/2` edge-disjoint simple cycles partitioning
  `G-E(H)`, leaving **exactly `H`**, and they can be selected in globally
  longest-first order.
* There is also a full partition of `G` into `(n-1)/2` simple cycles, each
  containing every vertex of `B`. This count is optimal even with
  singleton edges because every `B` vertex has degree `n-1`.

**Bad packing.** Walecki's even-complete-graph decomposition gives at least
`k` edge-disjoint Hamilton cycles `T_1,...,T_k` in `K_b`. Let `T` be their
union and

\[
 R_0=G-E(H)-E(T).
\]

Every vertex of `A` has degree `b` in `R_0`; every vertex of `B` has degree
`m+(b-1)-(m-1)=b`. Thus `R_0` is `b`-regular on odd `n` and
`b>=floor(n/2)`. The dense Hamilton theorem partitions it into `b/2`
actual Hamilton cycles. Follow these by the `k` cycles `T_i`. Their union
is exactly `G-E(H)` and the count is `b/2+k=(n-1)/2`. Each `R_0` cycle
spans the whole graph and is therefore longest whenever selected. After
all of them, only `T` on `B` and `H` on `A` remain; every `T_i` has length
`b>m` and is then globally longest.

**Good packing.** We modify the same `T_i` before taking a Hamilton
factorization. For each `a in A`, put `k_a=d_H(a)/2<=k` and assign it once
to each of `T_1,...,T_(k_a)`. In a cycle assigned to `a`, replace a chosen
edge `xy` by `x-a-y`. Choose these edges greedily subject to two rules:
no edge of a given `T_i` receives two insertions, and no endpoint in `B`
is reused by the same `a` across different cycles. When placing an
insertion, at most `m-3` endpoints have previously been used for `a`; at
most `2(m-3)` edges of the current Hamilton cycle touch them, and at most
`m-1` edges have already been assigned to other vertices in that cycle.
Since `3m-7<b`, an edge is available.

Each spliced cycle is simple: it traverses its original `B`-Hamilton cycle
once and inserts each assigned `a` at most once. Adjacent spliced edges are
allowed, as their inserted `A` vertices are different. Different base
cycles have disjoint `B-B` edges, and repeated `A-B` edges are excluded by
the endpoint rule; edges incident to different `A` vertices are distinct.
Let `S` be the union of these actual spliced cycles. Each `B` vertex has
degree `m-1` in `S`, and each `a` has degree `2k_a=d_H(a)`. Therefore

\[
 R_1=G-E(S)\quad\text{is `b`-regular on all `n` vertices}.    \tag{10}
\]

Apply the same dense Hamilton theorem to `R_1`. Its `b/2` spanning cycles
and the `k` spliced cycles give the claimed full partition; all contain
`B`. This proof explicitly handles multiple insertions, shared vertices,
and `A-B` crossings. It does **not** show that restricting the resulting
cycles to `H` gives `O(m)` cycles: a single cycle may leave and re-enter
`A` many times, creating many paths and fragments. Hence the join theorem
does not settle the conjecture for an arbitrary `H`.

### Fixed small thresholds, one original level, and hardness of cleanup

Fix `0<c<1`. Choose a power of two `K=2^r`, `r>=2`, so that

\[
 1/K<c<K/(K+1).                                                \tag{11}
\]

Pad any given even `p`-vertex graph with isolated vertices to
`m=2^h+1>p`, `h>=2`, with `n` large enough for the dense theorem. Set
`b=Km`. The padding can be chosen with `n=(K+1)m=O_c(p+1)`.
Every cycle of the prescribed residual `H` satisfies
`W_G(C)<=m/b=1/K<c`, while every cycle in either packing of the join
theorem contains all `B` vertices and has

\[
 W_G(C)\ge b/(n-1)>c.                                         \tag{12}
\]

The bad packing is therefore inclusion-maximal, longest-first, and leaves
exactly the arbitrary `H`; the good packing is a full heavy partition.
If `H=K_p`, with odd `p` and `m=Theta(p)`, the bad residual has
`Theta_c(n^2)` edges. In any full heavy partition every cycle using a core
edge must also meet `B`, and hence uses at most `p-1` edges of `K_p`.
Consequently at least `ceil(p/2)` core-using cycles are necessary. Since
none of the bad cycles uses a core edge, at least that many of its exact
cycles must be replaced in any equally sized full heavy partition.

The same claims hold for original inverse-strength weights. Every cut of
`G` has at least `b` edges. If a cut splits `B`, it has at least `b-1`
clique edges and at least one join edge; otherwise it has at least `b`
join edges. Thus `b<=kappa_G(e)<=n-1` for every edge. The residual cycles
have strength mass at most `m/b<c`, whereas each selected `B`-spanning
cycle has at least `b` edges and hence mass at least `b/(n-1)>c`.
With a padded isolated vertex of `H`, the edge and vertex connectivity are
both exactly `b`: fewer than `b` deleted vertices leave a universal `B`
vertex, and removing all of `B` isolates a padded vertex.

Moreover all original degrees and strengths lie in **one** dyadic band:

\[
 2^{r+h}<b=2^r(2^h+1)\le d_G(v),\kappa_G(e)
 \le n-1=2^{r+h}+2^r+2^h<2^{r+h+1}.                          \tag{13}
\]

For fixed `0<c<1`, the following assertion is therefore equivalent in
strength to Erdős 184 for even graphs: there is a universal linear bound
on `tau` of the residual of **every** inclusion-maximal original-`c`-heavy
packing. One direction is immediate from Erdős 184 applied to the residual;
the other embeds arbitrary even `H` as above. The same equivalence holds
with original inverse-strength weights. The equivalence persists if one
first discards all residual clique components: make any input even graph
connected and nonclique by adjoining a common new vertex `z` and, for one
representative `x_i` of each original component, a private `y_i` and the
triangle `z-x_i-y_i-z`. This uses `O(p)` vertices, preserves evenness,
and no simple cycle can mix an original component edge with an attached
triangle through the single vertex `x_i`. Thus a partition of the enlarged
graph restricts to one of the input. The trivial one-vertex case can be
handled separately.

### The endpoint `c=1` for bad maximal packings

For completeness, an arbitrary residual can also be hidden at `c=1` in a
linearly connected one-level graph, though now accompanied by visible
cliques. Set `q=K+1` odd with `K>=4` a power of two, `b=Km`, and divide
`B` into `q-1` parts of size `m`; take `A` as the remaining part. The
complete equal-part `q`-partite cross edges are present in `G=K_b\vee H`.
The explicit Hamilton decomposition in Section 6 removes them all. Every
selected Hamilton cycle has degree and strength mass at least
`n/(n-1)>1`. The residual is exactly `H` plus `q-1` copies of `K_m`; all
its cycles have both masses at most `m/b=1/K<1`. Thus the packing is
maximal, every selected cycle was globally longest, and deleting the clique
components leaves arbitrary connected nonclique `H`. This is a statement
about a **chosen** maximal packing; Section 2 is the separate every-packing
counterexample at degree threshold 1.

## 5. Individually heavy cycles and the limitation of pointwise arguments

Let `B` be a 2-vertex-connected block of `G` and define

\[
 \rho(B)=\min_{v\in B}d_B(v)/d_G(v).
\]

For any edge `xy in B`, there is an actual simple cycle `C` through `xy`
with

\[
 W_G(C)\ge \rho(B)/2+a_{xy}.                                  \tag{14}
\]

Indeed, every vertex has `a`-weighted degree in `B` at least `rho(B)/2`.
Bondy–Fan's heavy-path theorem, stated at
`/corpus/src/1111.5756/1111.5756.tex:66-70`, gives an `x-y` path of at
least this weight. If `a_xy<rho(B)/2`, the path is not the one-edge path
`xy`, so adding `xy` makes a simple cycle satisfying (14). Otherwise any
cycle through `xy` has vertex weight at least `1/d_G(x)+1/d_G(y)=2a_xy`,
which also implies (14). For a 2-connected original graph `B=G`, so every
edge has a containing cycle of weight at least `1/2+a_xy`. In particular,
for thresholds `c<=1/2` a 2-connected counterexample cannot arise merely
from an edge having no heavy cycle; compatible **edge-disjoint** choices
are still the issue.

The constant `1/2` in this general pointwise statement is asymptotically
sharp. Take `K_(2,k)` plus the edge between its two hubs, with odd `k`.
It is even and 2-connected; a cycle containing the hub edge is necessarily
a triangle of weight `1/2+2/(k+1)`, while the other cycles are 4-cycles
of weight `1+2/(k+1)`. For any fixed `1/2<c<=1` and large odd `k`, the
hub edge belongs to no heavy cycle. A residual even graph containing it
has at least three edges, and pairing all but one of the `k` other
vertices into 4-cycles achieves exactly three residual edges. This is a
linear-sized obstruction, not a superlinear one.

For every `c>0`, lack of a pointwise heavy cycle can also occur in an
**even regular** graph. Choose an even `r>3/c`, start with a central
triangle, and at each of its three vertices attach `(r-2)/2` private
copies of `K_(r+1)` with one edge subdivided through that central vertex.
All degrees are `r`; any cycle using a central edge is the central
triangle, of weight `3/r<c`. When `c<=1`, Walecki decompositions of the
lobes, with the subdivided edge replaced by its two-edge path, cover all
but the three central edges by heavy cycles. The core edges have original
strength 2, so strength weights avoid this particular pointwise failure.
Again this is not a superlinear every-packing lower bound.

## 6. Light clique residuals and repeated reweighting

For odd `q,m>=3`, partition `K_(qm)` into `q` parts of `m` vertices. Its
complete equal-part multipartite subgraph has a Hamilton decomposition of
`(q-1)m/2` cycles. One explicit construction is useful for accounting for
all crossings. Walecki-decompose `K_q` into oriented Hamilton cycles.
For each base cycle and each `r in Z/mZ`, put the perfect matching with
offset

\[
 r,\ r,\ 1-2r,\ r,-r,r,-r,\ldots
\]

on its successive base edges, continuing with `(r,-r)` pairs. Each
coordinate is a permutation of `Z/mZ` as `r` varies, since `m` is odd;
the offsets sum to 1. Following the matchings around the base cycle shifts
the coordinate by 1, so after `m` rounds one obtains a single simple
Hamilton cycle through all `qm` actual vertices. The matching-permutation
property covers every cross edge exactly once.

Removing these cycles from `K_(qm)` leaves `q` disjoint `K_m` components.
The selected cycles have original degree and strength mass
`qm/(qm-1)>1`; every residual cycle has mass at most `m/(qm-1)`. Thus for
fixed `0<c<=1`, choosing `q>1/c` and large odd `m` gives a maximal heavy
packing with `Theta(n^2)` residual edges. The residual cliques nevertheless
have an `O(n)` ordinary partition, and Walecki also gives a full heavy
partition of the original complete graph. This is not an every-packing
obstruction.

Take `q=m=a` odd, so `n=a^2`. The residual has `Theta(n^(3/2))` edges but
original edge mass

\[
 \frac{n(a-1)}{2(n-1)}=\Theta(\sqrt n)=o(n).                  \tag{15}
\]

Even an `o(n)` potential remainder cannot be replaced by singleton edges
for `O(n)` pieces.

Recomputing inverse-degree weights after each deletion also needs care.
For fixed odd `q>=3`, repeatedly apply the multipartite decomposition to
every current `K_(q^r)`, starting from `K_(q^h)`, and finish with the
`K_q` factors. At each stage the selected cycles are globally longest and
span their current component, hence are heavy for its **current** inverse
degrees. There are `(q-1)n/(2q)` cycles per level and `h` levels, for
`Theta(n log n)` cycles total. Reweighting greedily is therefore not by
itself a linear amortization.

## 7. A safe support budget and a shared-vertex trap

Let `F_i` be edge-disjoint subgraphs of `G`, with no isolated vertices,
and assume for each `i` that

\[
 \sum_{v\in V(F_i)}\frac{d_{F_i}(v)}{d_G(v)}
 \ge \alpha |V(F_i)|.
\]

Double-counting the original degree at each vertex gives the valid global
budget

\[
 \alpha\sum_i |V(F_i)|
 \le\sum_v\frac{\sum_i d_{F_i}(v)}{d_G(v)}\le n_+.             \tag{16}
\]

Thus if each cell has a known `tau(F_i)<=K|V(F_i)|`, their union can be
cleared in at most `K n_+/alpha` pieces, even when cells share vertices.
Edges outside their union, including all unassigned crossing edges, must
still be accounted for separately.

The retention condition in (16) cannot simply be omitted. Let `p` be an
odd prime, take the `n=p^2` points of the affine plane over `F_p`, and
make a `K_p` on each affine line. The `p(p+1)` line cliques have disjoint
edge sets whose union is `K_n`, but every vertex lies in `p+1` lines. Each
cell has retention `(p-1)/(p^2-1)=1/(p+1)`, and equality holds in (16).
Decomposing all the cliques separately uses `p(p^2-1)/2` cycles; one
global Walecki decomposition of `K_n` uses `(p^2-1)/2`, a factor `p`
less. All original strengths are `n-1`, so this happens in one strength
level. These overlapping cells are emphatically not connected components,
and the local count is not a lower bound on the global optimum.

## 8. Finite checks and reproducibility

Run, from the project root:

```text
python3 -m py_compile Submission/WeightedPotential184Verify.py
python3 Submission/WeightedPotential184Verify.py --exhaustive9
sha256sum Submission/Spec.lean
```

The verifier requires `networkx`, `python-igraph`, `ortools`, and nauty
`geng`. It enumerates simple cycles exactly where claimed, computes all
masses with `fractions.Fraction`, and checks the returned cycles and edge
partitions independently of CP-SAT. Its CP-SAT coverage optimization is
reported only when the solver returns `OPTIMAL`; Hamilton factorization
witnesses are checked edge by edge. Among the checks:

* All 64 even cores on 5 vertices are checked for the arbitrary-core
  padding, and the only enumerated 1-heavy cycles are the private
  triangles. For `m=7,9` in (3), CP-SAT certifies the forced core residual,
  and mincuts check original core strength `m-3` and petal strength 2.
  At `m=301`, the constructed `n=1505` example has 44,849 forced core
  edges, while its explicit ordinary partition has 751 cycles.
* The 2-connected apex example is checked for `m=5,7,9,21`; all edges in
  both the bad and the explicit switched packings are checked. CP-SAT
  independently finds a full heavy partition at `m=5`.
* For four 25-vertex joins (`m=5`, `b=20`), CP-SAT supplies Hamilton
  decompositions of both regular remainders. Both the bad residual and the
  good full partition, all cycle masses, and actual edge disjointness are
  independently checked. The splice bookkeeping is checked for all 64
  even graphs on the 5-vertex core.
* The multipartite residuals, affine-plane clique overlaps, the regular
  flower, and exact optimum for several 2-connected book graphs are checked.
  Exact cycle enumeration checks (14) for 6,496 edges in 538 biconnected
  NetworkX-atlas graphs.
* All 2,017 connected unlabeled even graphs on 3 through 9 vertices are
  found to have a full original-`2/3`-heavy partition by exhaustive cycle
  enumeration and exact cover. This finite fact is not an all-orders
  theorem; the regular-flower construction disproves the corresponding
  all-orders *full heavy partition* statement for every fixed `c>0`.

The expected SHA-256 of the unchanged specification is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
