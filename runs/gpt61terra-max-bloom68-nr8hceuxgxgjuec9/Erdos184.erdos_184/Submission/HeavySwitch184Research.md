# Heavy-cycle packings: compatibility, block peeling, and an explicit switch

## Status

This is an independent **partial** investigation, not a proof or disproof of
Erdős 184 in `Submission/Spec.lean`. The specification was not modified. In
particular, I have **not** shown that some fixed `0<c<1` always permits a
`c`-heavy cycle packing with `O(n)` leftover edges, and for no fixed `c<1`
have I found a family with superlinear minimum leftover. The quadratic
lower bound already known at `c=1` is in
`WeightedPotential184Research.md`.

The main results here are:

* Bondy--Fan and a leaf-block argument give an **acyclic, integer
  bounded-outdegree orientation** of every bridgeless light subgraph. For a
  maximal original-`c`-heavy packing in an even graph with an edge, this
  implies `|E(H)| < 2c |E(G)|`. It is only a constant-fraction bound,
  not `O(n)`.
* For every `0<c<1/4`, at most `2(n-1)/(1-4c)` edges of **any** simple graph
  fail to lie in an original-`c`-heavy cycle. Hence a superlinear obstruction
  at such a threshold cannot arise merely because many edges have no heavy
  cycle through them. This says nothing by itself about simultaneous
  edge-disjointness.
* At `c=1`, there is a connected even `n`-vertex family in which **every
  edge is individually 1-supported** but every 1-heavy packing leaves
  `Theta(n²)` edges; the exact optimum is computed. For each fixed `c<1`,
  this same family eventually has a full `c`-heavy partition, so it is not
  a counterexample at a fixed smaller threshold.
* For **every** `0<c<=1`, a connected even graph can have every edge in a
  heavy cycle, yet every heavy packing leaves at least three edges per copy
  of a fixed block. The optimum is exactly three per copy, and even fractional
  heavy packings have a positive deficit. This is a compatibility obstruction,
  but it is only linear in the number of vertices, so it is **not** a
  counterexample to the proposed `O(n)` leftover theorem. A separate
  2-connected obstruction works for every `1/2<c<=1`.
* There is an elementary explicit dense family in which a maximal `c`-heavy
  packing leaves `Theta(n²)` edges although a global switch partitions the
  entire graph into 1-heavy cycles. The graphs can have linear minimum degree,
  linear vertex connectivity, and **one exact edge-strength level**.
* An appealing stronger density shortcut is false, even for even `G` and an
  even, 2-connected `H`: the full family of Bondy--Fan/forest-rank inequalities
  does not alone give the conjectured improved residual fraction. The example
  contains a heavy cycle and therefore does **not** refute an assertion that
  explicitly assumes all cycles of `H` are light.

The accompanying `HeavySwitch184Verify.py` uses exact rational arithmetic,
CP-SAT only with certified optimum status for optimality claims, explicit
cycle/edge verification, and optional exhaustive unlabeled graph searches.
Infinite claims below have mathematical proofs; finite tests are not proofs
of a universal statement.

## 1. Weights and the required gap

All graphs are finite and simple. Let `G` have `n` vertices and `m` edges,
and ignore isolated vertices when writing `w(v)=1/d_G(v)`. For a simple
cycle `C`, define its **original** mass

\[
 W_G(C)=\sum_{v\in C}w(v),\qquad
 a_{uv}=\tfrac12\bigl(w(u)+w(v)\bigr).
\]

The sum of the `a`-weights on a cycle is its mass, and
`sum_{e in E(G)} a_e=n_+/2`, where `n_+` is the number of nonisolated
vertices. Consequently an edge-disjoint packing of cycles with
`W_G(C)>=c>0` has at most `n_+/(2c)` cycles. If one could choose such a
packing with `O(n)` leftover edges, this would prove the desired `O(n)`
cycle/edge partition bound after the standard even-graph reduction. All
weights in this note remain the **original** weights, even after edges are
removed.

We use Bondy--Fan's weighted cycle theorem: every 2-edge-connected weighted
`r`-vertex graph contains a cycle of edge weight at least
`2 a(E)/(r-1)`. A source stating the theorem is
`/corpus/src/1911.07778/introduction.tex:50-53`. A **block** below means a
2-vertex-connected block or a bridge `K_2`.

## 2. Light subgraphs have an acyclic bounded-outdegree orientation

### Theorem 2.1

Let `H` be a bridgeless subgraph of `G`, and suppose every simple cycle of
`H` has original mass **strictly less** than `t>0`. Then the vertices can be
ordered so that every vertex of positive original degree has fewer than
`t d_G(v)` neighbors later in the order. Equivalently, `H` has an acyclic
orientation satisfying

\[
 d_H^+(v)\le \lceil t d_G(v)\rceil-1\quad(d_G(v)>0).          \tag{1}
\]

In particular, if `G` has an edge,

\[
 |E(H)|\le\sum_{v:d_G(v)>0}(\lceil t d_G(v)\rceil-1)
       <2t|E(G)|.                                              \tag{2}
\]

**Proof.** It is enough to find, in every nonempty edge-subgraph `K` of `H`,
a nonisolated vertex with `d_K(v)/d_G(v)<t`, delete that vertex, and repeat.
Choose a nontrivial component of `K` and a leaf block `B` in its block--cut
tree; `B` has at most one articulation vertex in that component. A
nonarticulation vertex of `B` has no incident `K`-edges outside `B`.

If `B` is a bridge `uv`, one endpoint is a nonarticulation vertex and has
current degree one. Although `uv` is a bridge of `K`, it lies on a cycle of
**the original bridgeless subgraph `H`**. Thus `w(u)+w(v)<t`, so in
particular `1/d_G(v)<t` at the chosen endpoint.

If `B` is 2-connected, Bondy--Fan gives

\[
 \sum_{v\in B}{d_B(v)\over d_G(v)}<t(|B|-1).                 \tag{3}
\]

There are at least `|B|-1` nonarticulation vertices, so one of them has
`d_B(v)/d_G(v)<t`. This is its degree ratio in `K`. Deletion yields the
order, and (1) follows since the outdegree is an integer. Sum (1) for (2).
Original isolates are irrelevant. ∎

There is also a useful rank formulation. If `H` is bridgeless and light,
then

\[
 x_{uv}={w(u)+w(v)\over t}
\]

belongs to the graphic forest polytope of `H`: for every edge set `F`,
`x(F)<=r(F)`. Indeed, decompose `F` into blocks. A 2-connected block obeys
(3), while a bridge `uv` of `F` satisfies `w(u)+w(v)<t` because it lies on a
cycle of `H`. Block ranks add. The forest-polytope observation is weaker
than assuming all cycles are light; Section 6 exhibits the distinction.

### Arbitrary light subgraphs and hitting sets

Suppose now `H` may have bridges, `P` contains all its vertices, and

\[
 S=\sum_{v\in P}\bigl(d_G(v)-d_H(v)\bigr).
\]

Removing all bridges of `H` deletes at most its graphic rank
`r(H)<=|P|-1` when `P` is nonempty; the remaining graph is bridgeless. Thus,
when every `H`-cycle has mass `<t`,

\[
 (1-2t)|E(H)|\le r(H)+tS.                                    \tag{4}
\]

This is useful as an upper bound on `|E(H)|` only for `t<1/2`. In particular,
if `X` intersects every original-`c`-heavy cycle and `0<c<1/2`, apply (4) to
`H=G-X` with `S=2|X|` to get

\[
 |X|\ge (1-2c)|E(G)|-[n-\operatorname{cc}(G)].                \tag{5}
\]

If `G` is even, has at least one edge, and `X` is the union of an
inclusion-maximal `c`-heavy packing, `H` is even and therefore bridgeless.
Equation (2) gives the stronger no-additive estimate

\[
 |E(H)|<2c|E(G)|.                                               \tag{6}
\]

For an even `d`-regular original graph with `d>0`, applying Bondy--Fan
directly to each nontrivial residual component improves this to
`|E(H)|<c|E(G)|`: all its
cycles have fewer than `cd` edges, so its average degree is below `cd`.
Neither estimate implies a linear residual when the original graph is dense.

## 3. An `O(n)` bound for individually unsupported edges

Call an edge **unsupported** if it belongs to no original-`c`-heavy simple
cycle. The following bound does not assume `G` is even.

### Theorem 3.1

For every `n>=1` and `0<c<1/4`, the number of unsupported edges is at most

\[
 \boxed{\displaystyle {2(n-1)\over1-4c}}.                     \tag{7}
\]

**Cycle lifting.** In a 2-connected graph with nonnegative vertex weights,
for any cycle `C` and edge `xy` there is a cycle through `xy` with weight at
least half that of `C`. If `xy` is not already on `C`, use Menger's theorem
to connect `x` and `y` to distinct vertices of `C` by disjoint paths. For
an endpoint already on `C`, use a trivial path; if only one is on `C`, the
other can reach `C` while avoiding it. The two cycles formed from `xy`, the
paths, and the two arcs of `C` together contain all of `C`. Hence one has at
least half its weight. In particular, if an original block contains a cycle
of mass at least `2c`, **every** edge of that block is supported.

**Accounting for block degrees.** For each nonisolated vertex `v`, choose an
original block `B_v` maximizing its local degree. Root the block--cut tree of
each component at a vertex, and let `p(B)` be the parent vertex of a block.
Since `G` is simple,

\[
 \sum_v\bigl(d_G(v)-d_{B_v}(v)\bigr)
 \le\sum_B d_B(p(B))
 \le\sum_B(|B|-1)=n-\operatorname{cc}(G).                    \tag{8}
\]

For a non-root vertex compare `B_v` to its parent block; only degrees in its
child blocks need be charged. For a root all its blocks are children. An
edge is called retained if its block is chosen by **both** endpoints. Let
`R` be the number of nonretained edges. Every such edge contributes at least
one term on the left of (8), so `R<=n-cc(G)`.

Call a block light if it has no cycle of mass at least `2c`, and let `P`
be the vertices whose chosen block is light. The retained edges incident to
`P` have both endpoints in `P`, because their endpoints chose the same
block. Let `H` be those retained edges. Every cycle of `H` lies in one
original light block, so has mass `<2c`; its total original-degree deficit
on `P` is at most `2R`. Every unsupported edge lies in `H` or among the
`R` nonretained edges, by cycle lifting.

If `P` is nonempty, (4) with `t=2c<1/2` gives

\[
 (1-4c)|E(H)|\le |P|-1+4cR.
\]

Therefore, writing `U` for the unsupported set,

\[
 (1-4c)|U|\le R+|P|-1\le 2(n-1).
\]

The case `P` empty follows directly from `|U|<=R`. This proves (7). ∎

For each fixed `0<c<1/4`, the order `O(n)` in (7) cannot be replaced by
`o(n)`. Take an odd-order clique `K_m`, choose the least even `D>m/c`, and
attach `(D-m+1)/2` private triangles at each clique vertex. Every core
vertex then has original degree `D`, and every core cycle has mass at most
`m/D<c`. Thus all `m(m-1)/2` core edges are unsupported. The number of
vertices is `m(D-m+2)=Theta_c(m²)`, so the number of unsupported edges is
`Theta_c(n)`; the private triangles are heavy. The constant and the `1/4`
threshold in (7) are not claimed sharp.

The theorem rules out only a **pointwise** obstruction; a large family of
supported cycles may still be incompatible, as the next section demonstrates.

## 4. Every threshold has a pure compatibility obstruction

### A nine-vertex core

Let `T` be the double-star tree on vertices `0,...,7`, with hubs `A=6` and
`B=7`: leaves `0,1` meet `A`, leaves `2,3,4,5` meet `B`, and `AB` is an
edge. Add a vertex `z=8` adjacent to all eight tree vertices. The 15 core
edges are

```text
06 08 16 18 27 28 37 38 47 48 57 58 67 68 78
```

The graph is even and 2-connected, with original degrees
`(2,2,2,2,2,2,4,6,8)`. Every core cycle is `z` plus a simple path of `T`.
There are seven triangles, thirteen 4-cycles, and eight 5-cycles. At
`c=9/10` or `c=1` all 21 nontriangles are heavy, all triangles are light,
and **every core edge** lies in a heavy cycle. Nevertheless, any packing
has at most three heavy core cycles: each uses two `z`-spokes and at least
two of the seven tree edges. Thus it misses a spoke. The three cycles

```text
0 6 1 8       2 7 6 8       3 7 4 8
```

leave exactly the triangle `5 7 8`. Because the residual is even, three
edges are also a lower bound. CP-SAT independently gives optimum 3.

### Tuning to arbitrary `c`

Attach private triangles at core vertices to raise their original degrees;
each triangle adds two to the chosen degree and introduces two private
degree-2 vertices. Every private triangle has mass greater than 1. Choose
original core degrees as follows, where `0<c<=1`:

1. If `c<=1/2`, set all nine degrees to `D=2 floor(2/c)`. Then `D>=8` and
   `3<cD<=4`, so the core triangles have weight `3/D<c` and every other
   core cycle has weight at least `4/D>=c`.
2. If `1/2<c<=7/8`, put `x=c-1/2` and `D=2 floor(3/(2x))`. Set the hub
   and root degrees to `D`, and keep the leaves at degree 2. Here `D>=8`
   and `2<xD<=3`. A one-leaf triangle has weight `1/2+2/D<c`, while a
   one-leaf 4-cycle has weight `1/2+3/D>=c`; the hub triangle is also light
   and every two-leaf cycle is heavy.
3. If `7/8<c<=1`, use hub/root degrees `(4,8,8)` and leaf degrees 2. The
   heaviest triangle has mass `7/8<c`; each one-leaf 4-cycle has mass 1,
   and every two-leaf cycle has mass greater than 1.

In each case these even target degrees are at least the core degrees, and
there is at least one private triangle at `B`. The core has exactly the
same pattern: its triangles are light and its 21 other cycles are heavy.
All its edges are individually supported: every tree edge extends to a
path of at least two edges, and every tree vertex is an endpoint of such a
path. The preceding counting and explicit three-cycle packing prove that
the minimum core residual is **exactly 3**.

For `k` copies, make the graph connected by replacing one private triangle
`B-x-y-B` in each copy by `B-x-h-y-B`, using a common new vertex `h`.
Core degrees are unchanged, `d(h)=2k`, and every connector has mass
`1+1/d_G(B)+1/(2k)>1`. The original cores, the other private triangles,
and the connectors are blocks; no simple cycle mixes them. Hence every edge
is supported, while every heavy packing leaves at least `3k` core edges,
and the explicit packing leaves exactly `3k`. For fixed `c`, the total
number of vertices is `Theta_c(k)`: this obstruction is **linear**, not
superlinear.

The obstruction is not only integral. A fractional heavy packing has at
most 7 covered spoke units and at most 7 covered tree-edge units, hence
covers at most 14 of the 15 core edges in total. Equality is achieved by
these fractional cycle weights:

```text
1:   0 6 1 8       1/2: 2 7 4 8       1/2: 2 7 5 8
1:   3 7 6 8       1/2: 4 7 5 8
```

They cover every core edge to level 1 except `78`, which has level 0. Thus
the fractional deficit is exactly 1 per core, versus integral residual 3.
This is a true compatibility deficit, but again only `O(n)`.

### Quadratic compatibility at `c=1`, with every edge supported

Let `m>=7` be odd and start with a core clique `K_m` with distinguished
vertices `x,y`. Attach one private triangle at each of the other `m-2`
core vertices. Add two internally disjoint paths of **three** edges from
`x` to `y`, with four new internal vertices in total. All noncore vertices
have degree 2; every core vertex has original degree `m+1`. Thus this is
an even connected graph on exactly `n=3m` vertices.

Every edge lies in a 1-heavy cycle. Each private triangle does. Each ear
path together with the core edge `xy` has mass `1+2/(m+1)>1`. For any
other core edge there is an `x`--`y` core path containing it; combining
that path with either ear gives a simple cycle containing two degree-2 ear
vertices, hence mass greater than 1.

However, each core-only cycle has mass at most `m/(m+1)<1`. A simple
cycle cannot combine a private triangle with other blocks, and a cycle
containing a core edge and an ear must use the ear's **entire** path and
an `x`--`y` core path. The two ears cannot both be used in such a cycle.
Consequently any 1-heavy packing has at most two cycles containing core
edges, each covering at most `m-1` core edges. The residual has at least

\[
 \binom m2-2(m-1)={(m-1)(m-4)\over2}=\Theta(n²).           \tag{9}
\]

The bound is exact. Label `x=0`, `y=1`, and put `q=m-2`, which is odd and
at least 5. The core paths

```text
0, 2, 3, ..., m-1, 1
0, 2+(2+2i mod q) for i=0,...,q-1, 1
```

are edge-disjoint Hamilton `x`--`y` paths: the second uses step 2 modulo
`q`, never a consecutive pair from the first, and has different first and
last core neighbors. Close each with a different ear and take all private
triangles. Every selected cycle is 1-heavy, and (9) is attained. The same
lower bound also holds for a **fractional** heavy packing: each of the two
ears has capacity 1, so the total weight of core-containing cycles is at
most 2. The displayed integral packing attains the fractional optimum as
well. CP-SAT checks the exact integral optima 9 and 20 for `m=7,9`.

This supplies a **pure compatibility** counterexample at threshold 1,
stronger than relying on unsupported core edges. It does not extend to
any fixed `c<1`: eventually `m/(m+1)>=c`, and the classical Walecki
Hamilton factorization of `K_m`, all private triangles, and the cycle made
from the two ear paths form a full `c`-heavy partition. Walecki's theorem
is stated in `/corpus/src/1907.08479/arxiv-submission.tex:11`; the verifier
also checks the actual factorization edges.

### A 2-connected family for every `1/2<c<=1`

Fix such a `c` and choose an odd integer `d>=5` with
`(c-1/2)(d+1)>4`. For arbitrarily large `L>=d+1`, make a tree whose `L`
hubs form a path, attach `d-1` leaves to each end hub and `d-2` leaves to
each internal hub, and add a universal root `z`. There are

\[
 N=L(d-1)+2\quad\text{tree vertices},\qquad n=N+1.
\]

The graph is even and 2-connected: the hub degrees are `d+1`, the leaf
degrees 2, and `d(z)=N` is even. Every edge lies in a 1-heavy cycle. A leaf
edge and spoke lie in a 4-cycle through another leaf of the same hub; a
hub-chain edge lies in a 5-cycle with a leaf on each side. For a spoke from
`z` to a hub, take the path to a leaf at the farther end of the hub chain;
`L>=d+1` gives that cycle mass at least 1.

Every cycle is the root plus a tree path. If a `c`-heavy cycle uses a
hub spoke, the tree path has a hub endpoint and hence at most one leaf.
Writing `h` for the number of hubs on the path,

\[
 {h\over d+1}+\frac12+\frac1N\ge c,
 \qquad
 h\ge(c-\tfrac12)(d+1)-{d+1\over N}>3.
\]

Thus the cycle consumes at least three hub-chain edges. Different packing
cycles consume disjoint chain edges, and each covers at most two hub spokes.
Every packing leaves at least

\[
 L-2\bigl\lfloor(L-1)/3\bigr\rfloor\ge L/3=\Omega_c(n)
\]

hub spokes. The graph has only `2N-1=O(n)` edges, so this is a stronger
**linear** compatibility example, not a superlinear one. For `c=9/10`,
`d=7`, and `L=8,12`, the weaker direct inequality above is already valid;
CP-SAT finds exact total residuals 12 and 18, respectively.

### Another 2-connected mechanism: matching deficiency

Let `H` be a connected cubic graph on even `N` vertices and `G` its cone.
Every nonroot vertex has original degree 4 and the root has degree `N`.
If `c>3/4+1/N`, every `c`-heavy root cycle projects to a path in `H`
with at least three edges. Choose an edge whose two endpoints are internal
to the path. Internal vertices of two edge-disjoint paths cannot coincide
in a cubic graph, so these chosen edges form a matching. Thus at least
`N-2 nu(H)` root spokes remain uncovered. Every edge is individually
1-supported: a cubic edge can be the middle edge of a simple 3-edge path,
and any vertex starts such a path; the resulting root cycle has mass
`1+1/N`.

There are connected cubic examples with deficiency linear in `N`. For odd
`k`, form a bipartite tree with `k` central degree-3 vertices,
`(k-1)/2` degree-3 connector vertices, and `3(k+1)/2` leaves. Such trees
arise by repeatedly replacing a leaf by one connector joined to two new
central vertices, each with two new leaves. Replace every leaf by a
5-vertex odd lobe: `K_5` with `pa,pb,xy` deleted, attached at the degree-2
port `p` to its central vertex. The resulting `H` is cubic on `N=9k+7`
vertices. Removing the `k` central vertices leaves `2k+1` odd components,
so at least `k+1` vertices are unmatched by any matching. Therefore, for
any fixed `3/4<c<=1` and all sufficiently large `k`, every heavy packing of
the 2-connected cone leaves at least `k+1=(n+1)/9` spokes. Its edge count
is linear, so this too is not an every-packing counterexample to `O(n)`.

## 5. A dense maximal trap and an explicit global switch

Let `a,D,b` be even integers with `0<a<D<=b`, let `b` be a power of two, and
put `d=D-a<=b/2`. Let `A={A_0,...,A_{a-1}}`, `B=Z/bZ`, and let `R` be the
union of the `d/2` Hamilton cycles on `B` with odd steps
`1,3,...,d-1`. They are edge-disjoint because each odd step is invertible
modulo `b` and is strictly less than `b/2`. Set

\[
 G=K_{A,B}\cup R.
\]

Then `d_G(A_i)=b` and `d_G(x)=D` on `B`; all degrees are even. Put
`s=d/2` and define a path through the integers `0,...,d` by

\[
 p_{2j}=2j,\quad p_{2j+1}=d-1-2j\quad(0\le j<s),\quad p_d=d.
\]

For `j=0,...,b/2-1`, form the cycle

\[
 \begin{split}
 A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{a-1},B_{2j+a-1},\,
 B_{2j+a-1+p_1},\ldots,B_{2j+a-1+p_d},A_0,
 \end{split}                                                   \tag{10}
\]

with `B` indices modulo `b`. It is simple: its `B` offsets are exactly
`0,...,D-1`. At every `A_i`, the two offsets of its incident `B`-neighbors
have opposite parity; translating by the even shifts `2j` covers every
cross edge exactly once.

The successive signed differences of `p` consist of each odd absolute
value `1,...,d-1` twice, with the same sign and opposite starting parity.
Indeed the differences from even positions are `d-1-4j`, while those from
odd positions give the same list in reverse. The two occurrences, under
all even translations, cover every edge of the corresponding step cycle
of `R` once. Consequently (10) partitions **all** of `G` into `b/2` cycles.
Each has mass

\[
 W_G(C)=a/b+D/D=1+a/b>1.
\]

The number `b/2` is optimal even if singleton edges are permitted, because
`A_0` has degree `b` and a piece uses at most two of its incident edges.

Conversely, if `a/b+a/D<c<1`, the Hamilton factors of `R` alone form a
`c`-heavy packing, each of mass `b/D>=1`. Their exact residual is
`K_{a,b}`; a cycle there uses at most `a` vertices from each part and has
mass at most `a/b+a/D<c`. The packing is inclusion-maximal and leaves
`ab` edges, but the switch above leaves none. For example `(a,D,b)=(2,6,8)`
at `c=2/3` has a 16-edge bad residual and a full four-cycle 1-heavy
partition.

The edge strength of **every** edge is exactly `D`. If a cut splits `B`,
each Hamilton factor of `R` crosses it at least twice, contributing `d`,
while the complete bipartite edges contribute at least `a`; an unsplit `B`
gives a nontrivial cut of size at least `b>=D`. Thus `G` is `D`-edge
connected, and every edge meets a degree-`D` vertex. Deleting fewer than
`a` vertices leaves an `A` vertex and a `B` vertex, and the former connects
all remaining `B` vertices, so vertex connectivity is at least `a`.
Also, if `2a/D<c`, the bad residual has no `c`-heavy cycle even under
original inverse-strength weights, since such a cycle has at most `2a`
edges, all of strength `D`.

For every fixed `0<c<1`, choose fixed `lambda>2` and
`0<alpha<c/(1+1/lambda)` and let `b` grow through powers of two with
`D/b` tending to `1/lambda` and `a/D` to `alpha`, rounding to even values.
The conditions hold eventually, all degrees and connectivities are
`Theta(n)`, and the bad residual is `Theta(n²)`. Its edge fraction tends to
`2alpha/(1+alpha)`; by choosing `lambda` large and `alpha` close to `c`, it
can approach `2c/(1+c)`. These statements concern a **bad maximal choice**:
the same graph has the full 1-heavy partition above.

## 6. A tempting density shortcut is false

One might try to improve (6) to the fraction `2c/(1+c)` using only the
forest-rank constraints forced by Bondy--Fan. The following even example
shows that this line of inference is insufficient.

Start from the 7-vertex graph with edges

```text
01 02 03 12 13 15 16 23 24 25
```

Blow up each vertex to an independent class of `r=18` vertices and replace
each base edge by a complete bipartite graph; call the result `H`. Within
each of classes 4 and 6, add the 6-regular circulant of steps `1,2,3` to
form `G`. Then `n=126`, `|E(H)|=3240`, `|E(G)|=3348`; both graphs are even
and `H` is 2-connected. The original degrees by class are

```text
54, 90, 90, 54, 24, 36, 24.
```

Let `w_i` be the corresponding original inverse degree and set
`x_i=18w_i=(1/3,1/5,1/5,1/3,3/4,1/2,3/4)`. If `U` contains `k_i` members
of class `i`, then

\[
 {\sum_{uv\in E(H[U])}(w_u+w_v)\over |U|-1}
 = {\sum_{ij\in E(Q)}(x_i+x_j) k_i k_j/18\over \sum_i k_i-1}.
\]

With all but one `k_i` fixed, this is a linear-fractional function and is
monotone or constant; the trivial single-class case has numerator 0. Thus
a maximum occurs with each `k_i` either 0 or 18. The maximum numerator
`sum_{ij in E(Q[S])}(x_i+x_j)` for `|S|=1,...,7` is respectively

```text
0, 19/20, 9/5, 16/5, 23/5, 111/20, 13/2.
```

Checking these seven values gives

\[
 \max_{|U|\ge2}
 {\sum_{uv\in E(H[U])}(w_u+w_v)\over |U|-1}
 = {117\over125}< {937\over1000}< {15\over16}
 = {|E(H)|\over |E(H)|+2|E(G)\setminus E(H)|}.              \tag{11}
\]

The same first inequality holds with `|U|-1` replaced by the graphic rank
of an arbitrary edge subset, by summing over its connected components.
Yet

\[
 {|E(H)|\over|E(G)|}={30\over31}
 > {2(937/1000)\over1+937/1000}.
\]

This **does not** falsify that improved ratio under a genuine light-cycle
hypothesis. The alternating `2`--`4` class cycle using all 18 vertices of
each class has mass `1/5+3/4=19/20>937/1000`. Thus (11) is a counterexample
to a proposed *derivation from density/rank inequalities*, not a heavy
packing counterexample.

## 7. Exact finite searches and reproducibility

Run

```text
python -m py_compile Submission/HeavySwitch184Verify.py
python Submission/HeavySwitch184Verify.py --exhaustive9 --blowup3
sha256sum Submission/Spec.lean
```

The verifier checks the explicit switches and exact edge strengths; the
block accounting and unsupported-edge bound on 280 random small graphs and
explicit padded cores; 875 maximal-packing light-residual peelings; the
quadratic `c=1` family and tuned compatibility gadgets, including exact
CP-SAT optima for several rational thresholds; the two 2-connected
constructions; the 126-vertex rank-density example; and independently
verified full 1-heavy CP-SAT partitions of the 2- and 3-blowups of the
nine-vertex core. In particular, naive blowup repairs the base compatibility
obstruction in those finite cases.

`geng -q -C n` enumerates unlabeled 2-connected graphs; filtering even
degrees and running exhaustive simple-cycle enumeration plus exact-cover
DFS gave the following counts. `Unsupported` means at least one edge is in
no heavy cycle; `incompatible` means every edge is supported but no full
heavy cycle partition exists. The node limit was not hit in these rows.

| `n` | `c` | graphs | unsupported | incompatible | full partitions |
|---:|---:|---:|---:|---:|---:|
| 8 | 1 | 162 | 0 | 0 | 162 |
| 9 | 3/4 | 1648 | 0 | 0 | 1648 |
| 9 | 4/5 | 1648 | 1 | 0 | 1647 |
| 9 | 9/10 | 1648 | 1 | 6 | 1641 |
| 9 | 1 | 1648 | 1 | 13 | 1634 |

The nine-vertex core is graph6 `H??E@~~`. The search and CP-SAT outputs are
finite evidence only. In particular, none of the positive numerical checks
proves a universal heavy-packing theorem, and the linear incompatibility
examples do not disprove it. The missing step is a genuinely global
edge-disjoint compatibility/switching argument, or an example with minimum
residual-to-vertex ratio tending to infinity.
