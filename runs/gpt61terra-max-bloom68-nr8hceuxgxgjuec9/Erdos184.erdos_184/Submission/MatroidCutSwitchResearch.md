# Erdős–Gallai: 3-separator gluing, frozen switches, and a binary-matroid barrier

## Status

The general Erdős–Gallai linear **edge-partition** conjecture is not settled
here, and no superlinear lower bound is claimed for a simple graph. The main
positive result is an explicit reduction to **4-vertex-connected topological
minors**, with a linear accounting invariant. The note also proves a genuine
superlinear lower bound for certain **non-graphic** binary matroids and
constructs simple graphs with superlinear *locally frozen* decompositions even
though their actual optima are linear or smaller. These are different
statements; none of the latter examples disproves the graph conjecture.

Write `tau(G)` for the minimum number of simple cycles and singleton edges in
an edge partition. A graph is *even* if every degree is even. We use labelled
parallel edges and 2-cycles temporarily; the input and final graph are simple.
An even multigraph has a cycle-only partition: repeatedly take a simple cycle,
allowing a 2-cycle. In a cycle-and-edge partition of an even graph, the
singleton-edge subgraph is even and can be replaced by such cycles without
increasing the number of pieces.

## 1. A 4-connected topological-minor reduction

Define

\[
 M(G)=\max\left(1,\ \max_{\substack{H\text{ a simple 4-vertex-connected}\\
                         \text{topological minor of }G}}
                   \frac{\tau(H)}{|V(H)|}\right).
\]
The inner maximum is omitted if there is no such minor. A topological minor is
represented by distinct branch vertices and pairwise internally vertex-disjoint
edge paths. The following is an invariant for **each individual graph**, not
just an asymptotic reduction.

**Theorem 1.** For every finite simple `n`-vertex graph,

\[
             \boxed{\tau(G)\le (6M(G)+5)n.}             \tag{1}
\]

Consequently, the Erdős–Gallai conjecture is equivalent, up to absolute
constants, to the same linear bound restricted to simple 4-vertex-connected
graphs. In particular, any family with unbounded `tau(G)/|V(G)|` has a family
of 4-connected simple **topological minors** with unbounded ratio. For
example, graphs with no 4-connected topological minor satisfy `tau(G) <= 11n`.
No general bound for the remaining 4-connected minors is proved here.

### Proof: parity gluing

First consider a connected even loopless multigraph `F` with at least one
edge; isolated vertices require no pieces and may be ignored. Repeatedly split
at a smallest vertex separator `S` of size `q` in `{1,2,3}`, if one exists. Let
`A,B` be the two sides, each containing `S` and a nonempty union of components
of `F-S`; assign each edge inside `S` to exactly one side. The sides have
disjoint edge sets and meet only in `S`.

Each side is connected: every component of `F-S` attaches to every vertex of
`S`, or else its smaller neighborhood would be a separator of size less than
`q`. All vertices outside `S` have even degree in each side. Hence the set of
odd vertices of either side is an even-sized subset of `S`; the two sets are
equal, since `F` is even. For `q<=3` it is either empty or `{u,v}`. In the
latter case, add one new labelled virtual `uv` edge to **each** side. The two
augmented sides are even. For `q=1` no virtual edge is ever necessary.

Cycle partitions of the children glue without increasing their total size.
If no virtual edges were added, simply take their union. Otherwise remove the
unique child cycle containing each virtual edge. After removing that edge it
is a simple `u-v` path. The two paths are edge-disjoint and meet only in `S`.
Besides `u,v` they can share at most one vertex. If they share no further
vertex, their union is one simple cycle; if they share a third vertex `w`,
split both paths at `w` and obtain two simple cycles. Thus the two deleted
cycles are replaced by at most two cycles. A 2-cycle is allowed at intermediate
multigraph stages. The final simple graph has no 2-cycles. This construction
works recursively, retaining every other virtual edge until its own split is
glued.

### Proof: terminal and virtual-edge accounting

Every side has fewer vertices than its parent. For active subproblems define
`Phi_j = sum_X max(|V(X)|-j,0)`. If an `s`-vertex subproblem splits at `q`
vertices, its two children have sizes `s_1+s_2=s+q` and `s_i>=q+1`. The
changes satisfy

| `q` | `Phi_2` | `Phi_3` | `Phi_4` |
|---:|:---:|:---:|:---:|
| 1 | decreases by 1 | nonincreasing | nonincreasing |
| 2 | unchanged | decreases by 1 | nonincreasing |
| 3 | increases by 1 | unchanged | decreases by 1 |

For example, a 3-split has `s_i>=4`, so its contribution to `Phi_4` changes
from `s-4` to `(s_1-4)+(s_2-4)=s-5`. For smaller cuts the nonincrease follows
from the same size formula, including children of size 2 or 3. Applied
componentwise, the initial potentials are at most `n`. Thus there are at
most `n` 2-splits and at most `n` 3-splits, at most `4n` virtual edges are
created, and the terminal value of `Phi_2` is at most `2n`. Since
`s <= 3(s-2)` for `s>=3`, the sum of terminal orders with at least three
vertices is at most `6n`.

Each terminal support, after identifying parallel edges, is a triangle, a
`K_4`, or a simple 4-vertex-connected graph, apart from a two-vertex parallel
bundle. Let `p(T)` be a terminal's number of edges beyond its simple support.
Every parallel class has at most one original edge, so
`sum_T p(T) <= 4n`. For an order-at-least-3 terminal, decompose its simple
support using `tau` and put the extra parallel copies in singleton pieces.
The terminal is even, so replace the union of singleton pieces by cycles.
Its cost is at most `M(G)|V(T)|+p(T)`, once the topological-minor assertion
below is established. The triangle and `K_4` need at most their orders in
pieces: a 4-cycle and two singleton edges suffice for `K_4`. A two-vertex
terminal has an even number `d>=2` of parallel edges and decomposes into
`d/2 <= d-1=p(T)` digons. Gluing all terminal decompositions therefore costs
at most `(6M(G)+4)n` cycles for an even simple input.

It remains to justify that each terminal's simple support is a **topological
minor** of the original even graph, not merely an arbitrary augmentation.
Maintain, separately for each active multigraph, a model in the original
simple graph: each labelled edge is represented by an edge-disjoint path;
all path interiors are outside the active vertex set and mutually disjoint.
Initially use the original edges. Old models are simply restricted to a
child. When a new virtual `uv` edge is placed on one side of a 2- or 3-cut,
every component on the *opposite* side meets every vertex of `S`: otherwise
its neighborhood would be a smaller separator, contrary to choosing `q`
minimally. Choose a `u-v` path through one such component, avoiding the other
vertices of `S`, and expand its old virtual edges using their models. This
path has interior outside the child and is disjoint from the models retained
in that child except possibly at its endpoints. It represents the new virtual
edge. The two children's models
need not be simultaneously disjoint from each other. This proves the
invariant by induction; delete surplus parallel edge models at a terminal.

Finally, for an arbitrary graph root a spanning forest and select each edge
whose descendant subtree contains an odd number of odd-degree vertices. This
parity-correcting subset has at most `n` edges; remove them as singletons. The
remainder is even and all its topological minors are also topological minors
of `G`. Adding those at most `n` pieces proves (1). ∎

The `<=2` gluing bound at a 3-cut cannot in general be improved to one cycle.
A checked 3-connected example is obtained from two octahedral graphs
`A=K_{0,1,2,3,4,5}-{02,13,45}` and
`B=K_{0,1,2,6,7,8}-{12,06,78}` by deleting the common edge `01` from both.
Each octahedral graph is 4-connected. Deleting `01` leaves each side
3-connected: after deleting any two vertices, the original side is still
2-connected, hence has no bridge. The two sides meet in three vertices, so
their union remains connected after deleting any two vertices; deleting
`{0,1,2}` disconnects it. Their first Hamilton cycles below contain `01` and
vertex `2`:

```
A:  0 1 2 4 3 5       0 3 2 5 1 4
B:  0 1 6 7 2 8       0 2 6 8 1 7
```

Removing `01` from the first cycle of each and splitting their union at `2`
gives `(0,5,3,4,2,8)` and `(2,1,6,7)`. Together with the second cycles these
partition the graph into four cycles. Vertex `2` has degree 8, so four pieces
are necessary. In particular, replacing the two virtual-edge cycles by just
one is impossible in this example.

### Why the same proof does not automatically pass a 4-separator

Let `k>=1`. Take two edge-disjoint paths through `k` triangles in a chain:

```
P = a u_0 u_1 ... u_k b
Q = c u_0 w_1 u_1 ... w_k u_k d.
```

Add two disjoint outside paths `a z_1 c` and `b z_2 d`. The separator is
`{a,b,c,d}`. On **each** side the four boundary vertices are odd. If the
virtual matching `{ab,cd}` is added to each side, the outside augmentation is
one 6-cycle and the chain augmentation is the two cycles `P+ab` and `Q+cd`.
But the original graph is a cactus with the `k` chain triangles and two end
4-cycles as its only simple cycles. Therefore

\[
 \tau(G_k)=k+2,\qquad \tau_{\rm cyc}(A+\{ab,cd\})+
                   \tau_{\rm cyc}(B+\{ab,cd\})\le3.
\]

So arbitrary decompositions of the two augmented sides can require an
unbounded, not `O(|S|)`, number of pieces when glued across a 4-cut. This
example has cut vertices. Its `k+2` value is still only linear in its `2k+7`
vertices.

**A 4-connected version of the local obstruction.** For `k>=2`, retain the
same chain side and outside side, and add one isolated vertex `z_3` to the
outside side. Let `S={a,b,c,d}` and `M={ab,cd}`. On the outside side replace
the edge set by `K_7 - M`; on the chain side replace it by
`K_{2k+5} - E(K_S)`. The two resulting edge sets are disjoint, since only the
outside side has edges internal to `S`. At each boundary vertex both sides
have odd degree; at every other vertex each has even degree. Subtracting the
original chain and outside edge sets consequently leaves an even subgraph
on each side. Partition these two auxiliary even subgraphs into cycles, and
keep the three original cycles after adding `M`: one outside cycle and the
two chain cycles.

The union graph is 4-connected: after deleting at most three vertices, a
boundary vertex and a chain-interior vertex survive, and every remaining
vertex reaches them; deleting `S` disconnects the two interiors. Both augmented
sides are themselves 4-connected: they are `K_7` and
`K_{2k+5} - (E(K_S) - M)`. However, if a gluing operation leaves all auxiliary
cycles untouched, then it must replace the three virtual-edge cycles by at
least `k+2` cycles, because the remaining edges are exactly the original
cactus. This is an unbounded loss even for 4-connected sides and input.
It does **not** imply a comparable lower bound on the global optimum: an
operation allowed to change auxiliary cycles may use their edges to shortcut
the cactus. Thus it falsifies a local gluing lemma, not a 4-connected
reduction in which all cycles may be reorganized.

## 2. A clean circuit switch and its limitations

Call a cycle family *linear* if any two member cycles share at most one
vertex. Construct its bipartite incidence graph with one node for each graph
vertex and one for each cycle. If the incidence graph is a forest and the
family has `c` cycles on `n>=1` graph vertices, then

\[
 3c\le |E(\text{incidence})|\le n+c-1,\qquad c\le(n-1)/2.\tag{2}
\]

If the incidence graph has a cycle, take one of shortest length `2k`. Linearity
forces `k>=3`. Its `k` cycle-nodes form a *clean ring*: consecutive cycles
share exactly their indicated distinct junction, and nonconsecutive cycles
are disjoint. Indeed, a further shared vertex on the incidence cycle gives a
chord; one outside it gives a shorter cycle using the shorter arc. Replace
each original cycle by its two paths between its junctions. Concatenating one
path from each around the ring and then the complementary paths yields **two**
edge-disjoint simple cycles, replacing `k` by 2. Thus any linear family with
more than `(n-1)/2` pieces admits a strictly improving, edge-preserving
switch.

This does not prove the conjecture. The two new cycles share all `k` junctions,
so the family need no longer be linear. Also the clean-ring hypothesis cannot
be assumed for a general decomposition. Partition `K_{2s,2s}` into the
`s^2` 4-cycles induced by pairs `A_i` and `B_j` in fixed pairings of the two
sides. Any two pieces meet in 0 or 2 vertices, so there is no clean ring, yet
`s^2/(4s)` is unbounded. The actual optimum is `s`, by pairing consecutive
perfect matchings into Hamilton cycles. There are other useful switches: an
L-shaped selection of three cells, using `A_0={a,b}`, `A_1={c,d}`,
`B_0={x,y}`, `B_1={z,w}`, switches into

```
a z b x c y a       a w b y d x a.
```

These two 6-cycles partition exactly the edges of the three selected cells.

## 3. A 4-connected graph with an almost-quadratic 3-switch trap

Let `p` be an odd prime and `A` an even-sized subset of `F_p` with no
nontrivial 3-term arithmetic progression. Use three disjoint copies of
`F_p`, denoted `V_0,V_1,V_2`, and for every `x in F_p, a in A` take

\[
 T_{x,a}=\bigl((0,x),(1,x+a),(2,x+2a)\bigr).\tag{3}
\]

These `p|A|` triangles are edge-disjoint. For example an edge between `V_0`
and `V_1` uniquely specifies `a`; the same holds on the other two pairs of
parts because `2` is invertible. Every triangle of their union is one of
(3): if its three edge offsets are `a,b,c`, then `a+b=2c`, and the
progression-free hypothesis forces `a=b=c`.

Two original triangles share at most one vertex. Three cannot have three
distinct pairwise junctions, since those junctions would make a nonoriginal
triangle in the graph. Therefore the incidence graph of any three original
triangles is a forest. A forest of triangle-nodes joined through vertex-nodes
has no simple graph cycle other than its individual triangles: replace each
edge of any alleged other cycle by its two-edge incidence path and compress
consecutive steps through the same triangle; this would give a nonbacktracking
closed walk in a forest. It follows that **no replacement of at most three
original pieces by at most the same number of cycles/edges partitioning their
union can change the partition**, even by an equal-count switch.

Nevertheless the true optimum is exactly `|A|`. Pair the elements of `A`.
For a pair `a != b`, take one 2-factor using matching offsets `a` on
`V_0V_1`, `a` on `V_1V_2`, and `-2b` on `V_2V_0`. One trip through the
three parts advances the `V_0` index by `2(a-b) != 0`, hence this is a
Hamilton cycle. Use offsets `b,b,-2a` for a second Hamilton cycle. These two
cycles partition all edges belonging to slopes `a,b`. Thus the graph is a
union of `|A|` edge-disjoint Hamilton cycles. It has `3p|A|` edges and each
piece has at most `3p` edges, so

\[
 \boxed{\tau(G)=|A|,\qquad
 \frac{\text{frozen triangle pieces}}{\tau(G)}=p=|V(G)|/3.}\tag{4}
\]

The example is robustly connected. Its degree and edge-connectivity both
are `2|A|`: each Hamilton cycle crosses every nontrivial cut at least twice,
and the edge cut isolating a vertex has exactly that size. It is also
**4-vertex-connected** for `|A|>=2`. To see this, two slopes can be normalized
to `0,1` by an affine relabelling in each part. Their spanning subgraph is the
line graph of the cubic bipartite graph with vertices `L_x,R_x` and edges
`L_x R_x, L_x R_{x-1}, L_x R_{x-2}`. The first two matchings form a
`2p`-cycle, and the third joins each even cycle position to the odd position
three steps earlier. A cut of the cycle has at least two edges. If it has
exactly two, its smaller side is a cyclic interval; when that interval has
size between 2 and `p`, the extra matching has at least two crossing edges:
choose an even position among its first two and an odd position among its
last two. Thus every cut of size at most 3 isolates a vertex. Deleting at
most three edges of the cubic graph leaves all remaining edges in one
component, so deleting at most three vertices of its line graph leaves it
connected. Adding the other slopes preserves 4-connectivity.

There are such traps with `p|A|=p^{2-o(1)}`. For completeness, here is a
self-contained progression-free construction. Choose `b=2^d`, base `B=2b`,
and a largest equal-squared-norm class of vectors in `{0,...,b-1}^d`. It has
at least `b^d/(d(b-1)^2+1)` vectors. Encode them as base-`B` integers. If
`x+z=2y`, there are no digit carries, and equal norms plus the parallelogram
identity force `x=y=z`. All encoded numbers are below `B^d/2`. By Bertrand's
postulate choose a prime `B^d<p<2B^d`; modular progressions are then integer
progressions. Delete at most one element to make `|A|` even. The resulting
size is `p^{1-o(1)}`. An elementary smaller instance is
`p=11`, `A={0,1,3,4}`: 44 frozen triangles versus the exact optimum 4.

## 4. No fixed-size switching rule suffices, even for graphs known to be linear

A stronger local-search obstruction holds for every fixed `r>=2`. Put
`t=max(r,4)` and `alpha=1/(t-1)`. There are arbitrarily large 2-connected,
even, `C_4`-free simple graphs on `N` vertices with a triangle decomposition
of at least `c_r N^{1+alpha}` pieces, in which no replacement of at most `r`
pieces by at most the same number of pieces partitioning their union can
change the decomposition. Nonetheless each graph has a cycle decomposition
with at most `433N` cycles.

**Existence proof.** Independently select each 3-set of an `n`-set with
probability `p_n=(1/4)n^{-2+alpha}`. A Berge `j`-cycle consists of distinct
hyperedges and distinct junction vertices `v_i` with `v_i` in consecutive
hyperedges; a 2-cycle means two hyperedges share two vertices. Its number of
ordered descriptions is at most `n^{2j}`, so its expected number is at most
`(1/4)^j n^{j alpha}`. The expected number of hyperedges is
`(1/4+o(1))n^{1+alpha}/6`. For `j<t` the bad-cycle expectation has smaller
order, and for `j=t` it is at most `(1/4)^t n^{1+alpha}`. Since `t>=4`, the
expected number of hyperedges minus all short-cycle descriptions is at least
`c n^{1+alpha}` for a positive constant. Delete one hyperedge from each Berge
cycle of length at most `t`; some outcome retains that many hyperedges.

Their incidence graph has no cycle with at most `t` hyperedge-nodes. In
particular, the triangles are edge-disjoint, and every at-most-`r` subfamily
has a forest incidence graph, proving local rigidity as in Section 3. The
2-section is `C_4`-free: a 4-cycle would be contained in the union of at most
four triangles, whose incidence graph is a forest, and a forest union has no
nonoriginal cycle. Every triangle lies in a unique block; blocks have total
vertex order at most `2n`. One block therefore contains at least
`(c/2)n^alpha |V(B)| >= (c/2)|V(B)|^{1+alpha}` triangles. Its order tends to
infinity, since it is a simple graph, and it is 2-connected and even. This
proves the claimed family.

For the stated independent **linear upper bound**, a `C_4`-free graph on `u`
vertices has at most `u^{3/2}` edges: two vertices have at most one common
neighbor and Cauchy–Schwarz gives
`e <= u(1+sqrt(4u-3))/4 <= u^{3/2}`. Use the following standard Pósa lemma,
stated in Conlon–Fox–Sudakov, `/corpus/src/1310.0632/1310.0632.tex:55-59`:
if a graph has no cycle longer than `3h`, some nonempty `S` has
`|S|<=h` and `|N(S)|<=2|S|`.

For a residual graph on `N` vertices with `m>N` edges, deletion of vertices
of degree below `d=m/N` leaves a nonempty graph of minimum degree at least
`d`. Let `T` be its circumference and apply the lemma with `h=ceil(T/3)`.
For `U=S union N(S)`,

\[
 d|U|/6\le e(U)\le |U|^{3/2},\qquad |U|\le T+2\le3T,
\]

so `T>=d^2/108`. Repeatedly remove longest cycles. In the scale
`2^i N < m <= 2^{i+1}N`, each such cycle has length greater than
`4^i/108`. The total edges removed from cycles *starting* in this scale are at
most `2^i N+N <= 2^{i+1}N`: the final cycle can overshoot the lower threshold
by at most `N`. Thus at most `216N/2^i` cycles start in this scale. Summing
scales costs at most `432N`; when at most `N` edges remain, use singletons
(or, for an even residual, cycle-decompose those edges). Hence `433N` pieces
always suffice. This uses Pósa's lemma, not the conjecture.

## 5. A genuine superlinear lower bound for simple 3-connected binary matroids

The next construction falsifies the tempting extension from **graphic** to
arbitrary binary matroids, even if one imposes simplicity, 3-connectivity,
Eulerian parity, and the global quadratic edge bound of a simple graph.

Fix `k>=4` and let

\[
 t=\left\lceil\frac{2^{k+1}}{(k-2)^2}\right\rceil,\quad
 V=U_0\oplus W_1\oplus\cdots\oplus W_t,\quad
 \dim U_0=2,\ \dim W_i=k-2.
\]

Let the matroid columns be the distinct nonzero vectors in
`U_i=U_0 direct-sum W_i`, over all `i`. Thus its rank and number of elements
are

\[
 R=2+t(k-2),\qquad m=3+t(2^k-4).
\]

The matroid is simple, and the xor of all columns is zero: the three nonzero
core vectors xor to zero, as do the `2^k-4` private vectors of each `U_i`.
It has an explicit circuit partition: take the core 3-circuit, pair each
private vector `x` with `x+u` for a fixed nonzero `u in U_0`, and combine the
pairs two at a time into 4-circuits. The number of such pairs is even; each
four-set has xor zero and no dependent proper subset.

Every circuit has at most `3k` elements. For a minimal zero-sum set `C`,
let `C_i` consist of its elements in `U_i-U_0`. Projection to `W_i` is zero,
so `sum C_i` lies in `U_0`. If it is zero, minimality puts all of `C` in
`U_i`, where `|C|<=k+1`. Otherwise regard the nonempty groups `C_i`, together
with each individual core element of `C`, as vectors in `U_0`. Their sums
form a minimal zero-sum multiset of rank at most 2, and hence there are at
most 3 groups. Each private group is an independent proper subset of `C`, so
has at most `k` elements. This proves the bound.

The matroid is also **3-connected**. For a partition `E=X union Y`, write
`lambda=dim(span(X) intersection span(Y))`. Each full projective block
`U_i-{0}` is 3-connected: its nonzero vectors cannot be covered by two
proper subspaces, and if either side spans the full space the intersection
has dimension at least 2 when both sides have at least two elements. Thus, if
`lambda<2`, each block has at most one element on one side. If the three core
vectors are split 2-versus-1, the singleton-core side can contain no private
vector, contradicting that both sides have size at least 2. If the entire
core lies in `X`, then `Y` has at most one private element per block. For
any `y in Y`, both `u` and `y+u` belong to `X`, so `y in span(X)`; distinct
nonzero binary vectors in `Y` have rank at least 2. Again `lambda>=2`. Every
element lies in a 3-circuit, so there is no 1-element coloop separation.

The choice of `t` gives `m <= R^2/2`, while asymptotically
`R=Theta(2^k/k)`, `m=Theta(R^2)`, and `k=Theta(log R)`. Since each circuit
or singleton has at most `3k` elements, **every** such partition has at least

\[
 \boxed{\frac{m}{3k}=\Omega\!\left(\frac{R^2}{\log R}\right)}\tag{5}
\]

pieces. In fact this is sharp up to a constant: the matroid has a circuit
partition with `O(m/k)` pieces. For `k>=8`, let `s=2^q` be the largest power
of 2 at most `k/2`, so `s>=k/4` and `q>=2`. We use the following elementary
affine tiling. In an `h`-dimensional binary space with `h>=s-2`, let

\[
 C=\{0,e_1,\ldots,e_{s-2},e_1+\cdots+e_{s-2}\}.
\]

Map the `e_i` to all nonzero vectors of `F_2^q` except one, and map any
remaining basis vectors to zero. Since the xor of all vectors of `F_2^q` is
zero, this linear map `pi` is bijective on `C`. Thus the translates
`C+z`, `z in ker(pi)`, partition the space. If `v` is outside this space,
each `v+C+z` is a circuit: an odd subset has nonzero `v`-coordinate, and the
only nonempty even subset of `C` with xor zero is `C` itself.

Apply this to each branch's private vectors. Fix an ordered basis of `W_i`;
partition the private vectors according to their first nonzero `W_i`
coordinate. These are affine slices `v+F_2^h` with exactly one slice for
each `h=2,...,k-1`. Tile every slice with `h>=s-2` by the `s`-circuits above.
The remaining fewer than `2^{s-2}` vectors form 4-circuits `x+U_0`. Hence
one branch needs at most

\[
 2^k/s+2^{s-4}=O(2^k/k)
\]

circuits. Together with the core triangle, this proves that the minimum
circuit/singleton partition number is `Theta(m/k) = Theta(R^2/log R)`.

This is a true superlinear lower bound, but **not for a graph**: the
restriction to a single rank-`k` block has `2^k-1` elements, whereas a simple
graphic matroid of rank `k` has at most `binom(k+1,2)`. Graphicity controls
local rank densities, not just the total number of elements. In particular,
these matroids also disprove a binary-matroid analogue of the graph
long-cycle/density lemma: `m/R=Theta(R)`, yet every circuit has size
`O(log R)`.

## 6. Verification and remaining gap

`python3 Submission/MatroidCutSwitchVerify.py` uses only the Python standard
library. It exhausts the small binary matroids `(k,t)=(3,2),(3,3)`, including
all bipartitions for 3-connectivity and exact circuit/singleton optima. It
checks the quadratic matroid formulas and explicit partitions, including
the affine tiling for branch dimensions 8, 10, 12 and 16, and the
`p=11,29,83` Hamilton and triangle constructions (all 14,234 subfamilies of
at most 3 triangles for `p=11`), the two-slope line-graph connectivity
certificate, finite high-girth examples, the ring/grid switches, and both
4-cut gadgets. For the 4-connected completion it checks all deletions of up
to three vertices from the parent and augmented children, the auxiliary
cycle partitions, and the cactus cycles, for `k=2,4,8`. It reconstructs
cycles and checks internally disjoint original-graph models for every virtual
edge on all 1,098 labelled even graphs on 3–6 vertices, and checks the
displayed 9-vertex 3-cut. It also verifies the forest parity correction and
reconstructed decompositions for all 1,100 labelled graphs on 0–5 vertices.
With `--slow` it additionally checks all 32,768 labelled even graphs on 7
vertices and all 32,768 arbitrary graphs on 6 vertices. These computations are
finite checks; the infinite claims are proved above.

The main missing ingredient is still a uniform linear decomposition bound for
4-connected simple graphs, or a genuinely superlinear lower bound for a
**graphic** matroid/simple graph. The clean-ring operation cannot be iterated
under its own hypothesis, bounded-support local switches have the traps
above, and the 4-cut example rules out naive constant-cost gluing. Nothing in
this note turns Pyber's cover or Lovász's path decomposition into a general
edge-disjoint cycle decomposition. `Submission/Spec.lean` was not edited.
