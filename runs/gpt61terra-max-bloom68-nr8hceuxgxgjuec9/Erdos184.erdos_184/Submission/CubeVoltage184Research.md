# Edge partitions of voltage products, and an equivariant Euler-orbit barrier

## Status and significance

**INCOMPLETE for Erdős–Gallai:** this note does not prove or disprove the
universal `O(n)` cycle/edge **partition** statement in `Spec.lean`, and it
gives no unbounded lower bound for `tau(G)/|V(G)|`. The Lean target is
unchanged. The results below are mathematical arguments, not Lean proofs;
the supplied finite certificates check the constructions but cannot prove
an infinite theorem.

The positive results are actual edge-disjoint cycle/singleton partitions,
not the known easy linear cycle **cover**. They concern graphs with large
Cartesian fibers, which an arbitrary graph need not possess:

1. A binary cube-bundle theorem handles **arbitrary hypercube automorphisms**
on every lifted base edge, including noncommuting coordinate permutations.
Its singleton edges form a minimum-possible parity matching, and, when the
lift is even, it produces a minimum-palette 2-factorization. Its normalized
number of cycles tends to zero when the dimension is large enough relative to
the base degree.
2. A ternary theorem handles **arbitrary translation voltages** on an even
base. It also produces a minimum-palette factorization with exponentially
small cycle density. A spare-coordinate pool and 4-regular abelian Cayley
Hamilton decompositions handle the nontrivial inside-block holonomy.
3. A different global Euler-tour construction proves that, for any connected
   even base and all sufficiently large ternary dimensions, the entire
   translation-voltage product has an edge partition consisting of a
   **single translation orbit** of simple cycles. Nevertheless, the base
   projection of one such cycle can contain every edge of the base. Thus even
   full translation-equivariance does not justify normalizing a lift partition
   and projecting it back to the base. Complete graphs give an unbounded
   obstruction to that *quotient inequality*, not to Erdős–Gallai.

The key unresolved question is how to produce a cheap partition of the
original arbitrary graph: none of these constructions removes that need.
The base matching coloring in (1) is used only to allocate palette slots in a
new fiber-based factorization; it is not a claim that an arbitrary fixed
2-factorization of an arbitrary graph can be repaired. The constructions do
not assume bounded overlap, noncrossing, or local-only switches.

## Definitions and established inputs

All graphs are finite and simple. Let `tau(G)` be the least number of
edge-disjoint simple cycles and singleton edges whose union is `E(G)`. For an
even graph with maximum degree `2k`, let `nu(G)` be the least total number of
cycle components in a partition into `k` color classes, each having degree
0 or 2 at each vertex. Then `tau(G) <= nu(G)`. Such a factorization always
exists: add `k-d(v)/2` loops at each vertex, Euler-orient the regularized
graph, split the resulting `k`-regular bipartite arc graph into perfect
matchings, and remove the loops. The original graph is simple, so the
remaining nonempty components are simple cycles.

We use the following established results:

* Vizing's `Delta+1` edge-color theorem for simple graphs.
* Alspach–Godsil: a Cartesian product of finitely many cycles has a Hamilton
  decomposition. In particular `Q_(2k) = C4^square k` has `k` Hamilton
  cycles. The theorem is stated in
  `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
* Bermond–Favaron–Mahéo: a connected 4-regular Cayley graph of a finite
  abelian group has a Hamilton decomposition into two cycles; a precise
  statement is in `/corpus/src/2203.11017/main.tex:207-212`.
* Walecki's Hamilton decomposition of `K_(2q+1)`.

The second and third results are used as theorems; the finite Python checks
are not substitutes for them. A parity-correcting subset of a spanning
forest has at most `n-c(H)` edges and, when removed from any base graph,
leaves an even graph.

## 1. Arbitrary hypercube-automorphism bundles

Let `H` have `n>=1` vertices, `m` edges and maximum degree `Delta`. Fix
an orientation of each base edge. For every oriented `e=uv`, let

\[
 A_e(x)=\pi_e(x)\oplus t_e,\qquad x\in\mathbb F_2^r,
\]

where `pi_e` is an arbitrary coordinate permutation and `t_e` is arbitrary.
These are precisely the automorphisms of the `r`-cube. The bundle `G` has
vertices `(v,x)`, all cube edges within each fiber, and the matching
`(u,x)(v,A_e(x))` over each base edge. Reversing the orientation uses the
inverse automorphism. Different base edges give disjoint matching edge sets.
No simultaneous block preservation or commutativity is assumed.

Let `L>=1` be odd, and suppose

\[
 r\ge 2\max\{\Delta,1\}L,\quad
 T=r-\Delta L,\quad N=n2^r,\quad
 O=|\{v:d_H(v)+r\text{ is odd}\}|.
\]

### Theorem 1

There is an edge partition of `G` into

\[
 S=O2^{r-1}
\]

singleton edges, forming a perfect matching of the odd-degree vertices,
and cycles, each of length at least `2^L`. The singleton number is optimal
among **all** cycle/edge partitions. In particular,

\[
 \boxed{\frac{S}{N}\le\frac{\tau(G)}N
 \le \frac{O}{2n}+
       \frac mn\frac{L+1}{2^{L+1}}+\frac{T}{2^{T+1}}.} \tag{1}
\]

If `G` is even, the cycles can additionally be colored in exactly
`(Delta+r)/2` degree-0-or-2 factors, the minimum possible palette; thus

\[
 \boxed{\frac{\nu(G)}N\le
       \frac mn\frac{L+1}{2^{L+1}}+\frac{T}{2^{T+1}}.} \tag{2}
\]

For example, if `L` grows faster than `log_2(Delta+2)` and the displayed
condition on `r` holds, the cycle term in (1) is `o(1)` uniformly in the
base. The leading singleton term is an actual lower bound, not a cover
estimate.

### Proof: assigning coordinates at the two endpoints

Process the base edges one at a time. For `e=uv`, suppose at most
`(Delta-1)L` coordinate positions have previously been assigned at either
endpoint. Choose an `L`-set `B_(e,u)` avoiding both the positions already used
at `u` and the inverse image under `pi_e` of those already used at `v`.
At most `2(Delta-1)L` choices are forbidden, so the hypothesis supplies the
`L` positions. Set `B_(e,v)=pi_e(B_(e,u))`. Thus the blocks belonging to
different incident base edges are disjoint at every vertex, although a block
at one endpoint need not equal its block at the other. Translations do not
affect this coordinate disjointness.

For each `e=uv`, use the lifted matching over `e` and the cube directions
in its assigned block at each end. Fixing the other coordinates at `u`
produces a cell isomorphic to `Q_(L+1)`: its matching maps the `u` half-cube
isomorphically to the `v` half-cube. There are `2^(r-L)` cells for each
base edge, and `Q_(L+1)` has `(L+1)/2` Hamilton cycles. These cells use
all lifted base edges and their assigned fiber directions exactly once.

At a base vertex `v`, all still unused cube directions form a `Q_(t_v)`
in each fiber slice, where

\[
 t_v=r-Ld_H(v)\ge T\ge1.
\]

An even-dimensional cube has a Hamilton decomposition. An odd cube
`Q_(2k+1)` has `k` Hamilton cycles plus a perfect matching: take Hamilton
decompositions of the two `Q_(2k)` layers, select one edge from each of the
`k` Hamilton cycles with all selected endpoints distinct, and replace the
two copies of each selected edge by the two vertical edges through its
endpoints. The cycles become Hamilton in the prism. Their complement is a
perfect matching. The disjoint choices exist greedily: before choice `i`,
at most `4i < 2^(2k)` edges of the next Hamilton cycle touch a previously
selected endpoint. `Q_1` is just a matching.

Thus all edges are partitioned. The unused cube dimension has parity
`t_v == r-d_H(v) (mod 2)`, so a residual perfect matching occurs exactly in
the fibers of odd-degree lift vertices, covers each of them once, and has
`S` edges. Every partition must have at least `S` singleton edges because
only singletons contribute odd degree and one singleton has two ends.

The number of active-cell cycles is exactly
`m 2^(r-L) (L+1)/2`. The residual count is exactly

\[
 \sum_v 2^{r-t_v}\lfloor t_v/2\rfloor.
\]

Since `t/2^(t+1)` is nonincreasing for `t>=1`, (1) follows on division by
`N`. Active cycles have length `2^(L+1)`; residual cycles have length
`2^t_v >= 2^L`.

For (2), let `q` be the number of colors in a proper edge coloring of `H`,
with `q<=Delta+1`. When `Delta=1` take `q=1`, and for `Delta=0` take
`q=0`. Put `h=(L+1)/2` and `k=(Delta+r)/2`. The dimension hypothesis gives
`qh<=k`: for `Delta>=2` it suffices that
`r+Delta >= (Delta+1)(L+1)`, whose excess is at least
`(Delta-1)L-1>=0`; the smaller-degree cases are immediate.
Give each base matching color its own `h` slots and use these for its active
cells. At `v`, the active cells use `d(v)h` slots, so at least

\[
 k-d(v)h=\frac{t_v+\Delta-d(v)}2\ge t_v/2
\]

slots remain for the residual even cube. The choice of residual slots may
vary with `v` because residual edges lie within one fiber. Each slot has
degree 0 or 2 at every lift vertex, and at a maximum-degree vertex all `k`
slots are necessary. This proves (2). ∎

## 2. Ternary translation bundles and holonomy

Let `H` be even with `n>=1`, maximum degree `2q`, and let
`r >= (q+1)L`, `L>=2`. Define `G` on `V(H) x F_3^r`. Each fiber is the
Cartesian torus `C3^square r`. For a directed base edge `u -> v`, an
**arbitrary** translation `t_uv` supplies the matching
`(u,x)(v,x+t_uv)`; reverse traversal subtracts it. Set `N=n3^r` and
`a=floor((L-2)/2)`.

### Theorem 2

`G` has a factorization into exactly `q+r=Delta(G)/2` degree-0-or-2
factors such that every cycle has length at least `9*3^a`, and

\[
 \boxed{\frac{\nu(G)}N\le
     \frac{qL}{9\,3^a}+\frac{L}{3^L}.} \tag{3}
\]

In particular, the right side is `o(1)` when `L` grows sufficiently faster
than `log(q+2)`. The theorem includes `q=0`, where only the fiber tori
remain.

### Proof

Factor the even base into `q` degree-0-or-2 colors. Give each color a private
block of `L` coordinates; reserve the remaining `r-qL>=L` directions. For
one base factor cycle `C` of length `ell>=3`, sum the oriented edge voltages
around `C` and split the holonomy as `(b,a_out)` inside and outside its
block. The lifted edges over `C`, together with its block directions, form
cells as follows.

* If `a_out != 0`, its outside orbit has length 3. Going three times around
  `C` also makes the inside translation `3b=0`; after gauge changes the cell
  is `C_(3ell) square C3^square L`.
* If `a_out=b=0`, it is `C_ell square C3^square L`.

In either case the product-of-cycles theorem partitions each cell into
`L+1` Hamilton cycles, all of length at least `3^(L+1)`. The cycle/vertex
ratio for this part is at most `(L+1)/3^(L+1)`.

In the remaining case `a_out=0`, `b!=0`, temporarily defer one block direction
`e_k`. Choose `i` with `b_i!=0`. If `b` has another nonzero coordinate, take
`k` to be one of them; otherwise take any `k!=i`, possible because `L>=2`.
The screw cell is a Cayley graph of

\[
 A=(\mathbb Z\oplus\mathbb F_3^L)/\langle(\ell,-b)\rangle,
 \quad \ell g=b,\quad K=\langle g,e_i\rangle,
 \quad W=\operatorname{span}\{e_j:j\notin\{i,k\}\}.
\]

Here `F_3^L` embeds in `A`, `K intersect F_3^L=span{b,e_i}`, and the
choice of `k` gives `K intersect W=0`. Also `|K|>=3ell>=9`, and
`{+/-g,+/-e_i}` consists of four distinct nonzero elements. Therefore the
Cayley graph on `K` is connected, simple and 4-regular. By
Bermond–Favaron–Mahéo it is the edge union of two Hamilton cycles. After
deleting `e_k`, the screw cell is the union of cosets of the Cartesian graph
`Cay(K,{+/-g,+/-e_i}) square C3^square(L-2)`.

Split those `L-2` remaining directions as evenly as possible between the
two Hamilton cycles. Applying the product-of-cycles theorem separately to
the two groups uses `L` factor slots, all cycles have length at least
`|K|3^a >= 9*3^a`, and their cycle/vertex ratio is at most

\[
 \frac{a+1}{|K|3^a}+\frac{(L-2-a)+1}{|K|3^{L-2-a}}
 \le\frac{L}{9\,3^a}.                                      \tag{4}
\]

This bound also dominates the ratio in the two previous cases. The deferred
coordinate `k` depends on the base cycle and its holonomy, not on the fiber
point.

At each base vertex, collect the reserved directions, every block direction
of each inactive base color, and the one deferred direction of each active
bad cell. Their number is some `t_v>=r-qL>=L`. On each fixed complementary
coordinate slice they form a `C3^square t_v`, with `t_v` Hamilton cycles.
Their normalized contribution is at most `L/3^L`, since `t/3^t` decreases.
Their lengths are at least `3^L>=9*3^a`.

For palette accounting, assign `L+1` slots to each base color and one slot
to each reserved direction. A good active color uses all its slots; a bad
active color uses `L` and leaves one for its deferred direction; an inactive
color leaves `L+1` slots for its `L` directions. Therefore at every vertex
there are at least `t_v` free slots for the residual Hamilton factors. Slot
choices may vary by vertex. The total is
`q(L+1)+(r-qL)=q+r=Delta(G)/2`. The active colors contribute at most `q`
times (4) after normalizing by `N`, and the residual contributes at most
`L/3^L`, proving (3). ∎

For a non-even base, remove a parity-correcting forest `F`, make its
`|F|3^r` lifted edges singleton pieces, and apply (3) to the even remainder.
This yields an actual partition with at most

\[
 |F|3^r+N\left(\frac{q'L}{9\,3^a}+\frac L{3^L}\right),
\]

where `2q'=Delta(H-F)`, provided `r >= (q'+1)L`. This is a restricted
large-fiber statement, not a universal partition theorem.

## 3. One global Euler orbit and the strengthened quotient obstruction

The following theorem makes precise why symmetry alone does not make a
lift-to-base descent valid. It also handles arbitrary ternary translations.
Let `sigma(G)` be the minimum size of a cycle/singleton edge partition that
is invariant, as a **set of pieces**, under all translations of `F_3^r` in
the fiber. A partition into cycles only is also permitted.

### Theorem 3: one orbit for any connected even base

Let `H` be any connected even simple graph with `n>=3` and `m>0`. For every
sufficiently large `r` (depending on `H`), and every choice of ternary edge
voltages, the bundle `G` admits a cycle-only edge partition consisting of
one full fiber-translation orbit. In fact,

\[
 \boxed{\sigma(G)=3^{r-1},\qquad
        \text{each cycle has length }3(m+nr).}                \tag{5}
\]

Each cycle projects to a closed base walk in which **every base edge is
traversed exactly three times**. Thus one projected orbit need not be one
simple base cycle.

### Proof: a simple fundamental Euler walk

Fix an Euler tour of `H`, and choose a positive integer `B` with
`Bm<=r`. At the head of every base-tour edge, assign `B` coordinates unique
to that tour edge; all `mB` anchor coordinates are distinct. At each base
vertex, assign each of the remaining coordinate directions to one occurrence
of that vertex in the tour. Hence every pair `(v,i)` is assigned exactly
once, and after each base edge there is a block containing `B` distinct
anchor directions.

Construct a lifted walk `P` starting at `(v_0,0)`: follow the Euler tour's
lifted matching edges, and at each occurrence traverse the assigned fiber
directions once. Independently choose the sign of each `(v,i)` step to be
`+1` or `-1`, each with probability `1/2`. The walk has

\[
 p=m+nr
\]

edges and ends at `(v_0,h)` for some `h in F_3^r`. Its horizontal voltages
are fixed throughout this probability argument.

We show that some choice has `h!=0` and no repeated lifted vertex after
quotienting by the subgroup `<h>`, apart from the two endpoints. For two
positions `a<b` of `P` projecting to the same base vertex, let `d` be the
fiber displacement along the interval. An interval or its cyclic complement
with a positive number of horizontal edges has at least two: the base has
no loop. Between its first two horizontal edges it contains an entire
anchor block, hence at least `B` distinct coordinate directions. For each
such direction, conditioning on all its other random signs, the chance that
its displacement equals any prescribed element of `F_3` is at most `1/2`.
Signs for distinct directions are independent. Therefore:

* `Pr(d=0) <= 2^(-B)` when the interval has horizontal edges; otherwise its
  nonempty fiber steps all lie at one base vertex and use distinct
  coordinates, so `d!=0` deterministically.
* `Pr(d=h) <= 2^(-B)` when the complementary interval has horizontal edges;
  otherwise `h-d` is a nonzero sum of distinct coordinate directions at
  one vertex. The pair of endpoints `(0,p)`, for which `d=h`, is excluded.
* `Pr(d=-h) <= 2^(-r)`: in `d+h=2d+(h-d)` every one of the `nr` random
  signs has a nonzero coefficient in its coordinate, regardless of which
  side of the interval it lies on. Also `Pr(h=0)<=2^(-r)`.

There are fewer than `(p+1)^2` position pairs. The union bound is less than
one once

\[
 (p+1)^2(2^{1-B}+2^{-r})+2^{-r}<1.                           \tag{6}
\]

For example, for fixed `H`, take `B=floor(r/m)` and then take `r` large;
`p` is only linear in `r`. This proves the claimed simple quotient path.
The estimate is uniform in the chosen voltages.

Now concatenate `P`, `h+P`, and `2h+P`. The quotient simplicity and
`h!=0` make this a simple cycle `C` of length `3p`. The path `P` uses
exactly one edge from each fiber-translation orbit of graph edges: once for
each base edge, and once for each `(v,i)` direction. The translation group
`A=F_3^r` acts freely on unordered edges, since it has odd order; thus each
edge orbit has size `3^r`.

The subgroup `<h>` stabilizes `C`. Conversely its full stabilizer acts
faithfully on the cycle. Its elements have order 3, hence act as rotations
rather than reflections; the rotation group is cyclic, so this elementary
abelian stabilizer has order at most 3. It is exactly `<h>`. Consequently
`C` has `3^(r-1)` translates. The cycle contains exactly three edges from
each edge orbit, and its translates cover every edge in that orbit exactly
once. This is the required invariant edge partition.

For the lower bound, in **any** invariant partition, an orbit of a simple
cycle has at least `3^(r-1)` pieces by the same dihedral argument; an orbit
of singleton edges has size `3^r`. The graph is nonempty, so every invariant
partition has at least `3^(r-1)` pieces. This proves (5). ∎

**Odd-prime extension.** The same argument works for every fixed odd prime
`ell`: replace the fiber by `C_ell^square r`, use arbitrary `F_ell^r`
translation voltages, and take `r` sufficiently large. Then the exact
translation-invariant optimum is `ell^(r-1)`, attained by one orbit of
cycles of length `ell(m+nr)`. For the proof, exclude all equations
`d=k h` for `k in F_ell`: `k=0,1` have the same anchor-block bounds, while
for each other `k`, in

\[
 d-kh=(1-k)d-k(h-d)
\]

every random fiber sign has a nonzero coefficient. The probability of that
particular equality is at most `2^(-r)`. The same union bound works with
`ell-2` such terms. For odd `ell`, translations act freely on unordered
edges and every stabilizer element of order `ell` acts as a rotation; the
stabilizer has size at most `ell`. The fiber step `+/-1` is a legitimate
edge of `C_ell` for all these primes.

### The quotient inequality actually fails

Let `H=K_(2q+1)` and choose `r` as in Theorem 3. Every cycle/edge piece of
`H` has at most `|V(H)|` edges, while Walecki gives `q` Hamilton cycles.
Hence both the integral optimum and the ordinary fractional partition LP
optimum satisfy

\[
 \tau(H)=\phi(H)=q.
\]

But `sigma(G)/3^r=1/3`. Therefore

\[
 \frac{\phi(H)}{\sigma(G)/3^r}=3q\longrightarrow\infty.       \tag{7}
\]

Thus no universal constant can make `phi(H) <= K sigma(G)/3^r`, even for
connected even complete bases, odd fibers, zero voltages, and fully
translation-invariant **edge partitions**. Formula (7) is an obstruction
to a normalized lift-to-base argument, **not** an unbounded `tau(H)/n`
construction. In Theorem 1 the discrepancy is even more explicit: each
active output cycle projects to just one base edge, possibly traversed many
times, and no such projection is a simple base cycle.

## 4. Reproducible checks

Run from the project root:

```sh
python3 -B Submission/CubeVoltage184Verify.py
python3 -B Submission/TernaryVoltage184Verify.py
python3 -B Submission/EquivariantOrbit184Verify.py
```

The first script checks exact edge multisets, cycle simplicity, singleton
parity optimality, and factor degrees on all 150 labeled bases of order at
most four in two parity regimes, for both the fixed-block and arbitrary
cube-automorphism constructions. It additionally checks odd block sizes 3
and 5, noncommuting holonomy, and unequal endpoint blocks. The second
checks literal Hamilton-decomposition certificates and four nonzero/zero
holonomy cases of a `243`-vertex ternary lift, and a `3,645`-vertex
bow-tie lift with two base factors and inactive-block palette reuse. The third
checks entire edge sets and translation invariance for eight one-orbit
partitions, including two over `F_5` and two on a `3,645`-vertex lift of a
bow-tie base with a cut vertex. It also checks larger complete-graph
fundamental paths symbolically without
enumerating their exponentially large lifts. The scripts use the Python
standard library and checked-in finite certificates, not an optimizer.

These are finite consistency checks. The general claims are the paper
arguments above, conditional on the explicitly cited established theorems;
there is no formal proof of `erdos_184` or its negation here.
