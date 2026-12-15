# Erdős 184: global 2-factor switches, rigidity, and loads

## Status and definitions

**No proof or disproof of `Submission/Spec.lean` is obtained.**  In particular,
no family is proved to have an unbounded optimum per vertex.  The examples
with superlinearly many initial cycles below all have alternative
factorizations with at most linearly many, and sometimes sublinearly many,
cycles.  `Spec.lean` has not been edited.

Write `tau(G)` for the least number of simple cycles and singleton edges in
an edge partition of a finite simple graph.  For an even graph `G`, put
`Delta(G)=2k` and define `nu(G)` to be the least total number of nontrivial
cycle components in a partition of `E(G)` into `k` color classes, each of
which has degree 0 or 2 at every vertex.  Isolated vertices are not counted.
For an edgeless graph set `nu=0`.  We call such a partition a
**loop-deleted 2-factorization**; on a `2k`-regular graph, every color class
is a spanning 2-factor.  Plainly `tau(G) <= nu(G)`.

The rigorous conclusions are:

* A permanent-and-cycle-moment argument gives the **universal** bound
  `nu(G) <= (n k/log n) log(4 e n/k) = O(n²/log n)` for every even simple
  graph with `Delta=2k>0`.  It handles the actual labelled-loop
  regularization, but remains far short of `O(n)`.
* Any two edge-disjoint spanning triangle factors with `m` triangles apiece
  admit an improving alternating switch of at most `2 floor(log_2(m+1))`
  edges.  This follows from their cubic bipartite intersection graph; it
  does not iterate automatically once longer components appear.
* For every prime `p>=7` and every set `A` of `t>=2` slopes in `F_p`, a
  `2t`-regular graph on `3p` vertices has a factorization into `pt`
  triangles from which **no recoloring of at most five edges** is possible.
  A simultaneous whole-layer exchange gives `t` Hamilton factors and
  `nu=t`, which is optimal even as a cycle/edge cover.  For `A=F_p` the
  initial count is quadratic.  A six-edge improving switch exists in the
  `p=7, t=2` example, so five cannot be replaced by an arbitrary fixed
  switch size in this specific assertion.
* Nevertheless, for **every fixed** `L>=2`, there are connected regular
  graphs on arbitrarily large `N` with a triangle factorization that is
  frozen under all recolorings of at most `L` edges.  It has at least
  `Omega_L(N^(1+1/L)/(log N)^(1/L))` initial triangles, while a different
  factorization has at most `O_L(N/log N)` cycles.  The proof uses the
  permutation lopsided local lemma plus an independent permutation-cycle
  moment bound; it does not infer optimality from an incomplete search.
* The connected `r`-regular flower below has **exact**
  `tau=nu=p(p-1)/2` on `p²` vertices, where `r=p-1`.  Every factorization
  has reciprocal-length load `(p-1)/6` at its central vertex.  Thus a
  uniformly bounded load at every vertex is false, even when the true
  optimum is linear.  Its forced center triangles also have degree-weight
  `3/r -> 0`.
* For binary Cayley graphs of even degree, the earlier matroid-group cycle
  construction actually yields `nu<=3n/2`, and `nu<=n` in the bipartite
  case.  For Cayley graphs on `F_p^d` with `p` odd, it yields `nu<=n`.
  These are bounds on actual 2-factorizations, not only on arbitrary cycle
  partitions.  A self-contained weaker `nu<9n/4` binary proof is included.
* A universal graphic-matroid relaxation of the objective has defect at
  most `n-c(G)`, so it cannot certify a superlinear optimum.  Conversely,
  an optimal packing by linear forests can fail to extend to the needed
  factors even in `K_5`; actual rearrangement may be necessary.  A related
  additive vertex-weight lower certificate is also at most `n-c(G)`.

The key gap is still a universal `nu(G)=O(n)` theorem, or a family for which
`nu(G)/|V(G)|` is proved unbounded.  The first would prove the specification;
the second would refute this **strengthened factorization approach** but
would not by itself disprove Erdős–Gallai, because `tau` may be much smaller
than `nu`.  We prove neither a constant-factor converse `nu=O(tau+n)` nor
any such implication in the other direction.

### Inputs and verification

Besides elementary Euler tours and Hall's theorem, the non-elementary
inputs used are:

1. The lopsided local lemma for products of permutations, with bad events
   specified by partial permutation values and the shared-domain/range
   dependency graph; see Harris–Srinivasan, *A constructive algorithm for
   the Lovász Local Lemma on permutations*, arXiv:1612.02663, Section 1.2,
   local source `/corpus/src/1612.02663/lllperm-journal3-arxiv.tex:53-75`.
   We use the standard lower bound `P(no bad events)>=product(1-x_B)` as
   well as its criterion.
2. Matroid union, including Nash–Williams' forest-partition criterion; the
   precise general union criterion is stated at
   `/corpus/src/1302.3811/1302.3811.tex:47-55`.
3. The Alspach–Godsil theorem that a Cartesian product of finitely many
   cycles has a Hamilton decomposition, stated at
   `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
   In particular `Q_{2s}=C_4^square s` has a Hamilton decomposition.
4. The van der Waerden permanent theorem: an `n` by `n` doubly stochastic
   matrix has permanent at least `n!/n^n`.  An application to regular
   bipartite perfect matchings is stated in
   `/corpus/src/1006.1268/1006.1268.tex:315-326`.
5. Pyber's linear *cover* theorem, stated for example at
   `/corpus/src/1310.0632/1310.0632.tex:19-22`; it is not a partition
   theorem.

The finite companion `Submission/TwoFactor184Verify.py` explicitly checks
edge sets and degrees, and `Submission/TwoFactor184.lean` kernel-checks a
21-vertex affine example and the `K_5` obstruction.  The probabilistic and
all-prime theorems are mathematical arguments below, **not** Lean theorems
and not consequences of checking a few instances.  None of these files
imports or changes the conjectural proof in `Spec.lean`.

## 1. What loop regularization actually gives

Let `G` be even with `Delta=2k`.  At vertex `v`, add exactly
`k-d_G(v)/2` labelled loops, counting each loop twice in the degree.  The
result is a `2k`-regular multigraph.  Orient an Euler tour of each of its
components; loops become arcs `v->v`.  Every vertex has `k` incoming and
`k` outgoing arcs.  Put an arc `u->v` as an edge between `u_L` and `v_R` in
a `k`-regular bipartite multigraph, and split this graph into `k` perfect
matchings using Hall's theorem.  Each matching gives indegree and outdegree
one at every vertex.  Remove the labelled loops.

A nonloop matching component is an ordinary simple cycle: directed
2-cycles would require two opposite copies of the same underlying edge,
which a simple `G` does not have.  This proves that `nu(G)` is well-defined.
Conversely every coloring in the definition can be completed by a loop at
each vertex absent from a color.  Thus minimizing over factorizations of the
particular loop-regularization really is the minimization defining `nu`.

For any graph, the odd-degree vertices in each component have even
cardinality.  Select the usual parity-correcting edges in a spanning
forest and delete them.  There are at most `n-c(G)` such edges, and the
remaining graph is even.  Consequently a universal `nu(G)<=Cn` for even
`G` would give an `O(n)` cycle/singleton partition for every graph.  In an
even graph, the singleton edges of *any* partition form an even graph, so
they can be replaced by a cycle partition without increasing the number of
pieces.  This is useful for the lower bounds below.

### A universal permanent-moment bound for the actual factorization

**Theorem.** Let `G` be an even simple graph on `n>=3` vertices with
`Delta(G)=2k>0`.  Then

\[
 \boxed{\nu(G)\le
 \min\!\left\{\frac{|E(G)|}{3},\,
 \frac{nk}{\log n}\log\!\left(\frac{4en}{k}\right)\right\}
 \le \frac{\log(8e)}{2}\frac{n^2}{\log n}.}                 \tag{P1}
\]

All logarithms are natural.  Thus `nu=O(n²/log n)` universally, but this is
not the desired linear bound.  The proof explicitly permits arbitrarily
many labelled regularizing loops.

**Proof.** Use the balanced orientation and `k`-regular bipartite
multigraph above.  After choosing and deleting any `k-j` perfect matchings,
the residual adjacency matrix `A` has every row and column sum equal to
`j`; each diagonal entry is at most `j`, and each off-diagonal entry is
0 or 1 because `G` is simple.  Opposite arcs between distinct vertices
cannot both occur.  The permanent counts labelled perfect matchings and the
van der Waerden theorem gives

\[
                 \operatorname{per}(A)\ge n!\,(j/n)^n.      \tag{P2}
\]

For a permutation `sigma`, write `f(sigma)` for its fixed points and
`c_*(sigma)` for its cycles of length at least two.  A matching inducing
`sigma` has at most `j^{f(sigma)}` choices of labelled loops; all its other
edges, if present, are unique.  Its nonloop components are exactly the
`c_*(sigma)` cycles (and 2-cycles are in fact impossible).  Taking the
`n`th exponential moment over all permutations and using the permutation
cycle index,

\[
 \begin{aligned}
 \sum_{\sigma\in S_n}j^{f(\sigma)}n^{c_*(\sigma)}
 &=n!\,[x^n]\exp\!\left(jx+n\sum_{\ell\ge2}{x^\ell\over\ell}\right)\\
 &=n!\,[x^n]e^{(j-n)x}(1-x)^{-n}
 \le n!\,4^n.                                               \tag{P3}
 \end{aligned}
\]

For the last inequality, the first generating function has nonnegative
coefficients; evaluating it at `x=1/2` is at most `2^n` because `j<=n`,
and coefficient extraction costs another factor `2^n`.  Hence a uniformly
random labelled perfect matching has

\[
       \mathbb E\,n^{c_*}\le (4n/j)^n.                      \tag{P4}
\]

Some matching therefore has at most `n log(4n/j)/log n` nonloop cycles.
Choose such a matching, delete it, and repeat for `j=k,k-1,...,1`.
Equations (P2)-(P4) remain valid at every step, since deleting a perfect
matching decreases all row and column sums by one and cannot create a new
off-diagonal multiplicity.  The chosen matchings give an actual
factorization and

\[
 \nu(G)\le\frac{n}{\log n}\sum_{j=1}^k\log\frac{4n}{j}
 \le\frac{nk}{\log n}\log\frac{4en}{k},                    \tag{P5}
\]

using `k! >= (k/e)^k`.  Independently, any factorization has at most
`|E|/3` cycles.  As `k<= (n-1)/2` and
`x log(4e/x)` increases on `(0,1/2]`, the uniform last bound in (P1)
follows.  For `k=0` there is nothing to prove.  This proves the theorem.
The counting estimate by itself leaves roughly `n/log n` components per
factor when `k=Theta(n)`; controlling that cost across `Theta(n)` factors
is the missing step, and we do not infer an `O(n)` result. ∎

## 2. A sharp short-recolor lemma and an affine global escape

### A general lemma for at most five recolored edges

Suppose two edge colorings of a finite **simple** graph have the same
number of edges of each color at every vertex.  If they differ on between
one and five edges, then the changed set is a 4-cycle alternating between
two colors, and the second coloring is the two-color swap on that cycle.

Indeed let `D` be the changed-edge set.  For a color `i`, consider the
symmetric difference `D_i` of its old and new edge sets.  At every vertex,
the number of old `i`-edges in `D_i` equals the number of new `i`-edges;
thus `D_i` has no degree-one vertex and has an even number of edges.  If
nonempty and `|D|<=5`, the simple graph `D_i` must be a 4-cycle, with old
and new `i`-edges alternating.  Every edge of `D` belongs to some `D_i`, so
it lies on a 4-cycle in `D`.  Two distinct 4-cycles in a simple graph have
at most two common edges, hence their union has at least six edges.
Therefore `D` is one 4-cycle.  At each of its vertices the two old colors
must be distinct and must swap; propagating around the cycle gives exactly
two alternating colors.  This also applies to two factorizations of a
`2k`-regular graph: since there are `k` colors of degree at most two, every
color has degree exactly two at every vertex.

### A global alternating merge, and a logarithmic-size theorem for triangle factors

Let `R,B` be edge-disjoint 2-regular-on-support factors.  Suppose a simple
alternating cycle has length `2s`, and its `s` red edges lie in `s` distinct
red components while its `s` blue edges lie in `s` distinct blue
components.  Switching its colors merges the `s` old red components into
one and independently merges the `s` old blue components into one: deleting
one edge from each old component leaves `s` vertex-disjoint paths, and the
new opposite-color edges join these paths cyclically.  The total component
count therefore decreases by exactly `2(s-1)`.  An optimum cannot contain
such a cycle.

This gives a general positive result for **any pair of spanning triangle
factors**, not just the affine examples.  Suppose the factors each contain
`m` triangles on the same `3m` vertices.  Their triangle-intersection
graph is a simple cubic bipartite graph on `2m` nodes: it is cubic because
each graph vertex lies in one triangle of each factor, and simple because
two edge-disjoint triangles cannot share two vertices.  Any incidence
cycle of length `2s` gives a simple alternating graph cycle of length
`2s`: consecutive intersection vertices lie in a common triangle, hence
are adjacent; all its red and blue edges come from distinct original
triangles.  The preceding merge decreases the component count by `2s-2`.

The cubic bipartite Moore bound gives girth at most
`2 floor(log_2(m+1))`: if its girth is `2s`, breadth-first trees of depth
`s-1` rooted at the two ends of an edge are disjoint and contain at least
`2(2^s-1)` vertices.  Thus a two-factor triangle system always admits a
strictly improving switch recoloring at most

\[
                   2\lfloor\log_2(m+1)\rfloor              \tag{0}
\]

edges.  High girth can rule out every **fixed** switch size, as in Section
3, but cannot freeze a pair of triangle factors against all logarithmic
switches.  After switching, some components cease to be triangles; no
iteration or `O(n)` bound for an arbitrary multi-factor system follows from
this lemma.

### Triangle factors

Let `p>=7` be prime and `A subset F_p` have `t>=2` elements.  Make three
parts `(0,F_p)`, `(1,F_p)`, `(2,F_p)`.  For `a in A`, `x in F_p`, put

\[
 T_{x,a}=\bigl((0,x),(1,x+a),(2,x+3a)\bigr).             \tag{1}
\]

For fixed `a`, these `p` triangles are vertex-disjoint and spanning.
Different slopes share no edge: their offsets on the three part pairs are
respectively `a`, `2a`, and `3a`, all injective in `a`.  Their union `G`
is therefore simple and `2t`-regular, with `3pt` edges.  The displayed
factorization has `pt` triangle components.

For two distinct slopes `a,b`, let `d=a-b`.  A red triangle `T_{x,a}`
and a blue triangle `T_{y,b}` meet exactly when

\[
                 y-x\in\{0,d,3d\}.                         \tag{2}
\]

The six ordered nonzero differences of this three-element set are
`+/-d,+/-2d,+/-3d`, all distinct in `F_p`.  Thus the bipartite incidence
graph of red and blue triangles has no `K_{2,2}`.  An alternating 4-cycle
would use two disjoint edges from each color, necessarily in two different
triangles of each factor, and would give such a `K_{2,2}`.  By the lemma,
**no different 2-factorization can be obtained by recoloring at most five
edges**.  This assertion permits any number of factor colors, not merely a
preselected pair.

### Whole-layer exchange and true optimum

Choose a derangement `pi` of `A`, for example a cyclic shift of its ordered
list.  In new factor `a`, retain its `(0,1)` and `(1,2)` matchings, but take
the `(2,0)` matching originally belonging to `pi(a)`.  All original edges
are still used once.  Starting at `(0,x)` and traversing the three layers
now sends

\[
                x\longmapsto x+3(a-\pi(a)).                  \tag{3}
\]

This nonzero translation generates `F_p`, so every new factor is a single
Hamilton cycle.  Thus

\[
            \boxed{\tau(G)=\nu(G)=t}.                        \tag{4}
\]

For the lower bound, `G` has `3pt` edges and any cycle or singleton has at
most `3p` edges; it even works for covers with overlapping pieces.  In
particular `A=F_p` gives `G=K_{p,p,p}`, `p²` original triangles, and true
optimum `p`.

For two slopes, exchanging the two entire `(2,0)` matchings is itself one
alternating cycle of length `2p` and replaces `2p` triangles by two
Hamilton cycles.  For general `A`, the simultaneous permutation in (3)
recolors exactly `pt` edges.  If a final factorization has `c` components,
every old triangle with no recolored edge remains an entire component,
because its color already has degree two at all three of its vertices.
Since the triangles are edge-disjoint, at least `pt-c` edges must change,
even after choosing the best global permutation of the final color names.
Thus escaping to `c=t` is genuinely global.

The five-edge threshold is sharp for this family.  For `p=7`, `A={0,1}`,
the six vertices

```text
(0,0), (1,1), (2,1), (0,5), (1,5), (2,0)
```

form an alternating cycle with edge colors `1,0,1,0,1,0`.  Switching it
changes 14 original triangles into ten cycles, five in each factor.  The
finite verifier checks this actual switch.  It also checks affine systems
with triangle-incidence girth 10 at `p=61,t=4` and `p=401,t=6`, and girth
12 at `p=7,t=2`.  These are finite illustrations, not the all-orders proof
of the next section.

## 3. All bounded exchange sizes, yet a sublinear true optimum

Fix `L>=2`.  The following result rules out a bounded-recolor local-search
proof, even when the true factorization optimum is much smaller than `n`.

**Theorem.** For arbitrarily large `N` there is a connected simple regular
graph on `N` vertices with a factorization into triangles such that:

1. recoloring at most `L` graph edges while preserving all factor degrees
   cannot change the coloring;
2. the original number of triangles is at least
   `c_L N^(1+1/L)/(log N)^(1/L)`; but
3. another factorization has at most `C_L' N/log N` cycle components.

Also, no replacement of at most `L` original triangles by no more
cycle/singleton pieces changes their partition.  Constants depend only on
`L`.  A stronger parameterized assertion follows from the proof.

### Random triangle factors and high Berge girth

Let `m` tend to infinity and let `t=t(m)` be even with

\[
 t\to\infty,\qquad t^L=o(m),\qquad \log m=o(t^{L-1}).        \tag{5}
\]

Take three vertex parts `A,B,C`, each indexed by `[m]`.  Independently
choose uniform permutations `f_i,g_i` for `i=1,...,t`.  Factor `i` consists
of the `m` triangles

\[
             (A_x,B_{f_i(x)},C_{g_i(x)})\qquad(x\in[m]).      \tag{6}
\]

View these as colored hyperedges in a 3-uniform hypergraph.  We forbid
Berge cycles of lengths `2,...,L`: a length-`j` Berge cycle has distinct
hyperedges `H_1,...,H_j` and distinct vertices `v_1,...,v_j`, with
`v_{h-1},v_h in H_h` cyclically.  The length-two condition forbids two
triangles sharing two vertices, hence on the good event their graph edges
are all distinct.  The graph is then simple and `2t`-regular, and (6) is a
factorization into `mt` triangles.

We give the local-lemma count, including the probability needed to combine
the girth and the alternative-factorization events.  Describe an ordered
Berge `j`-cycle by choosing its `j` intersection vertices, the third vertex
of each triangle, and the `j` colors.  The two intersection vertices of
each triangle must lie in different parts, which fixes the third vertex's
part.  There are at most

\[
                     3^j m^{2j}t^j                           \tag{7}
\]

descriptions.  Discard impossible atomic events and deduplicate identical
ones.  For a feasible event using `k_i` distinct triangles of color `i`,
its probability is exactly

\[
   \prod_i (m)_{k_i}^{-2}\le (2/m)^{2j} \quad(m\ge2L),       \tag{8}
\]

where `(m)_s=m(m-1)...(m-s+1)`.  Indeed the specified `x`, `y`, and `z`
coordinates must each be distinct within a color.  Thus the total
probability mass of all `j`-events is at most `12^j t^j`.

For a fixed domain or range **slice** of one of the `f_i` or `g_i`, an
incident `j`-event has at least one of its `j` triangles with prescribed
color and prescribed sheet coordinate.  Fixing the triangle costs a
factor `j`, its color costs `t`, and its coordinate costs `m`; (7)-(8)
therefore bound the total probability mass of such events by

\[
                    j\,12^j t^{j-1}/m.                       \tag{9}
\]

An event has at most `2L` atomic permutation constraints, hence at most
`4L` domain/range slices.  Connect two events if they share such a slice.
Its total neighbor probability is

\[
  O_L(t^{L-1}/m)=o(1).                                       \tag{10}
\]

The permutation lopsided local lemma allows this dependency graph.  Put
`x_E=2 P(E)`.  For large `m`, (10) gives the local-lemma criterion and
`x_E<=1/2`, and the standard avoidance bound gives

\[
 P(\text{no forbidden Berge cycle})
 \ge\prod_E(1-x_E)
 \ge \exp\!\left(-4\sum_{j=2}^L12^j t^j\right)
 \ge e^{-C_L t^L},                                           \tag{11}
\]

where one may take `C_L=4 sum_{j=2}^L 12^j`.

### Why every `L`-edge recoloring is frozen

On the good event, the triangle–vertex incidence graph of any subfamily of
at most `L` triangles is a forest: an incidence cycle using `j` triangle
nodes would be a forbidden Berge `j`-cycle.  In such a forest, a triangle
node at maximum distance from a root has at least two vertices private to
that subfamily.  Every edge of this triangle meets a private vertex.

Suppose at most `L` edges changed color and select their original
triangles.  At a private vertex of the selected deepest triangle, every
changed incident edge originally had that triangle's color; no incoming
changed edge of another original color is available to preserve the
color's degree.  Hence none of its edges can change, a contradiction.  This
works for any number of colors and any simultaneous recoloring, not merely
one alternating circuit.

The same incidence-forest property says that the only simple cycles in the
union of at most `L` selected triangles are the selected triangles
themselves: it is a tree of triangle blocks.  Partitioning that union into
no more pieces therefore leaves each triangle intact.  This is a statement
about replacing the selected pieces' exact edge union; it does not forbid a
switch that also changes other original triangles.

### Pairwise matching-layer exchange and the probability comparison

Pair the `t` colors.  In each pair `i,j`, retain each factor's `A-B` and
`B-C` matchings and exchange their entire `C-A` matchings.  The component
counts of the two new factors are both `c(g_j^{-1}g_i)`, the number of
cycles of the relative permutation.  For disjoint pairs these relative
permutations are independent uniform elements of `S_m`.  If `Z` denotes the
total number of resulting components, then the elementary cycle-index
identity gives

\[
  \mathbb E\,2^{Z/2}=(m+1)^{t/2},\qquad
  \mathbb E\,2^{c(\sigma)}=m+1.                              \tag{12}
\]

The identity follows by inserting element `m` into a permutation: the cycle
polynomial is `z(z+1)...(z+m-1)`.  Markov's inequality gives, for any fixed
`B`,

\[
 P(Z>B t^L)\le
 \exp\left({t\over2}\log(m+1)-{B\log2\over2}t^L\right).       \tag{13}
\]

The last condition in (5) makes the first term `o(t^L)`.  Choose `B=B_L`
so large that the right side is strictly less than the lower bound (11).
Thus there is a choice with both high Berge girth and `Z<=B_L t^L`.  On
this choice the exchanged matchings are an actual factorization of the
simple graph, proving `nu<=B_L t^L`.

For the displayed theorem choose

\[
 t=2\left\lfloor \frac12(m/\log m)^{1/L}\right\rfloor.       \tag{14}
\]

Then `mt=Theta_L(m^(1+1/L)/(log m)^(1/L))` and
`Z=O_L(m/log m)`.  To ensure connectedness, let `H_s` range over the graph's
components, with `n_s=|V(H_s)|` and `Z_s` exchanged-factor cycles.  Choose
one minimizing `Z_s/n_s`.  Every original and exchanged color is a
spanning 2-factor on each component, so `Z_s>=t`; moreover

\[
 {Z_s\over n_s}\le {Z\over3m},\qquad
 n_s\ge {3mt\over B_L t^L}\longrightarrow\infty.              \tag{15}
\]

The chosen component retains all girth and rigidity properties and has
exactly `t n_s/3` original triangles.  Since `n_s<=3m`, (14)-(15) give the
three stated bounds in terms of `N=n_s`.  This also proves the more general
parameterized version under (5), with original count `Nt/3` and exchanged
factorization cost at most `B_L t^L N/(3m)`.  None of these graphs is a
candidate with a superlinear *minimum*.

## 4. Why the old binary layer obstruction is not a counterexample

`GlobalExchange184Research.md`, Section 5, gives a more general cyclic
layer exchange: sorting `t` offsets around `Z_m` and sending each factor to
its successor in one layer produces at most `m` cycles, even for composite
`m`.  It also gives the exact binary obstruction.  Take
`K=F_2^{2r}`, `m=4^r`, and the linear map `L(u,v)=(v,u+v)` on each coordinate
pair.  Binary layer offsets `(a,La,(I+L)a)` give `m` triangle factors of
`K_{m,m,m}`.  Even allowing arbitrary independent permutations of **all
three original translation-matching sets**, the monodromy has order at most
2, so there are at least `m²/2` resulting components.  But the same note
constructs `m` Hamilton factors by first **refactoring inside the binary
matchings** into cyclic matchings.  Thus the quadratic obstruction is to a
fixed-support whole-matching rule, not to `nu` or `tau`.

The same note's optimal fractional support examples have `Omega(n²)`
discrepancy for every signed-integer or binary combination of their
prescribed Hamilton columns, but admit different optimal integral Hamilton
factors.  Neither fixed-support LP rounding nor relabeling indivisible
matchings is a valid universal replacement for arbitrary global
refactorization.

## 5. Exact regular family with forced large local load

Let `p>=5` be prime, `r=p-1`, and `k=r/2`.  On
`{infinity} union F_p`, define the Walecki matchings

\[
 M_i=\{\infty i\}\cup\{\{i+x,i-x\}:1\le x\le(p-1)/2\}.
\]

They partition `K_{p+1}`.  For `a=1,...,k`, `M_a union M_{-a}` is a
Hamilton cycle: two consecutive matching reflections translate by `4a`,
which generates `F_p`.  These `k` cycles partition `K_{p+1}-M_0`.
Shorten the cycle for `a=1` through `infinity` by replacing its two edges
at `infinity` by `{1,-1}`.  The new edge lies in the unused `M_0`.  The
resulting lobe has one distinguished hub of degree `r-2`, all other
vertices of degree `r`, one `p`-cycle omitting the hub, and `k-1` Hamilton
cycles partitioning its edges.

Take `r` disjoint lobes, pair their hubs, add a central vertex `o`, and for
each pair add the triangle formed by `o` and the two hubs.  The resulting
connected simple graph is `r`-regular on

\[
 n=1+r(p+1)=p^2.                                             \tag{16}
\]

Each lobe meets the rest only at its hub; hence every simple cycle is
entirely in one lobe or is one of the `k` central triangles.  At a nonhub
vertex of each lobe, degree `r` forces at least `k` lobe cycles.  The `k`
central triangles are also forced.  Conversely the lobe partitions attain
this lower bound and can be colored into `k` 2-factors: for each pair of
lobes, put their hub-omitting cycles in the same color as their central
triangle, and put the remaining lobe Hamilton cycles in the other colors.
Thus

\[
 \boxed{\tau=\nu=k(r+1)=p(p-1)/2}.                            \tag{17}
\]

In every factorization, every cycle containing `o` is one of the `k`
triangles, so the reciprocal-length load is

\[
  \sum_{C\ni o}1/|C|=k/3=(p-1)/6\longrightarrow\infty.        \tag{18}
\]

All vertices of a central triangle have ambient degree `r`, making its
reciprocal-degree weight `sum_{v in C}1/d(v)=3/r -> 0`.  Hence neither a
uniform pointwise reciprocal-length bound nor an argument charging each
cycle a fixed positive amount of reciprocal degree can work.  The *total*
load is still linear by (17), and the construction has cut vertices; it
does not rule out an averaged potential or a high-connectivity theorem.

## 6. Graphic-matroid potential, and what it fails to complete

For a loop-deleted factor `F`, let `r(F)` be its graphic-matroid rank,
computed with isolated vertices included.  Its nontrivial components are
cycles, so

\[
 r(F)=|E(F)|-\#\{\text{cycle components of }F\}.              \tag{19}
\]

Consequently

\[
 \nu(G)=|E(G)|-\max_{\text{factorizations}}\sum_{i=1}^k r(F_i).\tag{20}
\]

Let `r_k(E)` be the rank in the union of `k` graphic matroids.  Removing
one edge from every cycle of any factorization gives `k` forests, so
`|E|-r_k(E)<=nu(G)`.  However, for every even simple graph of maximum
degree `2k`,

\[
                 |E|-r_k(E)\le n-c(G).                        \tag{21}
\]

For a vertex set of size `s`,
`e(U)<=min(binomial(s,2),ks)<=(k+1)(s-1)`.  Nash–Williams therefore
partitions all edges into `k+1` forests.  Drop any one of them; it has at
most `n-c(G)` edges, and the remaining `k` forests witness (21).  This
relaxation cannot prove a superlinear lower bound on `nu`.

It is also unsafe to optimize the forest relaxation first and assume it can
be completed.  In `K_5`, take the two edge-disjoint spanning paths

```text
red:  0-1-2-3-4
blue: 1-3-0-4-2
```

The leftover edges are `02` and `14`.  The two paths use eight edges, the
maximum possible in two forests on five vertices, but neither leftover edge
can be added to either color without creating degree three.  Nevertheless
`K_5` has the two Hamilton factors `0-1-2-3-4-0` and `0-2-4-1-3-0`.
Optimal forest *selection* therefore need not extend without changing its
support.  In a fixed Euler orientation, a subset intended to belong to a
factor must satisfy both bipartite matching partition constraints; adding
its graphic-independence constraint is a third matroid, and it still needs
to extend to a perfect matching.  Ordinary two-matroid intersection alone
does not supply this completion.

A related lower-bound obstruction uses vertex weights.  Suppose `w_v>=0`
and `sum_{v in C} w_v<=1` for every cycle of an even graph.  Every
nonisolated vertex lies on a cycle, so its weight is at most 1.  Set
`y_uv=(w_u+w_v)/2`.  Every singleton and every cycle has total `y`-weight
at most 1.  Applying Pyber's cycle/singleton *cover* componentwise yields

\[
  \sum_v d(v)w_v/2=\sum_e y_e\le n-c(G).                     \tag{22}
\]

This additive certificate cannot establish a superlinear lower bound on
`tau` or `nu`.  It says nothing about more general edge weights, constraints
depending on colors, or a successful upper-bound potential.

## 7. A genuine uniform factorization theorem for elementary-abelian Cayley graphs

Let `G=Cay(F_2^d,S)` with distinct nonzero generators and even
`m=|S|`.  Then `G` is `m`-regular and has exactly `m/2` factors.  The
following upgrade of `Amplification184Research.md`, Lemma 5A, is rigorous:

\[
 \boxed{\nu(G)\le 3n/2,\quad
        \nu(G)\le n\text{ if }G\text{ is bipartite}.}         \tag{23}
\]

The reason is that the proof of that lemma partitions `S` into independent
even groups of sizes `h_j`.  A group of size `h` produces `n/2^h` copies of
`Q_h`, each with `h/2` Hamilton cycles.  Assign cycle number `a` in every
coset to one color.  These are `h/2` spanning 2-factors and contribute
exactly `n h/2^{h+1}` components.  The group's factor counts sum to
`m/2`; no extra colors are used.  The lemma's arithmetic bounds the sum of
these actual component counts by (23).  Its bipartite hypothesis is
equivalent to the existence of a linear functional equal to 1 on `S`.

For completeness, here is a shorter self-contained argument with the
weaker absolute constant `9/4`.  For even `m>=4`, take the largest even
`h` with `2^h<=m` and write `m=q h+r`, `0<=r<h`.  Both `h` and `r` are
even.  Since

\[
 q(h-1)\ge \left\lfloor 2^h/h\right\rfloor(h-1)
          \ge 2^{h-1}-1,                                     \tag{24}
\]

matroid union partitions `S` into independent groups of sizes
`h,...,h,r`, omitting an empty remainder.  To verify its criterion, a
rank-`s` subset has at most `2^s-1` elements.  If `s<h`, the truncated
matroid ranks supply at least `q s`, and `(2^s-1)/s` is increasing; if
`s>=h`, they supply the total capacity `m`.  Each group is independent and
all capacities are full.  The `h`-groups cost

\[
 n(m-r)/2^{h+1}<2n,                                          \tag{25}
\]

because maximality gives `m<2^{h+2}`.  A nonempty even remainder costs at
most `n/4`.  For `m=2`, one uses the disjoint `Q_2` cosets directly; `m=0`
is trivial.  This proves `nu<9n/4` without using the sharper threshold
calculation in the prior note.

Likewise, if `p` is odd and `G` is any simple Cayley graph on `F_p^d`,
choose one representative from each antipodal generator pair.  Theorem 5C
of `Amplification184Research.md` partitions those representatives into
independent groups and bounds the sum of `n h/p^h` by `n`.  For a group of
size `h`, its cosets are products `C_p^square h`; group the `h` Hamilton
cycles by index across cosets.  This gives exactly `h` spanning factors,
one per antipodal pair, and proves

\[
                   \boxed{\nu(G)\le n}.                       \tag{26}
\]

Equations (23) and (26) are restricted-class theorems with uniform
constants in the dimension and prime.  They require the cited product of
cycles theorem and matroid union; they do not assume that arbitrary
Hamilton-decomposable graphs have Hamilton-decomposable Cartesian products.
They show, in particular, that a failed binary matching-layer scheme can
still be overcome by globally regrouping generator directions.

## 8. Finite checks and the remaining target

Run

```text
python3 Submission/TwoFactor184Verify.py
lake env lean Submission/TwoFactor184.lean
sha256sum Submission/Spec.lean
```

The Python script checks all 1,100 even graphs through six vertices plus
160 deterministic examples for loop regularization; 1,936 exact residual
loop-matrix permanent/moment states; affine examples through `p=101`; the
six-edge switch and two larger-girth finite instances; 40
cubic-incidence merge switches and their Moore bounds; all possible
degree-preserving recolor signatures on changed supports of at most five
edges; the permutation moment through `m=8`; the `K_5`
obstruction; five exact regular flowers; 124 binary and 94 odd-prime
explicit group/coset factorizations.  It checks actual edge partitions and
factor degrees.  The Lean file checks the 49 triangles, seven Hamilton
factors, the 147 tripartite edges, all translated two-color incidence
rectangles, the seven-piece lower bound, the six-edge switch and its ten
simple output cycles, and the `K_5` extension failure.
Its printed axioms are only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`; it contains no `sorry` or new axiom.

What remains is precisely the hard global step: either prove that every
loop-regularized even graph admits `O(n)` total factor components, or give
a family whose **minimum over all** such factorizations divided by `n`
tends to infinity.  Neither arbitrary relabeling, bounded-size switching,
a fixed forest packing, pointwise vertex charging, nor fixed LP support
provides that step here.  A counterexample for `nu` alone would still leave
the Erdős–Gallai partition problem open.
