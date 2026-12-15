# Overlapping dense blocks, Pósa, and a regular two-hub obstruction

## Status and main conclusions

Let `tau(G)` be the minimum number of **edge-disjoint simple cycles and
singleton edges** partitioning a finite simple graph.  **The unrestricted
Erdős–Gallai `tau(G)=O(|V(G)|)` problem is not proved or disproved here.**
In particular, none of the counterexamples below has superlinear optimum;
in fact the main counterexample has a cycle-only partition with fewer than
`n` cycles.  `Submission/Spec.lean` was not edited.

There are, however, actual non-circular theorems and actual counterexamples
to specific overlap/clearing assertions.

1. **Overlap-profile tensorization.** For an arbitrary partial linear
   space, a fixed subquadratic bound on a simple block-incidence profile and
   fixed local sparsity *inside each block* imply a fixed global CFS sparsity
   bound.  Thus the union has `O(n)` pieces, even when the sum of the block
   supports is much larger than `n`.  The theorem applies both to
   high-Berge-girth systems and to coordinate-line systems, despite the
   latter's many Berge 4-cycles.  It is hereditary under edge deletion.
2. **Hereditary mixed-cycle theorem.** In every actual edge subgraph of a
   `k`-uniform, Berge-triangle-free partial linear space of maximum point
   multiplicity `r`, average degree `D >= 4(k-1)` forces a mixed cycle of
   length at least `D²/(40r)`.  Consequently at most
   `20rn/(k-1)` mixed cycles reduce the average degree below `4(k-1)`.
   More generally, bounded outside-block codegree `mu` allows mixed
   triangles, replacing `r` by `r+mu` in both bounds.  This pays for
   **all high-degree scales together**, not `n` per scale.  If
   `r+mu=O(k)`, the high-scale cost is `O(n)`.  The surviving `O(nk)`
   edges are not automatically cheap; see item 4.
3. **Regular two-hub counterexample.** For arbitrarily large odd `k` there
   is a 2-connected graph on `N` vertices whose edges are partitioned into
   `K_k` blocks, every point belongs to exactly `r=k-1` blocks, and the
   system has no Berge triangle.  Its block-overlap profile is uniformly
   subquadratic, its point degree is `(k-1)²`, and its block-intersection
   graph is `k(r-1)`-regular.  Nevertheless its circumference is `o(N)`,
   no global reservoir can edge-disjointly route even a specified load-one
   matching of `Theta(N)` demands, and it fails the fixed-parameter
   Pósa/high-cover/sparse local alternative of `DenseCore184Research.md` at the initial
   graph.  Nonetheless it has fewer than `N` cycles in an explicit
   cycle-only partition.  This refutes a precise natural **structural
   alternative**, not Erdős–Gallai.
4. **A low-scale survivor after linear long-cycle clearing.** From a full
   Hamming graph, fewer than `n/2` edge-disjoint mixed cycles, each longer
   than the current average degree, can leave a regular graph of average
   degree below `k` which is itself a disjoint union of smaller Hamming
   graphs.  It has fewer than `n/2` cycles in a partition, but for every
   fixed choice of parameters it defeats any high-cover/locally-sparse
   edge partition with `O(n)` total support and `O(n)` exceptional edges.
   Thus the high-scale theorem does not magically give a static
   dense/sparse final stage.  This is a counterexample to a guarantee about
   **all such clearing outcomes**; a better clearing of the original
   Hamming graph does exist.
5. **Two parallel clique classes need not be a product.** For every odd
   `k>=3`, two parallel classes of `K_k` blocks can form a 2-connected
   shadow with no Hamilton cycle, despite being regular and resolvable.
   A simple two-hub parity obstruction proves this.  It is nevertheless
   partitionable into fewer than `n` cycles.  Therefore the product-of-two-
   cycles switch cannot just be applied to arbitrary pairs of classes.
6. **A bounded-adhesion synthesis, strictly sufficient.** A tree of
   actual edge-disjoint high-cover, sparse-fiber, controlled Hamming-product,
   or finite-cover cells has an `O(n)` partition with an explicit constant,
   provided the bags have bounded adhesion and a fresh-point condition.
   This handles the two-hub example cell by cell and the expanding covers
   below in a single cell.  For every fixed choice of its parameters, even
   the easy graphs `K_k square K_{2k}` eventually fail its hypotheses; so
   it is not a disguised equivalent of the unrestricted conjecture.
7. **A universal block-cut dichotomy and a genuine cover theorem.** Every
   regular uniform clique system whose block-intersection graph has
   normalized edge expansion `phi` has a mixed cycle of length at least
   `phi n/24`; otherwise there is a correspondingly sparse block cut.  This
   extends to residuals only while each block stays cut-dense.  Separately,
   *every* cover of an odd `K_v` has a cycle-only partition of size `<n/2`,
   for arbitrary matchings between its fibers; even `v` gives `<n` pieces.
8. **Expansion is not a global reservoir.** There are `k`-uniform,
   `k`-regular clique systems with both point and block graphs uniformly
   expanding, `Theta(n)`-length mixed cycles, and a `<n/2` cycle partition,
   but a matching of `n/2` distinct-terminal demands of which only `o(n)`
   can be routed edge-disjointly, even using the entire shadow.  They also
   defeat every fixed-parameter static high-cover/sparse partition with
   linear total support.  A projective-plane cover and the established
   bipartite Ramanujan 2-lift theorem produce the family; the cycle
   partition itself is the elementary cover theorem above.

All proofs are mathematical proofs, not Lean formalizations.  The established
inputs and the remaining gap are made explicit below.  In particular, no
condition involving the unknown optimum `tau` is presented as a structural
lemma.

## 1. Conventions and established inputs

A *partial linear space* is a finite point set `V` with a family `B` of
blocks of size at least two, any two distinct blocks meeting in at most one
point.  Its **shadow** is the simple graph obtained by making each block a
clique.  Every shadow edge has a unique block owner.  A *Berge triangle* is
three distinct blocks with three distinct successive intersection points;
Berge 4-cycles are defined similarly.  For linear systems, absence of a
Berge triangle is equivalent to every triangle of the shadow lying in one
block.

We use the following established results, none of which is the universal
Erdős–Gallai assertion.

* **CFS local sparsity:** for fixed `0<eta<1` and `Gamma>=1`, if every
  `u`-point subgraph has at most `Gamma u^(2-eta)` edges, then
  `tau(G)<=B_{eta,Gamma}|V(G)|`.  This is Conlon–Fox–Sudakov (CFS),
  `/corpus/src/1310.0632/1310.0632.tex:212-234`.
* **Pósa:** if a graph with a cycle has circumference `c`, there is a
  nonempty `S` with `|S|<=ceil(c/3)` and `|N(S)|<=2|S|`; see CFS,
  `:53-59`, and `DenseCore184Research.md`, §1.
* **Linear-degree cover clearing:** for each fixed `alpha>0`, if an
  `h`-vertex graph has a vertex cover `A` and `d(a)>=alpha h` for every
  `a in A`, its partition number is at most `C_alpha h`.  This is Theorem A
  of `DenseCore184Research.md`, proved there using CFS; there is no degree
  hypothesis on the other vertices.  We do not use it for an arbitrary
  positive-density graph.
* Walecki's Hamilton decompositions: odd `K_k` is the disjoint union of
  `(k-1)/2` Hamilton cycles, while even `K_k` is the disjoint union of
  `(k-2)/2` Hamilton cycles and a perfect matching.  Also use the
  elementary two-torus switch: `C_k square C_k` is the disjoint union of
  two Hamilton cycles.  The latter follows by switching the opposite edge
  pairs in the squares `(i,i)`, `i=0,...,k-2`; the two resulting
  2-factors are connected.  See `DenseCore184Research.md`, §6, and the
  finite checker.
* Only for the expander counterexample in §8.3, the Marcus–Spielman–
  Srivastava theorem on bipartite Ramanujan 2-lifts
  (`/corpus/src/1304.4132/IF1.tex:155-181`).  The universal block-cut and
  cover theorems do not depend on this input.

All graphs in a partition below are **actual edge-disjoint subgraphs**.  In
particular, we never infer a partition of a subgraph just by restricting
cycles from a larger graph.  When a damaged cycle is used below, its
remaining edges are explicitly made singletons before any further repacking.

## 2. A universal overlap-profile theorem

For a block system `B` and `U subset V`, put

\[
 I_{\mathcal B}(U)=\sum_{B\in\mathcal B} (|B\cap U|-1)_+ .       \tag{2.1}
\]

This counts a spanning star on each nontrivial `B intersect U`, not all
clique edges.  The overlap profile condition with parameters `L,delta` is

\[
 I_{\mathcal B}(U)\le L|U|^{2-\delta}\quad\text{for all }U,       \tag{2.2}
\]

where `L>=1` and `0<delta<=1`.  Blocks may have unrelated sizes and a
point may belong to arbitrarily many of them.

**Theorem 2.1 — sparse fibers tensorize over a sparse overlap profile.**
Let `0<epsilon<1`, `gamma>=1`.  Suppose a graph `R` is edge-partitioned as
`R=dot-union_B R_B`, with `R_B` on `B`, and for all `T subset B`,

\[
 e_{R_B}(T)\le\gamma |T|^{2-\epsilon}.                           \tag{2.3}
\]

If (2.2) holds, then for all `U subset V`,

\[
 \boxed{e_R(U)\le 2\gamma L^\epsilon
                 |U|^{2-\epsilon\delta}.}                       \tag{2.4}
\]

Consequently `tau(R)<=B_{epsilon delta, 2 gamma L^epsilon}|V|`, with a
constant independent of the number, sizes, and overlaps of blocks.  The
same assertion holds after any vertex or edge deletions of `R`.

**Proof.** Put `u=|U|` and `t_B=|B intersect U|`; disregard `t_B<2`.
Linearity counts each pair of points at most once, so

\[
 \sum_B t_B(t_B-1)\le u(u-1),\qquad
 \sum_B t_B^2\le 2u^2,\qquad
 \sum_B t_B\le 2I_{\mathcal B}(U)\le2L u^{2-\delta}.             \tag{2.5}
\]

The second inequality uses `t²<=2t(t-1)` for `t>=2`, and the third uses
`t<=2(t-1)`.  Hölder, (2.3), and (2.5) give

\[
\begin{aligned}
 e_R(U)&\le\gamma\sum_B t_B^{2-\epsilon}\\
 &\le\gamma\bigl(\sum_B t_B^2\bigr)^{1-\epsilon}
             \bigl(\sum_B t_B\bigr)^\epsilon\\
 &\le2\gamma L^\epsilon u^{2-\epsilon\delta}.
\end{aligned}                                                       \tag{2.6}
\]

The case `u=0` is trivial.  CFS applies because `0<epsilon delta<1`.
Deleting edges preserves (2.3); restricting the blocks to any remaining
point set preserves (2.2) and linearity.  ∎

This is a genuine graph-density hypothesis with explicit constants, not an
assumed cycle partition.  It also exposes its limitation: a full `K_k` is
not `(epsilon,gamma)`-sparse for fixed parameters as `k` grows.  Condition
(2.2) alone does not make the dense fibers cheap.

### 2.1 High-girth partial linear spaces

If the incidence system has no Berge triangles or Berge 4-cycles, then

\[
 I_{\mathcal B}(U)\le |U|^{3/2}.                                  \tag{2.7}
\]

Indeed, in each `B intersect U` of size at least two select an arbitrary
star.  The resulting graph is simple and has exactly `I_B(U)` edges.  A
4-cycle cannot lie in one star.  If it uses two blocks, their intersection
would have to contain two points; if it uses three blocks, its repeated
block gives a Berge triangle; if it uses four, it gives a Berge 4-cycle.
Thus the star graph is `C_4`-free.  Counting common neighbors and using
Cauchy gives at most `u^(3/2)` edges on `u` points.

There is a useful stronger special case.  If every `R_B` is a forest, then
`R` itself is `C_4`-free, so the explicit CFS/Pósa codegree calculation in
`Counterfamily184Research.md`, §5.1, gives `tau(R)<=122n`, uniformly in
all block sizes and multiplicities.  To see why no mixed 4-cycle exists,
compress consecutive same-block edges in a putative cycle.  Its distinct
block runs give a non-backtracking closed walk in the point-block incidence
graph; this contains a Berge cycle of length at most four.  A one-block
cycle is excluded by the forest condition.

### 2.2 Hamming and product coordinate lines

Let `U` be any subset of a finite Cartesian product, and take all its
coordinate lines as blocks.  Then

\[
 I_{\mathcal B}(U)\le \tfrac12 |U|\log_2|U|\le |U|^{3/2}.       \tag{2.8}
\]

For completeness, take `X` uniform on `U` and let `s_i(X)` be the number
of points of `U` in its `i`-line.  The line contribution divided by `|U|`
is `E(1-1/s_i)`.  For integer `s=1` or `s>=2`,
`1-1/s <= (1/2) log_2 s`.  Moreover

\[
 \sum_i E\log_2 s_i=\sum_i H(X_i\mid X_{-i})\le H(X)=\log_2|U|,
\]

by the entropy chain rule.  This proves the first inequality in (2.8); the
second follows from `log_2 u<=2 sqrt(u)`.  It covers arbitrary subspaces
of a product as well as full products.  Hamming line systems have Berge
4-cycles, so this example is not a consequence of §2.1.

### 2.3 Block designs and arbitrary systems are different

In a `2-(v,k,1)` design every pair of points lies in one block; the shadow
is `K_v`.  For the affine triple system on `v=3^d` points,
`I_B(V)=v(v-1)/3`, so no fixed `L,delta>0` in (2.2) works as `v` grows.
This is an easy graph rather than a counterexample: Walecki and the parity/
edge-count lower bounds give

\[
 \tau(K_v)=\begin{cases}(v-1)/2,&v\text{ odd},\\
                         v-1,&v\text{ even}.\end{cases}          \tag{2.9}
\]

Thus dense-core clearing, rather than (2.2), handles this design.  More
generally, arbitrary partial linear spaces cannot automatically satisfy
(2.2): using only 2-blocks represents an arbitrary simple graph.  This is
not used as an alleged equivalence of our theorem to Erdős–Gallai.

## 3. Pósa gives mixed cycles that survive arbitrary edge deletions

### 3.1 Occupied blocks and the triangle-overlap parameter

Assume first that every block has size `k>=3` and every point is in exactly
`r>=2` blocks.  Put `d=r(k-1)` and `D=(r-1)(k-1)`.  For a block `B` and
`x,y in B`, let

\[
 \mu=\max_{B,\,x\ne y\in B}|(N(x)\cap N(y))\setminus B|.
\]

Since each `x in B` has exactly `D` neighbors outside `B`, `0<=mu<=D`.
The case `mu=0` is exactly absence of Berge triangles.

For any nonempty `S` with `|N(S)|<=q|S|`, let
`a=max_B |S intersect B|`.  Counting edges from `S` to `N(S)` gives

\[
 r(k-a)|S|\le e(S,N(S))\le ra|N(S)|,
 \qquad a\ge\left\lceil {k\over q+1}\right\rceil.              \tag{3.1}
\]

Choose `B` attaining `a`.  Every point in `S intersect B` contributes `D`
outside-`B` neighbors, and two such neighbor sets overlap in at most `mu`
points.  Cauchy's inequality therefore yields

\[
 |S\cup N(S)|\ge k+
 {aD^2\over D+\mu(a-1)}.                                         \tag{3.2}
\]

Here `B subset S union N(S)` because it is a full clique.  The right side
of (3.2) is nondecreasing in `a` because `mu<=D`.  With
`a_0=ceil(k/3)`, Pósa gives the concrete universal bound

\[
 \boxed{\operatorname{circ}(G)\ge
 k+{a_0D^2\over D+\mu(a_0-1)}-2.}                               \tag{3.3}
\]

For a block design, `mu=D=v-k`, and (3.3) gives `circ(G)>=v-2`, consistent
with `G=K_v`.  In the Berge-triangle-free case it strengthens to

\[
 \operatorname{circ}(G)\ge
 k+\lceil k/3\rceil(r-1)(k-1)-2\ge kd/6.                          \tag{3.4}
\]

In particular the longest cycle is mixed for large `k`.  This conclusion
is scale-sensitive: it is not a fixed fraction of the total graph order.

### 3.2 A hereditary version

**Theorem 3.1 — residual long cycles.** Let `B` be a `k`-uniform,
Berge-triangle-free partial linear space in which each point is in at most
`r` blocks.  Let `R` be **any edge subgraph** of its shadow, on any subset
of the points.  If `R` has minimum degree `h>=k-1` and a cycle, then

\[
 \operatorname{circ}(R)\ge {h(h-k+2)\over5r}.                    \tag{3.5}
\]

**Proof.** For `S` with `|N_R(S)|<=q|S|`, put
`a=max_B |S intersect B|`.  Each point of `S` has at most `r(a-1)` neighbors
in `S`; each point outside has at most `ra` neighbors in `S`.  Hence

\[
 h|S|-r(a-1)|S|\le qra|S|,
 \qquad a\ge{h/r+1\over q+1}.                                    \tag{3.6}
\]

For a block `B` attaining `a`, each selected point has at least
`h-k+1` neighbors outside `B`.  These outside neighbor sets are pairwise
disjoint: a common neighbor of two points of `B` would create a Berge
triangle.  Thus

\[
 |S\cup N_R(S)|\ge a(h-k+2).                                      \tag{3.7}
\]

Apply Pósa with `q=2`, and write `c=circ(R)>=3`.  Its set has
`|S union N(S)|<=c+2<=5c/3`.  Combining this with (3.6)–(3.7) proves
`c >= (h/r+1)(h-k+2)/5`, which implies (3.5).  No fullness, regularity, or
minimum degree of the original blocks is assumed in the residual.  ∎

**Corollary 3.2 — all high scales in one budget.** Start with any `n`-point
edge subgraph of such a shadow, retaining isolated points when measuring
average degree.  There is a sequence of at most

\[
 \boxed{{20rn\over k-1}}                                         \tag{3.8}
\]

edge-disjoint **mixed** cycles after which the average degree is less than
`4(k-1)`.  In particular, `r<=C(k-1)` gives at most `20Cn` cycles.  Keeping
the remaining edges as singletons also gives the unconditional, but
parameter-dependent, estimate

\[
 \tau(R)\le\left({20r\over k-1}+2(k-1)\right)n.                \tag{3.9}
\]

**Proof.** If a residual has average degree `D>=4(k-1)`, repeatedly delete
vertices of degree less than `D/2`.  Not all vertices can be deleted, since
otherwise fewer than `(D/2)n=e(R)` edges would be counted at their deletion.
The nonempty core has minimum degree `h>=D/2>=2(k-1)`.  By (3.5), its
longest cycle has length at least `D²/(40r)`.  It also has length at least
`h+1>k` by the longest-path endpoint argument, hence is not contained in a
single block.

For the phase `4(k-1)2^j <= D < 8(k-1)2^j`, the starting graph has fewer
than `4n(k-1)2^j` edges, and every chosen cycle has at least
`(4(k-1)2^j)^2/(40r)` edges.  The phase uses at most
`10nr/((k-1)2^j)` cycles.  Sum over `j>=0` to get (3.8).  The final graph
has fewer than `2(k-1)n` edges, proving (3.9).  ∎

The loss in (3.9) is real accounting, not an `O(n)` conclusion uniform in
`k`.  In particular, one cannot singletonize the last `Theta(nk)` edges.
The explicit low-scale example in §6 shows that even adding the former
static dense/sparse support rule does not automatically finish this step.

### 3.3 Bounded mixed-triangle overlap: a hereditary extension

The high-scale argument is not confined to Berge-triangle-free systems.
Let the blocks be `k`-uniform, with at most `r` through any point.  Define
`mu` as in §3.1, but for this possibly nonregular full shadow: it is the
maximum, over a block `B` and distinct `x,y in B`, of the number of common
neighbors of `x,y` outside `B`.

**Theorem 3.3.** For any edge subgraph `R` of this shadow, on any subset
of its points, if `R` has minimum degree `h>=2(k-1)`, then `R` has a
mixed cycle of length at least

\[
 \boxed{\frac{h^2}{10(r+\mu)}.}                                 \tag{3.10}
\]

Consequently, if its average degree on the original `n` points is
`D>=4(k-1)`, it has a mixed cycle of length at least
`D^2/(40(r+mu))`.  Repeating the dyadic argument of Corollary 3.2 gives at
most

\[
 \boxed{\frac{20(r+\mu)n}{k-1}}                                 \tag{3.11}
\]

cycles until the average degree is below `4(k-1)`.  Thus even with mixed
triangles, `r+mu=O(k)` suffices for a uniform `O(n)` **high-scale** cost;
it does not resolve the final remainder.

**Proof.** Apply Pósa to `R` and its circumference `c`; minimum degree at
least four guarantees a cycle.  Let `S` be the resulting set and put
`a=max_B|S intersect B|`.  Equation (3.6), which did not use the
Berge-triangle hypothesis, gives `a >= (h/r+1)/3`.  Set

\[
 t=\left\lceil {h/r+1\over3}\right\rceil,\qquad b=h-k+1.
\]

Choose `t` points in `S intersect B` for a block `B` attaining `a`.  Each
has at least `b>=h/2` neighbors outside `B`; choose exactly `b` of them.
Two chosen outside-neighborhoods intersect in at most `mu` points.  By
Cauchy, their union has size at least

\[
 {t b^2\over b+\mu(t-1)}.
\]

Here `t>=h/(3r)` and `t-1<=h/(2r)`: if `h/r<=2` then `t=1`, and
otherwise use `t-1<(h/r+1)/3<=h/(2r)`.  Since `b>=h/2`, the displayed
union has at least `h^2/[6(r+mu)]` points.  It lies inside
`S union N_R(S)`, whose size is at most `c+2<=5c/3`, proving (3.10).
The core-pruning and longest-path arguments in Corollary 3.2 give the
average-degree and mixedness assertions; the same dyadic sum gives (3.11).
All bounds apply to the **actual** residual edge graph.  ∎

For a concrete mixed-triangle test, add to `K_k^{square(k-1)}` one full
parallel class of diagonal `k`-blocks `(t,t+c,z_3,...,z_{k-1})`,
`t,c in Z_k`, for every fixed choice of the remaining coordinates; take
odd `k>=5`.  The enlarged system is linear, each point belongs to `r=k`
blocks, and `mu=2`: in a two-coordinate fiber the three directions form a
3-net, and a pair in one direction has just the two possible intersections
of the other directions as outside common neighbors; higher-coordinate
blocks create none.  There are now Berge triangles throughout, yet (3.11)
costs at most `20(k+2)n/(k-1)` cycles above block scale, even after
arbitrary deletions.  The full example is also directly cheap: switch the
original Hamming cycles as in §7.4, and decompose each new diagonal
`K_k` by Walecki; the two contributions sum to fewer than `n` cycles.

## 4. Combining overlap, dense-cover clearing, and Pósa locally

The preceding results give a concrete adaptive **sufficient** condition.
At a current graph `R`, fix a nonempty `S` with
`|N_R(S)|<=q|S|`, put `U=S union N_R(S)`, and define

\[
 A=\{s\in S:d_R(s)\ge\alpha|U|\}.
\]

Let `J` consist of all edges incident to `S`, and let `J_low` be obtained
by deleting from `J` every edge incident to `A`.  Suppose `J_low` admits
an edge partition over a partial linear space on `U` satisfying (2.2),
with all its actual block fibers satisfying (2.3), for fixed parameters.
The block system may change at each step and its total support is not
charged.

The high part has vertex cover `A`, and every `a in A` retains its full
`R`-degree in that high part.  The high-cover theorem and (2.4) therefore
clear all edges incident to `S` for at most

\[
 (1+q)\bigl(C_\alpha+B_{\epsilon\delta,\,2\gamma L^\epsilon}\bigr)|S|
                                                                    \tag{4.1}
\]

pieces.  This is a literal edge partition of the high and low parts.

For example, if a graph can be exhausted by repeatedly deleting either
(i) a vertex of degree at most `D`, (ii) a cycle of length at least `lambda`
times the **current global** vertex count, or (iii) such an `S`, then its
partition number is at most

\[
 \left[D+\lambda^{-1}+(1+q)
  (C_\alpha+B_{\epsilon\delta,\,2\gamma L^\epsilon})\right]n.    \tag{4.2}
\]

The deleted `S` sets are disjoint.  For (ii), use the potential
`Phi(v,m)=(v-1)/2+m/v`: arbitrary vertex/edge deletions do not increase it,
while a designated cycle lowers it by at least `lambda`; see
`DenseCore184Research.md`, §5.1.  Thus boundaries and sparse block supports
can overlap without being paid for repeatedly.  Equation (4.2) is not
asserted for all graphs, and §7 gives a linearly decomposable regular graph
for which none of these fixed-parameter options is available initially.

### 4.1 A non-circular bounded-separator cell theorem

There is a separate way to handle sparse overlap without making a global
routing claim.  Fix a nonnegative integer `h` and constants
`alpha,A,B>0`, `E>=0`, `L,gamma>=1`, `0<delta<=1`, and `0<epsilon<1`.
Call a cell a *controlled product-fault cell* if it has an explicitly
specified base `X=K_k^{square r}`, with odd `k>=3`, even `r>=2`, and
`r<=Ak`, and it is obtained from `X` by deleting `f` edges and adding `g`
edges, possibly using extra points.  Original points not retained in the
cell must have all their incident base edges among the `f` deletions.  If
its actual support order is `v`, require

\[
 |V(X)|\le Bv,\qquad k^2 f+g\le Ev.                              \tag{4.3}
\]

The factor switch and the damaged-cycle/singleton rule prove, without an
unknown partition hypothesis, that such a cell has at most
`(AB/2+E)v` pieces.  It is important that `f` counts the actual deleted
base edges, not merely the deleted vertices.

Now suppose `E(G)` is partitioned into actual cells `H_i` with support
sets `V_i`, indexed by the nodes of a rooted tree.  Require:

* the root bag is nonempty; for every point `v`, the nodes whose bags
  contain `v` induce a connected subtree; each child bag meets its parent
  in at most `h` points;
* every nonroot bag contains a point not in any earlier bag (in a
  parent-before-child order);
* each cell is either a linear-degree-cover graph with parameter `alpha`,
  a profile-plus-sparse-fibers graph with the fixed parameters of Theorem
  2.1, a controlled product-fault cell with (4.3), or a finite graph cover
  of a **connected** base of any of these three types, with the same fixed
  parameters.

For a cover, lift the base partition: each base edge has `s` lifted
edges, and each base cycle lifts to at most `s` simple cycles.  The cover
has `s` times as many vertices as its base, so the same linear constant
applies; see §8.2.  This requires an explicit structural base, not a
hypothesis about an unknown partition number.

Then

\[
 \boxed{\tau(G)\le(h+1)C|V(G)|,\quad
 C=\max\{C_\alpha,B_{\epsilon\delta,2\gamma L^\epsilon},AB/2+E\}.}
                                                                    \tag{4.4}
\]

Indeed, the running-intersection property says that a child bag's
intersection with the union of **all** earlier bags is precisely its
intersection with its parent.  Each bag contributes at least one fresh
point, so there are at most `n` bags and
`sum_i |V_i| <= n+h(number of bags-1) <= (h+1)n`.  Apply the appropriate
proved partition to each cell; their edges, not merely their vertices, are
disjoint.

This is an explicit sufficient graph architecture, not an equivalent
reformulation of Erdős–Gallai.  With suitable fixed parameter choices, it
covers the two-hub construction below: the cell tree is a star of adhesion
two, and the product-fault conditions hold by (7.3) and (7.11).  It also
covers full Hamming products in the stated range (odd `k>=3`, even `r>=2`,
`r<=Ak`), the disjoint smaller-product survivor of §6, and, taking
`alpha<=1/2`, each expanding complete-graph cover in §8.3 as one cell.
No claim is made that arbitrary clique systems admit such a tree, and
merely having a small separator in a block-intersection graph does not by
itself prove the required edge ownership or fresh-point budget.  The next
example proves, in a strong sense, that (4.4)'s explicit hypotheses are
not necessary even for an `O(n)` partition.

### 4.2 Strict non-equivalence: a different easy product

For **every fixed choice** of all the constants in §4.1, the graphs

\[
 G_k=K_k\square K_{2k},\qquad n=2k^2,\qquad k\to\infty
 \text{ through odd integers},                                  \tag{4.5}
\]

are eventually outside the cell-tree class, although each satisfies
`tau(G_k)<2n`.  In fact, decompose each of the `2k` copies of `K_k` into
`(k-1)/2` Hamilton cycles.  Each of the `k` copies of `K_{2k}` is
partitioned into `k-1` Hamilton cycles of a `K_{2k-1}` plus `2k-1` single
star edges.  The total number of pieces is

\[
 2k\,{k-1\over2}+k\bigl((k-1)+(2k-1)\bigr)
 =4k^2-3k<2n.                                                   \tag{4.6}
\]

First, deleting at most `h` vertices leaves `G_k` connected when `k>h`:
choose an untouched `K_{2k}` slice and join each remaining point directly
to its corresponding point in that slice.  Consider a putative cell tree.
For a tree edge, let `A` and `D` be the unions of bags on its two sides.
Running intersection gives `A intersect D` equal to the incident-bag
intersection, so it has at most `h` points; no graph edge joins
`A\D` to `D\A`.  On the child side, the child's fresh point does not occur
in the parent, and running intersection makes it exclusive to that side.
High connectivity therefore forces the parent-side exclusive set to be
empty.  A node cannot have two children, since a fresh point from either
child would be exclusive to the parent side of the other child's cut.
Consequently the tree is a chain.  For its final bag, the union of all
previous bags is contained in its at-most-`h` adhesion.  Hence the final
bag contains every graph vertex, while every earlier-cell edge has both
ends among at most `h` vertices.  The final actual cell is

\[
 H=G_k-F,\qquad |F|\le {h\choose2}.                              \tag{4.7}
\]

A one-bag tree also satisfies (4.7), with `F` empty.  We now exclude all
four permitted types for `H`, uniformly in their fixed parameters.

* Its maximum degree is at most `3k-2=o(n)`, so it has no nonempty
  `alpha`-linear-degree vertex cover for large `k`.
* Among the `k` vertex-disjoint `K_{2k}` coordinate slices, one avoids
  all edges of `F` for large `k`.  The conclusion (2.4) of the
  profile-plus-sparse-fibers hypothesis is violated on that intact clique,
  for any fixed `L,delta,epsilon,gamma`.
* Suppose instead that `H` is a controlled product-fault cell, with base
  `X=K_q^{square s}`, odd `q>=3`, even `s>=2`, `f` deleted base edges and
  `g` added edges.  The number of triangles in the target is

  \[
   T(G_k)=2k{ k\choose3}+k{2k\choose3}=\Theta(nk^2),              \tag{4.8}
  \]

  and each target edge lies in at most `2k-2` triangles.  Since `F` has
  bounded size, `T(H)>=c nk^2` for some absolute `c>0` and all sufficiently
  large `k`.  Every base edge lies in exactly `q-2` base triangles, while
  each added edge lies in at most `2k-2` triangles of `H`.  As
  `e(H)<=3nk/2` and `g<=En`, counting surviving all-base triangles and
  triangles using at least one added edge gives

  \[
   c nk^2\le {q-2\over3}e(H)+(2k-2)g
             \le {nkq\over2}+2Enk.                              \tag{4.9}
  \]

  Thus `q=Omega(k)`, and `q^2 f<=En` forces `f=O(1)`.  A discarded
  base vertex would require deleting all its `s(q-1)>=2(q-1)` incident
  base edges, so no base vertex is discarded for large `k`.  Each
  non-base point of `H` has degree at least `2k`, and all of its incident
  edges are added; summing degrees gives at most `2g/(2k)=O(k)` non-base
  points.  Hence `q^s=n-O(k)` and `q^s<=n=2k^2`.  With `q=Omega(k)` and
  even `s>=2`, this forces `s=2` and

  \[
   q^2=2k^2-O(k),\qquad q/k\longrightarrow\sqrt2.              \tag{4.10}
  \]

  Only `O(k)` base points lie in the closed base neighborhoods of the
  endpoints of the `O(1)` deleted edges.  Choose a base point `v` outside
  them.  The two disjoint `K_{q-1}` cliques in its base neighborhood, and
  all edges from `v` to them, survive in `H`.  But a neighborhood in
  `G_k` is the disjoint union `K_{k-1} dot-union K_{2k-1}`.  By (4.10),
  each surviving `K_{q-1}` is too large for the smaller target clique,
  and their combined order exceeds that of the larger target clique.
  This is impossible, irrespective of any added edges.
* Finally suppose `H` is an `s`-sheet cover of a connected base `Q` of one
  of the preceding types.  Let `D` be the endpoints of the `O_h(1)` edges
  of `F`.  Any two vertices outside `D` are at distance at most two in
  `H`: this was true in `G_k`, and their incident edges were not deleted.
  Two distinct points in one cover fiber cannot be adjacent or have a
  common neighbor, by local injectivity into the **simple** base graph.
  Thus each fiber contains at most one point outside `D`, and
  `n-|D|<=|V(Q)|=n/s`.  For large `k` this forces `s=1`, so `Q` is
  isomorphic to `H`, already excluded from the first three types.

Therefore no fixed-parameter instance of (4.4)'s architecture contains
all graphs with a fixed linear partition bound, even the elementary family
(4.5).  This is a proof of non-equivalence, not a claim that (4.4) covers
all products or all graphs.

### 4.3 The combined potential criterion

The cell and cover types can be used inside the original adaptive Pósa
scheme, without paying `n` per scale.  Fix the parameters of §4.1 together
with `D>=0`, `lambda>0`, and `q>=0`.  Suppose an `n`-vertex graph can be
exhausted by repeatedly performing at least one of these operations on its
actual current graph `R`:

1. delete a vertex of degree at most `D`, making its incident edges singletons;
2. remove a cycle of length at least `lambda |V(R)|`;
3. choose a nonempty `S` with `|N_R(S)|<=q|S|` and clear all incident
   edges `J` by either the high-cover/overlap-sparse rule of §4 or a
   §4.1 cell-tree decomposition of `J` on `U=S union N_R(S)`, and then
   delete `S`.

The cell-tree and fiber hypotheses are fixed, explicit structural
conditions on the **actual** graph `J`.  If `J` is edgeless, simply delete
`S`.  Put `B_*=B_{epsilon delta,2 gamma L^epsilon}` and let `C` be (4.4)'s
constant.  Then the entire partition satisfies

\[
 \boxed{\tau(G)\le
 \bigl[D+\lambda^{-1}+(1+q)\max\{C_\alpha+B_*,(h+1)C\}\bigr]n.}
                                                                    \tag{4.11}
\]

Indeed, the sets deleted in options 1 and 3 are disjoint, so they cost at
most the corresponding coefficient times `n`.  In option 3, the
cell-tree bound is `(h+1)C|U|<=(h+1)C(1+q)|S|`.  The potential
`Phi(v,m)=(v-1)/2+m/v` is initially at most `n-1`, does not increase under
any intervening deletions, and falls by at least `lambda` for each cycle
in option 2.  Thus **all** globally long-cycle removals together cost at
most `n/lambda`, independently of the number of scales.  With `q=2`, Pósa
supplies a small-boundary candidate when a graph has a cycle but no
globally long cycle; forests have a vertex of degree at most one.  Pósa
does **not** prove that the candidate's incident-edge graph has either
local architecture.  No claim is made that every graph admits this
exhaustion; (4.11) is a non-circular sufficient criterion, not an
unrestricted Erdős–Gallai proof.

## 5. Two parallel classes: the line graph is not necessarily a torus

Suppose two parallel classes each partition the points into `K_k` blocks.
Their incidence graph `B` has one vertex for each block, one edge for each
point, and is simple, bipartite and `k`-regular.  The union of the two
classes is the line graph `L(B)`.  Only when the incidence component is
`K_{k,k}` is the corresponding cell `K_k square K_k`.

For an explicit obstruction valid for **every odd `k>=3`**, take `k`
copies of `K_{k,k}-e`.  In each copy let `a_i,b_i` be the two endpoints of
the deleted edge, on the left and right respectively.  Add two nonadjacent
hub vertices `x` on the left and `y` on the right, and edges `x b_i` and
`y a_i` for every `i`.  The resulting root `B` is simple, bipartite,
`k`-regular, and 2-connected.  Its line graph `G` has

\[
 n=k(k^2+1),\qquad d_G=2(k-1),                                  \tag{5.1}
\]

and its edges are partitioned by the two parallel classes of star cliques.

`G` has **no Hamilton cycle**.  Let `P_i` be the points of `L(B)`
corresponding to the `k²-1` internal edges of copy `i`; its only external
ports are the two nonadjacent points `x b_i` and `y a_i`.  A Hamilton
cycle must use exactly one edge from `P_i` to each port and exactly one
edge from each port to the rest of `G`: otherwise its restriction to that
copy and a port would be a separate cycle.  The external neighbors of the
`x b_i` ports are precisely the other `x b_j` ports.  Their external cycle
edges would therefore form a perfect matching of a `K_k`, impossible for
odd `k`.

This is not an optimum obstruction.  Decomposing every original `K_k`
separately gives

\[
 2(k^2+1){k-1\over2}=(k^2+1)(k-1)<n                             \tag{5.2}
\]

edge-disjoint cycles.  The example refutes exact Hamilton synchronization,
not the possibility of a more flexible mixed-cycle theorem.

## 6. A nested Hamming survivor after fewer than `n/2` long cycles

Let odd `t>=3`, put `k=t²`, `r=k-1`, `s=t-1`, and take

\[
 X=K_k^{\square r},\qquad n=k^r.
\]

Partition the alphabet of each of the first `s` coordinates into `t`
groups of size `t`.  Let `Y` retain only edges in those first `s`
directions whose endpoints lie in the same alphabet group.  Then `Y` is a
disjoint union of copies of `K_t^{square(t-1)}`, has

\[
 d_Y=(t-1)^2<k,\qquad e(Y)={n(t-1)^2\over2},                  \tag{6.1}
\]

and itself has the explicit product partition of fewer than `n/2` cycles.
Its original `k`-line fibers consist of `t` disjoint `K_t`s.

We can remove **exactly** `E(X)\E(Y)` using

\[
 P={n\over2k^2}\bigl((r-s)(k-1)+s(k-t)\bigr)
  ={n\bigl((k-1)^2-(t-1)^2\bigr)\over2k^2}<n/2                \tag{6.2}
\]

cycles of length `k²`.  Since all intermediate graphs have average degree
at most `(k-1)²<k²`, every one of these cycles is longer than the **current
average degree**.  They are mixed cycles and are edge-disjoint from `Y`.
They are not claimed to meet the stronger bound `D²/(40r)` of Corollary 3.2
at every earlier stage.  Independently, `Y` is an actual edge subgraph to
which that corollary's stopping condition already applies.

Here is the construction of (6.2).  The inactive coordinate factor is
`K_k`, with `(k-1)/2` Hamilton cycles.  The factor to be removed from an
active coordinate is the complete `t`-partite graph with `t` vertices per
part, with `(k-t)/2=t(t-1)/2` Hamilton cycles.  For the latter, first
Hamilton-decompose `K_t` on the parts.  For each Hamilton cycle of the
parts, write its successive interfaces cyclically as `i=0,...,t-1`.
For each `j in Z_t`, use offset-`j` matching on the first `t-1` interfaces
and offset-`j+1` on the last.  Traversing once around the parts shifts the
within-part coordinate by `tj+1=1 (mod t)`, so the matching union is one
Hamilton cycle; the `t` choices of `j` partition the interface edges.
Pair the `r-s` inactive directions and, separately, the `s` active
directions.  Pair matching Hamilton factors in each two-coordinate cell;
`C_k square C_k` supplies two Hamilton cycles of length `k²`.  This proves
(6.2) and literal edge ownership.

**The survivor is still a decisive static-support obstruction.** Fix
`alpha,epsilon,gamma,K,C>0` with `0<epsilon<1`.  For sufficiently large
odd `t`, `Y` cannot be edge-partitioned into high-cover pieces (parameter
`alpha`), `(epsilon,gamma)`-sparse pieces, and at most `Cn` singleton
edges, with the two kinds of nonsingleton pieces having combined support
at most `Kn`.

Indeed, for every `W subset V(Y)`, the Hamming entropy bound, summed over
its disjoint components, gives

\[
 e_Y(W)\le {t-1\over2}|W|\log_t|W|.                              \tag{6.3}
\]

For (6.3), choose a uniform random point of `W` in one nonempty component
intersection.  Its average degree inside that intersection is
`sum_i E(s_i-1)`; for `1<=s_i<=t`,
`s_i-1 <= (t-1)log_t s_i`.  Conditional entropy sums to at most
`log_t|W|`.  Summing over components only decreases the bound, since each
component intersection has size at most `|W|`.

A nonempty high-cover piece has order at most `(t-1)²/alpha`, since its
cover vertex has degree at most `(t-1)²`.  Thus for large `t` its edges are
at most `(3/2)(t-1)` times its support.  For a sparse piece `P`, count on
the `K_t` coordinate lines of `Y`: with `u_L=|V(P) intersect L|`,

\[
 e(P\cap L)\le\gamma u_L^{2-\epsilon}
              \le\gamma t^{1-\epsilon}u_L,
\quad
 e(P)\le\gamma(t-1)t^{1-\epsilon}|V(P)|.                        \tag{6.4}
\]

Each vertex lies on `t-1` lines and each edge on one.  All alleged pieces
together therefore contain at most

\[
 Kn\bigl[\tfrac32(t-1)+\gamma(t-1)t^{1-\epsilon}\bigr]+Cn
 =o\bigl(n(t-1)^2\bigr),                                        \tag{6.5}
\]

contradicting (6.1).  The calculation permits pieces spanning many
components.  It does **not** say that all possible long-cycle executions
leave such a survivor: the full `X` also has a direct `<n/2` product-cycle
partition.  It shows exactly why an unrestricted claim about the residual
of a cheap long-cycle clearing is false.

## 7. Regular, 2-connected two-hub system with sparse overlap profile

This section constructs item 3 of the status.  It strengthens the two-hub
example in `DenseCore184Research.md`: the hubs now have exactly the same
clique multiplicity and graph degree as all other points.  We give a
self-contained existence proof; no random regular hypergraph or unproved
routing claim is used.

### 7.1 A packing lemma

If a graph `F` has `Q=bk` vertices, maximum degree at most `Delta`, and
`b>k Delta+1`, its vertices can be partitioned into `b` independent
`k`-sets.  To prove this, start with any equal-size partition minimizing the
number of monochromatic edges.  If a part `A` contains a monochromatic edge
`uv`, at most `k Delta` other parts contain a neighbor of any point of `A`.
Choose a different part `B` containing none and swap `u` with an arbitrary
`w in B`.  No new monochromatic edge is created and `uv` is removed, a
contradiction.  This elementary lemma is stronger than needed here and
avoids any appeal to an equitable-coloring theorem.

### 7.2 One regular interior with two low-incidence ports

Take odd `k>=13`, `r=k-1`, and the Hamming space

\[
 X_0=K_k^{\square r},\quad n_0=k^r,\quad
 s=2k^4-2,\quad d=r(k-1)=(k-1)^2.
\]

Select `s` points at pairwise Hamming distance at least three.  This is
possible greedily: a radius-two ball has size

\[
 1+D_2,\qquad
 D_2=r(k-1)+\binom r2(k-1)^2<k^4,
\]

and `s(1+D_2)<2k^8<n_0`.  Delete every one of the `r` coordinate blocks
through each selected point, and delete the selected points themselves.
Because the selected points have mutual distance at least three, the
surviving points of all those deleted lines form a disjoint set `D` of

\[
 |D|=sr(k-1)=s(k-1)^2.                                           \tag{7.1}
\]

Each point of `D` has lost exactly one block; every other surviving point
has lost none.  Add two new ports `x,y`.  On `D union {x,y}`, make a
conflict graph joining pairs of `D`-points at Hamming distance at most two,
and also join `x` to `y`.  Its maximum degree is at most `D_2`, and

\[
 Q=|D|+2\equiv0\pmod{k},\qquad b=Q/k>kD_2+1.                  \tag{7.2}
\]

For (7.2), `s=-2 (mod k)` and `(k-1)^2=1 (mod k)`, while
`D_2 <= k²(k-1)²/2` and `s=2k⁴-2`.  By §7.1 partition the conflict
vertices into `k`-sets and add these as new blocks.  No new block contains
both ports; any two nonport points in one new block have original Hamming
distance at least three.  Thus each interior point now belongs to exactly
`r` blocks and each port belongs to exactly one.

The resulting system is linear and Berge-triangle-free.  Old Hamming
blocks have both properties.  New blocks are disjoint, and two points in a
new block are not on an old line.  A Berge triangle using one new block
and two old blocks would give two points of the new block a common old
neighbor, contradicting their distance at least three.  Two new blocks
cannot participate in a Berge triangle because they are disjoint.

The private-point shadow, before adding the new blocks, remains connected
after deletion of any one private point.  Here is a quantitative proof.
At most

\[
 f=s r\binom k2\le k^7                                           \tag{7.3}
\]

old edges were removed.  Every surviving point lies in at most one deleted
line, so it lost at most `k-1` incident edges; deleting one more point
removes at most one further incident edge at it.  If the remaining graph
minus a private point were disconnected, choose a component `W` of size
at most `n_0/2`.  The Hamming entropy inequality gives

\[
 e_{X_0}(W,V\setminus W)\ge
 (k-1)|W|\bigl(r-\log_k|W|\bigr).                               \tag{7.4}
\]

For `|W|<=n_0/2` the factor `(k-1)log_k 2>=1`; all boundary edges were
removed and there are fewer than `2k^7` removed edges, so
`|W|<=2k^7`.  Consequently `log_k|W|<8`, and (7.4) is greater than
`(k-1)(k-9)|W|>k|W|` for `k>=13`.  This contradicts the per-point loss
bound of `k`.  Adding the new blocks can only help connectivity.  Each
port has `k-1>=2` private neighbors, so the complete two-port cell is
2-connected.

### 7.3 Glue `r` cells, and prove the claimed obstruction

Take `r=k-1` copies of the cell and identify all their `x` ports, and
separately all their `y` ports.  There are no further identifications and
no block contains both hubs.  Write `m=n_0-s` and

\[
 N=rm+2.                                                          \tag{7.5}
\]

Every point, including both hubs, belongs to exactly `r` blocks; hence the
shadow is `d=(k-1)²`-regular.  The system is still linear and
Berge-triangle-free.  A Berge triangle crossing cells would have to pass
between cells at both `x` and `y` and, with only three blocks, force one
block to contain both hubs.  Deleting either hub leaves the cells joined
at the other; deleting a private point leaves every cell connected.
Therefore the shadow is 2-connected.  Deleting both hubs leaves `r`
private interiors, and every simple cycle meets at most two of them.  Thus

\[
 \operatorname{circ}(G)\le2m+2=o(N).                             \tag{7.6}
\]

Conversely, (3.4) gives `circ(G)>=kd/6`, so it is not the trivial
`circ(G)=O(delta(G))` case either.

The block-intersection graph has degree exactly `k(r-1)`: each of the `k`
points of a block belongs to `r-1` other blocks, and linearity makes those
other blocks distinct.  This does **not** refute a dichotomy that explicitly
outputs a sparse block separator: deleting the `2r` blocks containing
`x` or `y` separates the block-intersection graph into the private cell
systems.  Indeed, exploiting this separator is how this example can be
handled cell by cell.  The point-side overlap profile is also uniformly
sparse.  For `U` of size `u`, the old lines live in disjoint private
interiors, and (2.8) bounds their total contribution by
`(u/2)log_2 u`.  Each private point occurs in at most one new repair
block, and each repair block contains at most one hub; consequently its
contribution to (2.1) is at most its number of selected private points.
Hence

\[
 \boxed{I_{\mathcal B}(U)\le\tfrac12u\log_2 u+u\le2u^{3/2}.}   \tag{7.7}
\]

There is no load-one **global** routing reservoir.  Since `r` is even,
pair the interiors in `r/2` pairs and match all `m` points in each pair.
This gives `(N-2)/2` demands with distinct terminals.  Every connecting
path uses `x` or `y` internally; every edge-disjoint path uses at least two
of the `2d` edges incident with the hubs.  At most `d` demands can be
routed, even if the reservoir is allowed to use **all** edges of `G`.
Since `d=o(N)`, no global all-matching routing claim is available here.

The next failure of admissibility actually holds in **every** `k`-uniform,
`r`-regular, Berge-triangle-free shadow with `r>=2`, as `k` grows; it is
not special to the constructed hubs.  For the fixed-parameter
Pósa/high-cover/sparse alternative, let `S != empty`,
`|N(S)|<=q|S|`, and `U=S union N(S)`.  Equations (3.1) and
(3.2), with `mu=0`, give

\[
 |U|\ge k+{k\over q+1}(r-1)(k-1),\qquad
 {|U|\over d}\ge {k\over2(q+1)}.                                \tag{7.8}
\]

For any fixed `alpha>0` and large `k`, no point has degree
`>=alpha|U|`; the high set `A` of §4 is empty.  A block `B` contains
`a>=k/(q+1)` points of `S`, and the low graph `J_low=J` contains at least

\[
 \binom k2-\binom{k-a}2\ge {k(k-1)\over2(q+1)}                 \tag{7.9}
\]

edges on `B`.  For fixed `epsilon,gamma`, (7.9) exceeds
`gamma k^(2-epsilon)` when `k` is large.  Thus **no** such `S` is
admissible even for the older, weaker condition that `J_low` merely be
locally sparse.  In particular it cannot satisfy the profile-plus-sparse-
fibers condition of §4.  Meanwhile `d` tends to infinity, the graph is not
locally sparse because it contains `K_k`, and (7.6) rules out any fixed
fraction of `N` as a cycle length.  This proves the advertised failure of
the local alternative at the initial graph, with regularity and 2-connectivity.

### 7.4 The counterexample actually has fewer than `N` cycles

For odd `k` and even `r`, the full `X_0` has

\[
 p={r(k-1)n_0\over2k^2}<n_0/2                                  \tag{7.10}
\]

edge-disjoint cycles, all of length `k²`: pair the `r` directions and use
Walecki plus the two-torus switch in each 2-coordinate fiber.  At most `f`
of these cycles meet a deleted old edge.  Keep every undamaged cycle and
make every surviving edge of a damaged cycle a singleton, at cost at most
`p+k²f`.  Finally add the new repair-block edges as singletons.  By
(7.2)–(7.3), their number is at most `k^7`, so the total is less than

\[
 n_0/2+k^9+k^7<n_0-s=m\qquad(k\ge13).                            \tag{7.11}
\]

The graph in each cell is even: `k-1` is even, and every point degree is a
multiple of `k-1`.  After retaining the undamaged cycles, the graph of
singleton edges is even and can be partitioned into simple cycles, using no
more pieces than its number of edges.  Thus each cell has fewer than `m`
cycles, and the glued graph has fewer than `rm<N` cycles.  The pieces from
different cells are edge-disjoint.  This verifies the claimed cheap
partition without ever restricting a broken cycle as if it were still a
cycle.

## 8. Block expansion, covers, and a stronger obstruction

### 8.1 A universal long-cycle versus block-cut theorem

Let a `k`-uniform partial linear space be `r`-regular, where `k,r>=2`,
with full shadow `G` on `n` points.  Write `H` for the block-intersection
graph.  By linearity it is `D_H=k(r-1)`-regular, has `b=nr/k` vertices,
and its normalized edge expansion is

\[
 \phi=\min_{\varnothing\ne T\subseteq V(H),\ |T|\le b/2}
 {e_H(T,V(H)\setminus T)\over D_H|T|}.                           \tag{8.1}
\]

**Theorem 8.1 — block expansion transfers to point expansion.** For every
`S subset V(G)` with `|S|<=n/2`,

\[
 e_G(S,V(G)\setminus S)\ge
 {\phi k r(r-1)\over2\bigl(r+\phi(r-1)\bigr)}|S|
 \ge {\phi\over6}\,r(k-1)|S|.                                   \tag{8.2}
\]

In particular, when `phi>0`, the full shadow has a **mixed** cycle of
length at least `phi n/24`.  Equivalently, for every `beta>0`, either
there is a mixed cycle of length at least `beta n`, or a nonempty block set
`T` with `|T|<=b/2` has at most

\[
 24\beta\,k(r-1)|T|                                               \tag{8.3}
\]

block-intersection edges leaving it.  No Berge-girth, product, or
codegree assumption is used.  This is a genuine universal structural
dichotomy **for the full regular system**.

There is a useful, explicitly limited residual version.  If `phi>0` and
an actual spanning subgraph `R` satisfies, for every block `B` and every
`Z subset B`,

\[
 e_{R[B]}(Z,B\setminus Z)\ge\theta |Z|(k-|Z|)                     \tag{8.4}
\]

for a fixed `0<theta<=1`, then `circ(R)>=theta phi n/24`.  Its longest
cycle is mixed whenever `theta r(k-1)>=k` or `theta phi n>24k`.  In
particular, (8.4) holds with `theta=1-2eta` if at most `eta(k-1)` edges
incident to each point were deleted **inside each original block**, for
some `eta<1/2`.  Once (8.4) fails there is no claim that expansion of the
original block graph survives in the residual.

**Proof.** Put `d=r(k-1)` and fix `S` of size at most `n/2`.  For each
block let `t_B=|B intersect S|`, and let `T` consist of the blocks with
`t_B>=k/2`.  Set

\[
 M=\sum_B\min(t_B,k-t_B),\qquad
 e=\sum_B t_B(k-t_B)=e_G(S,V\setminus S).
\]

Then `M<=2e/k`.  Since `sum_B t_B=r|S|`, rounding each `t_B/k` to the
majority side gives

\[
 \bigl|k|T|-r|S|\bigr|\le M,
 \quad k\min(|T|,b-|T|)\ge r|S|-M.                              \tag{8.5}
\]

At a point, at most `r` block-intersection cut edges can be charged to
each incident block whose majority side disagrees with that point's side.
Linearity makes every edge of `H` have a unique intersection point, so

\[
 e_H(T,T^c)\le rM\le {2r\over k}e.                              \tag{8.6}
\]

On the other hand, (8.1) and (8.5) give
`e_H(T,T^c)>=phi(r-1)(r|S|-2e/k)`.  Rearranging proves the first
inequality in (8.2).  The second follows from `phi<=1`, `r>=2`, and
`k/(k-1)>=1`.

Under (8.4), `e_R(S,S^c)>=theta e`, while every point has `R`-degree at
most `d`.  Hence every nonempty `S` of size at most `n/2` has at least
`theta phi|S|/6` external neighbors; in particular `R` is connected.
Also each original block contributes at least one retained edge at each
of its points, so `delta(R)>=r>=2` and `R` contains a cycle.  We use the
elementary fact that a connected graph of circumference `c>=3` has a
vertex separator of size at most `c` whose remaining components have size
at most half the graph.  To see it, take a depth-first search
tree, descend to a vertex whose subtree has more than half the points but
no child subtree does, and remove the last `c` vertices on its root path.
Every non-tree edge of an undirected DFS joins an ancestor and a
descendant; an edge skipping `c` or more tree edges would make a cycle
longer than `c`.  Thus the removed path separates the child subtrees from
one another and from the part above them.  If `c<n/4`, one can union some
remaining components to obtain a set of size between `n/4` and `n/2`;
its entire external neighborhood lies in the separator.  Otherwise the
desired bound is immediate.  This proves `c>=theta phi n/24`.

For the full shadow, minimum degree `d>=k` and the longest-path endpoint
argument gives a cycle of length at least `d+1>k`, so a longest cycle is
mixed.  Under (8.4) the minimum degree is at least `theta d`, giving the
stated mixedness condition.  The per-point deletion condition implies
(8.4) because the smaller side of a block cut has size at most `k/2` and
at most `eta(k-1)` deleted incident edges per point.  ∎

This also diagnoses the two-hub construction of §7: choosing all blocks
of one cell gives a block cut of exactly `2(r-1)` edges.  Since that cell
has `(rm+2)/k=N/k` blocks, its normalized expansion satisfies
`phi<=2/N`.  Thus it lies on the sparse-block-cut side of (8.3), rather
than refuting it.

### 8.2 A non-circular universal `O(n)` theorem for graph covers

A graph cover `p:F->Q` is a locally bijective graph homomorphism.  Assume
`Q` is finite and connected and `F` is a finite `s`-sheet cover; `F` need
not be connected.  For **any literal partition** of `Q` into cycles and
edges, its inverse image is a literal partition of `F`: the inverse image
of an edge is `s` single edges, and the inverse image of a simple cycle is
a 2-regular graph whose components are simple cycles, at most `s` of
them.  Thus

\[
 \tau(F)\le s\tau(Q),\qquad |V(F)|=s|V(Q)|.                     \tag{8.7}
\]

In particular, a cover of a base satisfying the fixed-parameter
linear-degree-cover theorem, or fixed-parameter CFS sparsity, has an
`O(n)` partition with the **same** constant as the base.  This is useful
when the cover itself has degree `o(n)` and is not locally sparse.  It is
not a hypothesis about the unknown optimum of an arbitrary input graph.

There is an especially concrete universal form.  Suppose the points of
`F` split into `v>=3` equal independent parts and the edges between every
two parts form a perfect matching.  The matchings may be completely
arbitrary; this is exactly a finite cover of `K_v`.  Walecki and (8.7)
give

\[
 \boxed{\tau(F)\le
 \begin{cases}
 n(v-1)/(2v)<n/2,&v\text{ odd},\\
 n(1-1/v)<n,&v\text{ even}.
 \end{cases}}                                                    \tag{8.8}
\]

The odd case is cycle-only.  For even `v`, the lifted perfect matching is
partitioned into `n/2` single edges.  This proves a uniform linear theorem
for **every** choice of the inter-part matchings, not merely a product or
a typical/random example.

### 8.3 Expanding block systems with no global routing reservoir

The following family separates the alternatives sharply.  It has
`r=k` growing, uniformly expanding block intersections, a macroscopic
mixed cycle, and an explicit `<n/2` cycle partition; nevertheless neither
an arbitrary load-one global routing reservoir nor a static
high-cover/locally-sparse partition of linear total support exists.

Take `q=2^j`, `j>=3`, let `k=q+1`, and let
`v=q^2+q+1=k^2-k+1`.  The point-line incidence graph `L_0` of the
projective plane over `F_q` is simple, bipartite, `k`-regular, and has no
4-cycle.  Its incidence matrix `M_0` obeys
`M_0 M_0^T=qI+J`, so its nontrivial adjacency eigenvalues are
`+-sqrt(q)`.  Use the Marcus–Spielman–Srivastava bipartite Ramanujan
2-lift theorem: every such graph has a bipartite 2-lift whose new
adjacency eigenvalues have absolute value at most `2 sqrt(k-1)`; see
`/corpus/src/1304.4132/IF1.tex`, lines 155–181.  Repeating it gives
arbitrarily large connected, bipartite `k`-regular graphs `L` covering
`L_0`, all with nontrivial eigenvalues bounded by `2 sqrt(k-1)`.
A lift of a 4-cycle-free graph is 4-cycle-free: a 4-cycle upstairs would
project to a non-backtracking closed walk of length four downstairs.

Use one side of `L` as points and the neighborhoods of the other side as
blocks.  If the covering has `s=2^ell` sheets, each side has
`n=sv` vertices; choose `ell>=1`.  The resulting system is linear,
`k`-uniform and `r=k`-regular, with shadow degree

\[
 d=k(k-1)=v-1.                                                    \tag{8.9}
\]

For every pair of distinct base points there is a unique base line.  At
each lifted point, its unique incident lift of that line contains exactly
one lift of the other base point.  Thus the shadow is an `s`-sheet cover
of `K_v`, and (8.8) gives an actual cycle-only partition into at most
`n(v-1)/(2v)<n/2` cycles, regardless of the chosen lifts.

Let `M` be the `n`-by-`n` incidence matrix of `L`.  Linearity gives
`A_G=MM^T-kI` and `A_H=M^TM-kI`.  Both `G` and its block graph `H` are
`d`-regular, with every nontrivial eigenvalue at most `3k-4`.  The
Rayleigh quotient for a cut yields, for sets of size at most `n/2`,
normalized edge expansion at least

\[
 {d-(3k-4)\over2d}\ge {1\over3}\qquad(k\ge9).                  \tag{8.10}
\]

So both graphs are uniformly expanding and Theorem 8.1 supplies a mixed
cycle of length at least `n/72`.

Now take the number of lifts large enough that `n>4d^{d^2}`.  Every
radius-`d^2` ball in `G` has fewer than `2d^{d^2}<n/2` points.  The graph
joining pairs at distance greater than `d^2` therefore has minimum degree
at least `n/2`; as `n` is even, it has a perfect matching.  For example, a
nonperfect maximum matching would leave two unmatched vertices whose total
degree exceeds twice the number of matched edges, forcing an augmenting
3-edge path.  Each of its `n/2` terminal pairs requires a path of more
than `d^2` edges.  Even allowing **all** `nd/2` edges of `G` as a reservoir,
edge-disjoint paths can route at most

\[
 {nd\over2(d^2+1)}< {n\over2d}=o(n)                              \tag{8.11}
\]

of those distinct-terminal demands.  Hence block expansion, point
expansion, and macroscopic cycles do not imply an arbitrary load-one
global reservoir.

Finally, for every fixed `alpha,epsilon,gamma,K,C>0`, `0<epsilon<1`,
these graphs eventually cannot be partitioned into `alpha`-high-cover
pieces, `(epsilon,gamma)`-sparse pieces, and at most `Cn` single edges,
with total nonsingleton support at most `Kn`.  The spectral bound gives,
for every `W`,

\[
 e_G(W)\le\tfrac12\left({d|W|\over n}+3k-4\right)|W|.          \tag{8.12}
\]

A nonempty high-cover piece has support at most `d/alpha`, so by
`n>=d^2` it has at most
`(3k-4+1/alpha)|W|/2` edges.  For a sparse piece `P`, sum its edge bound
over the unique owning blocks: each block has size `k` and each point
belongs to `k` blocks, giving

\[
 e(P)\le\gamma k^{2-\epsilon}|V(P)|.                           \tag{8.13}
\]

All proposed pieces together would have only

\[
 Kn\left[{3k-4+1/\alpha\over2}+\gamma k^{2-\epsilon}\right]+Cn
 =o(nk^2)                                                         \tag{8.14}
\]

edges, contradicting `e(G)=nd/2`.  This is a strong obstruction to
obtaining a global reservoir or static support clearing merely from a
well-connected block-intersection graph.  It is **not** an obstruction to
(8.3): these examples lie on its long-cycle side, and (8.8) explicitly
solves them.  Nor does one macroscopic cycle imply that repeated deletions
retain (8.4); that is still the missing universal step.

## 9. What remains and verification

The profile theorem and the cover theorem supply actual uniform `O(n)`
partitions for explicit graph classes, including some very highly
intersecting full-clique systems.  The hereditary Pósa theorem pays only
`O(n(r+mu)/k)` for all stages above block scale, and the block-expansion
theorem gives a long-cycle/block-cut dichotomy for every full regular
system.  These do not prove that an arbitrary union of full clique blocks
has a cheap final remainder: expansion need not survive edge deletion,
(2.2) does not imply the fiber hypothesis, and the nested Hamming example
shows that a cheap long-cycle clearing may leave a genuine multiscale
support obstruction.  Even uniformly expanding block systems need not
supply a global routing reservoir or static linear-support clearing.
The theorem for arbitrary `k`-uniform `r`-regular clique systems, and the
unrestricted Erdős–Gallai statement, remain open here.  None of the
examples is a counterexample to their `O(n)` optimum.

Run

```text
python3 Submission/OverlapDense184ResearchVerify.py
```

The checker exhausts 2,624 partial linear spaces on five points and 81,344
point subsets; checks the Fano plane, affine triple designs, a Berge-girth
control on all 16,383 nonempty subsets, Hamming entropy/occupied-block
bounds, and actual edge-deleted residuals; explicitly peels 16 mixed cycles
through three high-degree phases in a 243-point, 16-blocks-per-point
Berge-triangle-free system; verifies product and complete multipartite
Hamilton partitions and a nested-scale 2D certificate; checks
an explicit 306-point regular two-hub analogue with four 76-point
interiors, including a real 38-cycle cell certificate and 152 cycles for
its union; checks the odd-hub line-graph family at `k=3,5,7`; and checks
the large-construction arithmetic for odd `k=13,...,101`.  It also checks
all regular uniform linear systems on five points and the exact block-cut
transfer, every block cut in an edge-deleted `5 x 5` Hamming control, and
a 625-point mixed-triangle system with `r=5`, `mu=2`, a literal 450-cycle
partition, and three actual mixed-cycle removals.  It checks 24 arbitrary
odd/even complete-cover matching systems, real Fano-plane 2-lift
certificates on 14, 28, and 56 points, and an actual `GF(8)` projective
2-lift on 146 points with `k=r=9`, degree 72, 58 verified cover cycles,
and a 138-point mixed cycle.  The lift checks include numerical spectra,
block cuts, and literal edge ownership.  It also checks unequal-product
strictness and cover-fault controls, and the DFS separator on 603 connected
five-point graphs plus a 21-point low-circumference example.  The small
two-port fixture and the finite 2-lifts are certificates, not enumerations
of the enormous asymptotic constructions.  The checker uses NetworkX and
NumPy.  As usual, finite checks do not prove the infinite statements or the
cited theorems.

`Submission/Spec.lean` retained SHA-256
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
