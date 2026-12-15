# Heavy cycles via twin-class detachment and integral circulation

## Status

The universal integral statement in the question remains **unresolved**.  In particular, this note does not give constants `c,K` for all even graphs, nor a superlinear unrestricted counterexample for every `c>0`.  It proves full **integral** 1-heavy refactorizations for unbounded regular and certain nonregular twin-class families, an `O(L^2 n)` integral remainder in further nonregular families, and a separate exact **fractional** heavy-cycle partition for a thick-twin class.  The fractional theorem is not used as if it were an integral rounding theorem.  No claim of literature priority is made.  `Submission/Spec.lean` was not edited.

All degrees `D_v` and cycle weights are taken in the original graph.  The construction chooses all its cycles simultaneously; it does not select from a fixed fractional support or rely on maximality.

## 1. Twin graphs and their amalgamation

Let `H` be a connected simple graph.  Replace each vertex `v` by a nonempty fiber of `N_v` vertices; make the fiber a clique if `epsilon_v=1`, or independent if `epsilon_v=0`; and put all possible edges between fibers `u,v` precisely when `uv` is an edge of `H`.  Denote the resulting simple graph by `G`.  The original degree in fiber `v` is

\[
 D_v=\epsilon_v(N_v-1)+\sum_{u\sim v}N_u,\quad
 n=\sum_v N_v,\quad\Delta=\max_v D_v.
\]

We normally assume `G` has at least three vertices and at least one edge.  The connected case with at least two fibers automatically has no isolated vertices; a single clique fiber is also allowed.  The one-vertex independent graph is trivial.

Form the multigraph `Q` by amalgamating each fiber.  It has

\[
 m_Q(u,v)=N_uN_v\quad(uv\in E(H)),\qquad
 \ell_Q(v)=\epsilon_v\binom{N_v}{2},\qquad
 d_Q(v)=N_vD_v.
\]

Loops count twice in degrees.  The following is the needed part of the simultaneous colored detachment theorem of Bahmanian--Rodger, *Multiply Balanced Edge Colorings of Multigraphs*, Theorem 2, `/corpus/src/1710.03836/Multiply_Balanced_Edge_Colorings_of_Multigraphs.tex:75-84`.  When an edge-colored multigraph is detached with `N_v` clones at `v`, each total pair multiplicity is rounded from the corresponding total multiplicity divided by `N_u N_v`, and each pair in one fiber is rounded from `ell(v)/binom(N_v,2)`.  Each color-degree at a clone is rounded from the old color-degree divided by `N_v`.  If all those degree/clone ratios in a color are even integers, the number of components of its edge-induced support is preserved.  A vertex with one clone must have no loops; here it does not.  The colors are detached **simultaneously**.  Since all total pair averages are 0 or 1, the detached uncolored graph is precisely the original simple twin graph.

### Whole-fiber template lemma

Suppose an arbitrary collection of connected edge-colored submultigraphs `Q_i` fits edge-disjointly into `Q` and satisfies, for every `i,v`,

\[
 d_{Q_i}(v)\in\{0,2N_v\},\qquad
 \sum_{v:d_{Q_i}(v)>0}\frac{N_v}{D_v}\ge c.                 \tag{1}
\]

Add the remaining multiedges as one further, unrestricted color.  Simultaneous detachment gives pairwise edge-disjoint actual simple `c`-heavy cycles, with exactly `|E(Q)|-sum_i |E(Q_i)|` leftover edges.  Indeed, each selected color has degree 2 on every clone of a participating fiber and zero on all other clones; its edge support remains connected.  Thus it is a single simple cycle, and its original mass is the sum in (1).  In particular, no preselected cycles need survive.

Conversely, any actual cycle that uses either all or none of each fiber contracts to such a template.  Thus this is an exact packing reformulation **for whole-fiber cycles**.  Taking every fiber to have size 1 recovers the original difficulty, so the lemma itself is not a universal solution.

## 2. Integral Hamilton refactorization

Assume that `G` is `D`-regular, `D>0` is even, and put `q=D/2`.  Let `floor(Q/q)` be the multigraph obtained by taking the floor of each loop and cross-edge multiplicity of `Q` divided by `q`.

### Theorem A

If `floor(Q/q)` contains a connected, spanning, even submultigraph `F`, then `G` has a full edge partition into `q` Hamilton cycles.  Every such cycle has original mass `n/D>1`.

The graph `F` can use loops, and its multiplicities are bounded by those in `floor(Q/q)`.  For a one-vertex quotient, a zero-edge `F` is interpreted in the usual connected one-vertex sense; the proof still works for the nontrivial clique.

**Proof.**  Put one copy of `F` in each of `q` colors.  The remaining multigraph `R=Q-qF` is even, and at each base vertex

\[
 d_R(v)=q(2N_v-d_F(v))=2q b_v,\qquad
 b_v=N_v-d_F(v)/2\ge0.                                    \tag{2}
\]

We claim that any even multigraph with degrees `2q b_v` can be partitioned into `q` even color classes each of degree exactly `2b_v` at `v`.  Orient every component along an Euler tour, counting a loop once in and once out.  Thus the resulting directed multigraph has indegree and outdegree `q b_v`.  Split each vertex into an input and an output, with an internal arc of exact flow `b_v`, and put capacity equal to the available multiplicity on each original directed arc.  One `q`th of the oriented multigraph is a feasible fractional circulation.  Integral circulation therefore gives a directed submultigraph with indegree and outdegree exactly `b_v`.  Delete it and repeat with `q-1` colors.  This is the exact-degree case of an evenly equitable coloring, proved here directly by integral network flow; loops cause no difficulty.

Apply the claim to `R`, and add one copy of `F` to each color.  Each color is connected and has degree `2N_v` at every base vertex.  The whole-fiber template lemma gives `q` Hamilton cycles partitioning every edge.  When the quotient has one vertex, each color has positive degree and hence connected edge support on that vertex.  Since `G` is simple, `D<=n-1`; its Hamilton cycles have mass `n/D>1`.  ∎

Equivalently, `G` is Hamilton-decomposable if and only if `Q` admits a partition into `q` connected spanning even multigraphs of degrees `2N_v`: one direction contracts actual Hamilton cycles, and the other is the whole-fiber lemma.  Theorem A is a useful *sufficient* way of obtaining such a partition, not a characterization by the single backbone `F`.

### Explicit sufficient conditions

Let `R_cross` have multiplicity `floor(N_u N_v/q)` on each base edge and no loops.

* If `R_cross` contains two edge-disjoint spanning trees, Theorem A applies.  To see this without a further theorem, take one tree `T_1` and the unique subset of the other tree whose odd-degree set is the odd-degree set of `T_1`.  Their union is connected, spanning and even.
* In particular, it suffices that the graph on `V(H)` consisting of edges `uv` with `N_u N_v>=D` is connected: each of its edges supplies two parallel edges in `R_cross` and hence two copies of any spanning tree.
* It also suffices that the graph consisting of edges with `N_u N_v>=q` contains a connected spanning even subgraph, because it is a subgraph of `R_cross`.
* If every multiplicity of `Q` is divisible by `q`, one can take `F=Q/q`.  The conditions above do not require this divisibility.

For example, let `H` be connected and `d`-regular and use an equal independent blow-up by `N`.  If `Nd` is even and `N>=d`, the whole graph is Hamilton-decomposable, for arbitrary `H` and unbounded `d`.  If `d` is even, the same conclusion holds already for `N>=d/2`: use the connected even backbone `F=H`.  More generally `N>=d/2` suffices if `H` has two edge-disjoint spanning trees and `Nd` is even.  These claims have no divisibility assumption on `N` beyond the evenness of `Nd`.

A genuinely unequal example is the independent blow-up of `C_8` with cyclic fiber sizes

\[
 (4,4,2,2,4,4,2,2).
\]

It is 6-regular on 24 vertices, with `q=3`.  All cross products are 4, 8 or 16, so none is divisible by 3.  The `>=D` cross-edge graph is disconnected, but every cross product is at least `q` and the original `C_8` is a connected even backbone.  Theorem A gives three Hamilton cycles.  The companion verifier checks an explicit partition into three such cycles; each has original mass 4.

A mixed-clique infinite family is

\[
 G_a=\overline K_{a+1}\vee(K_a\sqcup K_a),\qquad a\ge1.
\]

It has `3a+1` vertices and is `2a`-regular.  The two cross products are `a(a+1)>=2a=D`; hence it has `a` edge-disjoint Hamilton cycles covering all edges.  For `a=3`, the verifier checks three explicit cycles including all clique edges.  The theorem also covers base graphs of arbitrarily large order and arbitrarily small relative density; it is not just a dense-graph assertion.

The hypotheses matter.  For example, form a connected 3-regular base by subdividing one edge in each of two copies of `K_4` and joining the two subdivision vertices by a bridge.  Its 2-fold independent blow-up is 6-regular, but the corresponding cut has only four edges.  Three Hamilton cycles would use at least six cut edges, so a Hamilton decomposition is impossible.  This does **not** rule out a packing by nonspanning heavy cycles with an `O(n)` remainder, and it is not a counterexample to the original statement.

### Transfer to overlapping cells

As one corollary, suppose an arbitrary host `G` is edge-partitioned into structured regular even cells `F_i`, each satisfying Theorem A with positive degree, plus an exceptional set `E_0`.  The cells may overlap arbitrarily in vertices.  Put

\[
 M_v=\max_i d_{F_i}(v)\ \text{(or 0 if none)},\qquad
 I=\sum_v(D_v-M_v).
\]

For `0<c<1`, retain a cell's entire Hamilton partition if its original host mass `sum_{v in F_i} 1/D_v` is at least `c`, and otherwise discard the cell.  The original-heavy **integral** residual has at most

\[
 |E_0|+\frac{I}{1-c}                                      \tag{3}
\]

edges.  For completeness: if `F_i` has local degree `b_i` and order `h_i`, a discarded cell obeys

\[
 P_i:=\sum_{v\in F_i} b_i(1-b_i/D_v)
       > (1-c)b_i h_i=2(1-c)|E(F_i)|,
\]

because `h_i>b_i`.  At a host vertex, `sum_i b_i<=D_v` and `sum_i b_i^2>=M_v^2`, so `sum_i P_i<=2I`.  This proves (3).  This is an application of the original-degree/overlap accounting in `HeavyPackingGlobal184Research.md`, not a universal bound: no argument here shows that every graph has such cells with `I+|E_0|=O(n)`.

## 3. Integral refactorization at several original degrees

The following separate result drops regularity, at the cost of arithmetic, thickness, and quotient-colorability hypotheses.  All fibers in this section are independent.

### Theorem B

Let `H` be connected and 3-colorable, with at least one edge.  For its independent-fiber blow-up `G`, let `D_v`, `Delta` and `n` be as in §1.  Suppose `Delta` is even and, for some positive integer `L`,

* `L` divides each `N_v`;
* `t_v:=L D_v/Delta` is an integer for every `v`;
* `L^2` divides `q:=Delta/2`; and
* the multigraph on `V(H)` with edge multiplicity `floor(2N_uN_v/Delta)` on `uv` contains a connected, spanning, even submultigraph `F`.

The last condition holds, in particular, if the graph of edges with `N_uN_v>=Delta` is connected: use a doubled spanning tree.  Then `G` is even and has a full integral partition into `q` simple cycles.  Every cycle visits exactly

\[
 r_v:=\frac{N_vD_v}{\Delta}
\]

vertices of fiber `v`, and therefore has original mass exactly `n/Delta>1`.  The degrees can be genuinely unequal, by a factor up to `L`.  The full partition is an unrestricted simultaneous refactorization.

**Proof.**  Write `b_v=N_v/L`, `r_v=t_v b_v` and `q'=q/L^2`.  All are positive integers and `1<=t_v<=L`.  Let `Q'` be the base multigraph with cross multiplicity `b_u b_v` on `uv`.  Its vertex degrees are

\[
 d_{Q'}(v)=\frac{N_vD_v}{L^2}=2q'r_v.                     \tag{B1}
\]

For every base edge `uv`, the multiplicity of `q' F` is at most
`q' (2N_uN_v/Delta)=b_u b_v`, so `q' F` fits in `Q'`.  Likewise,

\[
 d_F(v)\le\sum_{u\sim v}\frac{2N_uN_v}{\Delta}=2r_v.    \tag{B2}
\]

Give each of `q'` colors a copy of `F`.  The remaining multigraph has degree `2q'(r_v-d_F(v)/2)` at `v`.  The exact-degree integral circulation coloring proved in §2 splits those remaining edges into `q'` colors with degree `2r_v-d_F(v)` in each.  Consequently the full `Q'` is partitioned into `q'` connected spanning even multigraphs `M_i`, each with degree `2r_v` at `v`.

For each `M_i` separately, detach vertex `v` into `t_v` role vertices.  The colored-detachment theorem gives one connected role multigraph with degree exactly `2r_v/t_v=2b_v` at each role.  There are no role edges within the same original fiber.  Label these roles by distinct elements `0,...,t_v-1` of `Z/LZ`.

Use a proper 3-coloring of `H`.  For each independent uniformly varying pair `x,y in Z/LZ`, shift the role labels in color classes 1, 2, 3 by `x`, `y`, `x+y`, respectively.  The two shifts on any base edge are jointly uniform, even for composite `L`.  For every `M_i` and every one of the `L^2` shift pairs, make a distinct color by placing its role multigraph on the corresponding `L` slots of each base vertex.  This gives `q' L^2=q` colors.  Each color is connected on its support, with degree `2b_v` on selected slots and 0 on unselected slots.

For a fixed allowed pair of slots of `u,v`, every role edge between `u,v` lands there exactly once over the `L^2` shifts.  Summing over `i`, the total multiplicity on that slot pair is therefore exactly `m_{Q'}(u,v)=b_u b_v`.  Detach each slot into `b_v` clones simultaneously.  Total pair multiplicities become exactly 1 across allowed fiber pairs and 0 elsewhere, so the resulting uncolored graph is `G`.  Each color becomes one connected simple cycle, by degree/clone ratios 0 or 2.  It visits `t_v b_v=r_v` clones of `v`, giving the claimed original mass.  Finally `D_v=2(q/L)t_v` is even, since `L^2|q`.  ∎

For example, for every `s>=1`,

\[
 K_{2s,2s,6s}
\]

is even, has degrees `8s,8s,4s`, and Theorem B with `L=2` gives a full partition into `4s` cycles, each visiting `2s,2s,3s` vertices in the three parts.  Each cycle has length `7s` and original mass `5/4`.  The verifier checks an explicit four-cycle partition when `s=1`.  This example has the repeated smaller parts, so it is not the `a>=c` tripartite integral case recorded in `HeavyResolution184ResearchTripartite.md`.

For an arbitrary quotient one may replace the 3-color shifts by all independent shifts indexed by a proper coloring with `h` colors.  The same proof works if `L^h|q` and, in addition, `L^h` divides every `N_uN_v`; then use `q/L^h` templates and `L^h` shift patterns.  Every role edge hits each fixed pair of slots exactly `L^{h-2}` times, so the final slot-pair multiplicity is still `N_uN_v/L^2`.  These sufficient hypotheses still do not cover arbitrary graphs: taking singleton fibers forces `L=1` and the thick-edge condition fails at nontrivial degree.

### Theorem B-prime: a linear integral remainder without divisibility of `q`

Suppose `H` is connected and either **bipartite**, or 3-colorable with every `b_u b_v` even on `uv in E(H)`, where `b_v=N_v/L`.  Assume `L|N_v`, all `t_v=L D_v/Delta` are integers, and the graph of base edges with `N_uN_v>=Delta` is connected.  The fibers are independent.  No evenness or divisibility assumption on `Delta` is needed.  Then `G` has a packing by actual simple cycles of original mass `n/Delta>1`, leaving strictly fewer than `L^2 n` edges.  Thus, for any fixed `L`, this is a uniform `O(n)` integral remainder theorem for the stated subclass, including its even members.

**Proof.**  Put `r_v=t_v b_v` and `q_0=floor(Delta/(2L^2))`.  Since `r_v<=N_v` and `|E(G)|=(Delta/2) sum_v r_v`, the empty packing suffices if `q_0=0`.  Otherwise let `Q'` have cross multiplicities `b_u b_v` and choose a thick spanning tree `T`.  Applying (B2) to the scaled-quotient subgraph `F=2T` gives `d_T(v)<=r_v`.  Set `theta=2q_0 L^2/Delta<=1`.

We first find a submultigraph `S` of `Q'` with degree `2q_0 r_v` at each `v`, containing `2q_0` copies of each tree edge.  In the bipartite case, reserve these tree edges and impose residual vertex degrees `2q_0(r_v-d_T(v))`.  The fractional vector `theta Q'-2q_0 T` is feasible: on a tree edge, `theta b_u b_v=2q_0 N_uN_v/Delta>=2q_0`; it respects all residual capacities and has exactly the target degrees.  The bipartite capacitated `b`-matching/transportation polytope is integral, so an integral `S` exists.

In the alternative 3-colorable case, orient exactly half the parallel edges in each direction, possible because every `b_u b_v` is even.  The fractional directed circulation `theta Q'` has in- and outdegree `q_0 r_v`, and places at least `q_0` on each direction of every tree edge.  An integral circulation with those vertex degrees and tree lower bounds exists by node splitting.  Forgetting directions gives the desired `S`.

Remove `2q_0 T` from `S`, and apply the exact-degree circulation coloring from §2.  This produces `q_0` connected even base templates of degree `2r_v`.  Repeat verbatim the role detachment and the `L^2` pairwise-independent shifts from Theorem B.  For a slot pair, the selected colors use exactly `m_S(u,v)` of the available `b_u b_v` edges; put the difference into a residual color before simultaneous detachment.  The output consists of `q_0 L^2` edge-disjoint cycles, each containing `r_v` vertices from fiber `v` and having mass `n/Delta`.  If `R=sum_v r_v<=n`, the exact number of leftover edges is

\[
 |E(G)|-q_0L^2R
 =\left(\frac{\Delta}{2}-q_0L^2\right)R<L^2n.
\]

The fractional factor/circulation in this proof is rounded **before** detachment using a totally unimodular flow polytope; the final cycles are an actual integral packing, not a fractional cycle packing.  ∎

For bipartite `H`, the thick-tree assumption can be weakened to the connected even scaled-quotient backbone `F` of Theorem B.  Reserve `q_0 F` instead: `theta Q'-q_0F` is a feasible fractional bipartite factor of even target degrees `q_0(2r_v-d_F(v))`, and all subsequent steps are unchanged.

As a small nondivisible check, take the three-vertex path with fiber sizes `(2,6,10)`.  Its degrees are `(6,12,6)`, `L=2`, and `Delta/2=6` is not divisible by `L^2=4`.  The verifier constructs four actual 1-heavy cycles, each of length 12 and mass `3/2`, leaving 24 edges.  This is a sanity check of the counting; the complete bipartite graph happens to admit stronger decompositions.

## 4. Exact fractional partitions by rounded directed circulations

The next theorem is **fractional only**.  It allows arbitrary, unequal degrees, arbitrary connected quotient `H`, clique or independent fibers, and no divisibility of interface products.

### Theorem C

Let `k>=2` be an integer.  Suppose every cross edge and every nontrivial clique fiber satisfy

\[
 N_uN_v\ge k\Delta\quad(uv\in E(H)),\qquad
 N_v(N_v-1)\ge k\Delta\quad(\epsilon_v=1,\ N_v\ge2).     \tag{4}
\]

Then `G` has an exact fractional partition into actual simple cycles each of original mass strictly greater than

\[
 \frac{k}{k+1}\frac{n}{\Delta}>\frac{k}{k+1}.             \tag{5}
\]

In particular, `k=2` gives zero fractional deficit at threshold `2/3`.  If `n/Delta >= (k+1)/k`, it gives zero fractional deficit at threshold 1.  By the signed packing dual, every feasible dual for these thresholds has total at most zero, even when its negative entries are arbitrarily weak.

**Proof.**  For every quotient edge `uv`, make the two directed arcs with real flow `x_{uv}=x_{vu}=N_uN_v/Delta`.  For each clique fiber make one directed loop with flow `x_{vv}=N_v(N_v-1)/Delta`; omit a zero loop.  The total incoming and outgoing flow at `v` is

\[
 x_v^{\rm out}=N_vD_v/\Delta\le N_v.                     \tag{6}
\]

Consider directed circulations `z` with each arc between `floor(x_a)` and `ceil(x_a)` and outdegree at `v` at most `N_v`.  The real vector `x` is feasible.  This is a bounded integral circulation polytope: split each vertex into input and output, use an internal arc of capacity `N_v`, and put the stated integer bounds on the other arcs.  Integral network-flow theory expresses `x` as a finite convex combination of integer feasible circulations `z`.

Every present arc has `x_a>=k`, so each integer `z_a>=floor(x_a)>=k`; in particular, each cross interface occurs in both directions and the directed support is connected.  The graph has a directed Euler tour.  If `r_v=sum_u z_{vu}`, it visits `v` exactly `r_v<=N_v` times; assign distinct clones of `v` to those occurrences.  This lifts the tour to a simple cycle.  Its length is at least four if there is a cross interface.  In the one-fiber clique case the tour has length `N_v>=3`; the excluded one-edge graph is not being claimed.  Loops become edges between different clone occurrences.

For `x_a>=k`, `floor(x_a)>k x_a/(k+1)`.  Hence every lifted cycle satisfies

\[
 W_G(C)=\sum_v\frac{r_v}{D_v}
 >\frac{k}{k+1}\sum_v\frac{N_v}{\Delta}
 =\frac{k}{k+1}\frac n\Delta,
\]

which proves (5), since a nonempty simple graph has `Delta<=n-1`.

Finally average the lifted cycle over independent uniform permutations of the clones in each fiber.  The expected number of tour edges on interface `uv` is `2N_uN_v/Delta`; for a clique fiber it is `N_v(N_v-1)/Delta`.  Consequently every actual cross or clique edge is included with probability exactly `2/Delta`.  Multiplying this distribution by `Delta/2` loads **every actual edge exactly once**, proving the fractional partition.  ∎

### A connected thick skeleton with arbitrary other interfaces

The same fractional argument permits arbitrarily thin other interfaces.  Assume `H` has at least three vertices, and that the base graph `H_+` of edges with `N_uN_v>=Delta` is connected.  Put

\[
 D_v^+=\sum_{u:uv\in E(H_+)}N_u,\qquad
 \beta=\min_v D_v^+/D_v>0.
\]

Use the circulation polytope from the proof, now allowing an arc with `x_a<1` to round to 0 or 1.  Both directions of every `H_+` edge remain present in every integer circulation, so each template is connected and has length at least 4.  On every such arc `floor(x_a)>x_a/2`.  Consequently each lifted cycle satisfies

\[
 W_G(C)>\frac1{2\Delta}\sum_v N_v\frac{D_v^+}{D_v}
       \ge\frac{\beta n}{2\Delta}>\frac\beta2.
\]

The expected edge loads are unchanged, including on all thin interfaces and clique edges, so the resulting partition is **fractional and exact**.  If `beta` is bounded below by an absolute constant, this yields an exact fractional partition at a fixed positive threshold, but it gives no integral rounding theorem.  A one-edge quotient requires separate care to avoid a two-edge closed walk; it is not claimed in this corollary.

For an independent equal blow-up of an arbitrary connected base of maximum degree `d`, condition (4) holds as soon as `N>=kd`; in particular `N>=2d` gives an exact fractional `2/3`-heavy partition, and already gives an exact fractional 1-heavy partition when `|V(H)|>=3d/2`.  This requires neither regularity of the base nor divisibility of `N`.

The verifier also checks a concrete, nonregular, nondivisible circulation mixture on `K_{5,6,7}`.  Its three explicitly lifted cycles are actually 1-heavy, and the mixture has uniform expected edge load.  The graph has odd-degree vertices, so it cannot have a full **integral** cycle partition; this illustrates why the convex circulation mixture is not an integral refactorization.  It is not offered as a counterexample to the even-graph `O(n)` statement.

## 5. A degree-retention peeling bound

For later reductions, let `F` be any `q` deleted edges of any graph `G`, and let `0<alpha<1/2`.  Starting from `G-F`, repeatedly remove all remaining incident edges of a **nonisolated** vertex whose current degree is less than `alpha d_G(v)`.  At termination every nonisolated remaining vertex retains at least the `alpha` fraction of its original degree, and the total number of deleted edges is at most

\[
 \frac{q}{1-2\alpha}.                                      \tag{7}
\]

Indeed, if `t` additional edges were removed, a peeled vertex's then-current degree is at most `alpha/(1-alpha)` times its number of incidences lost earlier.  Summed over peeled vertices, the original `q` edges are counted at most twice and each of the further `t` edges at most once.  Thus

\[
 t\le \frac{\alpha}{1-\alpha}(2q+t),
\]

which gives (7).  This is only a degree-retention lemma: the peeling generally destroys evenness, and a parity repair can cost additional edges or destroy the retention property.  It does not establish a universal heavy packing or cancel weak signed-dual credits.

## 6. Verification and remaining gap

`HeavyTwinCirculation184ResearchVerify.py` checks the two explicit Hamilton partitions, a full `K_{2,2,6}` partition, its role-slot balancing formulas for `s=1,...,30`, the nondivisible bipartite four-cycle packing, formulas for the mixed infinite family, actual Euler-tour lifts of the three exact rational `K_{5,6,7}` templates, the expected edge-load identities, a `K_{2,3,8}` mixture with a thin interface, a clique-loop circulation, and deterministic random instances of (7).  These are sanity checks, not replacements for the detachment and integral-circulation theorems.

The unresolved issue remains global integral refactorization for arbitrary even graphs, or an unrestricted superlinear obstruction at every small threshold.  The quotient criterion is tautological for singleton fibers, the thick-interface assumptions exclude arbitrary graphs, and Theorem C is explicitly fractional.  In particular, none of these results justifies rounding an arbitrary fractional heavy-cycle support.
