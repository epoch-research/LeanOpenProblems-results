# Original-degree heavy packing: block LP, parity, and global switches

## Status and main results

**Erdős–Gallai remains unsolved here.** I do not prove that some fixed
`c<1/4` works for all even simple graphs, and I do not construct a family
for which every `c`-heavy packing leaves superlinearly many edges. No Lean
claim is made and `Submission/Spec.lean` was not modified. All results below
are mathematical proofs, not consequences of the desired conjecture.

The principal results are deliberately separated by scope:

1. **A genuine LP theorem for restricted classes.** For every `0<c<1`, if
   every block of an even graph is edge-transitive, the original-`c`-heavy
   fractional packing LP has deficit at most `2(n-cc(G))/(1-c)`. If all
   blocks are regular, this improves to `(n-cc(G))/(1-c)`. More generally,
   edge-disjoint connected bridgeless edge-transitive cells may overlap at
   vertices: if `I=sum_v(d_G(v)-max_i d_{F_i}(v))`, their deficit is at most
   `2I/(1-c)`, or `I/(1-c)` for regular cells. The constructed fractional
   residual is itself a nonnegative sum of actual simple cycles, so it also
   satisfies *every* single-edge cut-parity inequality. The hypotheses are
   not established for arbitrary graphs and do not give general rounding.
2. **Integral transfer for concrete classes.** The same transfer is
   integral when each block or cell has an appropriate locally heavy
   integral cycle partition. This includes arbitrary block trees whose
   blocks are even complete bipartite graphs or even-regular
   Hamilton-decomposable graphs, as well as overlapping cells with `I=O(n)`.
   For all sufficiently large regular blocks of degree at least half their
   order, a published Hamilton-decomposition theorem supplies the latter
   hypothesis. The leftover bound is linear; no compatibility across shared
   vertices is assumed away.
3. **A global refactorization with zero deficit.** An explicit cyclic
   path/ear exchange replaces `m` overlapping-on-vertices, edge-disjoint
   cycles at once by `L+1` new simple cycles, with exactly the same edge
   union. For every fixed `0<c<1/4`, it gives an even graph with a single
   large nonregular block and a *full block-locally 1-heavy integral
   partition* whose original-heavy members leave `Theta(n^2)` edges.
   The exchange produces a full original-`c`-heavy partition. Thus simply
   retaining the originally heavy members of a fixed local solution can
   fail quadratically even at `c=1/5`; the graph is not a counterexample to
   the unrestricted packing goal. A separate explicit voltage switch on a
   non-edge-transitive block replaces one Hamilton cycle and `n/3` light
   triangles by two 1-heavy Hamilton cycles.
4. **Heavy-aware global matching of cubic supports.** We adapt the
   whole-block matching switch from `CoverGlobal184Research.md`: its
   optimized matching excess gives an explicit bound on *light edges*, not
   just on the number of output factors. It rounds the prior Paley
   two-fold covers to optimal Hamilton partitions with zero residual,
   although fixed-support rounding leaves `Theta(n^2)` edges. The required
   matching bound is not established for arbitrary fractional supports.
5. **Parity can change the LP optimum.** On the prior nine-vertex block
   construction at `c=1/5`, the exact unconstrained fractional deficit is
   `k`, but the integral optimum and the LP strengthened by all
   single-edge cut-parity inequalities both equal `3k`. The proof includes
   the global cuts through the attached branches, not merely a parity
   assertion inside an isolated block.

The separately supplied `HeavyPackingGlobal184ResearchVerify.py` checks
actual cycles, weights and edge multiplicities, including the prior block,
maximal-packing, and Paley examples. Finite computations do not prove the
universal statements or the asymptotic constructions.

## 1. LP, original weights, and parity

Let `G` be a finite simple graph with `n` vertices, `r=n-cc(G)`, where
isolated vertices are included in `cc(G)`, and original degree `D_v`.
Write `n_+` for the number of nonisolated vertices. For a simple cycle `C`,

\[
 W_G(C)=\sum_{v\in C}\frac1{D_v},\qquad
 a_{uv}=\frac12\left(\frac1{D_u}+\frac1{D_v}\right).
\]

Thus `a(C)=W_G(C)` and `sum_e a_e=n_+/2`. A fractional original-`c`-heavy
packing has variables `x_C>=0` for cycles with `W_G(C)>=c` and edge
capacities `sum_{C contains e} x_C<=1`. Put

\[
 z_e=1-\sum_{C\ni e}x_C,\qquad
 p_c(G)=\min\sum_e z_e.                                      \tag{1}
\]

The same potential bound as for an integral packing gives

\[
 \sum_C x_C\le n_+/(2c).                                      \tag{2}
\]

The finite LP has the useful **signed** dual

\[
 p_c(G)=\max\left\{\sum_e y_e:\ y_e\le1,\quad
                  \sum_{e\in C}y_e\le0\ \text{for every $c$-heavy }C
            \right\}.                                        \tag{3}
\]

The `y_e` have no lower bound; imposing nonnegativity would change the LP.
Equation (3) follows directly from the equality form of (1), whose
singleton residual variables have cost one.

For an **integral** packing in an even graph, the actual residual `R` is
even, since cycles have even incidence at every vertex. In particular
`|R|` is either zero or at least three. It can be partitioned into at most
`floor(|R|/3)` simple cycles; using its edges as singletons is also valid.
An arbitrary fractional residual need not be even and need not lie in the
convex hull of even edge sets. A necessary inequality for every cut and
`e in delta(U)` is

\[
 z_e\le\sum_{f\in\delta(U)\setminus\{e\}} z_f.               \tag{4}
\]

Every even edge set crosses a cut evenly, so its incidence vector satisfies
(4). The inequality also holds whenever `z` is a nonnegative combination of
simple-cycle incidence vectors, which we call the **cycle cone**. Membership
in this cone should not be confused with membership in the convex hull of
even subgraphs, nor with integral rounding.

The proposed universal implication is valid: if a fixed `c>0` always
admits an integral packing with `|R|<=K n` in even graphs, then (2) and the
even residual give a linear cycle partition. For an arbitrary graph `H`,
choose a spanning forest and mark a forest edge when the subtree below it
contains an odd number of odd-degree vertices of `H`. The marked set `J`
has odd-degree boundary exactly the odd-degree vertex set of `H`, since
each component has an even number of odd-degree vertices. Thus `H-J` is even
and `|J|<=n-cc(H)`. Apply the hypothetical even-graph theorem to `H-J`,
then add the edges of `J` as singletons: at most
`n/(2c)+K n/3+n-cc(H)` pieces suffice. The transfer results below prove the
hypothesis only for explicit classes, not for arbitrary `G`.

## 2. A block transfer theorem with exact constants

A block is a maximal 2-vertex-connected edge block; for an even graph there
are no bridge blocks. Every simple cycle lies in one block, and every block
of an even graph is even. The latter follows by decomposing `G` into simple
cycles without imposing any bound on their number. Blocks may share
articulation vertices but never edges.

For a block `B`, write `b_v=d_B(v)>0`, `delta_B=min_v b_v`,
`Delta_B=max_v b_v`, and

\[
 p_{B,v}=1-b_v/D_v,\qquad
 P_B=\sum_{v\in B} b_vp_{B,v}.                               \tag{5}
\]

In this section all vertex weights on `B` denoted by `W_B` mean `1/b_v`,
while `W_G` always means the fixed original weights `1/D_v`.

### Root accounting

Root the block-vertex incidence tree of each nontrivial connected component
at a vertex. Let `p(B)` be the parent vertex of block `B`, and set

\[
 S=\sum_B d_B(p(B)).
\]

Then

\[
 \sum_B(|V(B)|-1)=r,\qquad S\le r,\qquad \sum_B P_B\le2S\le2r. \tag{6}
\]

Indeed, every vertex of a block except its parent is introduced exactly
once, and simplicity gives `d_B(p(B))<=|B|-1`. For a nonparent vertex
`v` of `B`, all edges at `v` outside `B` lie in child blocks of `v`; their
summed degrees, over all such `v,B`, are at most `S`. Since

\[
 b_vp_{B,v}=b_v(D_v-b_v)/D_v\le D_v-b_v,
\]

these nonparent terms sum to at most `S`. The parent terms sum to at most
`S` as well, because `p_{B,v}<=1`. This proves (6), including isolated
vertices and with no charge for merely sharing a vertex.

### Theorem 2.1: fractional and integral transfer

Fix `0<c<s` and put `lambda=1-c/s`. In every block `B`, suppose we have a
fractional packing of actual simple cycles of local weight at least `s`.
Let `D_0` be the sum of its local fractional edge deficits over the blocks.
The local packings may be integral. Discard from them every cycle with
`W_G(C)<c`, and keep the others.

For each block use either of the following valid constants:

* For an arbitrary block, `beta_B=Delta_B/(2 delta_B)`.
* If `B` is regular, `beta_B=1/2`.
* If `B` is bipartite and semiregular, with respective part-degrees `a,b`,
  `beta_B=max(a,b)/(a+b)<1`.

Then the resulting original-heavy packing is feasible and its deficit is
at most

\[
 \boxed{\displaystyle
 D_0+\frac1\lambda\sum_B\beta_B P_B
     \le D_0+\frac{2\beta_{\max}}\lambda\,r.}                \tag{7}
\]

Here `beta_max=max_B beta_B`, with `beta_max=0` if there are no blocks.
In particular, if all blocks have `Delta_B/delta_B<=R`, the extra loss is
at most `R r/lambda`; for regular blocks it is at most `r/lambda`; for
regular or semiregular bipartite blocks it is at most `2r/lambda`.

If all local packings are integral, so is the output, and its residual is
an even subgraph of `G`. If the local fractional deficits are all zero,
the *fractional* residual is the nonnegative combination of the discarded
simple cycles, hence belongs to the cycle cone and satisfies (4). More
generally this conclusion also holds when the initial local residual
vectors are themselves in the cycle cone.

**Proof.** Let `x_C` denote a local coefficient. Edge capacities imply

\[
 \sum_{C\ni v}x_C\le b_v/2                                  \tag{8}
\]

because a simple cycle has two incident edges at every vertex it visits.
For any discarded `C`, `W_B(C)>=s` and `W_G(C)<c`, so

\[
 \sum_{v\in C}\frac{p_{B,v}}{b_v}
   =W_B(C)-W_G(C)>\lambda W_B(C).                            \tag{9}
\]

In an arbitrary block, `W_B(C)>=|C|/Delta_B` and the left side of (9) is at
most `sum_C p_{B,v}/delta_B`. Therefore

\[
 |C|<\frac{\Delta_B}{\lambda\delta_B}\sum_{v\in C}p_{B,v}.
\]

Multiply by `x_C` and sum over discarded cycles, using (8). This bounds
their total edge-capacity loss by `beta_B P_B/lambda` for
`beta_B=Delta_B/(2delta_B)`.

For a regular block, every cycle has `W_B(C)=q_B|C|` with `q_B=1/d_B`.
For a semiregular bipartite block, every cycle alternates between the two
parts and has

\[
 W_B(C)=q_B|C|,\qquad q_B=\tfrac12(1/a+1/b).
\]

Using (9) and then (8), the discarded edge-capacity loss is at most

\[
 \frac{1}{2\lambda q_B}\sum_{v\in B}p_{B,v}
 \le\frac{\beta_B}{\lambda}\sum_{v\in B}b_vp_{B,v},
\]

with the stated regular or semiregular `beta_B`. Blocks are edge-disjoint,
so their kept cycles satisfy the original edge capacities even when their
vertices meet. Adding the original local deficit `D_0` and using (6) gives
(7). The parity and cycle-cone statements follow from the displayed
construction, not from a fractional parity assumption. ∎

### Corollary 2.2: an unconditional edge-transitive-block LP theorem

If every block of an even graph is edge-transitive, then for `0<c<1`,

\[
 \boxed{p_c(G)\le 2r/(1-c).}                                 \tag{10}
\]

There is a solution with residual in the cycle cone, so (10) remains valid
for the LP strengthened by all inequalities (4). If all blocks are regular,
replace the factor `2` by `1`. These are statements about fractional
**edge deficit**, not about integral packings.

**Proof.** Consider one block `B` with `b` vertices. Give an edge `uv`
weight `a^B_{uv}=(1/b_u+1/b_v)/2`. The Bondy–Fan theorem for a weighted
2-edge-connected graph gives a simple cycle `C` with

\[
 W_B(C)=a^B(C)\ge\frac{2a^B(E(B))}{b-1}=\frac b{b-1}>1.
\]

The stated theorem is in `/corpus/src/1911.07778/introduction.tex:50-53`.
Uniformly average the images of `C` under `Aut(B)`. Every image remains
locally 1-heavy. Edge transitivity makes each edge appear with the same
positive probability `p=|C|/|E(B)|`; multiply the distribution by `1/p`.
This is an exact fractional partition of the edges of `B` by local
1-heavy cycles.

A connected edge-transitive graph is regular or semiregular bipartite:
the unordered degree pair at every edge is the same; if its two entries
are unequal, adjacent vertices always belong to opposite degree classes.
Apply Theorem 2.1 with `s=1`, `D_0=0`, and the corresponding `beta_B`. ∎

This proof does not choose a compatible *integral* orbit. Section 3.2
gives a small edge-transitive example where an exact heavy fractional
Hamilton partition has cost two but integral cost three.

### Corollary 2.3: concrete integral classes

Suppose each block of an even graph is either

* an even-regular graph with a Hamilton decomposition; or
* `K_{a,b}` with `a,b` even and at least two.

Then, for every `0<c<1`, there is an original-`c`-heavy **integral** packing
with

\[
 |R|\le 2r/(1-c),\qquad \#\text{packed cycles}\le n_+/(2c).  \tag{11}
\]

All its original edges therefore have a cycle/edge partition with at most
`n_+/(2c)+2r/(1-c)` pieces; for even `G`, the residual can instead be
partitioned into at most `floor(|R|/3)` cycles.

**Proof.** In the regular case use its Hamilton decomposition: each
Hamilton cycle has `W_B=|V(B)|/d_B>1`. For `K_{a,b}`, assume `a<=b`, label
its parts `A_0,...,A_{a-1}` and `B_0,...,B_{b-1}`, and use, for
`j=0,...,b/2-1`,

\[
 A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{a-1},B_{2j+a-1},A_0.     \tag{12}
\]

All indices of `B` are modulo `b`. These are simple cycles. At each `A_i`
the two `B` offsets have opposite parity (including the closing edge at
`A_0` because `a` is even), so the even translations use every edge at
`A_i` exactly once. Every such cycle has local mass `1+a/b>1`. Thus all
blocks have exact local integral partitions at `s=1`, and (7) gives (11).
∎

For another concrete application, Csaba–Kühn–Lo–Osthus–Treglown prove that
there is an absolute `b_0` such that every `d`-regular graph on `b>=b_0`
vertices with `d>=floor(b/2)` decomposes into Hamilton cycles and at most
one perfect matching (`/corpus/src/1401.4159/1factrevision.tex:174-180`).
When `d` is even the matching cannot occur. Hence, if every block is
regular and this degree condition holds for the blocks of order at least
`b_0`, then leaving the smaller blocks entirely unselected and applying
Theorem 2.1 gives

\[
 |R|\le\left(\frac{b_0-1}{2}+\frac1{1-c}\right)r.
\]

Here `sum_{small B}|E(B)| <= (b_0-1)r/2`; no unproved Hamilton-decomposition
claim for small blocks is used.

### 2.4 An overlap-budget transfer beyond blocks

The same argument is not limited to block trees. Partition `E(G)` into
edge-disjoint nonempty graphs `F_1,...,F_h`, whose vertex sets may overlap
arbitrarily; remove isolated vertices from their declared vertex sets. Let
`d_i(v)=d_{F_i}(v)`, with `d_i(v)=0` outside `F_i`, and write

\[
 M_v=\max_i d_i(v),\quad
 I=\sum_{v:D_v>0}(D_v-M_v),\quad
 P_i=\sum_{v\in F_i}d_i(v)\left(1-\frac{d_i(v)}{D_v}\right). \tag{12a}
\]

For an edgeless graph take `I=0`. These definitions apply even if `G` is
not even. A cycle in `F_i` has local mass `W_{F_i}(C)=sum_{v in C}1/d_i(v)`.
Assume each `F_i` has a local-`s`-heavy fractional cycle packing, with
total local deficit `D_0`. Define `beta_i` by the same arbitrary,
regular, or semiregular-bipartite formulas as in Theorem 2.1. Keeping only
cycles of original mass at least `c`, where `0<c<s`, gives

\[
 \boxed{\displaystyle
 D_{\rm out}\le D_0+\frac{\sum_i\beta_iP_i}{1-c/s}
 \le D_0+\frac{2\beta_{\max}I}{1-c/s}.}                    \tag{12b}
\]

Here `D_out` is the resulting total fractional edge deficit, and
`beta_max=0` when there are no cells. The output is integral if the cell
solutions are integral. If `G` is even, its integral residual is even
regardless of how the cells meet. If the cell fractional deficits are zero,
its fractional residual is a nonnegative sum of discarded cycles and
satisfies all cut inequalities (4).

**Proof.** The derivation of the local loss bound `beta_i P_i/(1-c/s)` in
Theorem 2.1 uses only the cell's edge capacities and degrees, not the fact
that it is a block. Cells share no edges, so these local packings are
simultaneously feasible. At a nonisolated vertex,

\[
 M_v^2\le\sum_i d_i(v)^2\le M_vD_v,
\]

and consequently

\[
 D_v-M_v\le D_v-\frac{\sum_i d_i(v)^2}{D_v}
 \le2(D_v-M_v).
\]

Summing gives `I<=sum_i P_i<=2I`, proving (12b). The integral and
cycle-cone conclusions follow from the construction. ∎

In particular, if every cell is connected, bridgeless, and edge-transitive,
the Bondy--Fan/orbit argument of Corollary 2.2 gives exact locally
1-heavy fractional partitions, and for `0<c<1`

\[
 \boxed{p_c(G)\le\frac{2I}{1-c};\quad
        p_c(G)\le\frac{I}{1-c}\ \text{if all cells are regular}.} \tag{12c}
\]

The constructed residual lies in the cycle cone. For cells admitting exact
locally 1-heavy *integral* partitions, (12b) instead gives an integral
packing. If the cells are the original blocks, compare each non-root
vertex's maximum cell degree with its degree in its parent block; for a root
use `D_v-M_v<=D_v`. Summing child-block degrees gives `I<=S<=r`. Thus (12c)
recovers (10), and can give an even smaller instance-specific bound.

The condition `I=O(n)` is a checkable sufficient structural hypothesis
that allows shared vertices well beyond block intersections; it is **not**
proved for arbitrary graphs. In particular, decomposing an even graph into
individual cycle cells gives `I=2|E(G)|-2n_+`, which is quadratic in a dense
graph. No universal theorem follows from taking an arbitrary cell partition.

### Compatibility across odd-degree cells

Take two `K_{2,9}` cells sharing their two-vertex part `{x,y}` and with
otherwise disjoint vertices. At seven of the nine other vertices of each
cell attach eight private triangles. The resulting even graph has `n=244`,
`d_G(x)=d_G(y)=18`, degree 18 at each padded core vertex, and degree 2 at
every other vertex; its overlap budget is `I=242`.

At `c=1/5`, every four-cycle in the combined `K_{2,18}` has original mass
at least `2/9>1/5`. Yet neither `K_{2,9}` admits an integral partition into
its own cycles: its degree at `x` and `y` is odd, whereas every cycle
contributes degree two. Any such support-only packing leaves at least two
edges in each cell. Pair eight of the nine vertices inside each cell into
four four-cycles; the two unpaired vertices, one in each cell, yield one
**mixed** four-cycle covering the remaining four edges. Together with the
112 private triangles these nine four-cycles partition `G` with zero
residual. This is a genuine parity-compatible cross-cell switch, not a
per-cell evenness assumption.

At the different threshold `c=1/2`, give each of the `36` four-cycles of
each `K_{2,9}` coefficient `1/8`. This is an exact locally 1-heavy
fractional partition. Discarding the cycles with two padded vertices leaves
fractional residual `3/4` on each of 28 core edges, total 21, and zero on
all other edges. The number 21 is the deficit of this constructed solution,
not a claim about the optimum. It directly tests semiregular transfer with
odd local degrees and a cycle-cone residual.

### An explicit overlapping-cell global exchange

Let `a=6q` for odd `q>=1`, and let `G` be `K_{a,a}` with a factor of disjoint
triangles added inside each part. Then `n=2a`, every vertex has degree
`a+2`, and the cells consisting of `K_{a,a}` and the individual triangles
have

\[
 I=2n,\qquad \sum_i P_i=\frac{4an}{a+2}.                    \tag{12d}
\]

This is a single 2-connected block, but it is not edge-transitive: a side
edge lies in `a+1` triangles, while a cross edge lies in four. Use (12) for
a local Hamilton partition of the cross cell and one cycle for each
triangle cell. For any fixed `0<c<1` and sufficiently large `q`, every
triangle has original mass `3/(a+2)<c`, while every cross Hamilton cycle
has mass `2a/(a+2)>1`. Retaining that local support therefore leaves exactly
`n` edges, and (12b) accounts for them. They are not a lower bound on the
unrestricted packing: the following simultaneous switch partitions *all*
edges into 1-heavy Hamilton cycles.

Use base vertices `X_i,Y_i`, `i in Z/6Z`. Take the cross Hamilton cycle

```text
H0: X0 Y0 X1 Y1 X2 Y2 X3 Y3 X4 Y4 X5 Y5
```

and the four triangles `X0X1X2`, `X3X4X5`, `Y0Y2Y4`, `Y1Y3Y5`.
All choices of triangle factors in the original complete bipartite graph
are equivalent under independent permutations of its two parts. A direct
edge check shows that this base union is also partitioned by

```text
R0: X0 Y0 Y4 Y2 X3 X5 X4 Y3 Y5 Y1 X1 X2
B0: X0 Y5 X5 Y4 X4 X3 Y3 Y1 X2 Y2 Y0 X1
```

(all displayed sequences close at their first vertex). Give the directed
cross edges `X0->Y0` and `X3->Y3` voltage `+1` in `Z/qZ` and every other
base edge voltage zero, reversing signs on reversed edges. The net voltages
of `H0,R0,B0` in the displayed orientations are respectively `2,1,1`.
Because `q` is odd, each lift is **one** simple Hamilton cycle on `2a`
vertices, while the triangle edges lift to the stated triangle factors.
For even `q`, the `H0` lift instead has two components, so this particular
switch does not give the claimed Hamilton partition. The two lifted cycles
from `R0,B0` exactly partition the lifted `H0` plus all triangle edges.

Relabel the part vertices in the alternating order of the lifted `H0` and
apply (12), so that `H0` is one member of a Hamilton partition of
`K_{a,a}`. Replacing that member and all triangles by the two lifted cycles
leaves the other cross cycles untouched. The resulting `a/2+1` Hamilton
cycles partition `G`, all with original mass `2a/(a+2)>1`; the count is
optimal even allowing singleton edges because `|E(G)|/n=a/2+1`. This is an
actual global exchange on a non-edge-transitive block, not a claim that
arbitrary overlapping cells can be rounded.

### Sharp order and the `c=1` boundary

For each fixed `0<c<1`, let `m` be odd, choose the least even `D>m/c`, and
attach `t=(D-m+1)/2` private triangles at every vertex of `K_m`. All blocks
are edge-transitive and regular, the core degrees are `D`, and

\[
 n=m(D-m+2),\qquad p_c(G)=\binom m2.
\]

Indeed, a core cycle has mass at most `m/D<c`, and the attached triangles
are heavier than 1. All core edges are unsupported, so both the integral
and the fractional optima leave exactly those edges. As `m` grows,

\[
 \frac{\binom m2}{n}\longrightarrow\frac{c}{2(1-c)}.
\]

Thus an `O(n)` deficit cannot generally be strengthened to `o(n)` even in
this symmetric block class.

The strict restriction `c<1` in (10) is essential. Attach just one private
triangle at each vertex of an odd `K_m`. Then `n=3m`, each core degree is
`m+1`, every core cycle has mass at most `m/(m+1)<1`, and all triangles
are 1-heavy. Thus both optima at `c=1` leave `m(m-1)/2=Theta(n^2)` core
edges, although all blocks are regular and edge-transitive. For each fixed
`c<1`, a Hamilton decomposition of the core eventually becomes `c`-heavy.
This recovers the endpoint obstruction in `WeightedPotential184Research.md`
without implying a small-`c` counterexample.

## 3. Exact compatibility and integrality checks

### 3.1 The prior nine-vertex block at `c=1/5`

Let `T` be the tree on `0,...,7` with hubs `6,7`, leaves `0,1` at `6`,
leaves `2,3,4,5` at `7`, and the edge `67`. Add root `8` joined to all
eight tree vertices. Every core cycle is root `8` plus a simple tree path.
Its 15 edges consist of seven tree edges and eight spokes.

As in `HeavySwitch184Research.md`, in each of `k` copies attach private
triangles so that every core vertex has original degree `20`; there are
`75` such triangles per copy. Replace one triangle in each copy by a
four-cycle through one common new hub. The graph is connected, even, and
has

\[
 n=159k+1,\qquad |E|=241k.                                  \tag{13}
\]

The replacement preserves all core degrees. The core has 28 simple cycles;
its seven triangles have mass `3/20<1/5`, and its 21 other cycles have
mass at least `4/20=1/5`. Every core edge occurs in one of the latter.
All private triangles and connector four-cycles are heavier than 1.
No simple cycle mixes distinct blocks.

Let `r_s,r_t` be the total residual capacities on the eight spokes and
seven tree edges of one core. Every heavy core cycle uses exactly two
spokes and at least two tree edges, so any fractional packing satisfies

\[
 r_s-r_t\ge1.                                                \tag{14}
\]

This already gives fractional deficit at least one. Equality is attained by
using the following cycles with the displayed coefficients, plus weight 1
on every private/connector cycle:

```text
1:   0 6 1 8         1:   3 7 6 8
1/2: 2 7 4 8        1/2: 2 7 5 8        1/2: 4 7 5 8
```

They leave exactly edge `78` at fractional residual 1 in each core. Hence
`p_{1/5}(G_k)=k`. In an integral packing the residual is even, and its restriction to each
core is even as well: the core block is even and every selected cycle using
its edges stays in that block. Equation (14) makes this restriction nonempty,
and an even nonempty simple graph has at least three edges. The three integral cycles

```text
0 6 1 8       2 7 6 8       3 7 4 8
```

leave exactly triangle `5 7 8`, proving integral optimum `3k`.

The same lower bound holds for the fractional LP strengthened by **all**
inequalities (4). For a core tree vertex `v`, take the global set `U_v`
consisting of `v` and all branches attached to it outside that core. Its
global cut is exactly the set of core edges incident to `v`: the block-cut
tree forbids a branch from reaching a second core vertex. Applying (4) to
the spoke `v8` and summing over the eight tree vertices yields

\[
 r_s\le2r_t.                                                  \tag{15}
\]

Equations (14)–(15) give `r_t>=1`, `r_s>=2`, and total deficit at least 3
per core. The integral witness attains `3k`, so the strengthened optimum
is exactly `3k`. The original fractional residual consisting only of
`78` violates one of these actual global cut inequalities. Merely adding
the usual odd-cut inequalities of `G` would do nothing: every cut of an
even graph has even cardinality.

This also tests Theorem 2.1. The four displayed integral core cycles,
including the residual triangle, have minimum **local** mass `19/24`; the
core degree ratio is 4, and the other blocks are cycles. Retaining the
original-heavy local cycles loses exactly three edges per copy, within the
rigorous bounded-ratio bound. This linear incompatibility is not a
superlinear every-packing obstruction.

### 3.2 An edge-transitive fractional optimum that needs an integral switch

Let `P` be the Petersen graph in its Kneser model: vertices are the ten
2-subsets of `{0,1,2,3,4}`, with disjoint sets adjacent. Its line graph
`Q=L(P)` is 4-regular on 15 vertices with 30 edges. The permutations of
`{0,...,4}` act transitively on edges of `Q`: an edge of `Q` is a pair of
Petersen edges incident at one 2-set, and the two other 2-sets are distinct
2-subsets of its three-element complement.

Label the Petersen 2-sets by

```text
0:01  1:02  2:03  3:04  4:12  5:13  6:14  7:23  8:24  9:34
```

and label the vertices of `Q` by the following Petersen edges, in order:

```text
0:07  1:08  2:09  3:15  4:16  5:19  6:24  7:26  8:28
9:34  10:35  11:37  12:49  13:58  14:67
```

For example, the following is an actual Hamilton cycle in `Q`:

```text
0 1 2 5 3 13 10 9 12 6 8 7 4 14 11.
```

Its 120 images under `S_5`, each with coefficient `1/60`, cover every edge
exactly once: each edge appears in half the images. These cycles have
original mass `15/4>1`. Thus the fractional *cycle-count* optimum is 2,
since every cycle has at most 15 edges and `|E(Q)|=30`.

There is no partition into two cycles. More generally, if the line graph of
a cubic graph has a partition into two Hamilton cycles, the original cubic
graph has a Hamilton cycle. For completeness, color the two line-graph
cycles red and blue. At each original cubic vertex, its incident-edge
triangle has a 2-to-1 color split: a monochromatic triangle would be a
separate component of that spanning Hamilton cycle. Mark the original edge
represented by the triangle vertex
opposite the minority-colored triangle edge. That vertex has both incident
triangle edges in the majority color, so degree two forces both of its edges
in the other endpoint triangle to have the minority color. It is therefore
marked there as well; the marks form a perfect matching `M`. At each
unmarked original edge each Hamilton cycle passes from one endpoint
triangle to the other, while at a marked edge it stays inside one endpoint
triangle. Consequently each Hamilton cycle projects to the components of
the 2-factor `P-M`; its connectedness forces that 2-factor to be a Hamilton
cycle.

Petersen has no Hamilton cycle: its six perfect matchings, listed in the
edge labels above, are

```text
{0,4,8,10,12}  {0,5,7,9,13}   {1,3,7,11,12}
{1,5,6,10,14}  {2,3,8,9,14}   {2,4,6,11,13},
```

and the complement of each is two 5-cycles. The list is exhaustive: every
matching chooses exactly one of edges `0,1,2` at Petersen vertex `01`, and
for each choice the remaining four pairs give precisely the two listed
possibilities. On the other hand, these three
actual simple cycles partition `E(Q)` and are all 1-heavy:

```text
0 1 2 12 6 9 10 13 8 7 4 14 11
0 2 5 4 3 13 1 8 6 7 14
3 5 12 9 11 10
```

Therefore the integral cycle/edge optimum is exactly 3 versus fractional
cycle-count optimum 2. A packing restricted to the displayed Hamilton
orbit can use at most one cycle and leaves 15 edges, while the three-cycle
global exchange leaves none. This is a finite integrality obstruction, not
a superlinear heavy-packing counterexample.

## 4. A cyclic global path/ear exchange

### The exchange theorem

Let `m>=3` be odd, let `A=Z/mZ`, and let
`P=(p_0,...,p_L)` be a simple path on `A`. Assume its successive absolute
differences give distinct representatives `d_1,...,d_L` in
`{1,...,(m-1)/2}`, each a unit modulo `m`, and that
`delta=p_L-p_0` is also a unit. For each `j in A`, add a path `Q_j` of
three edges from `j+p_0` to `j+p_L`, with its two internal vertices
private to that path. The `m` cycles

\[
 C_j=(P+j)\cup Q_j
\]

are edge-disjoint. Their union has another partition into exactly `L+1`
simple cycles:

1. for each `d_i`, the Hamilton cycle on `A` of step `d_i`; and
2. one cycle obtained by following the `Q_j` in the order
   `j,j+delta,j+2delta,...`.

The last cycle has length `3m` and visits every vertex of `A` once. If this
union is a subgraph of an ambient graph `G` and

\[
 \mu_A:=\sum_{v\in A}1/D_v\ge c,                            \tag{16}
\]

all `L+1` new cycles are original-`c`-heavy. All other edges and any
edge-disjoint cycles outside the union remain untouched.

**Proof.** Translating one path edge of difference `d_i` produces every
edge of the step-`d_i` factor once; no two translations produce the same
undirected edge because `m` is odd and `d_i` is nonzero. Different
absolute differences give disjoint factors. Each is Hamilton because
`d_i` is a unit. The `Q_j` project to the step-`delta` factor, which is
Hamilton because `delta` is a unit; lifting its successive edges through
the globally private two-vertex interiors gives one actual simple cycle.
The two factor families have disjoint edge sets and together use every old
edge once. Every output cycle contains `A`, giving (16). ∎

For an odd prime `m`, take the graceful ordering

\[
 P=(0,L,1,L-1,2,L-2,\ldots)
\]

of `0,...,L`. Its absolute differences are `L,L-1,...,1` and its endpoint
is `ceil(L/2)`, so all the hypotheses hold whenever `1<=L<(m-1)/2`.
This operation is global: it simultaneously rearranges `m(L+3)` old
edges, and it does not insist on selecting any of the original `C_j`.

### A quadratic fixed-support failure at every `0<c<1/4`

Fix `c` and let `m` range over sufficiently large odd primes. Set

\[
 L=\lfloor cm/4\rfloor,\quad
 k=(m-1)/2-L,\quad D\text{ even with }D>4/c,\quad t=(D-2)/2.
\]

Start with `K_m` on the core `A`. Add the `m` private three-edge ears
`Q_j` for the graceful path above. For each difference
`d=L+1,...,(m-1)/2`, add **two** further internally disjoint three-edge
paths between `0` and `d`, with all four internal vertices private. Call
the resulting graph `B`. It is 2-connected: `K_m` is 2-connected and
adding a path with distinct endpoints in a 2-connected graph preserves
2-connectivity. Finally attach `t` private triangles at each of the `2m`
internal vertices of the `Q_j`, obtaining `G`.

All degrees are even. Each core vertex has degree at least `m+1`; vertex
`0` has maximum core degree `m+1+2k=2m-2L`; the two internal vertices of
each `Q_j` have local `B`-degree 2 and original degree `D`. The other
additional ear vertices and all petal vertices have degree 2. Precisely,

\[
 n=(3+4t)m+4k,\quad
 |E(G)|=\binom m2+3m+6k+6tm=\Theta_c(m^2).                 \tag{17}
\]

There is a full **local** 1-heavy integral partition of `B`:

* take the `m` graceful cycles `C_j`, which use the step factors
  `1,...,L` and all `Q_j`;
* for each `d>L`, delete edge `0d` from the Hamilton step-`d` cycle and
  close the resulting core path using the first `0`–`d` ear; use `0d`
  together with the second ear as a four-cycle.

These cycles partition `B`; each uses two degree-2 ear interiors and
therefore has local mass greater than 1. Add all private triangles to
partition `G` blockwise. However, the original mass of each `C_j` obeys

\[
 W_G(C_j)\le\frac{L+1}{m+1}+\frac2D<c.                       \tag{18}
\]

The other displayed cycles remain original-1-heavy: the extra ears have
unmodified degree-2 interiors, and every petal triangle has mass
`1+1/D`. Hence retaining **all** original-`c`-heavy cycles from this exact
local support leaves precisely

\[
 m(L+3)=\Theta_c(m^2)=\Theta_c(n^2)                           \tag{19}
\]

edges. No cycle confined to one of the simple `C_j` can repair them at
threshold `c`, because its only cycle is `C_j` itself.

This is emphatically **not** a counterexample to unrestricted heavy
packing. The core mass satisfies

\[
 \mu_A\ge m/(2m-2L)>1/2>c.
\]

The exchange theorem replaces all `C_j` by `L` core Hamilton cycles and
one long ear cycle; retaining all the other displayed cycles gives a full
original-`c`-heavy partition, with zero residual. Every edge is therefore
individually supported. The bad retained packing is **not maximal**: for
example, the first core Hamilton cycle is already available. The example
shows the necessity of a global refactorization and of some hypothesis in
the direct transfer theorem, not an every-packing lower bound. Here the
large block has `Delta_B/delta_B=m-L`, so the bounded-ratio estimate is
consistent with the quadratic loss.

## 5. Heavy-aware whole-block matching and the Paley test

The following is a quantitative heavy-weight refinement of the
whole-block matching switch in `CoverGlobal184Research.md`, not a claim
that arbitrary LP supports have its form.

### Theorem 5.1

Let `G` be simple and let `U` be an even set of `r>=4` vertices. Suppose
`H_1,...,H_h` are edge-disjoint spanning cubic graphs on `U`. For each
`i`, let `M_{i,0},M_{i,1},M_{i,2}` be three disjoint perfect matchings
whose union is `H_i`, with every pair of them forming a Hamilton cycle on
`U`. Put

\[
 \Delta=\max_{u\in U}d_G(u),\qquad q=|E(G)\setminus\bigcup_iE(H_i)|,
 \qquad 0<c\Delta<r.
\]

Pair the block labels, leaving at most one unmatched. For a matched pair
`i,j`, select one matching from each and let `k_{ij}` be the number of
simple cycles in their 2-factor union. Let

\[
 T=\sum_{ij}(k_{ij}-1).
\]

There is an actual original-`c`-heavy integral packing with

\[
 \boxed{\displaystyle
 |R|\le q+\mathbf1_{h\ {\rm odd}}\,\frac r2
             +\frac{c\Delta}{1-c\Delta/r}\,T.}              \tag{20}
\]

The number of selected cycles is at most
`h+floor(h/2)+T` and also at most `n_+/(2c)`. One may minimize `T` over
both the pairing and the selected matching types. In particular, if `q=0`,
`h` is even, and a pairing has every `k_{ij}=1`, the packing partitions
all edges into heavy cycles.

**Proof.** In each paired `i,j`, keep the complementary Hamilton cycle in
each block. Their original mass is at least `r/Delta>c`. Decompose the
union of the two selected perfect matchings into its `k=k_{ij}` actual
simple cycles; it is a simple 2-regular graph because the blocks are
edge-disjoint. Keep the heavy components and leave only the light ones.
For an unmatched block keep one complementary Hamilton cycle and leave
its remaining `r/2`-edge matching.

A light component has fewer than `c Delta` vertices. Write `L_F` for the
number of vertices in light components of one mixed factor, and
`gamma=c Delta/r<1`. If the factor has a heavy component, there are at
most `k-1` light components, giving `L_F<c Delta(k-1)`. If every component
is light, `k>r/(c Delta)` and

\[
 L_F=r<\frac{c\Delta}{1-\gamma}(k-1).
\]

This also handles `k=1`, where the spanning cycle is necessarily heavy.
Summing gives (20); every retained or mixed component is an actual simple
cycle and all edge sets are disjoint. If `G` is even, its *entire*
residual is even. For odd `h` the unmatched matching alone has odd degree
at `U`; the outside residual supplies the complementary parity, so it
would be incorrect to treat these two parts as separately even. ∎

The three pairwise Hamilton cycles in each `H_i`, each with coefficient
`1/2`, give an exact fractional partition of the block union. Thus (20) is
a real exchange from a half-integral heavy support, but its `T` hypothesis
is restrictive. In dense graphs the sufficient estimate `Delta T=O(n)`
can require only `O(1)` total excess. Neither (20) nor its optimization is
proved for arbitrary heavy fractional solutions.

### The previous Paley lifts

For a prime `p=1 mod 4`, let `S` be the nonzero quadratic residues and
`k=|S|=(p-1)/2`, which is even. On `{0,1,2,3} x Z/pZ`, use base matchings

```text
M0: 01,23       M1: 02,13       M2: 03,12.
```

For `t in S` and `i<j`, an edge of the corresponding base matching is
lifted with shift `(j-i)t+gamma_ij`, where
`gamma_01=gamma_02=gamma_13=1` and the other `gamma` values are zero.
This is exactly the `K_4`-Paley family in
`CoverGlobal184Research.md, Section 5`. The `k` cubic blocks are
edge-disjoint, every two matchings within a block give a Hamilton cycle,
and

\[
 n=4p,\quad d_G=3k,\quad |E|=6pk.
\]

For a matched pair `t,s`, take `M_0(t)` and `M_1(s)`. Traversing base
vertices `0,1,3,2,0`, the mixed voltage is

\[
 (t+1)+(2s+1)-t-(2s+1)=1\pmod p.
\]

Thus the mixed factor is one Hamilton cycle regardless of the pair. Theorem
5.1 gives a full partition into `3k/2` Hamilton cycles, all with original
mass `n/(3k)>1`. This count is optimal even fractionally because no cycle
has more than `n` edges and `|E|/n=3k/2`.

By contrast, at most one of the three original support cycles from a cubic
block can be chosen: any two share a perfect matching. Thus any
support-only packing leaves at least

\[
 k n/2=2pk=\Theta(n^2)                                      \tag{21}
\]

edges, attained by selecting one Hamilton cycle per block. Moreover, for
**any** actual cycle/edge partition, let `b` count transitions between
different blocks and `s` singleton edges. Each of the `nk` vertex/block
incidence sets has odd size three; a mixed transition accounts for two
such incidences and a singleton for at most two. Therefore

\[
 b+s\ge nk/2=2pk.                                             \tag{22}
\]

The switched Hamilton partition attains equality with `s=0`. Thus paying
for each changed transition or correcting only the prescribed support
would cost quadratically, whereas the actual global exchange has zero edge
deficit. This family is a positive test, not a proposed counterexample.

The verifier also tests a composite cyclic-offset instance with `r=210`,
`h=34`, `c=1/5`: a particular pairing/matching choice leaves exactly
2,940 light edges, while another pairing has `T=0` and a full heavy
partition. It separately checks an odd-`h` host in which the unpaired
matching and outside matching are individually odd but their combined
residual is even.

## 6. Prior maximal-packing test and the remaining gap

The explicit dense switch in `HeavySwitch184Research.md, Section 5` also
works at the requested small threshold. Let `a` range over powers of two
with `a>=2`, and take

\[
 D=8a,\quad b=32a,\quad d=D-a=7a,\quad c=1/5.
\]

The graph is `K_{a,b}` plus the union of the `d/2` Hamilton step factors
of odd steps `1,3,...,d-1` on the `b`-side. Its degrees are `b` and `D`,
its order is `n=33a`, and it has `144a^2` edges. The step factors form a
heavy packing leaving exactly `32a^2` cross edges. This packing is
inclusion-maximal: a residual cycle uses at most `a` vertices from each
part, so its mass is at most

\[
 a/b+a/D=1/32+1/8=5/32<1/5.
\]

The same earlier note gives an explicit global partition into `b/2=16a`
cycles, each of original mass `1+a/b=33/32`. For clarity, with
`p_{2j}=2j`, `p_{2j+1}=d-1-2j` and `p_d=d`, its cycles traverse all `a`
vertices of the small part, `D` consecutive-offset vertices of the large
part, and the translated path of differences from `p`. Opposite parity of
successive small-part neighbors covers every cross edge once; the path
differences cover each odd step twice, once from each starting parity, so
even translations cover every step edge once. Thus this is a genuine
maximal quadratic trap and a full global switch on the same graph; it does
not defeat all packings.

The remaining universal step is not supplied by the results above:

* The LP theorem (10) needs edge-transitive blocks, and (12c) needs an
  edge-transitive cell partition with a controlled overlap budget `I`;
  the bounded-ratio theorem needs locally heavy packings with a controlled
  deficit. The nonregular example in Section 4 shows that retaining an
  arbitrary exact local solution is not a substitute.
* The cubic matching theorem needs a special half-integral spanning-block
  structure and a small *optimized* matching excess. The Paley example and
  `StrengthGlobal184Research.md` rule out rounding a prescribed support or
  repairing its components separately. Neither (10), (12c), nor a general
  parity constraint proves the missing integral exchange.
* For `0<c<1/4`, the prior theorem in
  `HeavySwitch184Research.md, Section 3` bounds the number of individually
  unsupported edges by `2(n-1)/(1-4c)`. A counterexample with superlinear
  optimum must therefore exploit simultaneous incompatibility, not merely
  unsupported edges. No such family was found here.

In particular, no fixed `c<1/4` is proved to have `O(n)` integral residual
on **all** even simple graphs; no universal `O(n)`-deficit heavy LP theorem
or its integral rounding is proved; and no small-threshold every-packing
counterexample is claimed.

## 7. Verification and reproducibility

From `/workspace/leanproject` run

```text
python3 -B -c 'import ast,pathlib; ast.parse(pathlib.Path("Submission/HeavyPackingGlobal184ResearchVerify.py").read_text())'
python3 -B Submission/HeavyPackingGlobal184ResearchVerify.py
sha256sum Submission/Spec.lean
```

The checker uses exact `fractions.Fraction` arithmetic for all masses,
capacities, transfer bounds, and listed cycle certificates. It uses
NetworkX and imports existing local construction helpers; SciPy's LP solver
is used only to corroborate the two finite numerical LP values in Section
3.1, for which independent exact proofs are given above. The run checks:

* the spanning-forest even reduction on 147 arbitrary graphs;
* 220 rooted block trees, both integral and genuinely fractional local
  partitions, the exact root budget and cycle-cone residual identity; the
  edgeless cases; and 33 explicit complete-bipartite factorizations;
* 45 additional nonregular even cores with attached petals, testing the
  arbitrary-block transfer bound at `s=1/3`, `c=1/5`; 43 have nonzero
  discarded loss;
* 90 graphs with overlapping cells and attached petals, checking (12b) and
  `I<=sum P_i<=2I`; 71 have nonzero loss, and 62 local cell solutions are
  nontrivial averages of different partitions. Two overlapping semiregular
  `K_{2,9}` cells have odd local degrees but even original degrees; their
  fractional transfer leaves `3/4` of each of 28 edges at `c=1/2`, total
  21, while a mixed integral switch covers every edge at `c=1/5`;
* the voltage switch for odd `q=1,3,5,9,15`, including the full Hamilton
  partitions, triangle counts distinguishing edge orbits, and exact overlap
  budgets; for even `q=2,4,6` the two-component obstruction is also checked;
* all 120 Petersen automorphisms, the three actual switched cycles, and
  the six perfect matchings in the finite non-Hamiltonicity certificate;
* the nine-vertex core and its branch cuts for `k=1,2,5`, including exact
  fractional and integral witnesses and the `1` versus `3` LP values;
* six prior Paley prime lifts, with actual edge multiplicities, all cross
  Hamilton cycles, exact fixed-support loss, and mixed-transition count;
* the composite matching example and its odd-block parity case;
* 100 general path/ear exchanges with signed paths over prime and composite
  odd moduli, then the graceful exchange at primes `23,41,61,101`, and the
  original `c=1` and small-`c` padded cores; and
* three explicit prior maximal traps at `(a,D,b)=(2,16,64),(4,32,128),
  (8,64,256)`, each checked against its full 1-heavy switched partition.

For example, at `c=1/5`, the graceful construction with `m=101` has
`n=4523`, 11,683 edges, a prescribed-support residual of 808 edges, and
an actual full heavy partition of 2,116 cycles. These are finite
certificates only; the proof of (19) establishes the asymptotic quadratic
loss for fixed `c`.

The unchanged specification's SHA-256 was
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
