# Original-strength global packing: a lift and a limitation of the two invariants

## Status

This note does **not** prove or disprove the Erdős–Gallai statement in
`Submission/Spec.lean`. In particular, it gives neither a universal constant
heavy threshold with an `O(n)` integral remainder nor a superlinear
counterexample for the **actual** weights `1/kappa_G(e)`. The specification
has not been edited. The proofs below are ordinary mathematical proofs, not
Lean formalizations. The companion Python program tests finite instances; it
does not prove the infinite claims.

The results are:

1. A simultaneous, complete **integral** original-strength packing for an
   arbitrary system of even cliques joined by a perfect matching. The clique
   sizes and the quotient multigraph can be arbitrary. Every output is an
   actual simple cycle, its original inverse-strength mass is at least 2, and
   there are at most `n/4` cycles. After adding an arbitrary edge set `F`,
   the same construction retains original-`c`-heavy cycles leaving at most
   `|F|/(1-c)` edges for any fixed `0<c<1`. In particular this is not a
   rounding of a prescribed fractional support or a bounded-switch result.
2. A fully explicit **unrestricted quadratic packing obstruction** to any
   argument using only graphic-forest-polytope membership, the linear mass
   budget, and a sharp-heavy cycle through every nonbridge. It still works
   with strictly positive weights, an even bridgeless graph, and weighted
   degree at least one at every vertex. Its optimum is computed exactly, even
   for the fractional packing LP. **The obstruction's weights are not
   reciprocal original strengths.** With the genuine strengths, the very
   same graph has a complete original-heavy linear partition. Consequently it
   is a limitation of those abstract invariant assumptions, not an
   obstruction to the requested actual-strength packing statement.
3. A connected, quadratically dense actual-strength family with exact
   fractional sharp-heavy coverage but an unrestricted integral strict-heavy
   deficit of exactly `(n-1)/6`. This strengthens an existing finite cone
   obstruction by taking a block sum with a dense core. The deficit is only
   linear and therefore does **not** refute an `O(n)` remainder.
4. An exact integral reformulation of original-strength packing in cones over
   regular graphs. This records a concrete necessary special case of the
   missing global theorem and distinguishes endpoint-disjoint long paths
   from unconstrained Lovász paths.

No claim of literature priority is made. All edges and weights are fixed in
the original graph, and cycles are simple and edge-disjoint.

## 1. Globally lifting an arbitrary Eulerian clique quotient

Let `V(G)` be partitioned into even, nonempty sets `B_1,...,B_t`, and suppose

* each `G[B_i]` is the clique `K_{s_i}`, `s_i=|B_i|` even;
* the remaining edges form a perfect matching `M` of `V(G)`; and
* every edge of `M` joins distinct sets `B_i,B_j`.

There may be any number of cliques, their even sizes may differ, and the
matching may induce parallel edges or disconnected components on the
quotient. No bounded-overlap or expansion assumption is made.

**Theorem.** `G` has an edge partition into at most `n/4` simple cycles, all
with original-strength mass at least 2. In fact every such output cycle
remains of mass at least `3/2` after deleting any one of its edges.

**Proof.** Contract the cliques, retaining the matching edges as distinct
labelled edges. The resulting loopless multigraph `Q` has degree `s_i` at
vertex `i`, hence is even. Partition its edges into simple quotient cycles;
parallel-edge two-cycles are allowed. Each quotient cycle visits every
quotient vertex at most once. At clique `i`, its cycle transitions pair up
the `s_i` incident matching-edge labels. Since `M` is a perfect matching,
these transitions prescribe an arbitrary perfect matching of the actual
vertices of `B_i`.

For every even `s=2r`, and for every prescribed perfect matching of the
vertices of `K_s`, its edges partition into `r` Hamilton paths whose endpoint
pairs are precisely that matching. To prove this, add one new vertex `*` and
use Walecki's Hamilton decomposition of `K_{2r+1}`. Deleting `*` turns its
`r` Hamilton cycles into Hamilton paths; the pairs of neighbors of `*` are
a perfect matching, and a relabelling makes that matching the prescribed
one. Explicitly, for `j=0,...,r-1`, one may use the cyclic order

```
*, j, j-1, j+1, j-2, j+2, ..., j-(r-1), j+(r-1), j-r, *
```

with finite labels modulo `2r`. The endpoint pair is `{j,j+r}`. This also
covers `s=2`.

Choose the path partition in every clique using its prescribed transitions.
For each quotient cycle, join its clique paths using its labelled matching
edges. Because the quotient cycle visits no clique twice, these paths have
disjoint vertex sets, and their concatenation is **one simple cycle**; this
includes a labelled quotient two-cycle, which lifts to a cycle of length at
least four. Different lifted cycles use disjoint matching edges and disjoint
clique-path edges, and together exhaust `E(G)`.

The number of quotient cycles is at most `|E(Q)|/2=n/4`. For mass, every
vertex of `B_i` has original degree `s_i`. Thus an internal edge has original
strength at most `s_i`, and a matching edge between `B_i,B_j` has strength
at most `min(s_i,s_j)`. Charge to each visited clique all `s_i-1` internal
path edges and half of each of its two incident matching-edge weights. This
charge is at least

```
(s_i-1)/s_i + 2/(2s_i) = 1.
```

A quotient cycle visits at least two cliques, so the lifted cycle's original
mass is at least 2. All vertex degrees are even, hence `G` has no bridges;
every edge has strength at least 2. Consequently its edge weights are at
most `1/2`, so deleting any one leaves mass at least `3/2`. ∎

The quotient decomposition is only a device for jointly selecting the
transitions. It does not assert that a general quotient cycle, or a digon,
lifts: here each transition is realized by an explicitly selected Hamilton
path and no quotient vertex is revisited.

### Arbitrary sparse perturbations, still with original strengths

Let `G_0` satisfy the theorem, and let `G=G_0 union F` for an arbitrary edge
set `F` disjoint from `E(G_0)`. For every `0<c<1`, `G` has at most `n/4`
edge-disjoint simple cycles of **original-`G` strength mass at least `c`**
leaving at most

```
|F|/(1-c)
```

edges. In particular every family with `|F|=O(n)` has a linear partition
by original-`G` heavy cycles and singleton edges. The extra edges can be
arbitrarily concentrated; no bounded-degree or parity condition is assumed.

**Proof.** Construct the full `G_0` cycle partition above, but compute weights
using `G`. Write `D_v=d_G(v)` and put

```
f_i = sum_{v in B_i} d_F(v),     A_i = sum_{v in B_i} 1/D_v.
```

Since every `G_0` vertex in `B_i` has degree `s_i`, Cauchy--Schwarz gives
`A_i >= s_i^2/(s_i^2+f_i)`. On a cycle `C`, each edge `uv` has
`1/kappa_G(uv) >= (1/D_u+1/D_v)/2`, so

```
w_G(C) >= sum_{v in C} 1/D_v = sum_{B_i visited by C} A_i.
```

The equality uses the fact that a lifted cycle visits **all** vertices of
each visited clique. Call `i` bad if `A_i<c`. Every original-`c`-light
lifted cycle visits only bad cliques. For a bad clique,

```
f_i > ((1-c)/c) s_i^2.
```

Discard every light lifted cycle and leave all `F` edges uncovered. The
discarded original edges lie within bad cliques or are matching edges with
both ends in bad cliques. Their total number is at most

```
sum_bad [binom(s_i,2) + s_i/2]
  = (1/2) sum_bad s_i^2
  <= c/(2(1-c)) sum_bad f_i
  <= c|F|/(1-c),
```

because the `F`-degree sums over all cliques equal `2|F|`. Adding `|F|`
proves the claimed remainder; if `F` is empty there are no bad cliques.
All retained cycles are the explicit simple and edge-disjoint lifts from
the theorem, and there are at most `n/4` of them. ∎

## 2. A global obstruction to the abstract invariants

Fix `0<c<=1` and odd `s>=7`, eventually large enough that `1/s^2<c`. Let
`u,v` be distinct vertices of a core `K_s`. Add two internally disjoint
three-edge `u`--`v` paths, with four new internal vertices in total. At each
core vertex `a` attach a private triangle `a-p_a-q_a-a`. Call the graph
`G_s`. It has

```
n = 3s+4,       m = binom(s,2)+3s+6.
```

It is simple, connected and even, and consequently has no bridges. Put
`epsilon=1/s^3`, and give the edges these **artificial** weights:

* each core edge has weight `epsilon`;
* every edge on either three-edge `u`--`v` path has weight `2/3`;
* in each private triangle, both edges incident to the core vertex have
  weight `1-epsilon`, and the third edge has weight `epsilon`.

All weights are positive, every weighted vertex degree is at least 1, and
the weight vector lies in the graphic-forest polytope. Here is an explicit
forest distribution proving the last statement, not just a total-mass
check. In each of the two three-edge paths, delete one of its three edges
uniformly and independently. The resulting four-edge forest has `u` and
`v` in distinct components, and each ear edge has marginal `2/3`. Independently,
select at most one core edge: choose each core edge with probability
`epsilon`, and choose none with the remaining probability
`1-binom(s,2) epsilon>0`. Adding that edge still gives a forest because the
core vertices other than `u,v` are isolated and `u,v` are disconnected.
Each core edge has its required marginal.

For each private triangle, independently select one of the following
forests: both core-incident edges with probability `1-3epsilon/2`; either
one core-incident edge together with the third edge, each with probability
`epsilon/2`; or the empty forest with probability `epsilon/2`. The required
three marginals are `1-epsilon,1-epsilon,epsilon`. A private triangle meets
the rest of the graph only at its core vertex, so the union of all the
selected block forests is again a forest. In particular

```
sum_e w(e) = 2s+4 + (binom(s,2)-s)epsilon <= n-1.
```

Moreover **each edge lies on a sharp-heavy simple cycle**: in a private
triangle, removing a high edge leaves mass exactly 1, and removing its light
edge leaves mass greater than 1. Every core edge belongs to a simple
`u`--`v` path in `K_s`; adding either ear gives a simple cycle. The ear has
mass 2, so deleting any ear edge leaves at least `4/3`, while deleting any
core edge leaves at least 2. Every ear edge is also on such a cycle, using
core edge `uv`.

Nevertheless an **arbitrary global** packing of `c`-heavy cycles leaves at
least

```
D_s = binom(s,2) - 2(s-1) = (s-1)(s-4)/2 = Theta(n^2)
```

edges. Indeed a core-only cycle has at most `s` edges and mass at most
`1/s^2<c`. A simple cycle cannot visit a private triangle and any other
block. A simple cycle containing core edges and an ear uses precisely one
ear and a simple `u`--`v` core path, hence has at most `s-1` core edges.
The other possible ear-using cycle is the six-cycle formed by the two ears,
which contains no core edges. Thus the two ears permit at most two packed
cycles containing core edges, regardless of the packing or any exchanges.

The bound is attained. Let the internal core vertices of a `u`--`v` path be
labelled `1,...,ell`, with `ell=s-2` odd. Use the two Hamilton paths

```
u, 1, 2, ..., ell, v
u, 2, 4, ..., ell-1, 1, 3, ..., ell-4, ell, ell-2, v.
```

They are edge-disjoint for odd `ell>=5`. Close each with a different ear,
and use every private triangle. These are pairwise edge-disjoint `c`-heavy
simple cycles, covering every noncore edge and exactly `2(s-1)` core edges.

The same number is even the unrestricted fractional optimum. Set the signed
packing-deficit dual value to 1 on each core edge, to `-(s-1)` on one fixed
edge of each ear, and to 0 on all other edges. Every heavy cycle has dual
sum at most 0 by the preceding classification; all edge duals are at most
1. Its objective is `D_s`, matching the integral packing. This explicitly
rules out a fractional-to-integral repair based only on these abstract
invariants, rather than merely a bad initial packing or a local optimum.

### Why this is not an original-strength counterexample

For `s>=7`, the **actual** original strength of every core edge is `s-1`:
the core witnesses that lower bound, while an `s`-edge-connected witness
cannot use an ear's internal degree-two vertex or cross the two-edge cut of
a private triangle, and the remaining core has only `s` vertices. Every ear
and private edge has strength 2, as it lies on a cycle and has a degree-two
endpoint. Thus the artificial core weight `1/s^3` is much smaller than
`1/(s-1)` and is not admissible as an original inverse-strength weight.

The actual graph has a complete original-heavy partition: Walecki partitions
`K_s` into `(s-1)/2` Hamilton cycles of mass `s/(s-1)>1`; add the `s`
private triangles and the six-cycle formed by both ears. The latter cycles
have masses `3/2` and 3 respectively. This is `(3s+1)/2 < n/2` cycles.
The example therefore says precisely that the forest-polytope and individual
lift facts, even with whole-graph weighted minimum degree 1, are insufficient
**without additional structure specific to original strength**. In fact,
inside the main 2-connected block an ordinary core vertex has artificial
weighted degree `(s-1)epsilon<1`, whereas the original-strength weight has
the blockwise weighted-degree property from `StrengthGlobal184Research.md`.

## 3. A dense actual-strength integrality obstruction at zero remainder

The following uses the `r=3` cone obstruction from
`StrengthGlobal184Research.md` and makes it connected, quadratically dense,
and linearly additive. It is a genuine unrestricted packing statement for
**original** strengths, but the lower bound is only `Theta(n)`. It does not
contradict a desired linear remainder. Here “strict-heavy” means `w(C)>1`;
this differs from `w(C)>=1` and from a threshold `c<1`.

Let `B` be `K_5` with edges `p-a`, `p-b`, and `c-d` deleted. Take three
copies of `B` and add a vertex `z` adjacent to the three copies of `p`.
The resulting 16-vertex graph `H` is cubic and all three edges at `z` are
bridges. Add a universal vertex `h` to form its cone `J`. By the cut proof
in §4, every edge of `J` has original strength 4. Thus a strict-heavy cycle
in `J` has at least five edges.

No edge-disjoint strict-heavy family covers all of `J`. Otherwise, the 16
spokes force eight cycles through `h`. Each of these consumes at least three
edges of `H`, and `|E(H)|=24`; equality forces every selected cycle to
contain `h` and correspond to a three-edge simple path in `H`. The eight
paths partition `E(H)` and have each vertex of `H` as an endpoint exactly
once. Color positions 1 and 3 on every path red and position 2 blue. Every
vertex has red degree 2: its unique endpoint appearance contributes one red
edge and each internal appearance contributes one of each color. Thus the
red edges form a spanning 2-regular graph. No bridge can belong to it, but
all three edges incident with `z` are bridges, a contradiction. Since `J` is
even, the residual of any cycle packing is even; every nonempty even simple
graph has at least three edges. The explicit seven-cycle certificate in the
companion verifier leaves precisely a triangle, so the unrestricted integral
strict-heavy deficit of `J` is exactly 3.

In contrast, `J` has an **exact fractional** partition by strict-heavy
5-cycles, as in the cited note. For completeness, for each edge `uv` of `H`,
choose a bijection from `N(u)-{v}` to `N(v)-{u}` that never pairs a vertex
with itself. Such a bijection exists for the two-element sets. Each matched
pair gives a simple path `a-u-v-b`; assign every such path coefficient `1/6`.
Each `H` edge appears six times in the paths, and each vertex is an endpoint
six times. Closing through `h` gives edge load exactly one on all `J` edges.
Each 5-cycle is sharp-heavy, with mass `5/4` and mass 1 after any one edge
is deleted. This fractional statement is used only as a contrast, not as a
rounding argument.

For any integer `t>=2`, form `G_t` by taking a clique `K_{2t+1}` and `t`
copies of `J`, identifying their hubs with one chosen clique vertex. Then

```
n = 18t+1,    |E(G_t)| = 2t^2+41t,    p_int,strict(G_t) = 3t.
```

Here `p_int,strict` is the least number of uncovered edges among all
edge-disjoint simple cycles of **original** mass strictly greater than 1.
Every `J`-edge still has original strength 4: its `J` block witnesses 4 and
it has a non-hub endpoint of original degree 4. Every clique edge has
strength `2t` by the analogous degree bound. A simple cycle lies in a single
summand of the one-vertex sum, so the exact lower and upper bounds add. The
clique has a Walecki Hamilton partition, all cycles of mass
`(2t+1)/(2t)>1`; use the seven-cycle/three-edge certificate in each `J`
block. Combining the fractional certificates also gives an exact fractional
partition of all `G_t` edges into sharp-heavy cycles. Hence the global
integrality gap in uncovered **edges** is `(n-1)/6` even for a connected
`Theta(n^2)`-edge host, but this remains within the allowed `O(n)` budget.
The density is supplied by a separate dense block; no 2-connectivity claim
is made.

## 4. A necessary long-path problem in cones

Let `H` be any simple `r`-regular graph on `N` vertices, `r>=1`, and form
`G` by adding a universal vertex `h`. The original strength of every edge
of `G` is exactly `r+1`: for a cut with `h` outside and `s` ordinary
vertices on its other side, if `s<=r` there are at least
`s(r-s+2)>=r+1` crossing edges, and if `s>=r+1` the spokes alone suffice.
Every edge has an endpoint of degree `r+1`, giving the reverse bound.

For `c>0`, an original-`c`-heavy cycle not containing `h` is exactly a
simple cycle of `H` with at least `ceil(c(r+1))` edges. A heavy cycle
containing `h` is exactly a simple path of `H` with at least
`ceil(c(r+1))-2` edges, closed by its two spokes. In a packed family these
paths must be edge-disjoint from each other and from the selected cycles,
and **all their endpoints must be distinct**, because each spoke has
capacity one. Conversely every such family lifts to pairwise edge-disjoint
actual cycles. The only other uncovered edges are unused spokes, at most
`N`.

Thus a universal `O(n)` original-`c`-heavy integral remainder would in
particular imply that every regular `H` admits edge-disjoint cycles and
endpoint-disjoint paths of those respective lengths leaving only `O(N)`
ordinary edges. This statement is an exact integral special-case
reformulation, not an application of the fractional `r`-path certificate in
`StrengthGlobal184Research.md`. Lovász's path-and-cycle decomposition
alone does not impose the necessary lower length bound.

## 5. Verification and exact gap

From `/workspace/leanproject` run

```
python3 -B Submission/StrengthGlobalRounding184Verify.py
sha256sum Submission/Spec.lean
```

The verifier checks concrete simultaneous quotient lifts, actual min-cut
strengths, exact rational cycle masses and edge partitions. It separately
checks the artificial-weight obstruction, its forest distribution, sharp
individual lifts, the exact primal/dual bound, and the all-heavy partition
with genuine strengths, on finite sizes. The all-orders proofs above do not
rely on enumeration or on an LP solver.

What remains is the central, genuinely global step: for some fixed `c>0`,
prove that **every** original-strength graph has a pairwise edge-disjoint
family of actual simple cycles of mass at least `c` leaving `O(n)` edges,
or provide a family on which **every** such unrestricted family leaves
superlinearly many edges. The positive theorem covers only the stated
clique/matching class; the quadratic obstruction uses different weights.
No choice, rounding, or exchange argument in this note establishes the
missing statement. `Spec.lean` remains unchanged and both of its `sorry`s
remain.
