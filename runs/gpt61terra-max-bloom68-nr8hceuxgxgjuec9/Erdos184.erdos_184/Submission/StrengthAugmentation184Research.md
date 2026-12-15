# Original-strength heavy packings: bounded global exchanges and forest charges

## Status and scope

**This does not prove or disprove Erdős 184.**  No superlinear lower bound on
the unrestricted cycle/edge partition number is claimed.  `Spec.lean` was not
edited.  The arguments below are mathematical arguments, not Lean proofs.
The companion finite verifier is not a substitute for the existence proof.

The new obstruction is stronger than a bad maximal packing or a bad one-cycle
exchange, and uses the **original subgraph edge strength**, not residual
strength or a proxy.  For every fixed `0<c<=1` and every prescribed `k`, an
arbitrary even graph can be replicated as the residual of a packing of
sharp-heavy cycles in an even host with all original strengths in one dyadic
level.  Each residual edge individually has a sharp-heavy cycle, yet inserting
any new `c`-heavy cycle requires freeing **more than `k` whole packed cycles**.
A spanning forest can simultaneously charge every packed cycle, with the
original strength marginal sandwich still available.

We also give a genuine unbounded-size **positive exchange**: a clean incidence
ring containing three heavy cycles can be rebalanced into two heavy cycles,
without losing any edge.  If the replicated residual `H` contains a cycle,
this produces an explicit sharp-heavy augmentation of the frozen packing,
freeing at least `k+1` old cycles and at most `ceil(log_2(2n))` in the
construction.  It proves the frozen packing is not coverage-optimal in that
case.  On the clique specialization, many edge-disjoint global switches can
be batched to absorb more than `13/28` of its residual edges while preserving
all original packed edges and sharp heaviness.  This special-family gain does
not provide a universally compatible sequence clearing all but `O(n)` edges.

A separate one-strength-level construction makes **unrestricted** local
repacking fail: for arbitrarily large `k` it has `omega(n)` input triangles,
but no nontrivial nonincreasing replacement of at most `k` pieces, even when
the replacements may be arbitrary cycles or single edges.  These graphs are
`C_4`-free and have actual `O(n)` unrestricted partitions by the known
locally-sparse theorem; this is again a local-optimum barrier, not a graph
counterexample.

An explicit consequence has residual `omega(n)` edges and residual
original-strength mass `o(n)`, while the host itself has an actual partition
into **fewer than `n` cycles**.  Thus it is not an unrestricted counterexample.
Moreover, a universal claim that the residual of *every* such bounded-exchange
frozen packing can be decomposed in `O(n)` pieces is already equivalent to
the full conjecture.  The coverage of an *optimal* heavy packing is not
controlled quantitatively here; it may be larger than that of the frozen
packing, as the new exchange indeed shows.

No claim of literature priority is made.  The individual sharp-heavy lifts,
the inverse-strength rank budget, and the forest-marginal theorem are from
`StrengthGlobal184Research.md`; the present construction combines them with
long-incidence-girth cycle factors and is proved below.

## 1. Definitions and the frozen-packing theorem

Graphs are finite and simple, and cycles are simple.  The strength
`kappa_G(e)` is the largest edge-connectivity of a subgraph of the **original**
`G` containing `e`.  All weights in this note are fixed at
`w_G(e)=1/kappa_G(e)` before any cycle is removed.  Call a cycle `c`-heavy if
`w_G(C)>=c`, and sharp-heavy if `w_G(C-{g})>=1` for **every** `g in C`.

For an edge-disjoint `c`-heavy packing `P`, let `R` be its uncovered edge
graph.  Say that `P` is **k-frozen** if for every `S subset P` with
`|S|<=k`, the only `c`-heavy cycles in `R union (union S)` are the members of
`S`.  Thus releasing up to `k` old cycles and adding any number of new heavy
cycles cannot introduce a new cycle or cover a residual edge.  This is not
an assertion about nonmonotone sequences which first remove more than `k`
cycles, or about globally optimal heavy packings.

**Theorem A.** Fix `0<c<=1`, an integer `k>=1`, and a finite simple graph
`H` on `s>=3` vertices.  There are an integer `m>=1`, a simple graph `G` on
`n=ms` vertices, and an edge-disjoint cycle family `P` such that:

1. `R=G-E(P)` is exactly `m` vertex-disjoint copies of `H`.
2. Every component of `G` is `2t`-edge-connected for some even power of two
   `t>=s²`, and every original strength is in the **same dyadic interval**
   `[2t,4t)`.  If `H` is connected then so is `G`; if `H` is even then so is
   `G`.
3. Every member of `P` is sharp-heavy, and `|P|<n/2`.  Every residual cycle
   has original mass `<c`.  Nevertheless every residual edge lies on an
   original sharp-heavy cycle.  Every such cycle, indeed every new `c`-heavy
   cycle, uses edges from at least `k+1` distinct packed cycles.
4. `P` is `k`-frozen.  Its cycles admit one edge representative each forming
   a forest.  In fact the simultaneous hierarchy-forest distribution of
   Theorem 1B of `StrengthGlobal184Research.md` can be chosen to meet every
   packed cycle while retaining `w_G(e)<=Pr(e in T)<=2w_G(e)`.

The existence of the individual sharp-heavy cycles in item 3 uses Theorem 2
of the cited note, or the fact supplied in the task: all host edges have
strength at least `2t`, hence are nonbridges.  Such a cycle is `c`-heavy
because `c<=1`.  Its edge from `R` ensures that it is not already in `P`.

**Explicitly easy residuals, not counterexamples.** Take odd `s` tending to
infinity and `H=K_s`.  Choose `t>=s²`, and let the requested exchange size
`k=k(s)` tend to infinity arbitrarily slowly or quickly; choose `m` after
fixing the parameters.  The cut argument in Section 3 strengthens the general
bound: `G` is connected, even, `D`-regular and **D-edge-connected**, so
`kappa_G(e)=D` for every edge.  Every packed cycle is sharply heavy with
equality after deleting any edge.  Moreover

\[
 |E(R)|=\frac{n(s-1)}2=\omega(n),\qquad
 w_G(R)=\frac{n(s-1)}{2D}
       \le\frac{n(s-1)}{4t}\le\frac{n}{4s}=o(n).              \tag{1}
\]

Every vertex has residual degree `s-1`, which tends to infinity, so this
packing also fails every fixed-threshold high-degree clearing target.

On the other hand, Walecki decomposes each odd `K_s` into `(s-1)/2`
Hamilton cycles.  Together with the already selected `P` cycles this gives an
actual edge partition of `G` into

\[
 |P|+m(s-1)/2<n/2+n/2=n                                     \tag{2}
\]

simple cycles.  The large residual is therefore only a failure of bounded
heavy-only augmentation plus singleton clearing.  It is not an unrestricted
lower bound.  By the forest distribution in item 4 there is even a spanning
tree meeting all packed cycles whose number of residual edges is at most
`2w_G(R)=o(n)`: use the expectation bound and select a tree in the support.
This tree charges the cycles but does not by itself route the residual.

There is a sharp distinction between **some** forest transversal for the
full, easy partition and the original-strength marginal sandwich.  Write
`Q` for all the Hamilton cycles in the Walecki partitions of the island
cliques.  Then the *entire* family `P union Q` has a forest transversal:
for every nonempty vertex set `S`, the number `N(S)` of its cycles contained
in `S` satisfies

\[
 N(S)\le \left(\frac{t}{L}+\frac{s-1}{2s}\right)|S|<|S|.     \tag{2a}
\]

Indeed every vertex lies in exactly `t` members of `P`, each of length `L`,
and `(s-1)/2` members of `Q`, each of length `s`.  Charge each contained
cycle equally to its vertices.  The strict inequality makes
`N(S)<=|S|-1`; Rado's criterion then supplies one representative edge from
each cycle forming a forest.  More generally, any cycle family with
`sum_(C contains v) 1/|C|<1` at every vertex has such a transversal.

But **no distribution with constant-factor original marginals can force even
one fixed `Q` cycle to be hit almost surely** for large `s`.  If
`Pr(e in T)<=A/kappa_G(e)=A/D` for a fixed `A`, the expected number of tree
edges on a given `Q` cycle is at most `As/D=o(1)`.  Summing over `Q`, the
expected number of `Q` cycles hit is at most

\[
 A w_G(R)=\frac{A n(s-1)}{2D}=o(n),                           \tag{2b}
\]

whereas `|Q|=n(s-1)/(2s)=(1-o(1))n/2`.  In particular the factor-2 marginal
sandwich cannot simultaneously charge all these light residual cycles, even
though a different single forest does meet the entire displayed partition.
This is a limitation of *retaining the old marginals*, not a claim that a
forest transversal does not exist.

The packing is also asymptotically optimal for the **wrong scale of
approximation**.  In this uniform-strength regular host,
`|E(G)|=nD/2` and `|E(P)|=nt`, so `P` covers a fraction
`2t/D=1-(s-1)/D=1-o(1)` of all edges and mass.  In particular it covers a
`1-o(1)` fraction of the best possible heavy-packing coverage, but its
additive deficit is still `omega(n)` edges.  At threshold `c=1`, every heavy
cycle has at least `D` edges, so any heavy packing has at most `n/2` cycles,
while

\[
 |P|=\frac{nt}{D+1}=\frac n2\frac{2t}{2t+s}=(1-o(1))\frac n2.
\]

Thus `P` also has `(1-o(1))` of the maximum possible **number** of
1-heavy cycles.  Neither multiplicative near-optimality statement says the
packing is globally optimal, or that its additive residual is linear.

## 2. High-girth cycle factors

We first prove the existence input used in Theorem A.  Fix integers
`s>=1`, even `t>=2`, `L>=3`, and `h>=2`.  For arbitrarily large multiples
`m` of `L`, there are `st` partitions of `[m]` into `L`-element blocks such
that:

* the bipartite graph of block labels versus the `m` points has no cycle of
  length at most `2h`; and
* after partitioning the `st` labels into `s` sets of `t`, and pairing labels
  within each set, the union of the two `L`-cycle factors in every prescribed
  pair is connected.  Here an `L`-cycle factor is formed by putting an
  arbitrary simple cyclic order on every block.

The cyclic orders can be chosen after the partitions.  Two blocks of the
same partition are disjoint, and the high-girth condition implies that two
blocks from different partitions share at most one point.

**Probability of high girth.** Choose all `d=st` labelled partitions
independently and uniformly, and give their `b=m/L` blocks temporary
labels.  Equivalently, in each color choose a uniform bijection from `[m]`
to `b` labelled groups of `L` slots.  A point belongs to exactly one group
of each color, so there are no parallel incidence edges.  Let `X_ell` count
simple incidence cycles of length `2ell`, for `2<=ell<=h`, and set
`X=sum X_ell`.

For a fixed cycle, adjacent block nodes have different colors.  There are

\[
 K_\ell=(d-1)^\ell+(-1)^\ell(d-1)
\]

cyclic color sequences of length `ell`.  Counting labelled block nodes,
point nodes, and slot assignments gives the finite limit

\[
 \mathbb E X_\ell\longrightarrow
 \lambda_\ell=\frac{K_\ell(L-1)^\ell}{2\ell}.                 \tag{3}
\]

For `ell=2` this is the usual count of two blocks meeting in two points;
the divisor `2ell=4` correctly removes rotations and reversal.  For any fixed
collection of distinct cycles, prescribed incidences in a color have
probability `O(m^{-e_color})`: if a group is prescribed `a` points, its
numerator is `(L)_a`, and the total denominator is a falling factorial of
`m`.  Disjoint cycles asymptotically factor.  If two distinct cycles overlap,
their union has more edges than vertices in the overlapping component, so
all such labelled embeddings contribute `O(1/m)` for fixed parameters.
Consequently, for each fixed `r`,

\[
 \mathbb E (X)_r\longrightarrow \Lambda^r,\qquad
 \Lambda=\sum_{\ell=2}^h\lambda_\ell.                          \tag{4}
\]

The Bonferroni inequalities applied to the first finitely many factorial
moments imply `Pr(X=0)->exp(-Lambda)>0`.  This argument fixes `s,t,L,h`
**before** taking `m` to infinity; it does not require a uniform probability
as these parameters grow.

**Connectivity of a paired union.** Fix the first `L`-block partition and
choose the second independently.  If their union is disconnected, some
nonempty set of size at most `m/2` is a union of `a` blocks of both, with
`1<=a<=b/2`.  For a fixed set of `a` first-partition blocks, the probability
it is also a union of second-partition blocks is
`binom(b,a)/binom(Lb,La)`.  Hence the failure probability is at most

\[
 \sum_{a=1}^{\lfloor b/2\rfloor}
 \frac{\binom ba^2}{\binom{Lb}{La}}
 \le \sum_{a=1}^{\lfloor b/2\rfloor}\binom ba^{2-L}
 \le {1\over b}+{1\over b-1}\longrightarrow0.                \tag{5}
\]

For the first inequality, split `Lb` elements into `L` disjoint sets of
size `b` and choose `a` elements from each; this gives
`binom(Lb,La)>=binom(b,a)^L`.  The last bound uses `L>=3` and
`binom(b,a)>=binom(b,2)` for `2<=a<=b/2`.  There are finitely many
prescribed pairs, so all are connected with probability tending to one.
Combining this event with the positive limiting high-girth probability proves
the existence input.  No claim of an efficient search or a quantitative
uniform size bound is needed.

**Four-edge-cut lemma.** If two `L`-cycle factors on the same vertex set have
connected union, their union is at least 4-edge-connected, even if edges are
labelled parallel.  Every cut has even size.  A cut of size two would cross
one factor twice and the other not at all.  The uncut factor makes one side's
size a multiple of `L`; the cut factor has exactly one partial cycle, so that
size is **not** a multiple of `L`.  This contradiction proves the lemma.

## 3. Construction and proof of Theorem A

Choose `t` to be an even power of two with

\[
 t\ge s^2,\qquad s/(2t)<c,\qquad D:=2t+s-1<4t,
 \qquad L:=D+1=2t+s.                                          \tag{6}
\]

Put `h=max(k,2)` and choose `m` using Section 2, also requiring `m>=2t`.
The vertices are `(i,a)`, `i in [m]`, `a in V(H)`.  The `a`-th *layer*
contains a copy of `[m]`; the `i`-th *island* contains the `s` vertices
`(i,a)`.

For each layer, use its `t` partitions from Section 2.  Every `L`-block
produces a cycle through its `L` vertices in that layer; these are `P`.
Each island gets one labelled copy of `H`, and those edges form `R`.
Edges of `P` join distinct islands; edges of `R` stay inside one island.
If two different packed cycles shared an edge, their blocks would share two
islands, giving a forbidden 4-cycle in the incidence graph.  Hence `G=P union
R` is simple and the packing is edge-disjoint.  Each vertex lies in one
cycle of each of `t` factors, so

\[
 |P|=\frac{st m}{L}=\frac{nt}{L}<\frac n2,\qquad
 d_G(i,a)=2t+d_H(a)\le D.                                    \tag{7}
\]

Pair the factors in each layer as in Section 2.  Their pair unions are
connected and, by the four-edge-cut lemma, each is 4-edge-connected.  On the
high-girth event their edges are disjoint, so the entire layer is
`4(t/2)=2t`-edge-connected.

For a connected component `H_0` of `H`, the host induced by its layers is
connected.  If a nontrivial cut splits any layer, at least `2t` layer edges
cross.  Otherwise it separates whole layers, and some `H_0` edge crosses in
every island; this contributes at least `m>=2t` edges.  Thus each component
of `G` is `2t`-edge-connected.  If `H` is connected, so is `G`, and if `H`
is even, (7) makes `G` even.  The component itself witnesses
`kappa_G(e)>=2t` for every edge, and an endpoint degree bounds
`kappa_G(e)<=D`.  Since `2t` is a power of two and `D<4t`, all original
strengths lie in one dyadic level.

For the clique specialization `H=K_s`, all degrees equal `D`.  Its global
edge-connectivity is also exactly `D`.  Indeed, for a nontrivial cut let `a`
be the number of layers split by the cut.  If `a>=2`, the layer edges give
at least `4t>=D` crossings.  If `a=1`, the split layer contributes `2t`;
at least one island clique is nontrivially split because the split layer
assumes both sides while any other layer is wholly on one side.  That clique
contributes at least `s-1` more edges, for a total at least `D`.  If `a=0`,
every island clique is nontrivially split, giving at least
`m(s-1)>=D` edges.  The last inequality follows from `m>=2t` and
`t>=s²`, and `4t>=D` follows from (6).  Thus `lambda(G)>=D`; the degree
bound gives equality, and `kappa_G(e)=D` for every edge.

Every packed cycle has length `L=D+1`, whence, for every one of its edges,

\[
 w_G(C-\{g\})\ge (L-1)/D=1.                                 \tag{8}
\]

Every residual cycle is contained in an island, has at most `s` edges, and
has original mass at most `s/(2t)<c`.  This proves the weight statements.

It remains to prove the claimed exact local obstruction.  Form the
bipartite incidence graph with one node for each packed cycle, one for each
island, and an edge for each common vertex.  If `S subset P` has at most `k`
cycles, its incidence graph with all islands is a forest: an incidence cycle
would use at most `k` packed-cycle nodes and hence have length at most
`2k<=2h`.

For a fixed original vertex, all pieces containing it form a star in this
incidence forest centered at its island node.  Cutting any incidence-tree
edge therefore separates the corresponding unions of pieces at at most their
one shared original vertex.  A simple cycle cannot use edges from both sides
of a one-vertex separation.  Hence every simple cycle in
`R union (union S)` lies entirely in a single island or a single selected
cycle.  The former are light; the latter supply precisely `S`.  This proves
`k`-frozenness.  It also proves the conflict statement: any new `c`-heavy
cycle using edges of at most `k` packed cycles would be in such a free graph.

For the forest transversal, for any `I subset P`, the packed cycles are
edge-disjoint and (8) gives `w_G(C)>1`.  The given graphic-rank budget gives

\[
 |I|\le\sum_{e\in\cup_{C\in I}C}w_G(e)
      \le r_G\!\left(\bigcup_{C\in I}E(C)\right).              \tag{9}
\]

Rado's matroid-intersection criterion therefore selects one edge from each
packed cycle forming a forest.  The stronger forest-marginal claim follows
from the cited Theorem 1B, applied to the disjoint edge groups `E(C)` with
quota one; it retains the original marginals and does not find a new cycle
packing.  This completes the proof of Theorem A.

### A balanced global exchange, and why the frozen packing is not optimal

The following balancing observation is independent of the construction.  A
**clean Berge ring** is a cyclic list of `q>=3` edge-disjoint simple cycles
`C_1,...,C_q` with distinct marked vertices `v_i` such that consecutive cycles
meet only in their marked vertex, and nonconsecutive cycles are disjoint.
For `q=3` every pair is consecutive, and the three marks must be distinct.
Give the edges arbitrary nonnegative weights, and put `M_i=w(C_i)`.

**Balanced ring lemma.** The edge union of a clean Berge ring partitions into
exactly two simple cycles `C^+,C^-` with

\[
 \min\{w(C^+),w(C^-)\}\ge
 \frac{\sum_i M_i-\max_i M_i}{2}.                             \tag{10a}
\]

In particular, if at least three original cycles have mass at least `b`,
then *both* new cycles have mass at least `b`, regardless of the other
cycles' masses.  Thus if a `b`-heavy packing and a disjoint residual-cycle
family contain such a ring with at least three packed cycles and at least one
residual cycle, replacing its packed members by the two new cycles is a
**monotone coverage augmentation**: no previously packed edge is lost, every
ring residual edge is gained, and the number of packed cycles decreases.

**Proof.** In each `C_i`, the two marks split it into two nonempty arcs.
Choose one arc from each cycle and concatenate them around the ring; the
complementary arcs form the second cycle.  The clean-intersection condition
makes both concatenations simple and the two edge sets partition the old
union.  Let `delta_i` be the difference between the two arc masses.  Choose
its sign greedily opposite the current partial sum.  At every step the
absolute partial sum is at most `max_i |delta_i|<=max_i M_i`.  Since the sum
of the final two masses is `sum_i M_i`, (10a) follows.  Dropping the largest
`M_i` leaves at least two of the three `b`-heavy terms, proving the
corollary.  This is an actual cycle switch, not fractional rounding.  ∎

**Theorem B (crossing the prescribed exchange barrier).** In Theorem A,
assume that `H` contains a simple cycle `B` of length `b>=3`.  The particular
`k`-frozen packing `P` is *not* maximum in edge coverage.  There is a
monotone augmentation which removes `r` cycles of `P`, adds two actual
sharp-heavy cycles, and covers `rb` previously uncovered edges, where

\[
 \max\{k+1,3\}\le r\le \lceil\log_2(2n)\rceil.              \tag{10b}
\]

The resulting packing is still sharp-heavy and still admits the simultaneous
forest-marginal charge.  Thus the obstruction forces an unbounded exchange as
`k` grows, but does not prohibit an exchange of this size on the constructed
instances.  A batch version below covers a positive fraction of the clique
residual, but no `O(n)` residual-clearing statement is asserted.

**Proof.** Choose one of the `t` horizontal factors in each of the `b` layers
whose labels are the vertices of `B`.  All cycles of these chosen factors are
pairwise vertex-disjoint: cycles in one factor are disjoint, and different
layers are disjoint.  In every island take the copy of `B`; these `m`
residual cycles are pairwise vertex-disjoint and have mass `<c<=1`.

Let `J` be the bipartite *intersection graph* whose nodes are these horizontal
cycles and these residual copies of `B`, with an edge when the two meet.  A
horizontal cycle meets a residual copy in exactly one vertex or not at all.
Every residual node has degree `b`, every horizontal node has degree `L`, and

\[
 |V(J)|=m+bm/L<2m\le2n.                                      \tag{10c}
\]

The horizontal-cycle/island graph is a subgraph of the high-girth incidence
graph used in Theorem A.  Hence `J` has no cycle of length at most
`2 max(k,2)`.  It has a cycle because every vertex has degree at least 3.
Choose a shortest one, of length `2r`.  It is induced.  Consequently its
`r` horizontal cycles and `r` residual cycles form a clean Berge ring:
within either side the cycles are vertex-disjoint, and inducedness excludes
all nonconsecutive cross-intersections.  Its marks are distinct because two
neighboring horizontal cycles at the same island come from different layers.
It follows that `r>=max(k+1,3)`.

For the upper bound, a graph of minimum degree at least 3 and girth more than
`2h+1` has at least `1+3(2^h-1)` vertices, by breadth-first search.  Taking
`h=ceil(log_2 |V(J)|)` contradicts that bound, and the girth of `J` is even.
Thus `r<=ceil(log_2 |V(J)|)<=ceil(log_2(2n))`.

Apply (10a) to the `2r` selected cycles.  Each packed cycle has mass at least
`L/D=1+1/D`, while each copy of `B` has mass at least `b/D` because every
original strength is at most `D`.  The maximum-mass member is one of the
packed cycles, since every residual copy has mass `<1`.  Therefore both new
cycles have mass at least

\[
 \frac{(r-1)(1+1/D)+rb/D}{2}
 \ge 1+\frac{11}{2D}>1+\frac1{2t}.                           \tag{10d}
\]

The first inequality uses `r,b>=3`, and the last uses `D<4t`.  Every edge of
`G` has weight at most `1/(2t)`, so deleting *any* one edge of either new
cycle leaves mass greater than 1.  They are therefore sharp-heavy, including
when the original strengths are not uniform.  Their edges partition the
selected union, so the new packing retains all old covered edges and gains
exactly `rb` edges from `r` distinct islands.  Its size falls by `r-2>=1`.
The simultaneous forest-marginal theorem applies anew to the disjoint
sharp-heavy cycles.  ∎

**Theorem B' (batched global gain on the clique residual).** In the clique
specialization of Theorem A, with odd `s>=3` and `t>=s²`, there is a new
sharp-heavy packing `P'` such that

\[
 |P'|\le |P|<n/2,\quad E(P)\subseteq E(P'),\quad
 |E(P')\cap E(R)|>\frac{13}{28}|E(R)|.                       \tag{10f}
\]

It is obtained by actual pairwise edge-disjoint clean-ring switches; every
switch releases at least `k+1` original packed cycles.  As before, all
original inverse-strength weights are retained and a hierarchy-forest
marginal distribution can meet every member of `P'`.  This is a
**constant-fraction gain on this explicit family**, not an additive `O(n)`
residual bound or a universal result.

**Proof.** Write `a=(s-1)/2`.  Take a Walecki partition of each `K_s`
island into the same `a` Hamilton cycle types `B_1,...,B_a`, each of
length `s`.  Set `q=floor(t/a)`.  For each pair `(j,i)` with `1<=j<=a`
and `1<=i<=q`, allocate a fresh horizontal factor in *each* layer.  There
are at most `aq<=t` such factors per layer, so no original packed cycle can
be used by two different pairs.

Fix `j`.  Initially all `m` island copies of `B_j` remain uncovered.  At
one of its `q` batches let `M` copies remain.  Form the bipartite incidence
graph `J` of those `M` cycles and all horizontal cycles in the fresh
factors, one factor in each of the `s` layers.  Thus

\[
 |V(J)|=M+sm/L,\qquad |E(J)|=sM,\qquad
 |E(J)|-|V(J)|=(s-1)M-sm/L.                                  \tag{10g}
\]

The horizontal cycles are mutually vertex-disjoint, as are the chosen
island cycles.  A shortest cycle in `J` is induced and has length `2r`,
with `r>=max(k+1,3)` by the original incidence girth.  Its `r` horizontal
cycles and `r` island copies form a clean ring, so Theorem B's balance
argument replaces them by two sharp-heavy cycles.  Delete these `2r` nodes
of `J` and repeat until the incidence graph is a forest.  This chooses
vertex-disjoint rings *within the batch*, so their graph-edge unions are
disjoint; the distinct allocated factors and residual Hamilton types make
all batches edge-disjoint as well.  Sharing vertices between different
switches causes no problem for an edge packing.

Let `rho` be the sum of the `r` values in this batch.  Initially every
horizontal incidence-node has degree at most `L` and every residual node
has degree at most `s`.  For one induced incidence cycle the sum of its
node degrees counts its `2r` internal incidence edges twice; deleting its
nodes therefore removes at most `r(L+s)-2r` edges.  As it also removes
`2r` nodes, the surplus `|E|-|V|` decreases by at most `r(L+s-4)`.
The terminal forest has nonpositive surplus, so (10g) implies

\[
 \rho\ge\frac{(s-1)M-sm/L}{L+s-4}.                           \tag{10h}
\]

The right side may be negative, in which case the inequality remains true.
Exactly `rho` residual `B_j` copies are covered.  With
`M_*:=sm/[L(s-1)]` and `alpha:=(s-1)/(L+s-4)`, the remaining count after
one batch satisfies

\[
 M_{i+1}\le (1-\alpha)M_i+\alpha M_*,\qquad
 M_q\le M_*+(m-M_*)(1-\alpha)^q.                              \tag{10i}
\]

Here `q(s-1)>=2t-(s-1)`, `L=2t+s`, and `t>=s²`, so

\[
 q\alpha\ge\frac{2t-s+1}{2t+2s-4}\ge\frac34,\qquad
 M_*/m=\frac{s}{L(s-1)}\le\frac1{14}.                         \tag{10j}
\]

For the first bound, `2t>=10s-16` follows from `t>=s²`.
Consequently `(1-alpha)^q<=exp(-3/4)<1/2`, and more than `13m/28`
copies of each `B_j` are absorbed.  These types partition `R`, proving
(10f).  Every switch decreases the packing size, and the original
forest-marginal theorem applies to the final disjoint sharp-heavy family.  ∎

Repeated balanced ring augmentations cannot continue indefinitely: each one
reduces the number of packed cycles.  However, after an exchange the new
cycles may have large, complicated mutual overlaps, and no argument here
shows that another clean ring must exist while the residual is superlinear.
The possibility that this process stops with a hard residual is precisely
where a global selection, switching, or different invariant is still needed.

In fact, **clean rings alone cannot prove the unrestricted theorem**, even if
rings of unbounded length are permitted.  Partition each side of `K_(2m,2m)`
into `m` pairs, and take the `m²` induced squares.  Any two such squares meet
in zero or two vertices, so no clean ring exists at all.  Yet writing the
sides as `A_i,B_i`, `i in Z/(2m)`, the perfect matchings
`M_j={A_i B_(i+j)}` give an actual partition into the `m` Hamilton cycles
`M_(2j) union M_(2j+1)`.  This is optimal by degree.  The square partition
has `Theta(n²)` pieces while the unrestricted optimum is `n/4`, and all
original strengths are `2m`.  Thus one must also handle highly overlapping
pieces, not merely find longer clean rings.  See `BergeMerge184Research.md`
for stronger overlap barriers.

### An unrestricted local-optimum barrier with a linear global solution

A completely explicit quadratic two-piece trap is already available.  For
`N=3^a`, `a>=2`, take the affine lines
`{x,x+h,x+2h}` in `F_3^a` as triangles.  Every pair of vertices lies on a
unique line, so these `N(N-1)/6` triangles partition `K_N`; any two triangles
share at most one vertex.  Replacing one or two of them by arbitrary cycles
and edges without increasing the piece count is impossible unless the
triangles are left unchanged.  Nevertheless Walecki partitions `K_N` into
exactly `(N-1)/2` Hamilton cycles, which is optimal by the vertex-degree
lower bound.  All original strengths are `N-1`, and the starting triangles
have mass `3/(N-1)`.  Thus a quadratic-size locally frozen partition and a
linear global optimum coexist even in a one-strength-level clique.  This is
not an unrestricted graph counterexample.  The same verifier checks the
construction for `a=2,3`, including an actual three-triangle switch.

The previous trap concerns *heavy-only coverage*.  The next statement allows
arbitrary replacement cycles and singleton edges, but still restricts the
number of old pieces touched.  It shows why merely allowing light output
cycles does not turn a bounded-piece local search into a universal proof.

**Theorem C.** For every even `d>=2` and integer `k>=1` there are arbitrarily
large simple connected graphs `G` on `n` vertices with:

* every vertex degree, edge connectivity and original edge strength equal
  to `2d`, and a distinguished partition `T` into `dn/3` triangles;
* for every subset `A` of at most `k` triangles of `T`, the only simple
  cycles in the edge union of `A` are the triangles in `A`.  Hence no
  nontrivial replacement of at most `k` current triangles by *arbitrary*
  cycles and singleton edges, preserving their edge union, can avoid
  increasing the number of pieces; and
* an unrestricted cycle partition of at most `328n` pieces.  This bound is
  uniform in `d` and `k` and uses a known long-cycle lemma quoted below.

Choosing `d` and `k` to tend to infinity, then choosing `n` for each pair,
gives a starting partition with `omega(n)` pieces and an `O(n)` unrestricted
partition, but no nonincreasing bounded-`k` first move.  Any final partition
with at most `Cn` pieces retains at most `Cn` of the `dn/3` original triangles,
so it necessarily reassigns every edge of at least `dn/3-Cn` triangles:
`1-O(C/d)` of all graph edges change their containing piece.  This is a bound
for unrestricted **outputs**, not only for a fixed move sequence.

Each input triangle has original mass `3/(2d)`, so it is light at any fixed
positive threshold for large `d`; every edge nevertheless has an original
sharp-heavy cycle.  In fact any cycle of mass at least `c>3/(2d)` uses edges
from at least `k+1` input triangles, by the local-rigidity conclusion.  This
is **not** a lower bound on the unrestricted optimum.

**Construction and proof.** Apply Section 2 with `s=1`, `t=d`, `L=3` and
`h=max(k,4)`.  Put a triangle on each block of each partition.  Since the
block--vertex incidence graph has no 4-cycle, two blocks share at most one
vertex and no graph edge is repeated.  Each vertex lies in one triangle of
each of `d` factors, so its degree is `2d`, and the number of triangles is
`dn/3`.  Pair the factors.  Each pair union is connected and 4-edge-connected
by the four-edge-cut lemma.  As the pair unions are edge-disjoint, every cut
of `G` has at least `2d` edges.  The degree bound proves equality, and the
whole graph witnesses `kappa_G(e)=2d` for every edge.

If `A` contains at most `k` blocks, its incidence graph is a forest: any
incidence cycle would use at most `k` block nodes and contradict girth
`>2h`.  Splitting at the corresponding cut vertices shows that every simple
cycle of the edge union lies in one triangle.  A triangle not retained as a
cycle must be partitioned into its three singleton edges, so equality in the
piece count is possible only for the original collection `A`.

It remains to establish the unrestricted linear bound.  The graph has no
4-cycle.  Indeed, color every graph edge by its unique triangle.  If a
4-cycle uses four different colors, these are a Berge 4-cycle in the block
incidence graph.  If two consecutive edges have the same color, the other
two edges must have different colors, and those three colors form a Berge
3-cycle.  Two opposite edges cannot have the same color because a triangle
has only three vertices; two adjacent same-color pairs would make two
triangles share two vertices.  All cases contradict incidence girth `>8`.

A `C_4`-free graph on any `v>=1` vertices has at most `v^(3/2)` edges:
any pair has at most one common neighbor, so

\[
 \sum_x\binom{d(x)}2\le\binom v2,\qquad
 e\le \frac v4\bigl(1+\sqrt{4v-3}\bigr)\le v^{3/2}.         \tag{10e}
\]

The same holds for every subgraph of `G`.  The Conlon--Fox--Sudakov
long-cycle lemma, `/corpus/src/1310.0632/1310.0632.tex:218-227`, gives a
cycle of length at least `(m/(18n))²` in any such subgraph on `n` vertices
with `m>=4n` edges.  Greedily remove longest cycles while at least `4n`
edges remain.  In the bin `2^i n<=m<2^(i+1)n`, `i>=2`, there are at most
`648n/2^i` removals, and summing the bins gives at most `324n` cycles.
At most `4n` singleton edges remain, for `328n` pieces.  Because `G` is
even, the remaining singleton-edge graph is even and can itself be
partitioned into cycles without increasing the piece count.  ∎

The finite checker `StrengthUnrestrictedFreeze184Verify.py` separately
checks two explicit girth-10 incidence examples, including a 4-frozen
10-triangle partition of the 15-vertex line graph of the Petersen graph.
Its verified global partition has three cycles, while a concrete 5-triangle
Berge switch already reduces five pieces to two.  The second example has 63
vertices, strength 6, and the same 5-to-2 switch.  The checker does not infer
the infinite construction from these small instances.

### An explicit polynomial-size two-cycle barrier

For a concrete infinite family, the high-girth input can be replaced by
finite affine planes when `k=2`.  Let `x=3^(2a)` with `a>=1`, and set

\[
 q=x^3,\quad s=(x+1)/2,\quad t=2(x^2-x+1),\quad D=2t+s-1.
\]

Then `q` is an odd prime power, `s` is odd, `t` is even, `q+1=st`,
`t>=s²`, and `q>=D+1`.  Take the affine plane over `F_q`.  Its `q+1`
directions partition into `s` groups of `t`.  Use a layer of `q²` vertices
for each group.  In the corresponding layer, every affine line of one of
its directions becomes a simple `q`-cycle in an arbitrary cyclic ordering.
Add a `K_s` on the `s` layer-clones of each affine point.

Any two distinct affine lines share at most one point, so the line/island
incidence graph has no 4-cycle.  For each pair of different directions in
a layer, the union of their cycle factors is connected: every line of the
first direction meets every line of the second.  The four-edge-cut lemma
then gives layer connectivity `2t`, and the clique-cut proof above gives
`lambda(G)=D` and `kappa_G(e)=D` for **every** edge.  Each selected cycle is
sharp-heavy because `(q-1)/D>=1`.  All island cycles have mass at most
`s/D`, which tends to zero; hence for any fixed `0<c<=1`, they are light
for all sufficiently large `a`.  The packing is two-frozen by the same
incidence-forest argument.

Here `n=s q²=(x^7+x^6)/2`, the packing has `q(q+1)` cycles, and its
residual has

\[
 |E(R)|=n(s-1)/2=\Theta(n^{8/7}),\qquad w_G(R)/n\to0.
\]

The selected cycles together with Walecki decompositions of the island
cliques give fewer than `n` actual cycles.  This is an explicit infinite
*local* obstruction, not an unrestricted counterexample.  The all-`k`
construction in Theorem A is probabilistic and is not inferred from this
special case.

## 4. Why clearing every frozen residual is the whole conjecture

Fix `c,k` as above.  Consider the assertion that there is an absolute `C`
(depending on `c,k` but not on `G`) such that, for **every connected even**
`G` and every `k`-frozen original-`c`-heavy packing in it,

\[
                    \tau(R)\le C|V(G)|.                         \tag{10}
\]

Here `tau` counts an unrestricted edge partition into simple cycles and
singleton edges, not just heavy cycles.  If Erdős 184 holds, (10) follows by
applying it to `R`.  Conversely take an arbitrary connected even `H` on
`s>=3` vertices.  Theorem A gives a connected even `G`, with `n=ms` and
`R` equal to `m` vertex-disjoint copies of `H`.  A simple cycle or singleton
edge in `R` lies in one copy, so `tau(R)=m tau(H)`.  Equation (10) yields
`tau(H)<=Cs`.  Summing this bound over nontrivial components handles all even
`H`.  For an arbitrary graph, remove a parity-correcting subset of a spanning
forest, at most `n-cc(G)` edges, and use the even bound on the remainder;
restore the removed edges as singletons.  This gives a uniform linear bound
for the exact specification.  Thus (10) is equivalent to Erdős 184.

In particular, even the additional assumptions of one original strength
level, near-regular edge connectivity, tiny residual mass, individual sharp
lifts, a spanning-forest transversal, and every fixed bounded exchange size
do not make a *universal* residual-clearing theorem automatic.  The converse
above uses arbitrary `H`, not the easy clique subfamily.  It says nothing
about the residual of an optimally chosen heavy packing.

## 5. Finite verification and exact remaining gap

Run

```text
python3 -B Submission/StrengthAugmentation184Verify.py
python3 -B Submission/StrengthUnrestrictedFreeze184Verify.py
python3 -m py_compile Submission/StrengthAugmentation184Verify.py Submission/StrengthUnrestrictedFreeze184Verify.py
sha256sum Submission/Spec.lean
```

The verifier checks the balanced-ring inequality in 300 nonuniform rational
examples and the sharpness estimate in 30 further nonuniform-strength tests.
It also checks the equal-factor cut lemma and the exact finite 4-incidence-cycle
expectation on all 100 pairs of 3-block partitions of six points, as well as
the 6-incidence-cycle expectation on all 1,000 triples.  Independently, it
builds the affine plane of order 11: 121 islands,
three layers, four directions per layer, and 132 selected 11-cycles.  The
result has `n=363`, 1,815 edges, degree and edge-connectivity both 10, so
**every original strength is exactly 10**.  Every selected cycle satisfies
(8) with equality; all 121 residual triangles have mass `3/10<1/2`.
All 8,646 pairs of packed cycles meet in at most one island.  It checks
32 released-pair graphs' actual biconnected blocks, an actual 132-edge
forest transversal (found by graphic/partition matroid augmentations), and
the full unrestricted 253-cycle partition.  It also constructs a 253-edge
forest transversal for the **whole** partition, using 121 residual edges;
by contrast `2w_G(R)=363/5<121`, so no factor-2 marginal distribution could
hit all 121 light triangles almost surely.  It explicitly replaces three
packed 11-cycles and three light residual triangles by two sharp-heavy
cycles of lengths 22 and 20, gaining nine edges without losing any packed
edge; the new 131-cycle packing also has a checked forest transversal.  A
separate run of the batched incidence-surplus procedure on the same small
host (where `t=4<s²`, so the theorem's `13/28` corollary is not being
assumed) makes 27 disjoint ring switches, covers 97 of the 121 residual
triangles, gains 291 of 363 residual edges, and leaves an 89-cycle
sharp-heavy packing with a checked forest transversal.  It verifies the
per-batch surplus and recurrence bounds.
A particular naive greedy transversal selection stops at group 121, while
the verified matroid augmentation finds a transversal.  These finite checks
do not establish the probabilistic existence theorem for all parameters.

The exact remaining gap is a **globally compatible integral clearing**:
find, in every original graph, an `O(n)` cycle/edge partition, or a
strength-heavy packing with `O(n)` singleton residual (or an unrestricted
`O(n)` decomposition of its residual), allowing simultaneous exchanges of
unboundedly many packed cycles.  A fractional solution, a matroid forest
transversal, a pointwise heavy lift, an arbitrary maximal packing, or any
fixed bound on exchange size does not provide that step.  No genuinely
unrestricted superlinear counterexample is obtained.  Both `sorry`s in
`Spec.lean` remain, and its SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
