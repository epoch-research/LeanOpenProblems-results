# Erdős 184: interlacing through a forest, and a quadratic endpoint-join trap

## Status and results

This is **not a proof or disproof** of Erdős 184. `Submission/Spec.lean` is
unchanged. New infinite statements below have paper proofs here; earlier
results used as inputs are identified and cited. The finite CP-SAT and
edge-list tests in `PathInterlacing184Verify.py` do not establish an
all-orders statement. There is no claimed superlinear lower bound on the
unrestricted cycle/edge partition number, nor on the fragmentation required
by every unrestricted linear-piece partition.

Write `tau(G)` for the least number of simple cycles and single edges in an
**edge partition** of a finite simple graph. In an even graph, the single
edges of any such partition form an even graph and can be replaced by simple
cycles, without increasing the number of pieces. An endpoint is an occurrence:
a simple nontrivial path has two distinct endpoints, and `d(v)` is the number
of prescribed paths ending at `v`.

The conclusions are:

1. A **forest/interlacing certificate** produces an actual partition: paths
   with the same endpoints can be joined using an extremal internal
   intersection, while other paths use pairwise edge-disjoint routes in a
   forest. The routes may meet their paths and other paths at internal
   vertices. For an even graph, the parity-matched singleton graph can first
   be reduced to a forest plus an even graph, at a linear edge cost. A
   finite integer program finds the certificate or certifies that this
   particular method fails. This is a sufficient condition, **not** a
   universal forest-join theorem.
2. A separate greedy lemma closes paths through two-edge connectors in an
   `O(n)`-edge reserve, even when the connector's middle vertex is internal
   to the path. It needs the middle vertices to be outside the **set of all
   path endpoints**, not outside all paths. Omitting that exclusion makes a
   tempting local common-neighbor criterion false: a 10-vertex even graph
   with endpoint load 1 is an explicit CP-SAT-checked counterexample.
3. There is an unconditional, constructive linear theorem for a cyclic
   bipartite progression after **arbitrary deletion of edges at one vertex**,
   for composite as well as prime moduli. Its proof joins Hamilton paths at
   internal intersections and explicitly splits the resulting walks into
   simple cycles. This is stronger than applying the known cyclic matching
   pairing to the undeleted graph; `tau` is not assumed monotone under edge
   deletion.
4. There is an infinite family of even, 2-connected graphs with a prescribed
   Lovász-sized partition into paths and singleton edges such that:
   * retained endpoint load is **1**;
   * the singleton graph is a **matching**, with exactly the required
     endpoint parity;
   * the abstract graph obtained by contracting each path to an endpoint edge
     is a disjoint union of 4-cycles; each lifted component is 2-connected;
   * the **best possible** independent cycle decomposition of those lifted
     components costs `Theta(n^2)` pieces;
   * an explicit nonlocal switch of the actual graph gives `O(n)` cycles,
     in fact at most `6t-4` for `2t` input paths. However, this particular
     switch breaks **all** `8qt=Theta(n^2)` original path transitions in
     the dense regime, so it does not meet a linear-fragmentation requirement.

   Thus even optimal repair of each abstract endpoint component separately
   can be quadratically wasteful. It does not show a quadratic unrestricted
   optimum or that every linear-cycle repair requires quadratic fragmentation.
   A `4t`-regular augmentation has degree asymptotic to `n/25` and
   still has the same bad prescribed endpoint components if the added old
   cycles are kept intact. On this augmented graph there is also a simpler
   `4t-1`-cycle escape that **reuses and rearranges those old cycles** while
   preserving every original path. Keeping the old cycles fixed is therefore
   explicitly a restriction, not a universal lower bound.
5. The same cyclic matching exchange gives linear partitions of the dense
   affine frozen triangle system, and of the dense optimal-basic LP-support
   example. In the latter, every new two-part cycle is outside even the real
   span of the old Hamilton columns for `m>=2`. This does not assume that
   fixed-support rounding works.
6. A new **capped-path matching algorithm** matches middle subpaths across
   endpoint components, turns them into simple cycles at extreme internal
   intersections, and breaks at most three transitions per input path. Unlike
   the original forest certificate, it succeeds on an explicit infinite family
   of even, 2-connected graphs with `Theta(n^2)` edges, load 1, singleton
   matching, and an exact `Theta(n^2)` independent-repair cost. On that family
   it produces `4t=O(n)` cycles while breaking exactly `6t=O(n)` path
   transitions: this time both the output and the fragmentation are linear.
   Each input path is associated with a distinct output cycle differing from
   it in at most eight edges. The block orders are constructed by a
   deterministic dense-graph insertion algorithm, not postulated. This
   family `G_*` is different from `G_0`.
   The same matching algorithm fails on `G_0` for **every** permissible choice
   of its per-layer cap pivots.

The genuine unresolved step is to find such a global switch for **arbitrary**
endpoint-balanced Lovász paths and their parity graph, or to prove a
superlinear unrestricted optimum. The positive criteria in item 1 do not
follow from endpoint parity alone, and the construction in item 4 shows why
optimizing each lifted forest/endpoint component independently is insufficient.

## 1. Interlaced pairs and a forest-join certificate

All paths in this section are nontrivial, simple, and pairwise edge-disjoint;
any other displayed old cycles and the reserve edges are also edge-disjoint
from them. A cycle may share vertices with other cycles.

### 1.1 Two paths with a common extreme

Let `P,Q` be edge-disjoint simple paths from `a` to the distinct vertex `b`.
Orient both from `a` to `b`. If their interiors are disjoint, their union is
one simple cycle. Otherwise list their common internal vertices in their
respective orders. Suppose the **last** common internal vertex `w` on `P` is
the **first** on `Q`, or the same condition holds with `P,Q` exchanged.
Then `P union Q` partitions into two simple cycles.

Indeed, in the first case the prefixes `P[a,w],Q[a,w]` share only their two
ends, and so do the suffixes `P[w,b],Q[w,b]`. Joining each pair gives the two
cycles. The edge sets are disjoint and exhaust `P union Q`. There may be
arbitrarily many other common vertices, and the two resulting cycles may
intersect each other. This is an **extreme-pivot sufficient condition**, not
a claimed characterization of all two-cycle decompositions.

More generally, if `P` and `Q` are any edge-disjoint simple paths with the
same endpoints, `P union Q` is even. Any simple-cycle partition of it has
at most `|E(Q)|` cycles, since every cycle must use a `Q` edge. This remains
true when `Q` meets `P` internally many times. It is important that one
extracts **simple cycles**; a closed walk itself is not counted as one.

### 1.2 The certificate and its exact edge budget

Let `F` be a forest edge-disjoint from all `p` paths. Pick a set `M` of
disjoint pairs of path indices. Every pair in `M` must have the same two
endpoints and satisfy the preceding disjoint-interior or extreme-pivot test.
For every unpaired path `P_i`, require its endpoints to be in the same
component of `F`, and require the unique forest routes `Q_i` between those
endpoints to be pairwise **edge-disjoint**. Their vertices can be on `P_i`,
on other prescribed paths, or on each other.

**Forest-join theorem.** Under these hypotheses, the path edges and `F`
have an actual cycle/singleton partition with at most

\[
                         2|M|+|E(F)|                         \tag{1}
\]

pieces. Add one piece for each old cycle that is kept.

For each pair in `M`, use at most two cycles from Section 1.1. For every
unpaired `i`, partition the even graph `P_i union Q_i` into simple cycles;
there are at most `|E(Q_i)|`. Take unused forest edges as singletons. All
these edge sets are disjoint. This gives (1), including when an unpaired
connector passes through vertices of many other paths.

The certificate can be searched exactly. Create a Boolean variable `x_ij`
for each eligible pair, and `y_i` for each path with a forest route. Impose

```text
 y_i + sum_j x_ij = 1                         for each i,
 sum_{i: e in Q_i} y_i <= 1                  for each forest edge e.
```

Set `y_i=0` if its endpoints are in different forest components. A SAT
solution gives the explicit partition above; an UNSAT answer concerns only
this certificate. The companion program implements these constraints in
CP-SAT and checks every output edge. No polynomial-time complexity or
universal feasibility is asserted.

### 1.3 Parity reduction of the erased singleton graph

Suppose now that `G` is even and its edges are partitioned into `c` old
cycles, `p` paths, and a singleton graph `S`. Thus

\[
                 d_S(v)\equiv d(v)\pmod 2.                   \tag{2}
\]

Choose a spanning forest of `S`, and within it the standard `T`-join for
`T={v:d_S(v) odd}`: an edge is chosen if the subtree below it contains an
odd number of `T` vertices. Let this forest be `F`. Then `S-F` is even,
`|F|<=n-c(S)`, and `S-F` partitions into at most `|S-F|/3` cycles.

If the certificate is feasible for this `F`, it gives a cycle-only
partition of `G` with at most

\[
 c+2|M|+|F|+\frac{|S|-|F|}{3}                                \tag{3}
\]

cycles, interpreting the last term as a real upper bound. In fact **all**
`F` edges are used by the selected routes. Otherwise, after the paired and
routed even subgraphs are removed, the unused part of `F` is both even and
a forest, hence empty. Equivalently, for each `e in F` the number of
unpaired endpoint demands crossing its fundamental cut is odd, and the
certificate imposes capacity one.

For the endpoint-reselection theorem in
`EndpointRebalancing184Research.md`, `p+c=O(n)`, the endpoint load is
`O(log log n)`, and `|S|=O(n)` after retaining the extra erased cycles.
Thus (3) would give `O(n)` whenever its actual finite certificate succeeds.
Nothing here proves it succeeds in general. The matching example in Section
3 has load 1 and parity (2), but its certificate is infeasible.

### 1.4 A sparse two-edge reserve, without an external-path assumption

Let `W` be the set of all path endpoints, and let `S` be any edge-disjoint
reserve graph. Suppose that for each path with endpoints `x,y`,

\[
 |(N_S(x)\cap N_S(y))\setminus W|\ge d(x)+d(y)-1.            \tag{4}
\]

Then one can greedily choose pairwise edge-disjoint connectors `x-w-y` in
`S`, one for each path. The center `w` may lie **inside** that path or any
other path. Before routing a current path, at most `d(x)-1` edges incident
to `x` and at most `d(y)-1` incident to `y` have been used: previous
connector centers are outside `W`. Thus (4) gives an unused choice. If `w`
is outside `P`, the union is one simple cycle; if it is internal, split `P`
at `w` and obtain two simple cycles. The connector edges are not path
edges, so neither cycle is a digon.

For an arbitrary graph this gives at most `c+|S|` pieces: the routed paths
use at most `2p` cycles, the unused reserve edges are singletons, and
`2p<=|S|`. If the entire graph is even, the unused reserve is even, giving
at most

\[
             c+2p+(|S|-2p)/3                                 \tag{5}
\]

simple cycles. This is a real improvement over requiring each path to avoid
a reservoir: for `P=0-1-2-3-4` and `S={02,24}`, the only common neighbor
is the internal vertex 2, and the two output cycles are the triangles
`012` and `234`. The cyclic theorem below uses this phenomenon for many
Hamilton paths at once.

**The endpoint exclusion cannot be silently dropped.** Let the two paths be
`0-8-2` and `1-9-3`, and let

```text
S = {01,12,23,03, 04,15,26,37, 45,67}.
```

The union is even; the four path endpoints have load 1, and each prescribed
pair has two common `S`-neighbors. Nevertheless the only possible centers
are `{1,3}` for the first path and `{0,2}` for the second. Every connector for the first
shares an `S` edge with every connector for the second. Hence no pair of
edge-disjoint length-two connectors exists. Fourteen isolated vertices make
the total `2+10` input pieces Lovász-sized on 24 vertices. CP-SAT proves
this finite infeasibility. This refutes the stronger criterion with all
common neighbors counted, not the corrected condition (4).

### 1.5 A nonlocal capped-path matching algorithm

The following switch allows endpoint components to exchange path segments,
which the forest certificate above does not. A *path transition* is the
unordered pair of consecutive edges at an internal vertex of an input path.
It is **broken** if those edges occur in different output pieces. Cutting at
`B` distinct path transitions gives exactly `p+B` maximal contiguous fragments
of `p` nontrivial input paths.

Let `P_i` run from `u_i` to `v_i` and `Q_i` from `u'_i` to `v'_i`,
`i=1,...,t`. All `2t` paths are simple and edge-disjoint, their `4t`
endpoints are distinct and do not occur internally on any prescribed path,
and the two caps `u_i u'_i`, `v_i v'_i` are edges disjoint from all paths.
Choose two distinct internal vertices `a_i,b_i` that occur in that order
on *both* paths. Require their two prefixes to `a_i`
to meet only at `a_i`, and their two suffixes from `b_i` to meet only at
`b_i`. The caps close these prefixes and suffixes into **two simple cycles**.
The remaining two middle subpaths are `P_i[a_i,b_i]` and `Q_i[a_i,b_i]`.

Make a graph on the `2t` middle subpaths: two are adjacent exactly when they
have the same endpoints and pass the extreme-common-intersection test of
Section 1.1, including disjoint interiors. A maximum matching can be found
in polynomial time by a general-graph matching algorithm. For a matching
`M`, output the `2t` cap cycles and at most two simple cycles per matched
pair; leave each unmatched middle subpath as a path. This is an actual
edge partition with

\[
  \le 2t+2|M|\text{ cycles},\qquad 2t-2|M|\text{ remaining paths},\qquad
  B\le 4t+2|M|.                                              \tag{5a}
\]

The transition bound counts the two cap pivots on each input path and at
most one further pivot on each matched middle path. If `M` is perfect, the
result has at most `4t` cycles and at most `6t` broken transitions, i.e. at
most `8t` original-path fragments. Original cycles or disjoint singleton
edges may be kept separately. If `M` is not perfect, the new middle endpoints
can have much larger load, so (5a) alone does not preserve the balanced-load
invariant of endpoint reselection.

This is a sufficient, efficiently checkable certificate, not a claim that a
perfect matching exists. It strictly goes beyond the forest certificate: the
family `G_*` in Section 4.4 has private endpoints and a singleton matching,
so every path's ends lie in different forest components and no two have the
same endpoints. The forest certificate fails, whereas (5a) has an explicit
perfect matching and solves the whole graph with linear fragmentation. For
contrast, on `G_0` the matching graph has **no eligible pair** for *any*
choice of caps satisfying these hypotheses, as shown in Section 4.2. This
does not rule out more general cap cycles or a different switching method.

## 2. A punctured cyclic progression theorem

Let `m>=2`, let `g` be relatively prime to `m`, and take disjoint sets
`A={A_x:x in Z_m}` and `B={B_x:x in Z_m}`. For `s in Z_m` write

\[
 M_s=\{A_xB_{x+s}:x\in\mathbb Z_m\}.
\]

For distinct progression offsets
`S={a,a+g,...,a+(t-1)g}`, `0<=t<=m`, put
`B(S)=union_{s in S} M_s`. Delete a specified `A_{x0}` and its incident
edges, and denote the resulting graph by `B(S)-A_{x0}`.

**Theorem.** For `t>=2`,

\[
 \tau(B(S)-A_{x0})\le (2+(t\bmod2))(m-1).                  \tag{6}
\]

For `t=0,1`, the obvious bounds `0,m-1` apply. More generally, after
**arbitrary** deletion of edges at `A_{x0}`, the remaining graph has a
partition into at most

\[
 (2+(t\bmod2))(m-1)+t\le4m-3                                \tag{7}
\]

cycles and singleton edges, for `t>=2`; the smaller cases are immediate.
The same statements hold after interchanging the two sides. No primality,
minimum-degree, or external-reservoir hypothesis is used.

**Proof.** Reserve the first two matchings `M_a,M_{a+g}`. Pair the remaining
offsets consecutively. For each pair `s,s+g`, the union of the two
matchings is a Hamilton cycle on `A union B`: moving through the two
matchings changes the `A` coordinate by `-g`. Deleting `A_{x0}` leaves a
simple path `P_s` through **every other vertex**, with endpoints
`B_{x0+s}` and `B_{x0+s+g}`.

Let `w_s=A_{x0+s-a}`. It is not the removed vertex because `s!=a`, and it
lies internally on `P_s`. The two reserve edges at `w_s` join it to the
two endpoints of `P_s`. Different offset pairs have different endpoints,
so all chosen connector edges are distinct. They also belong to reserved,
not path, matchings. Split each `P_s` at `w_s` and close its two halves;
these are simple cycles. If there are `h=floor((t-2)/2)` pairs, they use
`2h` cycles and exactly `2h` reserve edges. Make the other
`2(m-1)-2h` reserve edges singletons; an unpaired last matching, when `t` is
odd, contributes `m-1` more singletons. This proves (6). To get (7),
make the at-most-`t` surviving edges incident to `A_{x0}` singletons. ∎

For dense `t=Theta(m)`, (7) is a genuine `O(m)` theorem for the punctured
progression, not a bound on a sparse input. In particular, the closure paths
above have no unused vertex of the graph available as a center on the
`A` side: every permissible center is an internal vertex of the path.

## 3. A two-path block with an exact linear repair cost

For `k>=1`, take `k` disjoint labelled copies of `K_4`, with vertices
`A_j,B_j,C_j,D_j` in block `j`. Let `u,u',v,v'` be four new vertices. Form

```text
P = u,  A_1 B_1 C_1 D_1,  A_2 B_2 C_2 D_2, ..., A_k B_k C_k D_k,  v
Q = u', B_1 D_1 A_1 C_1,  B_2 D_2 A_2 C_2, ..., B_k D_k A_k C_k,  v'
F = {uu', vv'}.
```

Let `J_k=P union Q union F`. The paths are edge-disjoint, and in each block
their six internal edges are all of `K_4`. The two paths visit every block
vertex. `F` is a matching, all four path endpoints have load 1, and `J_k`
is even and 2-connected. In particular, removing a single vertex from a
block leaves its remaining vertices connected and leaves at least one of
the two edges across each adjacent cut.

**Exact lemma.**

\[
                         \boxed{\tau(J_k)=k+1.}               \tag{8}
\]

**Upper bound.** In each block take the four-cycle `A_j B_j D_j C_j`.
The remaining two internal edges are `A_jD_j,B_jC_j`. Together with the
two connector edges between consecutive blocks and the two end paths
`A_1-u-u'-B_1` and `D_k-v-v'-C_k`, these form one simple Hamilton cycle.

**Lower bound.** It suffices to consider cycle-only partitions. There are
`k+1` two-edge cuts, separating the left cap, each successive pair of
blocks, and the right cap. A simple cycle meets each cut in zero or two
edges, so in a partition one cycle `C_j` is uniquely responsible for each
cut. A given cycle's cut indices form an interval. If `z` distinct cycles
are responsible for cuts, there are exactly `k+1-z` blocks whose left and
right cuts have the same responsible cycle. At such a block that cycle
uses all four boundary edges, incident to four distinct block vertices,
and exactly a matching of two internal `K_4` edges. The four remaining
internal edges cannot leave that block and require another cycle contained
there. These additional cycles are distinct for distinct blocks and from
the `z` crossing cycles, giving at least `k+1`. ∎

Identifying `u` with `u'` and `v` with `v'`, and deleting the two
resulting loops from `F`, gives two Hamilton paths with the **same** endpoints. For `k=2`, the 10-vertex paths

```text
P = 0 1 2 3 4 5 6 7 8 9
Q = 0 2 4 1 3 6 8 5 7 9
```

are edge-disjoint, their even union is 2-connected, and its optimum is 3.
Thus even 2-connectivity does not make two same-endpoint Hamilton paths
replaceable by two simple cycles. The common endpoints have load 2, and no
singleton graph is involved. The verifier enumerates all simple cycles and
uses exact CP-SAT set partition; it also exhausts all such path pairs through
10 vertices. The local lower bound is linear in vertices, not a counterexample
to the original conjecture.

## 4. A quadratic failure of independent endpoint-component repair

We now overlay many copies of the preceding block on the **same** core
vertices without reusing an edge. The construction also gives a nonlocal
switch that is much cheaper than repairing its individual copies.

### 4.1 Construction and parity

Let `q>=53` be prime and let `t` be even, with
`2<=t<=(q-1)/24`. Put

\[
 I=\{2t+1,2t+2,\ldots,3t\}\subset\mathbb F_q.
\]

Take four core parts `A,B,C,D`, each indexed by `F_q`. For each `i in I`
let `u_i,u'_i,v_i,v'_i` be four private endpoints. Put

\[
 x_j=2ij\pmod q,\qquad j=0,\ldots,q-1,
\]

and let block `j` of layer `i` consist of

\[
 (A_{x_j},B_{x_j+i},C_{x_j+2i},D_{x_j+3i}).                 \tag{9}
\]

Since `q` is prime and `i!=0`, these blocks partition all `4q` core
vertices. In this order use the two paths and two singleton edges of
Section 3. Call their union `J_i`; let `G_0` be the union over `i in I`.
Each path goes through **every** core vertex exactly once, but the endpoints
are all distinct.

The edge sets `J_i` really are disjoint. The six kinds of internal `K_4`
edge are complete translation matchings, with the following offset sets:

```text
          pair    AB    AC    AD    BC    BD    CD
          offset   I    2I    3I     I    2I     I
```

Offsets are measured from the earlier to the later named part. All scalar
multipliers 1,2,3 are invertible modulo `q`. The inter-block `P` edges have
`AD` offset `i`; the inter-block `Q` edges have `BC` offset `-i`. The two
closing edges omitted from those matchings are respectively `A_0D_i` and
`B_iC_0`, because the last `x_j` is `-2i`. The sets `I,3I` and `I,-I`
are disjoint in the needed pairs: `I` is between `2t+1` and `3t`, `3I`
is between `6t+3` and `9t<q`, and `-I` lies near `q`. Within a given
matching, different `j` give different edges. Private endpoint edges are
also distinct. This proves disjointness, not just an edge count.

Write `n=4q+4t`. The graph `G_0` is even and 2-connected; every core vertex
has degree `4t`, while every private endpoint has degree 2. The initial
partition consists of `2t` paths and `2t` singleton edges. Its retained
endpoint load is 1, its singleton graph `F` is a matching, and its endpoint
parity is exact. Moreover `4t<=n/2`, so even counting the singletons as
one-edge paths gives a Lovász-sized partition.

Contract each path to a labelled edge between its endpoints and keep `F`.
The abstract endpoint graph is exactly `t` disjoint 4-cycles. The lifted
edge subgraph of each one is `J_i=J_q`. Therefore, by (8), **every**
strategy which partitions the lifts independently has exact cost

\[
 \sum_{i\in I}\tau(J_i)=t(q+1).                              \tag{10}
\]

This allows an optimal unrestricted cycle partition *inside each lift*;
it is not merely the cost of one particular Euler-trail splitting.

### 4.2 A single global interlacing scheme

The same `G_0` has a concrete cycle-only partition of at most

\[
                    \boxed{6t-4}\quad\text{cycles}.         \tag{11}
\]

Here is the switch, with all edges accounted for.

* Pair adjacent offsets of each of the six full matching progressions in
  the table. There are `t/2` pairs per progression; each pair gives a
  Hamilton cycle on its two parts. This uses `3t` cycles.
* The remaining `AD` connector graph is the progression `I` punctured at
  `A_0`. Viewed from `C` to `B`, the remaining `CB` connector graph is
  also the progression `I`, punctured at `C_0`. Apply the construction in
  Section 2 to each. Each contributes exactly `t-2` cycles plus unused
  edges from two reserved matchings. Thus `5t-4` cycles have been chosen.
* Set aside the `4t` private endpoint-to-core edges and the `2t` singleton
  matching edges, as well as the unused reserved-matching edges. Call their
  union `R`. Since `G_0` and the selected cycles are even, `R` is even.
  Deleting `A_0,C_0` from `R` leaves a forest: each pair of reserved
  matchings was a Hamilton cycle before puncturing, hence becomes a path,
  and deleting connector edges preserves acyclicity; the endpoint edges
  left after deleting `A_0,C_0` are just pendant stubs. Every cycle of `R`
  therefore meets `A_0` or `C_0`. Both vertices have residual degree `t`,
  so any cycle decomposition of `R` has at most `t` cycles, by counting
  their incidences with those two vertices.

This proves (11). It explicitly interlaces many old paths at internal
vertices and changes their edge grouping; it neither preserves the old
endpoint-component support nor counts nonsimple trails as cycles. Each core
vertex has degree `4t`, so `tau(G_0)>=2t`. Hence this construction is within
a factor 3 of the actual cycle optimum.

**A failed common-hub shortcut.** Close the natural left cap at `A_0` and
right cap at `C_0` in each layer. All `2t` middle paths then have endpoints
`A_0,C_0`. Write the two middle paths of layer `i` as `R_i,T_i`. Their
first and last internal vertices are

```text
             R_i: B_i,    B_{-i};       T_i: C_{2i},  A_{-2i}.
```

Moreover `R_i` omits only `D_i` from the core, while `T_i` omits `B_i` and
`D_{3i}`. For `R_i,R_j` an extreme pivot would force `j=-i`, impossible
because `I` and `-I` are disjoint. For `T_i,T_j` the first and last common
vertices have different part types `C,A`. For `R_i,T_j`, the last common
on `R_i` is `B_{-i}` and the first common on `T_j` is `C_{2j}`. In the
opposite orientation, the last common on `T_j` is `A_{-2j}`, while the
first common on `R_i` is `B_i` if `i!=j` and `C_{2i}` if `i=j`.
Consequently the matching graph of Section 1.5 has **no edges** for these
caps, even though every middle path has the same two hubs.

In fact *no permissible cap choice* makes that matching algorithm succeed.
The two initial block orders are `A B C D` and `B D A C`, so the only
common vertices with disjoint left prefixes are `A_0,B_i`. The two final
block orders similarly make `C_0,D_i` the only vertices with disjoint right
suffixes. For distinct layers, the resulting middle paths have matching
endpoint pairs only if both layers chose the common hubs `A_0,C_0`, already
ruled out above. Within one layer, an eligible middle-path pair together
with the two cap cycles would partition `J_q` into at most four cycles,
contradicting `tau(J_q)=q+1>4`. Thus its eligibility graph is empty for
**all** choices in Section 1.5. The verifier exhausts these options and
all eligible pairs for `q=53,101`. This is not an obstruction to arbitrary
other cap cycles or more general switches.

**Fragmentation caveat.** This particular global switch breaks *every*
original path transition. Each edge of a block's `K_4` belongs to one of the
selected two-part full-progression cycles, which use only the two parts
containing that edge. At every core vertex on either old path, its two
consecutive path edges meet three different parts, or two parts and a private
endpoint: for the `P` path the pairings are `AD/AB`, `AB/BC`, `BC/CD`,
`CD/AD` (with an endpoint edge replacing `AD` at the caps); for `Q` they
are `CB/BD`, `BD/AD`, `AD/AC`, `AC/CB` (again with endpoint edges at the
caps). Hence no consecutive old path edges occur in the same output cycle.
The `2t` paths each have `4q` internal transitions, giving exactly `8qt`
broken transitions and `8qt+2t` maximal contiguous original-path fragments.
This is quadratic in `n` for the dense choice of `t` below, despite only
`O(n)` *output* cycles. This proves neither that quadratic fragmentation is
necessary for `G_0`, nor that a linear-fragmentation switch exists there.
The separate augmented-graph construction in Section 4.3 preserves all path
transitions, but uses edges absent from `G_0`.

Set `t=2 floor((q-1)/48)` and let `q` grow through primes. Then
`t~q/24`, `n~25q/6`, and

\[
 \frac{t(q+1)}{n^2}\longrightarrow\frac{3}{1250},\qquad
 \tau(G_0)\le6t-4=O(n).                                    \tag{12}
\]

This is a superlinear counterexample to **independent lifted-component
repair**, even with load 1 and a parity-correcting matching. It is **not**
a superlinear counterexample to Erdős 184.

### 4.3 Even regular, linearly dense augmentation

On the `4t` private endpoints, add all edges of `K_{4t}-F`; call the result
`G_1`. This is edge-disjoint from the prescribed paths and `F`. The graph
`K_{4t}-F` has a partition into `2t-1` Hamilton cycles: use the standard
Walecki construction of `K_{4t-1}` and subdivide one suitable edge in each
Hamilton cycle with the new vertex, leaving any prescribed perfect matching
as the unmatched edges. The verifier materializes these cycles.

Thus the initial partition of `G_1` has `2t` paths, `2t` singletons, and
`2t-1` old cycles, altogether `6t-1<=n/2`. Every vertex has degree `4t`:
a private endpoint gets one path edge, one `F` edge, and `4t-2` new edges.
So `G_1` is even and regular, with degree asymptotic to `n/25` for the
choice in (12). If the old endpoint cycles are kept intact and the lifts
`J_i` are treated independently, the cost is `t(q+1)+2t-1`.

There are **two different global escapes**. Keeping the old endpoint
cycles intact, the switch in Section 4.2 uses at most `8t-5` cycles.
Alternatively, the complete graph on the private endpoints contains the
perfect matching `M` joining the two ends of each prescribed path. Close
each path with its edge of `M`, and decompose the remaining `K_{4t}-M`
into `2t-1` Hamilton cycles. This gives

\[
                2t\le\tau(G_1)\le4t-1.                       \tag{13}
\]

The upper construction leaves **all path edges and path transitions
intact** but rearranges the old endpoint cycles. Consequently the quadratic
claim in this section must never be read as saying that every global repair
must switch the core paths, or that a dense regular graph has superlinear
`tau`.

### 4.4 A dense overlay with an actual linear-fragmentation switch

We now construct a **different** overlay `G_*`. It has the same quadratic
independent-repair obstruction, but, unlike the exhibited switch for `G_0`,
it is closed with only a constant number of broken transitions per path.
This is an unconditional infinite-family theorem, not a claim about all
Lovász partitions or a proof of Erdős 184.

Let `q` be prime, let `t>=2` be even, and assume `q>=32t+3`. Put

\[
 I=\{\pm1,\ldots,\pm(t/2)\}\subset\mathbb F_q.
\]

Take core parts `A,B,C,D` indexed by `F_q` and four private endpoints for
each `i in I`. In layer `i`, the block indexed by `x` is

\[
 (A_x,B_{x+i},C_{x-i},D_{x-2i}).                            \tag{13a}
\]

Select an order `pi_i` of *all* `q` block indices, beginning at `0` and
ending at `2i`. In that order use the same two paths and two caps as in
Section 3. We first construct these orders so that the layers really are
edge-disjoint.

**Dense insertion algorithm for the orders.** The six full `K_4` matching
offsets, from the earlier to the later named part, are

```text
          pair       AB    AC    AD    BC    BD    CD
          offset      I    -I   -2I   -2I   -3I    -I.
```

Each scalar is nonzero modulo `q`, so within each part pair the full
matchings of different layers are disjoint. A transition from block `x`
to block `y` adds an `AD` edge and a `BC` edge, *both* with offset
`x-y-2i`. Reject a directed successor `x -> y` if either edge belongs to
any full matching, or was used by a previously ordered layer. There are
at most `t` forbidden `y` from the full matchings, and each previous layer
forbids at most one `y` for each of the two connector types. The same
bound holds for forbidden predecessors. Thus, after `k<t` layers, each
vertex has at most `t+2k` forbidden in-neighbors and at most `t+2k`
forbidden out-neighbors. The full-matching prohibition already excludes
`x=y`.

Keep an undirected edge `xy` only when **both** `x -> y` and `y -> x` are
allowed. This graph has at most `d=6t` nonneighbors per vertex. Let its
distinct prescribed ends be `a=0,b=2i`, and let `U` be their common
neighborhood; `|U|>=q-2-2d`. Greedily extend a path inside `U` until its
last vertex has no unused neighbor. Since that last vertex has at most `d`
nonneighbors, the path contains at least `|U|-d` vertices. Add `a,b` to its
ends; the resulting `a`--`b` path has at least `q-3d>=2d+2` vertices.
For any vertex `x` still outside it, more than half of the current path's
vertices are neighbors of `x`. Some two consecutive path vertices are
therefore neighbors of `x`; insert `x` between them. Repeat to obtain the
required spanning order. Its directed transitions are allowed. Register its
connectors and continue to the next layer. This is deterministic polynomial
time, and directly proves existence at every stage; no random regularity or
unproved Hamilton-connectedness assumption is used.

The resulting `G_*` has `n=4q+4t` vertices and `(8q+4)t` edges. Every
layer is a `J_q`, all layers are edge-disjoint, every core vertex has degree
`4t`, every private endpoint has degree 2, and the union is even and
2-connected. The input partition has `2t` paths and `2t` singletons, at
most `n/2` pieces. Endpoint load is 1 and the singleton graph is the
required parity-matching matching. Its abstract endpoint graph is `t`
disjoint 4-cycles; the optimum if their lifts are repaired independently is
again exactly `t(q+1)`.

**Linear-fragmentation global switch.** The first and last blocks of layer
`i` have indices `0` and `2i`. The two cap cycles are

```text
 A_0, u_i, u'_i, B_i, D_{-2i};
 D_0, v_i, v'_i, C_i, A_{2i}.
```

After removing them, let `R_i=P_i[A_0,D_0]` and
`T_i=Q_i[A_0,D_0]`. The penultimate vertex of `R_i` is `C_i`, and the
second vertex of `T_{-i}` is **the same** `C_i`. Thus the pair
`R_i,T_{-i}` satisfies the extreme-pivot rule, independently of all the
other common vertices. For each `i`, the two resulting simple cycles are:

* the long `R_i[A_0,C_i]` closed by the single edge `C_iA_0` of `T_{-i}`;
* the long `T_{-i}[C_i,D_0]` closed by the single edge `D_0C_i` of `R_i`.

The bijection `i -> -i` uses every middle path once. The cap cycles and
these `2t` long cycles partition the graph exactly. Their lengths are `5`
for each of the `2t` caps, `4q-1` for `t` cycles, and `4q-5` for `t`
cycles. In particular,

\[
  2t\le\tau(G_*)\le4t,\qquad
  \boxed{B=6t,\quad\text{input-path fragments}=8t.}          \tag{13b}
\]

Indeed, each old path is broken exactly at `A_0`, `D_0`, and its indicated
`C` pivot. More strongly, there is a bijection between the `2t` old paths
and the `2t` long output cycles: each `P_i` has **four** edges in the
symmetric difference with its corresponding cycle (three old edges removed
and one foreign edge added), while each `Q_i` has **eight** (seven removed
and one added). The total symmetric difference over these pairs is `12t`.
This is an inter-component exchange using only the original path and
matching edges; it neither adds endpoint chords nor repacks all edges of all
old paths. It is the perfect matching in Section 1.5, while the forest
certificate in Section 1.2 is infeasible.

There is also a useful **unconditional lower bound** on fragmentation in
this family: *every* cycle/singleton partition breaks at least `4t` old
path transitions. For a cycle-only partition, a path with at most one
break has a first retained fragment and a last one. The first fragment's
cycle must use the left cap and the first core edge of its partner, and
the last fragment's cycle must similarly use the right cap and the last
core edge of its partner. Hence the unique break, if any, must occur no
later than the partner's first core vertex and no earlier than its last
core vertex. These two vertices occur in the opposite order required for
that inequality: they are `B_i` then `C_i` on `P_i`, and `A_0` then
`D_0` on `Q_i`. Each of the `2t` paths therefore loses at least two
transitions. If singletons are present, their edges form an even graph;
replace them by simple cycles. No transition originally kept inside a cycle
is destroyed, so the lower bound also applies before this replacement.
Thus (13b) is within a factor `3/2` of the least possible number of broken
transitions, without asserting the exact general optimum.

For `t=2 floor((q-3)/64)` and primes `q` tending to infinity,
`t~q/32`, `n~33q/8`, and

\[
 \frac{t(q+1)}{n^2}\longrightarrow\frac{2}{1089},\qquad
 \frac{4t}{n}\longrightarrow\frac1{33},\qquad
 \frac{6t}{n}\longrightarrow\frac1{22}.                     \tag{13c}
\]

Adding `K_{4t}-F` on the endpoints makes a `4t`-regular graph of degree
asymptotic to `n/33`, with `2t-1` old Hamilton cycles. Even if those old
cycles are frozen, the switch above uses `6t-1` total cycles and breaks
only `6t` path transitions; reusing the old cycles gives the separate
zero-break chord escape of Section 4.3. Neither augmentation is needed for
the base-family switch.

## 5. Frozen affine triangles and fixed LP support

The preceding algorithm is not justified by assuming bounded local
recolorings or a fixed fractional support. The following explicit checks
connect it to the two requested obstructions.

### 5.1 The frozen affine system

For prime `p>=7`, the dense system in `TwoFactor184Research.md` has triangles

\[
 T_{x,a}=(A_x,B_{x+a},C_{x+3a}),\qquad x,a\in\mathbb F_p.
\]

It partitions `K_{p,p,p}` into `p^2` triangles in `p` triangle factors.
The cited note proves that no different degree-preserving factorization is
obtained by recoloring one through five edges, while a whole-layer exchange
gives the optimal `p` Hamilton cycles. The present verifier independently
poses the 1-to-5-edge question to CP-SAT for `p=7` and gets **INFEASIBLE**.

There is also an elementary partition using only the cyclic-matching
primitive of Section 2. For each pair of parts, pair the nonzero offsets
`(1,2),(3,4),...,(p-2,p-1)` into Hamilton cycles on those two parts. The
three unused offset-zero matchings form the `p` diagonal triangles
`T_{x,0}`. The total is

\[
                 3(p-1)/2+p=(5p-3)/2                         \tag{14}
\]

simple, edge-disjoint cycles. It is not a factor-preserving five-edge
recoloring; it is a global reassignment.

For a cycle partition, call an unordered pair of consecutive incident edges
at a vertex a *transition*. Every old triangle not retained as an output
triangle loses at least one of its old transitions, since preserving all
three would force that triangle to be an entire simple output cycle.
Consequently **any** output with `P` pieces loses at least `p^2-P` old
transitions. The explicit partition (14) retains exactly the `p` slope-zero
triangles, and loses exactly `3p(p-1)` old transitions: every other output
cycle stays within two parts, whereas each old triangle transition joins
two different part pairs. Large simultaneous switching is therefore
necessary for a linear output from this prescribed triangle decomposition.
There is no conflict with the low-fragmentation `G_*` switch: its input
pieces are paths, not these `p^2` old triangles, it creates new cap cycles,
and it does not preserve the degree of every old factor color. Its
constant-edge changes per path are not a permitted degree-preserving
five-edge recoloring of the affine 2-factorization.

### 5.2 The quadratic-discrepancy LP example

Use the optimal basic half-integral solution of
`GlobalExchange184Research.md`, Section 2, on
`K_{2m,2m,2m}` with `n=6m`. Its `4m` old Hamilton cycles have cost `2m`;
every signed-integer or binary combination of those prescribed columns has
at least `4m^2=n^2/9` erroneous edges. This is a fixed-support discrepancy,
not an integral gap: the cited note also has an optimal `2m`-cycle partition.

Independently, pair offsets `(0,1),(2,3),...,(2m-2,2m-1)` between each
pair of parts, now viewed as `Z_{2m}`. This produces `3m=n/2` simple
cycles of length `4m`, partitioning the entire graph. They are new cycles,
not old support cycles. More strongly, for `m>=2` **every one lies outside
the real span** of the prescribed support:

* Each old support column is constant (all 0 or all 1) on each of the
  `m` labelled lifts of a fixed base edge in a fixed old layer; other old
  layers are edge-disjoint from that block.
* Among the two consecutive new offsets, choose one with nonzero residue
  `r modulo m`. For one fixed source half of a part, its cyclic matching
  splits between the two target halves into nonempty portions of sizes
  `r` and `m-r`. The edges in either portion lie in one old-layer/base-edge
  block, but occupy only part of its `m` edges. The other new offset has a
  different residue modulo `m` and does not fill that block.

Thus the new cycle vector is not constant on that block and cannot lie in
the real span. The small `m=1` case can be checked directly; the verifier
checks it with exact rational rank. CP-SAT also independently minimizes the
binary discrepancy for `m=1,...,6`, obtaining exactly `4m^2`. The verifier
checks every edge of the new partition and independently checks its cycles
are outside the old binary span. The nonlocal construction does not select
or round the fixed old support.

## 6. Verification, caveats, and the remaining gap

Run

```text
python3 -m py_compile Submission/PathInterlacing184Verify.py
python3 Submission/PathInterlacing184Verify.py --full
sha256sum Submission/Spec.lean
```

The `--full` run checks 10,084 punctured progression instances, including
composite moduli and different incident-edge deletions; 1,125 random even
graph instances of the corrected common-neighbor rule (802 selected centers
lie inside their path); the 10-vertex CP-SAT counterexample to the uncorrected
rule; and 400 small forest-certificate instances. It enumerates all simple
cycles and proves CP-SAT optima `k+1` for the block graph with `k=1,...,6`.
For the common-endpoint Hamilton-path search, all 4,174 edge-disjoint ordered
pairs on 10 vertices are 2-connected and exactly four need more than two
cycles; none of the pairs through nine vertices does. This is a finite search,
not the proof of (8).

For the actual overlays, the fully edge-checked output includes:

| `q` | `t` | `n` | independent cost `t(q+1)` | global `G_0` cycles | broken path transitions | regular chord escape |
|---:|---:|---:|---:|---:|---:|---:|
| 53 | 2 | 220 | 108 | 8 | 848 | 7 |
| 101 | 4 | 420 | 408 | 20 | 3232 | 15 |
| 241 | 10 | 1004 | 2420 | 56 | 19280 | 39 |
| 503 | 20 | 2092 | 10080 | 116 | 80480 | 79 |
| 1009 | 42 | 4204 | 42420 | 248 | 339024 | 167 |

The separate `G_*` construction produces the following fully edge-checked
partitions; every original path transition is checked against the outputs:

| `q` | `t` | `n` | independent cost `t(q+1)` | output cycles | broken transitions | input-path fragments |
|---:|---:|---:|---:|---:|---:|---:|
| 67 | 2 | 276 | 136 | 8 | 12 | 16 |
| 131 | 4 | 540 | 528 | 16 | 24 | 32 |
| 331 | 10 | 1364 | 3320 | 40 | 60 | 80 |
| 643 | 20 | 2652 | 12880 | 80 | 120 | 160 |
| 1291 | 40 | 5324 | 51680 | 160 | 240 | 320 |

The solver also tests a small member of the same block template, with `q=7`,
`t=2`, `I={1,-1}`, and block orders

```text
 pi_1  = (0,1,3,4,6,5,2),
 pi_-1 = (0,1,3,6,2,4,5).
```

These orders are checked explicitly; `q=7` is outside the sufficient
`q>=32t+3` existence bound. Its 8-cycle switch breaks 12 transitions.
CP-SAT proves that **11 or fewer** are impossible, even with no prescribed
limit on the number of cycle/singleton pieces. To see why 15 colors suffice
in the test: replacing singleton edges by cycles cannot increase the number
of broken transitions; the matching reserve contains no cycle; and any
cycle partition with `B` breaks has at most `p+B=4+B` cycles, since each
cycle contains an original-path fragment. The model permits each color to
be a union of vertex-disjoint cycles, so it is a relaxation of every cycle
partition with at most 15 cycles. The result is a finite solver certificate,
not an all-`q` proof of exact fragmentation optimality. A separate
solver-discovered, fully edge-checked 7-cycle partition has transition breaks
`[2,4,3,4]` across its four paths. It falsifies the tempting stronger claim
that *each* path must lose at least three transitions.

The affine test includes `p=7,11,17,31,101`; CP-SAT proves the frozen
five-edge statement at `p=7`. The LP-support tests use `m=1,...,6` and
prove the stated finite binary optima. The verifier uses OR-Tools CP-SAT and
the local, independent construction data from `TwoFactor184Verify.py` and
`GlobalExchange184Verify.py`. An `OPTIMAL` or `INFEASIBLE` solver result is
finite computational evidence, not a kernel-checked proof of the infinite
claims.

The missing universal step remains substantial. The forest certificate can
fail even when parity, load one, and a singleton matching all hold. The
overlay shows that charging each optimal lifted endpoint component is
quadratically expensive, while the affine and LP examples show why bounded
local recoloring or rounding only prescribed support cycles is insufficient.
The punctured-progression and overlay switches solve their explicitly
structured families, not arbitrary balanced path systems. Moreover, the
`G_0` switch fragments the original paths quadratically; whether `G_0` or
general balanced systems can always be closed with both `O(n)` output pieces
and only `O(n)` path fragments remains open here. No superlinear lower bound
on the fragmentation of every unrestricted linear-piece output is proved.

`Submission/Spec.lean` SHA-256 remains
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
