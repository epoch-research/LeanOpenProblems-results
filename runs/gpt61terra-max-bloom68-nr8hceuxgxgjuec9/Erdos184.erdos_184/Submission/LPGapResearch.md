# Cycle-and-edge partition LP: obstruction to parity-based rounding

This note concerns the ordinary simple-cycle/single-edge interpretation of
`Submission/Spec.lean`; all examples are finite simple graphs. It does **not**
prove or disprove the Erdős–Gallai linear decomposition conjecture. The
principal result below is an explicit, connected, 4-regular family for which
the partition LP, even strengthened by every odd-cut/T-join inequality, has
optimum 2 while the exact integral optimum tends to infinity. The accompanying
`LPGapVerify.py` checks all finite certificates with exact arithmetic and no
third-party library. In particular, no change to `Spec.lean` is required.

## 1. The LP and two upper bounds

Write `tau(G)` for the minimum number of simple cycles and individual edges in
an edge partition. The fractional partition relaxation is

\[
\phi(G)=\min\left\{\sum_C x_C+\sum_e s_e:
  \sum_{C\ni e}x_C+s_e=1\ (e\in E),\quad x_C,s_e\ge0\right\}.
\]

Its dual is

\[
\phi(G)=\max\left\{\sum_e w_e: w_e\le1,\quad
  \sum_{e\in C}w_e\le1\text{ for every simple cycle }C\right\},
\]
where **the `w_e` can be negative**. The singleton constraints are `w_e <= 1`,
not `0 <= w_e <= 1`.

Using the Pyber cycle-and-edge cover bound stated in the task, one gets
`phi(G) <= n-c(G)`. Indeed, for any feasible signed dual `w`, apply the cover
bound separately to components of the positive-edge subgraph `G+`; since all
weights on `G+` are positive, multiplicity in its cover only increases its
weight. Each covering cycle or edge weighs at most 1. Thus

\[
\sum_{e\in E(G)}w_e\le\sum_{e\in E(G+)}w_e
 \le n-c(G+)\le n-c(G).
\]

An integral partition's singleton set `S` has the same degree parity as `G`.
Consequently it satisfies the valid inequalities

\[
\sum_{e\in\delta_G(U)}s_e\ge1
\quad\text{whenever }|\delta_G(U)|\text{ is odd}.\tag{1}
\]

Let `phi_odd` be the LP after *all* such inequalities are added. Despite this
strengthening it still has a linear fractional upper bound:

\[
\phi_{\rm odd}(G)\le 2(n-c(G)).\tag{2}
\]

For a proof, let `T` be the odd-degree vertices. In each component choose a
spanning tree and its unique subset `S` whose odd-degree set is `T`; the
standard leaf-to-root parity rule constructs it, and `|S| <= n-c(G)`. The graph
`H=G-S` is even. Take a fractional partition of `H` of cost at most
`n-c(H) <= n-c(G)` and add `S` as singleton pieces. Each cut whose size in `G`
is odd is crossed oddly, hence at least once, by `S`, so (1) holds. This proves
(2). If `G` is even there are no odd cuts at all, so `phi_odd=phi`.

Selecting such an `S` also proves the ordinary conjecture is equivalent (up to
a change of constant) to decomposing every even graph into `O(n)` cycles: for
the reverse direction remove `S`; for the forward direction, singleton edges
of a partition of an even graph themselves form an even graph and can be
replaced by edge-disjoint simple cycles without increasing the number of
pieces.

## 2. A 4-regular family with unbounded odd-cut-LP gap

### 2.1. A finite four-port certificate

Let `P` be the Petersen graph on vertices `0,...,9`: vertices `0,...,4` form
an ordinary 5-cycle, each `i` is joined to `i+5`, and `5,...,9` form the
5-cycle of step 2 modulo 5. Let `H=L(P)`. Label its 15 vertices by the edges
of `P` as follows; e.g. label `0` means edge `{6,8}` of `P`.

| label | P edge | label | P edge | label | P edge |
|---:|:---:|---:|:---:|---:|:---:|
| 0 | 6,8 | 5 | 7,9 | 10 | 1,2 |
| 1 | 6,9 | 6 | 2,7 | 11 | 5,7 |
| 2 | 0,4 | 7 | 3,8 | 12 | 4,9 |
| 3 | 3,4 | 8 | 1,6 | 13 | 2,3 |
| 4 | 0,5 | 9 | 5,8 | 14 | 0,1 |

Put `F=H-0`, and define the left ports `L_0=1, L_1=8`, and right ports
`R_0=7, R_1=9`. These are the four neighbors of label 0 in `H`. The 14-vertex
graph `F` has 26 edges. Here are eight Hamilton paths in `F`, written from a
left port to a right port:

```
1  5 12  3  2 14  8 10 13  6 11  4  9  7
1  8 10 14  2 12  3  7 13  6  5 11  4  9
1  8 14 10  6  5 11  9  4  2 12  3 13  7
1 12  5 11  6 10  8 14  4  2  3 13  7  9
8  1  5 12  2 14  4  9 11  6 10 13  3  7
8  1 12  5  6 10 13  7  3  2 14  4 11  9
8 10 14  4  2 12  1  5 11  6 13  3  7  9
8 14 10 13  6  5  1 12  3  2  4 11  9  7
```

They have two readily checked properties: (i) each of the four possible
left/right endpoint pairs occurs twice; (ii) each of the 26 edges of `F`
occurs in exactly four paths. The companion Python program checks this directly
from the 15 labelled edges, not from a floating-point LP calculation.

### 2.2. Ring construction and the fractional solution

For `k >= 3`, take disjoint copies `F_i`, `i` modulo `k`. For each `i` and
`j in {0,1}`, add the connector edge `R_j(i) L_j(i+1)`. Call the resulting
simple graph `G_k`. It is connected and 4-regular, with

\[
|V(G_k)|=14k,\qquad |E(G_k)|=28k.
\]

There is a probability distribution on Hamilton cycles in which every edge is
present with probability 1/2: independently select a fair bit `b_i` for every
connector interface. In block `i`, choose uniformly one of the two displayed
Hamilton paths from `L_{b_{i-1}}` to `R_{b_i}`, and join these paths using the
selected connectors. The result is a Hamilton cycle. For each block, its four
endpoint pairs are equiprobable and its two paths for each pair equiprobable;
so each displayed path occurs with probability 1/8 and hence each internal
edge with probability 1/2. Every connector is also selected with probability
1/2. Assigning each Hamilton cycle twice its probability gives a fractional
partition of cost 2, with no singleton edges. Conversely, every piece has at
most `n` edges, so `phi(G_k) >= |E|/n=2`. Hence

\[
\phi(G_k)=\phi_{\rm odd}(G_k)=2.\tag{3}
\]

For even `k` this distribution can be supported on just **eight** Hamilton
cycles: choose independent fair bits `A,B,C`, alternate the connector states
`A,B,A,B,...`, and let the one bit `C` select one of each pair of local paths.
Thus there are eight Hamilton cycles, each edge appearing in exactly four of
them; coefficient 1/4 on each gives the fractional partition. The verifier
checks this stronger certificate for several even `k`.

### 2.3. Two structural lemmas

**Petersen non-Hamiltonicity.** A putative Hamilton cycle uses an even number
of the five spokes. Zero is impossible. If it uses two spokes at indices
`i,j`, its edges within each 5-cycle are a spanning path, so `i,j` must be
adjacent both in the outer 5-cycle (difference `+/-1`) and in the inner one
(difference `+/-2`), impossible. If it uses four spokes, all but index `h`,
then the outer edges are forced to be the two at `h` and the edge between
`h-2,h+2`; inner edges are forced to be the two at `h` and the edge between
`h-1,h+1`. Together with the four spokes these are two disjoint 5-cycles, not a
Hamilton cycle.

**Triangle-color argument.** Let `J` be a simple cubic graph. Its line graph
has a triangle `Delta_z` for each vertex `z` of `J`, on the three incident
edges of `J`. Suppose that the edges of `L(J)` are colored red and blue and
both colors have degree 2 at every line-graph vertex, with neither color
having a triangular component. Each `Delta_z` is then mixed. Its red local
degrees are `(1,1,0)` or `(1,1,2)`. Call an edge of `J` *balanced* if the
corresponding line-graph vertex has local red degree 1 at both endpoints.
Because its total red degree is 2, local red degree 1 at one endpoint forces
1 at the other. Thus the balanced edges form a spanning 2-factor of `J`.
Moreover each red component corresponds to a cycle of this 2-factor: at a
triangle the two balanced edge-vertices are joined directly or by a 2-edge
red path through the remaining edge-vertex. Hence, if red is connected, `J`
is Hamiltonian.

Applying this with `J=P` proves that `H=L(P)` cannot be partitioned into two
Hamilton cycles: the two colors would be connected and have no triangular
component, contradicting the preceding non-Hamiltonicity proof.

The following related **port-pairing lemma** is needed for the exact integral
value. Suppose the 26 edges of `F` are partitioned into a Hamilton cycle and
two vertex-disjoint paths whose endpoints are its four ports. Then those paths
must pair `L_0` with `L_1`, and `R_0` with `R_1`.

To prove it, color the Hamilton cycle red and the two paths blue, reinsert
vertex 0 and color its four incident edges blue. Blue now consists of two
cycles meeting only at 0. No triangle not containing 0 is monochromatic: a
red one would be a component of the 14-cycle, and a blue one would be a
component not containing 0. The two triangles containing 0 correspond to the
ends `6,8` of its Petersen edge. If either is wholly blue, its two ports form
one of the blue paths, yielding the claimed same-side pairings. Otherwise,
the unique edge of each such triangle not incident to 0 is red. At `6` and
`8` the two Petersen edges other than `{6,8}` therefore have local red degree
1; at every other Petersen vertex the mixed triangle has exactly two such
edges. The corresponding line-graph vertices have total red degree 2, so these
edges form a spanning 2-factor of `P` avoiding `{6,8}`. As before, its
components correspond to red components; the single red component would give
a Hamilton cycle of `P`, a contradiction. This proves the lemma.
The verifier independently enumerates the finite instances: `H` has 160
Hamilton cycles, none with a Hamilton complement; `F` has 52 Hamilton cycles,
of which 32 have a two-path complement, all with the stated port pairing.

### 2.4. Exact integral optimum

Every cycle-and-edge partition of `G_k` contains a piece entirely inside
each `F_i`. Indeed, if not, its 26 internal edges would be covered entirely
by crossing cycles. There are four cut edges, so there are at most two such
cycles. If one uses all four cut edges, its two disjoint internal paths cover
at most `14-2` internal edges. If two use two cut edges each, each contributes
at most `14-1` internal edges. Covering all `26=2(14-1)` requires two
edge-disjoint Hamilton paths with all four ports as endpoints; closing them
through vertex 0 would partition `H` into two Hamilton cycles, impossible.
Singleton cut edges only reduce the available crossing capacity. This also
provides a valid LP inequality, absent from the parity LP:

\[
\sum_{C\subseteq F_i}x_C+\sum_{e\in E(F_i)}s_e\ge1.\tag{4}
\]

The `k` internal pieces are distinct, and another piece is needed for the
connectors, so `tau(G_k) >= k+1`. Suppose equality held. Then there is exactly
one internal piece per block and just one noninternal piece, which must be a
cycle using all `2k` connectors. Inside each block it has two vertex-disjoint
paths, with at most `14-2` edges total. Thus the one internal piece must cover
at least `26-(14-2)=14` edges; it must be a Hamilton cycle of `F`, and the two
paths must span all 14 vertices. The port-pairing lemma then says that in
each block the paths pair left ports together and right ports together. But
then the purported single crossing cycle splits into `k` separate cycles,
one per interface, a contradiction. Therefore `tau(G_k) >= k+2`.

For the matching upper bound, use the first displayed 14-vertex path in every
block. Its edge complement in `F` is the triangle `(3,7,13)` plus the path

```
8 1 12 2 4 14 10 6 5 11 9.
```

Join the first paths around the ring using state-0 connectors, join these
complementary paths around it using state-1 connectors, and take each block's
triangle. These are exactly `k+2` edge-disjoint simple cycles. Therefore

\[
\boxed{\tau(G_k)=k+2,\qquad\phi(G_k)=\phi_{\rm odd}(G_k)=2.}\tag{5}
\]

The ratio in (5) tends to infinity even though all the singleton variables are
zero, the graph is even, and for even `k` the fractional solution uses only
eight Hamilton cycles. In particular neither a constant integrality gap for
the basic LP nor one for all odd-cut/T-join inequalities is possible. In fact,
the integral `k+2`-cycle partition also has `s=0`, so **every** valid
inequality involving only the singleton variables is satisfied by the bad
fractional point. This is **not** a counterexample to the conjecture:
`tau(G_k)=(n/14)+2=O(n)`, and the 4-regular graph has only `2n` edges anyway.

## 3. Why signed dual weights are essential

Take `k >= 2` triangles in a chain: vertices `v_0,...,v_k`, with a direct
edge `v_i v_{i+1}` and a second two-edge path through a new vertex for every
`i=0,...,k-1`; add the shortcut `e_0=v_0v_k`. There are `2k+1` vertices and
`3k+1` edges. Every cycle is either one of the `k` triangles or a long cycle
consisting of `e_0` and one of the two routes through each triangle.

The two long cycles using respectively all direct edges and all detours cover
the graph, so its cycle-and-edge cover optimum is 2. Its *fractional partition*
optimum, however, is exactly `1+k/2`. For the upper bound put weight 1/2 on
those two long cycles and on each small triangle. For the signed dual lower
bound put

* `w(e_0)=1-k/2`;
* weight `1/2` on each direct edge;
* weight `1/4` on each detour edge.

Every triangle and every long cycle weighs exactly 1, every edge weight is at
most 1, and the total is `1+k/2`. In this optimal dual the shortcut weight is
negative for `k>=3`; restricting all dual weights to be nonnegative misses an
unbounded gap. The nonnegative dual assigning 1/2 to
the direct edge and 1/2 to one detour edge in each of two different triangles
proves even the fractional *cover* optimum is 2.

The integral partition optimum is `k+1`: with no long cycle, the shortcut is
a singleton and each triangle needs a piece; with one long cycle, at least one
edge from each triangle remains a singleton, since no second cycle survives.
Either `k` triangles plus the shortcut, or the all-detour long cycle plus the
`k` direct edges, attains this. Thus even a 2-cycle cover with only one common
edge need not convert to `O(1)` partition pieces. Its cycles also meet at
many vertices; ignoring that overlap is the failure mode.

An especially simple basic-LP gap has three *Hamilton* cycles. For odd
`m>=3`, take the Möbius ladder on `Z/(2m)` with its three perfect matchings

\[
M_0=\{\{2i,2i+1\}\},\quad
M_1=\{\{2i+1,2i+2\}\},\quad
M_2=\{\{i,i+m\}\},\qquad 0\le i<m.
\]

Every pair of matchings forms a Hamilton cycle: for `M_0` with `M_2`, an even
vertex advances by `m-1` in two alternating steps, and for `M_1` with `M_2`
it advances by `m+1`; both increments have gcd 2 with `2m`. Put weight 1/2
on each of the three Hamilton cycles: every edge is covered exactly once and
`phi=3/2`, by the edge-count lower bound. Each of the `2m` vertices has odd
degree 3, so a partition needs at least `m` singletons and also a cycle (or
else all `3m` edges are singletons). A Hamilton cycle plus its complementary
matching attains this, so `tau=m+1=n/2+1`. The odd-cut LP also has this value:
its vertex cuts give `sum s_e>=m`, and cycles have at most `2m` edges. This
example has only three half-integral Hamilton cycles in its fractional
solution; its basic-LP integrality gap is unbounded, and any attempted bound
`tau <= A phi+B n` must have `B>=1/2`, whatever fixed `A` is. The 4-regular
ring shows that adding all the parity inequalities still cannot give a
bounded multiplicative gap.

A theta graph of three internally disjoint `u`-`v` paths of `L>=2` edges is
another elementary basic-LP gap: `n=3L-1`, `phi=3/2`, and `tau=L+1`, while
`phi_odd=L+1`.

## 4. A dense-family lower-bound check

Let `p` be an odd prime and `b=pt`. In `K_{p,b}`, every vertex on the `b` side
has odd degree, so at least `b` edges are singleton pieces, and every cycle
has length at most `2p`. Consequently

\[
\tau(K_{p,b})\ge b+\frac{(p-1)b}{2p}.
\]

This is attained blockwise. Partition the `b` side into `t` blocks indexed by
`Z/pZ`, take as singleton edges the perfect matching of offset 0, and for
`j=1,...,(p-1)/2` take the 2-regular graph of edges with offsets `+j,-j`.
Each is a Hamilton `2p`-cycle since `2j` is invertible modulo `p`. The same
bound holds for `phi_odd` by summing the odd-cut inequalities at the `b`
vertices, so it is exact there as well. The basic LP instead has value `b/2`:
in each block, take weight 1/2 on each of the `p` Hamilton cycles formed by
consecutive offsets `r,r+1`; each edge appears twice. The edge-count bound
`|E|/(2p)=b/2` gives equality.

With `b=p²`, this yields `tau=(3p²-p)/2` on `p²+p` vertices. Thus any
uniform linear bound in the Lean specification has asymptotic constant at
least 3/2. It also forces `A/2+B>=3/2` in any universal rounding bound
`tau <= A phi+B n`, since `phi/n` tends to 1/2. This is a linear, not a
superlinear, lower bound.

## 5. Remaining gap

The structural inequality (4) cuts off the 4-pole fractional example, but no
rounding theorem using such inequalities for arbitrary, potentially
intersecting or nested obstructions has been proved here. A bound of the form
`tau(G) <= A phi_odd(G) + B n` would imply the desired conjecture by (2); the
examples show that the additive `Bn` cannot in general be omitted.

As a baseline constructive attempt, repeatedly remove a longest cycle whenever
the current graph has `q>2n` edges, then make every remaining edge a singleton.
There is a subgraph of minimum degree at least `q/n`: otherwise deleting
vertices of smaller degree would count fewer than `q` edges in total. An
endpoint of a longest path in that subgraph produces a cycle of length at
least its minimum degree plus one, hence greater than `q/n`. On each dyadic
edge-count scale `(2^j n, 2^(j+1) n]`, this removes all but the next scale in
at most `2n` cycles. There are `O(log n)` scales and at most `2n` final
singletons. This proves an `O(n log n)` bound but loses `O(n)` pieces at each
scale; it does not give the requested linear bound.

No superlinear integral construction or `O(n)` integral rounding is
established. Run `python3 Submission/LPGapVerify.py` for all exact finite
checks. The script also checks the explicit upper decompositions and bipartite
and signed-dual examples; the lower bounds and all-`k` claims are proved above.
