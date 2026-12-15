# Fixed-fraction clearing: an all-optimal joint-selection obstruction

## Outcome

**No universal proof or disproof of `Submission/Spec.lean` was obtained.**
The fixed-fraction clearing lemma remains unproved, and `Spec.lean` was not
modified. The example below isolates a concrete obstruction: even after
seeing a Hamiltonian, even, `O(n)`-edge reservoir, *every* minimum-piece
source partition, and even every sufficiently near-minimum partition, can
force essentially all its paths through a two-edge reservoir cut. Both the
source and the whole graph are 2-connected and even, and the whole graph has
linear minimum degree. An explicit **nonminimum** source-cycle selection
solves this same example. Thus this is a limitation of a particular
selection/routing strategy, not a counterexample to Erdős--Gallai. The proofs
are mathematical, not Lean formalizations.

## The 2-connected source and Hamiltonian reserve

Fix `r>=2`. Let `H_0` be a chain of seven copies `C_1,...,C_7` of
`K_(2r+1)`. Consecutive cliques meet in a single vertex
`x_i=C_i intersect C_(i+1)`; the six `x_i` are distinct and there are no
other intersections. Put

\[
 n=|V(H_0)|=14r+1,\quad L=C_1\setminus\{x_1\},\quad
 Z=C_7\setminus\{x_6\}.
\]

The graph `H_0` is connected and even. Each `x_i` has degree `4r`, all
other vertices have degree `2r`, and `|L|=|Z|=2r`.

There is a Hamilton cycle `R` in the complement of `H_0`, and a set `S`
with

\[
 L\subseteq S,\quad Z\cap S=\varnothing,\quad
 |\delta_R(S)|=2.                                             \tag{1}
\]

Explicitly, let `U_i` be the private vertices of `C_i`, and put
`B_i=U_i union {x_i}` for `i<=6`, `B_7=U_7`. The seven sets partition
the vertices; there are no `H_0` edges between `B_i,B_j` when `|i-j|>=2`.
Let `Q=U_4 union {v}`, with `v` any vertex of `U_5`; then
`|Q|=|L|=2r`. Put `S=L union Q`, and list its vertices alternately from
`L,Q`, with `v` last. Follow this arc with one unused vertex from each
successively named group in

```text
B2 B4 B6 B3 B1 B5 B7,
then 2r-2 copies of (B2 B6 B3 B5 B7),
then B2 B6 B3 B7,
```

and close the cycle. The group counts fit exactly; every consecutive pair
is in groups whose indices differ by at least two, including both joining
edges, so the cycle avoids `H_0`. Its initial `S`-arc has two boundary edges.

Choose `w in U_4`, then `u in L` with `uw notin R`; this is possible
because `|L|=2r>=4` and `d_R(w)=2`. Since `u,w in S`, and at most two
`R` edges cross `S`, choose `z in Z` with `uz,wz notin R`. The triangle
`T=(u,z,w,u)` is disjoint from `H_0 union R`. Define

\[
 H=H_0\cup T,\qquad G=H\cup R.                               \tag{2}
\]

`H` is even and 2-connected: the edge `uz` joins the two sides of every
former articulation `x_i`, and deleting any other vertex already leaves
`H_0` connected. Also `R` is even, connected, and has exactly `n` edges;
`G` is Hamiltonian, even and 2-connected, with
`delta(G)=2r+2>n/7`. The `x_i` still have source degree `4r`.

## Optimal and near-optimal source partitions

Write `p_min` for the minimum number of pieces in a partition of `H` into
simple paths, cycles and singleton edges. Since `d_H(x_1)=4r` and each
piece has degree at most two at `x_1`, `p_min>=2r`. Conversely,
`p_min<=2r+1`, with a witness whose endpoint load is at most two. To see
this, decompose every `C_i` into `r` Hamilton cycles. For each cycle label
`j`, choose distinct `ell_j in L` and `z_j in Z`, split its first and last
clique cycles at `ell_j,x_1` and `x_6,z_j`, and split the other five at
their two articulation vertices. Concatenate corresponding arcs across the
seven blocks. The resulting two simple `ell_j`--`z_j` paths per label
partition `H_0`, and every active endpoint has load two. Add the triangle
`T` as one cycle.

Now take **any** source partition into `p=2r+t` pieces, selected after `R`
is known. Here `t>=0` is an integer. At every `x_i`,

\[
 \sum_{P}(2-d_P(x_i))=2t.                                    \tag{3}
\]

Call a piece faulty if it uses an edge of `T`, and write `f` for the number
of faulty pieces. Edge-disjointness gives `f<=3`. Every other piece is a
subgraph of `H_0`. A good piece using two edges of `delta_(H_0)(L)` is
trapped in `C_1`; similarly, one using two edges of `delta_(H_0)(Z)` is
trapped in `C_7`. These two piece families are disjoint and all have zero
degree at `x_3`, so (3) bounds their combined size by `t`.

Each of the two `H_0` cuts has `2r` edges. Faulty pieces cover at most
`2f` edges of either cut, since all cut edges at that end meet the same
articulation. Thus, together, at least `4r-4f-2t` good-piece occurrences
cross one of the cuts exactly once. Each such piece is a path, possibly a
singleton edge, with one endpoint in the corresponding end set. There are
`p-f` good pieces, so inclusion-exclusion gives at least

\[
       2r-3t-3f                                               \tag{4}
\]

good pieces with endpoints in `L` and `Z`. None is a singleton, since
`H_0` has no `L`--`Z` edge. Each must cross `delta_R(S)`, so at most two
can have pairwise edge-disjoint individual connectors in `R`. Consequently,
for **any** source partition and routing,

\[
 q:=\#\{\text{individually routed source paths}\}
   \le 4t+3f+2\le4t+11.                                      \tag{5}
\]

This remains true if connectors meet their source paths internally. For a
minimum partition, `t<=1`, so `q<=15`, regardless of how that partition is
chosen. In contrast, it contains at least `2r` pieces.

A good source cycle or singleton edge lies in one clique of `H_0`, so it
misses at least four of the six `x_i`. Summing (3) over those six vertices
shows that there are at most `3t/2` such good pieces, and at most
`3t/2+f` source cycles and singleton edges altogether. Remove all of them,
all `q` individually routed source paths, and even all of `R` for free.
Each removed simple source piece uses at most two edges at any vertex, so
its remaining source degree is at least

\[
        2r-11t-8f-4\ge2r-11t-28.                              \tag{6}
\]

If at most `A n` further arbitrary edges are removed, then, for
`2r-11t-28>B`, the number of vertices of residual degree at most `B` is
at most

\[
       \frac{2A n}{2r-11t-28-B}.                               \tag{7}
\]

For `t<=r/10` and fixed `A,B`, this is `O(A)=o(n)`. In particular it
holds for **every minimum** source partition. This refutes the restricted
near-minimum-partition/individual-routing procedure as a route to the
fixed-fraction lemma, even if it may pay for `O(n)` additional **edges**.
It does not rule out globally cutting and recombining the unrouted paths or
removing additional long cycles.

## An explicit bypass and the unresolved universal step

The same source admits a nonminimum partition into `7r-2<n/2` cycles.
Start with the `7r` clique Hamilton cycles and `T`. Select one Hamilton
cycle from each of `C_1,C_2,C_3,C_4`, along with `T`. These five cycles
have clean cyclic intersections at `x_1,x_2,x_3,w,u` and no other mutual
intersections. Split each at its two marked vertices; concatenating one
arc from each yields a simple cycle, and the complementary arcs yield a
second. Replace the five old cycles by these two. Adding `R` gives an
explicit `7r-1`-cycle partition of `G`. Thus no general lower bound is
claimed: choosing source cycles, rather than minimizing the number of
source pieces, bypasses the obstruction completely here.

A universal proof still needs to choose the reservoir and a *compatible,
not necessarily minimum* source family jointly, or to switch/repack paths
globally, while accounting for actual simple cycles, source/connector
intersections, and unused reservoir edges. The degree-adaptive sample and
parity/connectivity repair in `UniversalSampleGap184Research.md` and
`JointParityLocalLemma184Research.md` do not supply such a non-circular
theorem. CFS's `n^1.9` residual-edge bound likewise does not imply bounded
residual degree on a fixed fraction of vertices. No universal
multiscale/overlap amortization completing this step was found.

## Verification

Run `python3 -B Submission/FixedFractionOptimalRoutingVerify.py` from the
project root. It checks the actual source paths, reserve, cut, degree and
parity bounds, fault-aware partition inequalities, and the five-to-two
cycle switch for `r=2,3,5,9,15,25,39`; for `r<=5` it also checks source
2-connectivity after every vertex deletion. As a boundary test, the script
checks the unaugmented `r=1` chain and exhausts its 3,924 oriented simple
paths; exactly 1,024 have a complementary simple path, all with the stated
endpoint property. These finite tests do not prove the infinite arguments
or the conjecture.
