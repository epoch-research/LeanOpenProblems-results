# Balanced split-graph detachment: integral near-1 packing and overlap

## Results and scope

This note gives an **unrestricted integral** global refactorization, not a
selection from a fixed fractional cycle support. It applies to complete
split graphs, to certain edge-disjoint cells with arbitrarily overlapping
cores, and through block cuts. All cycles are actual **simple cycles**;
weights use the degree in the stated **original host**, never the degree in a
residual subgraph. Graphs are finite and simple. There is no claim of
literature priority, and the universal small-threshold questions remain
open. `Submission/Spec.lean` was not altered.

For `S=K_k join I_a`, `k>=2,a>=1`, write `D=a+k-1=|V(S)|-1`.

1. If `k` is even, there is a packing into cycles all containing the
   **entire** `k`-vertex core, each of original mass at least
   \[
      1+\frac1D-\frac1k>\frac12.                                \tag{1}
   \]
   It leaves no edge when `a` is odd, and precisely a core perfect matching
   of `k/2` edges when `a` is even. Parity gives the exact value
   \[
     \boxed{p^{\rm int}_{1/2}(S)=
        \begin{cases}0,&a\text{ odd},\\ k/2,&a\text{ even},
        \end{cases}\qquad k\text{ even}.}                       \tag{2}
   \]
   In particular, **every even complete split graph has a full integral
   original-`1/2`-heavy cycle decomposition**. The uniform full-packing
   threshold `1/2` is best possible for this class: in `K_2 join I_a`,
   every cycle containing the core edge is a triangle of mass
   `1/2+2/(a+1)`. A nontrivial clique `K_s` with `s>=3` is included by
   writing it as `K_{s-1} join I_1`; the other degenerate even split
   graphs are edgeless.
2. Without any parity hypothesis,
   \[
      \boxed{p^{\rm int}_1(S)\le\frac92(|V(S)|-1).}             \tag{3}
   \]
   This is an explicit additive-`O(n)` unrestricted rounding statement for
   this class: since `p_1>=0`, it also implies
   `p^{int}_1(S)<=p_1(S)+(9/2)(|V(S)|-1)`. It does **not** assert a
   bounded-support selection theorem or a theorem for general graphs.
3. If `S_i=K_{k_i} join I_{a_i}` are edge-disjoint cells with even
   `k_i>=2`, private independent sides, and
   `a_i>=k_i-1-(a_i even)`, then their core vertices may overlap in any
   manner compatible with edge disjointness, and
   \[
      \boxed{p^{\rm int}_{1/2}(G)\le |E_0|+
           \sum_{i:a_i\ {\rm even}}k_i/2\le |E_0|+|V(G)|.}     \tag{4}
   \]
   Here `E_0` is the set of edges outside the cells and may not touch any
   private side. If the simpler condition `a_i>=k_i-1` holds for all
   cells, the sum in (4) is at most `|V(G)|/2`. If every `a_i` is odd,
   every cell edge is covered; in particular `E_0=empty` gives a full
   original-`1/2`-heavy integral partition. The side-privacy condition is
   essential to this particular original-degree proof. A separate harmonic
   condition in §4.1 permits arbitrary overlap of sides as well, including a
   dense even example with full integral `3/4`-heavy coverage and quadratic
   degree-overlap quantity.
4. Let every nonbridge block of `G` be a complete split graph, complete
   bipartite graph, or `K_{a,a,c}` with `a>=c>=1`. For every `0<theta<1`,
   with `r(G)=|V(G)|-cc(G)`,
   \[
      \boxed{p^{\rm int}_\theta(G)\le
             \frac{8r(G)}{1-\theta}.}                           \tag{5}
   \]
   No evenness assumption is needed. If `G` is even, the sharper bound
   `6r(G)/(1-theta)` follows; for `theta<1/2` one also has
   \[
      \boxed{p^{\rm int}_\theta(G)\le
             \frac{2r(G)}{1/2-\theta}.}                          \tag{6}
   \]
   The endpoint is sharp in this block class: the even clique with one
   private triangle at every clique vertex has quadratic `p_1`, even
   fractionally. These are special-class results, not universal rounding.

The companion `HeavyResolution184ResearchSplitIntegralVerify.py` checks
aggregate colors, the balancing schedules, actual small cycle
refactorizations, all original-degree inequalities, and overlap/block
examples using integer or exact rational arithmetic. Finite checks do not
replace the external detachment theorem in the proof.

## 1. The detachment input, including loops

We use the colored-detachment theorem of Bahmanian and Rodger, *Multiply
Balanced Edge Colorings of Multigraphs*, Theorem 2, as stated in
`/corpus/src/1710.03836/Multiply_Balanced_Edge_Colorings_of_Multigraphs.tex`,
lines 75--89. The source allows loops in the amalgamated multigraph `H`
and produces a **loopless** detached graph. We use these clauses:

* `(A2)` each clone's degree in a color is floor or ceiling of the color's
  aggregate degree divided by the number of clones;
* `(A3)` multiplicities between clones of a vertex with `k>=2` clones are
  floor or ceiling of its total loop count divided by `binom(k,2)`;
* `(A5)` multiplicities between two different clone classes are floor or
  ceiling of the total cross multiplicity divided by the product of the
  clone counts; and
* `(A7)` a color whose degree/clone ratios are all even integers preserves
  its number of connected components on the **edge-induced support**.

The theorem requires a vertex with one clone to have no loops; this holds
below. All colors are detached **simultaneously**. For us, one amalgamated
core vertex `K` has `k>=2` clones, `binom(k,2)` loops, and exactly `k`
parallel edges to each of `a` individually represented side vertices.
There are no other edges. Thus `(A3)` and `(A5)` force the detached
uncolored graph to be exactly `S`: one core edge per pair and one spoke
per core--side pair.

A selected color consists of `k-t` core loops and two spokes to each
member of some set of `t` side vertices, with `1<=t<=min(k,a)`. Its
aggregate core degree is `2(k-t)+2t=2k`, each selected side has degree 2,
and every other side has degree 0. Its edge support is connected. By
`(A2)` and `(A7)`, after detachment it is one connected 2-regular simple
graph on the entire core and exactly those `t` sides: hence one actual
simple cycle of length `k+t`. It has original local mass
\[
       \frac{k}{D}+\frac{t}{k}.                                 \tag{7}
\]
A residual color has no connectivity requirement and may contain any
unallocated edges. It is important that total multiplicities, not the
individual color multiplicities, force the final uncolored graph to be
simple.

## 2. Balanced refactorization for even cores

Suppose `k` is even. Put
\[
 h=k/2,\quad H=\lfloor D/2\rfloor,\quad
 \epsilon=D-2H=\mathbf1_{a\text{ even}},\quad
 T'=\frac{ak}{2H}.                                             \tag{8}
\]
There are `H` selected colors. Index them cyclically modulo `H`, and
index the side vertices by `j=0,...,a-1`. Assign side `j` to the `h`
colors
\[
       jh,\ jh+1,\ldots,jh+h-1\pmod H.                       \tag{9}
\]
Since `H>=h`, these `h` colors are distinct for each side. The `ah`
consecutive positions in (9) are equidistributed modulo `H`, so the number
`t_i` of sides in a color is either `floor(T')` or `ceil(T')`. Moreover
\[
 1\le \frac{ak}{D}\le T'\le\min(k,a).                          \tag{10}
\]
The left inequality is `(a-1)(k-1)>=0`; for the right, `2H>=a` and
`H>=k/2`. Thus `1<=t_i<=min(k,a)`.

Give color `i` the template from §1 with its assigned sides. Every side
receives exactly `k/2` colors and hence all `k` of its amalgamated spokes
are used. The number of used loops is
\[
 \sum_i(k-t_i)=kH-ak/2=\binom{k}{2}-\epsilon k/2.              \tag{11}
\]
If `epsilon=1`, put the remaining `k/2` loops in one residual color;
otherwise the residual is empty. Simultaneous detachment gives the
claimed cycles. In the residual color the core clone-degree ratio is 1,
so `(A2)` makes it a perfect matching; there are no residual spokes.

Since `t_i>=T'-1>=ak/D-1`, (7) gives (1). If `a` is even, the `k` core
vertices have odd degree in `S`; in any cycle packing they have odd
residual degree, and at least `k/2` edges must remain. This proves (2).
The graph is even precisely when `k` is even and `a` is odd.

For sharpness of the uniform full-packing threshold, let `k=2` and let
`a` be odd. A simple cycle using the sole core edge must return between its
endpoints through exactly one side vertex. Its original mass is
`1/2+2/(a+1)`, so for any fixed `theta>1/2` this edge is uncovered when
`a` is sufficiently large. This is a one-edge obstruction to a *full*
packing, not a superlinear fractional counterexample.

### 2.1. Odd cores and a local near-1 bound

Now let `k>=3` be odd and put `k'=k-1`. Delete one core vertex and all its
`D` incident edges. Apply the even-core construction to
`K_{k'} join I_a`. It leaves at most a further `k'/2` edges. In the
**original** `S`, its remaining core vertices have degree `D=a+k'` and
side vertices have degree `k'+1`. Every selected cycle contains all `k'`
remaining core vertices and `t` sides, where
`t>=ak'/(D-1)-1`. Hence
\[
 \begin{aligned}
 W_S(C)&\ge\frac{k'}D+
       \frac{ak'/(D-1)-1}{k'+1}\\
 &>1-\frac{2}{k'+1}=1-\frac2k.                                 \tag{12}
 \end{aligned}
\]
Indeed, after subtracting `(k'-1)/(k'+1)`, the displayed lower expression
is `k'/(k'+1) * [1/D+a/(D(D-1))]>0`. Thus, for all `k>=2`, the local
construction leaves at most `(3/2)(|V(S)|-1)` edges and has cycle mass at
least `1-2/k`; in an even split graph the remainder is zero and the
stronger lower bound is `1-1/k`. Every such cycle obeys
\[
       |C|\le 2k\le 2d_S(v)\quad(v\in C),                      \tag{13}
\]
because side vertices are independent and all local degrees are at least
`k`. Equation (12) is measured before deleting the core vertex, as required.

## 3. Unrestricted 1-heavy integral remainder in every split graph

First, if `a=1` the graph is `K_{k+1}`. Walecki's standard Hamilton
cycle decomposition covers all edges when its order is odd, and all but a
perfect matching when its order is even. Every Hamilton cycle has mass
`(k+1)/k>1`, and the remainder is at most `D`.

Assume `a>=2`. Define
\[
 t=\left\lceil\frac{k(a-1)}D\right\rceil,\quad q=k-t,\quad
 h=\lfloor k/2\rfloor,\quad \epsilon=k-2h\in\{0,1\}.          \tag{14}
\]
Then `1<=t<=min(k,a)` and, by (7), every template with `t` sides is
1-heavy. Let
\[
 A=\begin{cases}\binom{k}{2}/q,&q>0,\\+\infty,&q=0,\end{cases}
 \quad B=\frac{ah}{t},\quad H_0=\lfloor\min(A,B)\rfloor.     \tag{15}
\]
For `i=0,...,H_0-1`, assign to color `i` the `t` sides with indices
`it,...,it+t-1` modulo `a`. They are distinct, and each side is assigned
at most `ceil(H_0 t/a)<=h` colors. Thus the selected colors use at most
`k` spokes per side and at most `binom(k,2)` core loops. Allocate all
unselected edges to a residual color and apply §1. This produces `H_0`
edge-disjoint **new** 1-heavy core-spanning cycles, leaving
\[
 R=\binom{k}{2}+ak-H_0(k+t).                                   \tag{16}
\]
All side counts and both actual edge capacities are respected; the
construction does not round each fractional cycle independently.

We bound (16). Write `D/2` for the trivial linear scale and put
`Delta=ak-tD`. Before flooring, if `A<=B`, then `q>0` and the remainder is
\[
 R_* =\frac{k\Delta}{q}\le D,\quad
 Dq-k\Delta=(k-1)\bigl(tD-k(a-1)\bigr)\ge0.                   \tag{17}
\]
If `B<=A`, including `q=0`, then
\[
 R_* =\frac{k(tD-ak)}{2t}+\epsilon\frac{a(k+t)}{2t}.          \tag{18}
\]
The ceiling in (14) gives `tD-ak<a-1` and `tD>=k(a-1)`. Consequently the
first term in (18) is less than `D/2`, while the second is at most
\[
 \epsilon\,\frac{aD(k+t)}{2k(a-1)}\le 2D.                     \tag{19}
\]
Thus always `R_*<5D/2`. Flooring in (15) adds less than
`k+t<=2k<=2D`, establishing (3). For even `k`, (18) has no second term,
and the same argument gives the stronger `R<3D`.

## 4. Many overlapping cells, with original host degrees

### 4.1. A harmonic transfer with no privacy or overlap bound

Let the simple host `G` contain edge-disjoint split cells
`S_i=K_{k_i} join I_{a_i}`, with `k_i` even and at least 2. Write
`K_i,A_i` for their core and side, respectively. No vertex-disjointness,
side privacy, evenness of `G`, or bound on the number of overlapping cells
is assumed. Put
\[
 H_i=\left\lfloor\frac{a_i+k_i-1}{2}\right\rfloor,\qquad
 q_i=\left\lfloor\frac{a_i k_i}{2H_i}\right\rfloor.             \tag{19a}
\]
For each side, order its original reciprocal host degrees increasingly as
`w_{i,1}<=...<=w_{i,a_i}`, and define
\[
 \mu_i=\sum_{v\in K_i}\frac1{d_G(v)}+
       \sum_{j=1}^{q_i}w_{i,j}.                                 \tag{19b}
\]
If `mu_i>=theta` for every cell, then
\[
 \boxed{p^{\rm int}_\theta(G)\le |E_0|+
          \sum_{i:a_i\ {\rm even}}k_i/2,}                      \tag{19c}
\]
where `E_0` is the set of edges in no cell. In particular, if all `a_i`
are odd and `E_0` is empty, all host edges are partitioned into actual
original-`theta`-heavy cycles. The sum in (19c) need not be `O(n)` for
arbitrary cells; that additional cost must be separately controlled.

Indeed, every §2 cycle contains the entire cell core and at least `q_i`
side vertices, so its original host mass is at least (19b). It is a
simple host cycle even when its vertices belong to other cells. The cell
edge sets are disjoint, so their simultaneously chosen decompositions do
not conflict. This is a harmonic sufficient condition, not a claim that it
holds for arbitrary cells.

### 4.2. The private-side corollary

For each even-core cell use the balanced construction of §2. A side
vertex belongs to exactly `k_i/2` colors. With `D_i=a_i+k_i-1` and
`epsilon_i=1` for even `a_i`, the average number of sides per color is
`a_i k_i/(D_i-epsilon_i)`. If
\[
 a_i\ge k_i-1-\epsilon_i,                                      \tag{20}
\]
this average is at least `k_i/2`; the row-balanced construction therefore
uses at least `k_i/2` side vertices in **every** color.

The cell's side vertices are private and have original host degree exactly
`k_i`. Consequently every selected cycle has original host mass at least
`(k_i/2)/k_i=1/2`, even if its core vertices have arbitrarily many other
incident edges. Cell edges are disjoint, so all these integral cycle
packings coexist. Their only cell residuals are core perfect matchings of
size `k_i/2` when `a_i` is even; add `|E_0|`.

The private sides of different cells are disjoint: otherwise an incident
edge of one of the edge-disjoint nontrivial cells would violate privacy in
the other. For even `a_i`, (20) and `a_i>=2` imply `k_i/2<=a_i`. Hence
`sum_{i:a_i even} k_i/2<=sum_i a_i<=n`, proving (4). Under
`a_i>=k_i-1`, an even `a_i` is at least `k_i`, giving the stated `n/2`
bound. The core sets are subject only to edge disjointness; in particular
there is no bound on how many core cells can meet one vertex.

### 4.3. Dense shared sides and unbounded overlap

The privacy-free condition is useful even when many cells share **every**
side vertex. Let `k>=2` be even, `r>=2`, take `r` disjoint core cliques
of size `k`, and join each completely to one common independent side of
size `k-1`. There are no other edges. The `r` split cells are edge-disjoint
and have odd side size. The host is even, with
\[
 n=(r+1)k-1,\quad |E|=\tfrac32 r k(k-1),\quad
 d(\text{core})=2k-2,\quad d(\text{side})=rk.                   \tag{20a}
\]
For each cell the balanced rows have exactly `k/2` side vertices, so every
cycle in its full integral decomposition has original host mass
\[
 \frac{k}{2k-2}+\frac{k/2}{rk}
 =\frac12+\frac1{2(k-1)}+\frac1{2r}
 >\frac12+\frac1{2r}.                                          \tag{20b}
\]
Thus all host edges have an integral partition at threshold
`1/2+1/(2r)`, with the side vertices belonging to `r` cells and no
privacy. For `r=2` this is a dense `3/4`-heavy example with
`n=3k-1`, while the degree-overlap quantity
`sum_v(d_G(v)-max_i d_{S_i}(v))` is `k(k-1)=Theta(n^2)`. Taking `r`
unbounded makes the number of cells at each side vertex unbounded, while
retaining a full original-`1/2`-heavy partition. This is a verified
positive example, not a counterexample to unrestricted rounding.

## 5. Original-degree transfer through blocks

For a block `B` of `G`, let `b_v=d_B(v)` and `D_v=d_G(v)` and define
\[
 P_B=\sum_{v\in B}b_v\frac{D_v-b_v}{D_v}.                      \tag{21}
\]
The block--vertex incidence forest gives
\[
 \sum_B P_B\le2r(G),\qquad \sum_B(|V(B)|-1)=r(G).             \tag{22}
\]
For completeness, root each incidence tree at a vertex and write `p(B)`
for a block's parent vertex. At `p(B)`, the summand of `P_B` is at most
`b_{p(B)}`. At any other vertex it is at most the total degree there from
its child blocks. Charging those child degrees to the respective child
block parents gives `sum_B P_B<=2 sum_B d_B(p(B))<=2r(G)`.

Suppose a local edge-disjoint packing in `B` uses cycles of local mass at
least `theta+eta`, with `|C|<=2b_v` at every vertex of every cycle.
Discard cycles whose **original host** mass is below `theta`. Since each
cycle contributes two incident edges at each of its vertices,
\[
 \begin{aligned}
 \eta\sum_{C\ {\rm discarded}}|C|
 &\le\sum_C |C|\sum_{v\in C}\left(\frac1{b_v}-\frac1{D_v}\right)\\
 &\le 2\sum_v\frac{D_v-b_v}{D_v}
           \#\{C\ {\rm discarded}:v\in C\}\\
 &\le P_B.                                                     \tag{23}
 \end{aligned}
\]
This is an **edge-mass** bound for the actually discarded integral
cycles. It does not replace original degrees by residual degrees.

For the block families in (5), let `k_B=delta(B)`. We have local packings
with mass at least `1-2/k_B`, length at most `2d_B(v)` at every cycle
vertex, and at most `(3/2)(|V(B)|-1)` initially uncovered edges:

* Split blocks: §2.1, with `k_B` the core size.
* Complete bipartite `K_{p,q}`, `p<=q`: remove at most one vertex from
  each odd part, losing at most `p+q-1` edges. If both remaining parts
  are nonempty, their sizes `p',q'` are even, `p'<=q'`, and the explicit
  cycles
  \[
    (A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{p'-1},B_{2j+p'-1}),
       \quad 0\le j<q'/2,                                      \tag{24}
  \]
  with `B` indices modulo `q'`, partition the remaining complete
  bipartite graph. Each has original-local mass
  `p'/p+p'/q>=1-1/p` and length `2p'<=2p`. If a part becomes empty,
  leave the entire (linear-size) star. An even bipartite block has both
  part sizes even, zero remainder, and local mass at least 1.
* Symmetric tripartite `K_{a,a,c}`, `a>=c>=1`: the explicit cyclic
  refactorization in `HeavyResolution184ResearchTripartite.md`, §3.2,
  gives local mass at least 1, at most `3a/2<=|V(B)|-1` uncovered edges,
  and cycles of length at most `2(a+c)=2delta(B)`. If the block is even,
  it covers every edge. The special odd-parity `c=1` Hamilton cycles also
  satisfy this length bound.

For all these blocks, `|E(B)|<=k_B(|V(B)|-1)`; for a split or bipartite
block this is immediate, and for a complete tripartite block it follows
from `a(b+c)+bc<=(b+c)(a+b+c-1)` when `a>=b>=c`. Bridges cost one edge.

Set `eta=(1-theta)/2`. In a block with `k_B>=2/eta`, the local mass is at
least `theta+eta`; keep only the original-`theta`-heavy cycles and apply
(23). Discard every edge of every other block. By (22), the sum of the
initial remainders and the small-block/bridge losses is at most
`(2/eta)r(G)`, and the subsequent discarded-cycle loss is at most
`(2/eta)r(G)`. This proves (5).

If `G` is even, every block is even (an even graph is a union of cycles,
and each simple cycle lies in one block); in particular there are no
bridges. The local packings now have zero initial remainder, and split
blocks have mass at least `1-1/k_B`. Using cutoff `k_B>=1/eta` gives a
small-block loss of at most `r(G)/eta` and a host-degree loss at most
`2r(G)/eta`, proving `6r(G)/(1-theta)`. For `theta<1/2`, every local
cycle in every block already has mass at least `1/2`; retain only the
original-`theta`-heavy ones and apply (23) with
`eta=1/2-theta` to prove (6).

## 6. Verification and unresolved universal gap

Run from `/workspace/leanproject`:

```text
python3 -B Submission/HeavyResolution184ResearchSplitIntegralVerify.py
sha256sum Submission/Spec.lean
```

The verifier checks 8,000 balanced even-core schedules, 50,000 exact
1-heavy rounding cases, and 25,100 odd-core original-degree calculations.
It independently materializes small literal refactorizations by deterministic
exact-cover search, and tests both private and shared nonprivate sides. For
`k=6,r=2`, it checks all 90 edges of a 17-vertex even host are partitioned
by 10 cycles of original mass `17/20`, with degree-overlap quantity 30.
An even 71-block host checks the original-degree deletion charge directly.
No optimizer or fixed-support lower bound is used. The detachment theorem
is an explicitly cited external mathematical input; finite checks do not
prove it.

The unrestricted fractional `O(n)` question for **all** even graphs at a
fixed small positive threshold, and a general additive-`O(n)` integral
rounding theorem, remain unresolved here. Neither the single-edge `1/2`
sharpness example nor any fixed-support obstruction is a counterexample
to those universal statements. The genuine unrestricted quadratic
counterexample at `c=1` is in `HeavyResolution184Research.md`.
