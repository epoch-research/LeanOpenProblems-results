# Heavy cycles: signed duals, weak credits, and the rounding barrier

## Status and main findings

**The universal question remains open here.** I do not prove an `O(n)`
fractional or integral original-degree-heavy deficit for all even graphs,
and I do not construct a superlinear *unrestricted fractional* deficit for
any fixed `c<1/4`. In particular, no disproof of Erdős 184 is claimed.
`Submission/Spec.lean` was not modified. The results below are ordinary
mathematical arguments, not Lean formalizations.

The main new points are as follows.

1. **A deletion-sensitive signed-dual theorem.** For `0<c<1/4`, a set of
   deleted edges `F` creates at most
   `[2 r(G-F)+4c|F|]/(1-4c)` edges of `G-F` that are unsupported there,
   with support still defined using degrees in the *original* `G`.
   Consequently every feasible signed deficit dual `y` satisfies

   \[
   \sum_e y_e\le {2r(G)\over1-4c}+
       \sum_{-b<y_e<0}(b+y_e),\qquad b={4c\over1-4c}.
   \]

   Thus duals whose negative entries are all at most `-b` have `O(n)`
   objective. In particular, for `c<=1/8` the **integer-valued** signed
   dual has `O(n)` objective. This is *not* the unrestricted LP theorem:
   weak negative credits remain, and the integer dual need not be optimal.
2. **An exact all-supported family and forced weak credits.** A family with
   a single 2-connected core and private triangle blocks has an exact
   fractional deficit and an explicit optimal dual. For every fixed
   `0<c<1/4` and every `alpha>0`, parameters can be chosen so that its
   deficit is `Theta(n)`, every edge is supported, and **every** optimal
   dual has `Theta(n)` edges with `-alpha<y_e<0`. There is also a sequence
   with `Theta(n/log n)` fractional deficit, `Theta(n)` such negative
   edges, and their common magnitude tending to zero. Thus one cannot
   assume an optimal dual has a fixed gap below zero, or only `o(n)` weak
   negative entries. These examples have only linear or sublinear deficit,
   so they do **not** refute the proposed fractional bound.
3. **An exact integral calculation in a subfamily.** At `c=1/5`, for
   every integer `t>=1` there is a connected even graph with all edges
   supported and

   \[
     n=2400t^2-48t,\quad
     p_{1/5}=100t^2-{100t\over3},\quad
     p^{\rm int}_{1/5}=100t^2-32t.
   \]

   The residual integrality gap is exactly `4t/3`, unbounded but
   `O(sqrt(n))`. This is not a superlinear gap.
4. **Why shared padding does not amplify this obstruction.** Replacing the
   private padding by a shared complete bipartite reservoir would make the
   putative positive dual support quadratic in the new order. However, an
   explicit heavy mixed cycle has signed value `+2`, so the proposed dual
   is infeasible. In fact the shared-reservoir graph has a full explicit
   original-heavy integral partition. This rules out this particular
   superlinear amplification, not all possible constructions.
5. **A nonnegative-length minimax theorem, and its limitation.** In a
   2-connected block, if a vertex or an edge is an anchor whose containing
   cycles are all heavy, the block has a fractional cover by anchored heavy
   cycles of cost at most `|B|-1`. The proof uses arbitrary nonnegative
   edge lengths and Bondy--Fan. This is a **cover** theorem, not the
   packing-deficit dual. A subdivided clique gives rooted fractional cover
   cost `Theta(n)` but rooted fractional/integral packing deficit
   `Theta(n^2)`; the same graph has an unrestricted full heavy partition.
   Even two individually supported edges in a 2-connected even graph need
   not lie together on any heavy cycle.
6. **A particularly simple support-rounding obstruction.** On even regular
   bipartite graphs there is an exact zero-deficit fractional heavy packing
   with all coefficients `1/2`, each edge in exactly two supported cycles,
   and the support conflict graph a disjoint union of triangles. Every
   integral selection *from that support* leaves `Theta(n^2)` edges. A
   second connected even-regular construction has an **optimal extreme**
   fractional solution with the same quadratic barrier even though any
   two support cycles share at most one edge. Both graphs nevertheless
   have full heavy integral partitions by global
   refactorization. A general collision-cost rounding lemma is also
   recorded, but its additional `O(n)` hypothesis fails in these examples.

The new proofs build on the reviewed `HeavySwitch184Research.md` and
`HeavyPackingGlobal184Research.md`. Those notes established, among other
things, the `O(n)` number of individually unsupported edges for `c<1/4`,
the linear `c=1/5` fractional compatibility example, a quadratic maximal
packing trap, and fractional transfer for certain original blocks and
controlled-overlap cells. They did **not** establish the arbitrary-overlap
packing or safe rounding step. The present results do not fill that step.

## 1. The correct LP and its two very different nonnegative formulations

Write `r(G)=|V(G)|-cc(G)`, including isolated vertices in `cc(G)`, and let
`D_v=d_G(v)`. All degrees, even in subgraphs, are the original degrees of
`G`. For a simple cycle let

\[
 W_G(C)=\sum_{v\in C}{1\over D_v},\qquad
 a_{uv}=\frac12\left({1\over D_u}+{1\over D_v}\right).
\]

Then `a(C)=W_G(C)` and `sum_e a_e=n_+/2`. In particular, every integral
or fractional `c`-heavy packing has `sum_C x_C<=n_+/(2c)`.

Let `p_c(G)` be the minimum total residual of a fractional packing:

\[
 p_c(G)=\min\left\{\sum_e z_e:
 z_e=1-\sum_{C\ni e}x_C\ge0,\quad x_C\ge0,\quad W_G(C)\ge c\right\}.
\]

The variables range over actual **simple** cycles. Finite LP duality gives

\[
\boxed{p_c(G)=\max\left\{\sum_e y_e:\ y_e\le1,\quad
              y(C):=\sum_{e\in C}y_e\le0\quad
              \text{for every $c$-heavy }C\right\}.}             \tag{1}
\]

The `y_e` may be arbitrarily negative. Equivalently, put
`ell_e=1-y_e>=0`. The packing-coverage dual has the **lower** constraints

\[
 \ell(C)\ge |C|\quad(C\ \text{heavy}),\qquad
 p_c(G)=|E(G)|-\min_{\ell}\sum_e\ell_e.                         \tag{2}
\]

One may not impose `ell_e<=1`, equivalently `y_e>=0`: that would eliminate
negative credits and reduce (1) to a pointwise unsupported-edge calculation.

By contrast, nonnegative lengths satisfying `ell(C)<=1` for heavy cycles
are the dual of a **fractional cover** with edge loads at least one, not
of the packing in (1). Section 5 gives a real minimax theorem in that
upper-constraint setting and an exact example showing why it cannot simply
be read as a packing theorem.

For context, a maximal integral heavy packing in an even graph leaves a
light even subgraph; the earlier light-sparsity argument yields
`p_c(G)<2c|E(G)|` when `G` has an edge. This is a constant-fraction bound,
not `O(n)` on dense graphs.

## 2. A deletion-sensitive unsupported-edge and dual theorem

For `J=G-F`, let `U_c(J;G)` consist of the edges of `J` on no simple
cycle of `J` with original mass at least `c`. Thus, unlike unsupported
edges in `G`, the definition is sensitive to deletions but never recomputes
degrees.

### Theorem 2.1

For every simple `G`, every `F subset E(G)`, and `0<c<1/4`,

\[
 \boxed{(1-4c)|U_c(G-F;G)|\le 2r(G-F)+4c|F|.}                  \tag{3}
\]

The graph need not be even. For `F=empty` this recovers the previous
linear unsupported-edge estimate, with `r(G)` in place of `n-1`. The
Bondy--Fan theorem used below says that in any 2-edge-connected weighted
graph on `s` vertices, nonnegative edge weights have a simple cycle of
weight at least `2w(E)/(s-1)`; see the statement in
`/corpus/src/1911.07778/introduction.tex:50-53`.

**Proof.** We spell out the deletion accounting, since applying the old
unsupported bound to `G-F` using its *new* degrees would be invalid.

First, if every cycle of a subgraph `H` has original mass `<t<1/2`, put
`S=sum_{v in V(H)}(D_v-d_H(v))`. Then

\[
 (1-2t)|E(H)|\le r(H)+tS.                                      \tag{4}
\]

Indeed, delete the bridges of `H`; their number is at most `r(H)`. The
remaining graph `K` is bridgeless and light. A leaf-block/Bondy--Fan
argument gives an orientation of `K` with outdegree at each vertex with
`D_v>0` below `tD_v` (vertices with `D_v=0` are isolated): for each edge
subgraph choose a leaf block; a bridge of that edge subgraph
lies on a light cycle of `K`, while a 2-connected leaf block `B` satisfies
`sum_v d_B(v)/D_v<t(|B|-1)` by Bondy--Fan. Delete a nonarticulation vertex
of ratio below `t`, and repeat. Hence `|E(K)|<=t sum_{v in V(H)}D_v`;
using `sum D_v=2|E(H)|+S` proves (4).

Next use blocks of `J`, including bridge blocks. At each nonisolated
vertex choose a block of maximum local degree. Root each block--vertex
incidence tree. Comparing the chosen block with the parent block, and
charging child blocks at their parent vertices, gives

\[
 \sum_v\bigl(d_J(v)-\max_{B\ni v}d_B(v)\bigr)
 \le \sum_B d_B(p(B))\le r(J).                                \tag{5}
\]

Here `d_B(p(B))<=|B|-1` uses simplicity. An edge is **retained** when
both ends chose its block; let `R` count the others. Each nonretained edge
is counted at least once in (5), so `R<=r(J)`.

Call a block light if it contains no cycle of original mass at least
`2c`. In a 2-connected block, for any edge `e` and cycle `C` there is a
cycle through `e` containing at least half the nonnegative vertex mass of
`C`. Indeed, if `e` is disjoint from `C`, Menger gives disjoint paths from
the two ends of `e` to distinct vertices of `C`; adjoining `e` and either
complementary arc of `C` gives two cycles whose union contains `C`. The
one-end-on-`C` and chord cases are analogous, and `e in C` is immediate.
Thus every edge of a non-light block is `c`-supported in `J`. Bridge
blocks are light.

Let `P` be vertices whose selected block is light, and let `H` consist of
the retained edges whose selected block is light. If a retained `J`-edge
is incident to `P`, it belongs to `H`; thus the total original-degree
deficit on `P` is at most `2|F|+2R`. Every `H`-cycle lies in a light
original `J`-block, hence has mass `<2c`. Applying (4) with `t=2c` gives

\[
 (1-4c)|E(H)|\le r(J)+4c(|F|+R).
\]

An unsupported edge is nonretained or lies in `H`, so

\[
 (1-4c)|U_c(J;G)|\le (1-4c)R+r(J)+4c(|F|+R)
                   \le 2r(J)+4c|F|.
\]

This proves (3). Empty edge sets and isolates cause no exception. ∎

### Corollary 2.2: the weak-credit remainder

Set

\[
 A={2\over1-4c},\qquad b={4c\over1-4c}.
\]

For any feasible `y` in (1), let `F={e:y_e<0}`, `P={e:y_e>0}`, and
`J=G-F`. Every heavy cycle of `J` has nonnegative signed value, so if it
contained a positive edge it would violate (1). Consequently
`P subset U_c(J;G)`. Combining (3) with `y_e<=1` yields the sharper bound

\[
 \sum_e y_e\le A r(J)+\sum_{e\in F}(b+y_e)
                         -\sum_{e\in P}(1-y_e),                \tag{6}
\]

and hence the simpler boxed inequality in the status section. In
nonnegative packing lengths it reads

\[
 \sum_e(1-\ell_e)\le A r(G)+
   \sum_{1<\ell_e<1+b}(1+b-\ell_e).                            \tag{7}
\]

Thus an `O(n)` bound for the last term for **some optimal dual** would
prove the desired fractional `O(n)` bound. It is not proved here. If no
negative value lies in `(-b,0)`, the term vanishes. When `c<=1/8`, `b<=1`,
so this applies to integer-valued `y`. The following exact family shows
that optimal duals cannot in general be assumed to have this quantization.

## 3. Exact supported-edge fractional gaps with forced weak dual values

### 3.1 Construction and exact LP optimum

Let `0<c<1/4`. Choose even integers `N,h,d`, with `h>=2` and `d>=2`, and a
simple `d`-regular graph `R` on rim vertices `v_0,...,v_{N-1}` whose edges
are partitioned into `d/2` Hamilton cycles. Put

\[
 r=\lceil cN\rceil,\qquad k=r-2h,\qquad
 N\ge h+d,\quad k>\max\{2,d\},\quad k\ge h,\quad N\ge2k+1.    \tag{8}
\]

Add `h` independent hubs, each adjacent to every rim vertex. At every rim
vertex attach `(N-h-d)/2` **private triangles**, each otherwise disjoint
from everything. Call the result `G`. The hub and rim degrees are all
`N`, and each private vertex has degree 2. The graph is connected, even,
and has

\[
 n=N(N-h-d+1)+h.                                                 \tag{9}
\]

The original core `K_{h,N} union R` is 2-connected. Every core edge is
individually `c`-supported: a guard Hamilton cycle has mass 1, and a
cycle comprising one hub and an `N-1`-edge Hamilton path of `R` has mass
`1+1/N` and can contain any specified spoke. Every private triangle has
mass `1+1/N`. A simple cycle containing private edges is exactly that
private triangle, because its attachment vertex is a cut vertex.

We claim the following exact value:

\[
 \boxed{p_c(G)=hN\left(1-{d\over k}\right).}                   \tag{10}
\]

**Dual lower bound.** Assign signed value `+1` to all `hN` hub--rim
spokes, `-2h/k` to each of the `dN/2` edges of `R`, and zero to all
private-triangle edges. Every core cycle uses at most `2h` spokes. Since
all its vertices have original degree `N`, a heavy core cycle has at
least `r` edges and hence at least `k=r-2h` guard edges. Its signed value
is therefore at most `2h-(2h/k)k=0`. Private triangles have signed value
zero. This is a feasible dual with value (10).

**Matching fractional packing.** Select every private triangle with
coefficient 1. For each Hamilton factor, cyclically label its rim order.
For every one of the `N` starting positions form a cycle as follows:
use a rim path of `k` consecutive factor edges, all `h` hubs, and `h-1`
singleton rim paths outside the long path, alternating those paths with
the hubs. For instance, with hubs `a_0,...,a_{h-1}` and positions read
modulo `N`, it is

\[
 a_0,v_i,\ldots,v_{i+k},a_1,v_{i+k+1},a_2,\ldots,
 a_{h-1},v_{i+k+h-1},a_0.                                     \tag{11}
\]

The positions are distinct because `N>=k+h`. The cycle has `k+2h=r`
edges and is heavy. Give each (11) coefficient `1/k`. Every guard edge
is used in `k` such paths of its unique factor, hence gets load 1. In
each factor, a fixed spoke occurs in exactly two translated cycles, so its
total load over all factors is `d/k<1`. The fractional residual is exactly
`1-d/k` on each spoke and zero elsewhere, proving (10) by equality with
the dual.

### 3.2 Every optimal dual has the same weak guard credits

The conclusion is stronger than exhibiting one weak dual. In **every**
optimal signed dual for this graph,

\[
 \boxed{y_e=1\ \text{on every spoke},\qquad
        y_e=-{2h\over k}\ \text{on every guard edge}.}        \tag{12}
\]

The private-triangle values need not be unique.

To prove this, use complementary slackness with the explicit packing
above. Every spoke has positive residual, so its dual value is 1. Every
cycle (11) has positive coefficient, so its signed value is 0. Therefore,
in each Hamilton factor, **every `k` consecutive guard edges have dual
sum `-2h`**.

Fix distinct edges `e,f` in one factor. Since `N>=2k+1`, one of the
`(k-1)`-edge paths immediately preceding or following `f` is
vertex-disjoint from `e`. Call it `P`. There are at least `h-2` other rim
vertices outside `P` and `e`: `N>=k+h`. Connect the paths `P`, `e`, and
those `h-2` singleton vertices alternately through all `h` hubs. This is a
simple heavy cycle with exactly `k` guard edges and `2h` spokes. Its dual
constraint says `y(P)+y(e)<=-2h`, while the tight `k`-edge interval
`P+f` says `y(P)+y(f)=-2h`; hence `y(e)<=y(f)`. Interchanging `e,f`
gives equality. The common value on the factor is `-2h/k`. This holds for
every factor, proving (12).

### 3.3 Arbitrarily weak credits, even with linear deficit

For an explicit infinite supply of factors, take `N=2^s` and use the
Hamilton step cycles of odd steps `1,3,...,d-1`, with `d-1<N/2`. Distinct
steps give edge-disjoint Hamilton cycles because each is a unit modulo
`N` and no two are opposite.

Fix `0<c<1/4` and any `alpha>0`. Choose

\[
 0<\beta<\min\left\{{c\over8},\ {\alpha c\over2(1+\alpha)}\right\},
 \qquad \gamma={c\over4},
\]

and take even `h/N -> beta`, `d/N -> gamma` along powers of 2. All
conditions (8) hold for large `N`. By (9)--(12),

\[
 \frac{p_c(G)}{n}\longrightarrow
 {\beta\bigl(1-\gamma/(c-2\beta)\bigr)\over1-\beta-\gamma}>0,
 \quad
 \frac{|E(R)|}{n}\longrightarrow
 {\gamma\over2(1-\beta-\gamma)}>0,
 \quad
 {2h\over k}\longrightarrow {2\beta\over c-2\beta}<\alpha.    \tag{13}
\]

Thus the fractional deficit and the number of forced weak negative edges
are both `Theta(n)`, with every optimal guard value in `(-alpha,0)`.
Alternatively, choose `h=2 floor(N/(2s))` and `d/N -> c/4`; then
`p_c(G)=Theta(n/log n)`, `|E(R)|=Theta(n)`, and all forced negative guard
values tend to zero. For a finite numerical certificate within the
integer-dual range, `c=1/20`, `N=512`, `h=2`, `d=8` give `k=22`,
`n=257538`, and `p_c(G)=7168/11`. Every optimal dual assigns all 2,048
guard edges `y=-2/11`, strictly between `-b=-1/4` and zero. These are
compatibility examples, but not a superlinear fractional obstruction.

### 3.4 Exact unrestricted integral optimum when `d=2`

Suppose `R=C_N`, so `d=2`, still under (8). Then

\[
 \boxed{p_c^{\rm int}(G)=hN-2h\left\lfloor{N\over k}\right\rfloor,\qquad
 p_c^{\rm int}(G)-p_c(G)=2h\left\{{N\over k}\right\}.}         \tag{14}
\]

Every heavy core cycle uses at least `k` of the `N` rim edges and at
most `2h` spokes, giving the lower bound. For equality, let
`s=floor(N/k)>=2` and partition the rim edges into `s` consecutive
segments of lengths at least `k`. For each segment make a cycle using it,
all hubs, and `h-1` distinct internal vertices of the **next** segment as
singleton rim paths. There are enough because `k>=h`. The segments have
disjoint edges; at each shared endpoint the two cycles use different hubs,
and the singleton vertices are distinct and not endpoints. The resulting
cycles are edge-disjoint, cover every rim edge and exactly `2hs` spokes,
and are all heavy. Add the private triangles.

At `c=1/5`, set `N=50t`, `h=2t`, `d=2`, so `r=10t`, `k=6t`, and
`floor(N/k)=8`. This gives the exact formulas in the status section.
The core is 2-connected and every edge is supported, but the full padded
graph has `Theta(t^2)` vertices; the residuals are only `Theta(n)`.

## 4. A tempting superlinear amplification fails exactly

Start from Section 3, but replace all private triangles by `q=N-h-d`
**shared** independent padding vertices, each adjacent to every rim
vertex. The hubs and padding vertices together form a side of size
`a=N-d`, so the new graph is

\[
 G^{\#}=K_{a,N}\cup R,\qquad |V(G^{\#})|=2N-d,
\]

and is `N`-regular and even. For the parameters of (13), the old
positive-spoke set has `hN=Theta(|V(G#)|^2)` edges. But extending the old
dual by value 0 on the new padding edges is **not feasible**. Put
`t=ceil((r-2)/2)`; for the parameters in (13), `1<=t<=q` and `t+1<=N`.
The cycle

\[
 a_0,v_0,p_1,v_1,p_2,\ldots,p_t,v_t,a_0
\]

has at least `r` vertices, hence is heavy, uses two positive hub spokes,
no guard edge, and only zero-valued padding edges. Its signed value is
`+2`.

Indeed `G#` has **zero integral deficit**. Partition `R` into its
Hamilton factors, each of mass 1. For the complete bipartite part, with
`a=N-d` even, use for `j=0,...,N/2-1`

\[
 A_0,v_{2j},A_1,v_{2j+1},\ldots,A_{a-1},v_{2j+a-1},A_0.
\]

Each is simple, has mass `2a/N>c`, and the even translates cover each
cross edge exactly once: at every `A_i` its two offsets have opposite
parity. Thus the failed amplification is repaired by mixed heavy cycles.

## 5. An upper-length minimax theorem is a cover, not a packing

Let `B` be a 2-vertex-connected block with `b` vertices. Suppose there is
an **anchor vertex** `v` such that every `B`-cycle through `v` is
original-`c`-heavy; `1/D_v>=c` is a sufficient condition. Then the edges
of `B` have a fractional cover by such anchored cycles of total
coefficient at most `b-1`.

**Proof by arbitrary nonnegative lengths.** Let `ell>=0` and suppose
`ell(C)<=1` for every `B`-cycle through `v`. For any `B`-cycle `D`, if
`v` is not on `D`, a two-fan from `v` to distinct vertices of `D` and
the two complementary arcs of `D` form two anchored cycles. Nonnegativity
gives `ell(D)<=ell(C_1)+ell(C_2)<=2`; if `v` lies on `D` the conclusion
is immediate. Bondy--Fan applied to `ell` in `B` supplies a cycle of
length at least `2 ell(E(B))/(b-1)`, so `ell(E(B))<=b-1`. Finite LP
duality gives the stated cover. The same proof works with an anchor edge
whose containing cycles are all heavy, using the two-endpoint cycle-lift;
`1/D_u+1/D_v>=c` suffices for `uv`.

Block ranks add. Consequently if every nonbridge block has an anchor,
there is a fractional heavy-cycle/singleton-edge cover of cost at most
`r(G)`; singleton bridges are included. These are covers with possible
large edge congestion, and no `O(n)` packing residual follows from this
argument.

### Exact rooted cover/packing separation

Let `N>=5` be odd, subdivide an edge `ab` of `K_N` with a new vertex `w`,
and call the even graph `G`. Its order is `N+1`, `d(w)=2`, and every
other degree is `N-1`. For `c<=1/2`, `w` is an anchor.

The minimum fractional cover by `w`-containing cycles is **exactly
`N-2`**. For the lower bound give length 1 to each of the `N-2` edges
`ax` with `x notin {a,b}`, and 0 to other edges: every rooted cycle uses
exactly one of these. For the upper bound take the uniform distribution on
Hamilton cycles containing `w` and multiply it by `N-2`. Equivalently,
list the `N-2` other clique vertices in a uniform random order between
`b` and `a`. Each `ax` or `bx` has cover load 1, each edge `xy` among the
other clique vertices has load 2, and both edges at `w` have load `N-2`.

On the other hand **every** fractional or integral packing using only
rooted cycles has total coefficient at most 1, because all use `aw`.
One rooted Hamilton cycle is optimal, and its exact deficit is

\[
 |E(G)|-(N+1)=\frac{N(N-3)}2=\Theta(|V(G)|^2).                \tag{15}
\]

This is not an unrestricted gap. A Walecki Hamilton decomposition of
`K_N`, subdividing `ab` in the unique factor using it, partitions all of
`G` into cycles of mass greater than 1. Thus it has a full unrestricted
heavy integral partition. Explicitly, for `N=2m+1` label the vertices
`infinity` and `Z/(2m)`; for `0<=j<m` use the cycle

\[
 (\infty,j,j-1,j+1,j-2,j+2,\ldots,j-(m-1),j+(m-1),j-m,\infty),
\]

with residues modulo `2m`. Its non-`infinity` edges have endpoint sums
`2j-1` or `2j`; varying `j` partitions all odd and even sums, while the
edges at `infinity` are also partitioned. This formula is used in the
verifier and again in Section 6.

### Two supported edges need not share a heavy cycle

For any `0<c<=1/2`, take an even integer `q>4/c`. Begin with the 4-cycle
`u-x-v-y-u`. For each `z` in `{x,y,v}`, add `q` new vertices `p_{z,j}`,
each joined to both `u` and `z`. The resulting simple graph has

\[
 n=4+3q,\quad d(u)=2+3q,\quad d(x)=d(y)=d(v)=2+q,\quad d(p_{z,j})=2.
\]

It is even and 2-connected: deleting `u` leaves the tree consisting of
`x-v-y` and the pendant `p` vertices, while deletion of any other vertex
leaves every remaining vertex connected to `u`. Since `G-u` is a tree,
the only cycle containing **both** `ux` and `uy` is `u-x-v-y-u`, and

\[
 W_G(u x v y u)={1\over 2+3q}+{3\over2+q}<{4\over q}<c.
\]

Nevertheless every edge is individually supported, indeed the graph has a
full heavy integral partition. Use `u-x-v-p_{v,1}-u` and
`u-y-v-p_{v,2}-u` for the four initial edges. Pair all the remaining
2-edge `u-p_{z,j}-z` paths at each `z` to form 4-cycles. These cycles
are edge-disjoint and cover all edges, and each contains a degree-2 vertex
and has mass strictly greater than `1/2`. For instance, `(c,q)=(1/5,22)`
gives `n=70` and unique common-cycle mass `19/136`; `(1/20,100)` gives
`n=304` and mass `84/2567`. Thus neither individual support nor
2-connectivity alone provides simultaneous heavy support for two chosen
edges. This is not a packing counterexample.

### A false simultaneous half-merging shortcut

One also cannot simply apply Bondy--Fan once to the mass and once to
arbitrary `ell` and assert a cycle retaining half of both values. On base
vertices `0,1,2,3`, take cycles `A=0,1,2,3` and `B=0,2,3,1`; regard
coincident base edges as separate and subdivide every edge, giving a
simple 2-connected graph. Put mass weights `(4,2,2,1)` on the four
`A`-subdivision vertices and length weights `(3,3,0,1)` on the four
`B`-subdivision paths. There are 19 simple cycle signatures. Every cycle
with `A`-mass at least 5 has `B`-length at most 3; yet `A`-mass is 9 and
`B`-length is 7. The verifier enumerates all 19.

This can even be realized with original inverse-degree weights in a
2-connected **core block**: replace the four `A` edges by paths with
`20(4,2,2,1)` internal vertices, keep one internal vertex on each `B` path,
and raise every core degree to 180 by private triangles. The reference
`A` has mass `184/180`; every cycle with `ell>=7/2` has at most 80 of the
`A` internal vertices plus at most 8 other core vertices, so its mass is
at most `88/180<92/180=W(A)/2`. The whole graph is even, and private
triangle cycles have `ell=0`. This only refutes that particular
half-and-half shortcut; it does not disprove a smaller-constant merger or
the desired packing theorem.

## 6. Rounding a fractional packing: an exact quadratic support barrier

Let `q>=7` be prime, and `k=2 floor(q/6)`. On two copies of `Z/qZ`, put
perfect matchings

\[
 M_j=\{\,x_L(x+j)_R:x\in\mathbb Z/q\mathbb Z\,\},\quad
 0\le j<3k.
\]

Let `G` be their union. Its order is `n=2q`, its degree is the even number
`3k`, and `|E(G)|=3kq`. The union of any two distinct matchings is one
Hamilton cycle: following the alternating edges advances by a nonzero
mod-`q` difference. Thus every such cycle has original mass
`2q/(3k)>1`.

For each triple of matchings `M_{3i},M_{3i+1},M_{3i+2}`, take its three
pairwise unions with coefficient `1/2`. Every graph edge occurs in exactly
two support cycles, so this is a fractional heavy partition with deficit
zero. Within a triple the support cycles pairwise share a whole matching;
cycles from different triples are edge-disjoint. Hence the support
conflict graph is `k` disjoint triangles, and every integral subfamily has
at most one cycle per triple. The exact support-only residual is

\[
 \boxed{kq=\Theta(n^2).}                                        \tag{16}
\]

A global switch covers all edges: keep the cycle `M_{3i} union M_{3i+1}`
for every `i`, and pair `M_{3i+2}` with `M_{3(i+1)+2}` for even `i`.
There are `3k/2` edge-disjoint heavy Hamilton cycles in total. Therefore
(16) is a failure of rounding a **prescribed support**, not a fractional
or integral counterexample for `G`.

### The same obstruction with at most one shared edge per pair

The previous support cycles within a triple share an entire matching. The
following connected, 2-connected, even-regular family shows that bounding
pairwise intersections by **one edge** does not suffice for safe rounding.
Let `q>=5` be any odd prime and choose a primitive root `r` of
`F_q^*`. Put `a=(1+r)^{-1}`. Since the order of `r` is `q-1>=4`, both
`1+r` and `1-2a=(r-1)/(r+1)` are nonzero.

First work inside one `K_q` with vertices `F_q`. For each index `i` let

\[
 C_i=(i+1,\ i+r,\ i+r^2,\ldots, i+r^{q-2}),
\]

a simple cycle of length `q-1` that misses `i`. For distinct `i,j`, set

\[
 e_{ij}=\{(1-a)i+aj,\ ai+(1-a)j\}.                            \tag{17}
\]

The ordered linear map in (17) has determinant `1-2a != 0` and commutes
with swapping coordinates, so the unordered pairs `e_{ij}` are all
`binom(q,2)` distinct edges of `K_q`. For fixed `i`, put `j=i+t`:

\[
 e_{ij}=\{i+at,\ i+(1-a)t\}=\{i+x,\ i+rx\},\qquad x=at\ne0.
\]

As `t` varies, these are exactly the `q-1` edges of `C_i`. Therefore
**each clique edge belongs to exactly two** of the `C_i`, and each pair
`C_i,C_j` has the single common edge `e_{ij}`.

Now take two disjoint copies of `K_q` and join them by the matchings
`M_0,M_1` from the preceding example. Their union `H` is a `2q`-cycle.
The whole graph is connected and `(q+1)`-regular, with `n=2q` and
`m=q(q+1)`; its degree is even. It is also 2-connected: deleting one
vertex leaves both cliques connected and at least one cross edge. Give
coefficient `1/2` to all `2q` clique cycles `C_i` and coefficient 1 to
`H`. This is a **zero-deficit fractional partition**. Its support cycles
have pairwise edge intersection at most one, and their conflict graph is
`K_q disjoint-union K_q disjoint-union K_1`. All cycles are
`c`-heavy for `c<=1/2`, since the clique cycles have mass
`(q-1)/(q+1)>1/2` and `H` has mass `2q/(q+1)>1`.

This fractional solution is an **optimal extreme point** of the full
heavy-cycle packing polytope, not just of a restricted support LP. Indeed,
in any convex decomposition of it, nonnegativity forces all cycles outside
its support to have coefficient zero in both summands. Saturation of
`e_{ij}` then forces `x_i+x_j=1` in each summand for all `i!=j`, whence
`x_i=1/2` for every `i` (use any three indices). Cross edges similarly
force `x_H=1`. Thus the summands coincide with the displayed solution.
Equivalently, the verifier checks that the active constraints for the
`q` pairs `{i,i+1}` have determinant 2 in each clique; the other active
constraints and zero coordinates finish the rank certificate.

A support-only integral packing can use at most one cycle in each clique
and may also use `H`; the exact best residual is

\[
 q(q+1)-2(q-1)-2q=(q-1)(q-2)=\Theta(n^2).                    \tag{18}
\]

In fact, support-only rounding retains only `4q-2=O(n)` of the
`Theta(n^2)` edges, a vanishing fraction.

For the unrestricted packing, take a Walecki Hamilton decomposition of
each `K_q` plus `H`. Every clique Hamilton cycle has original mass
`q/(q+1)>1/2`, so this partitions all edges into heavy cycles. Thus even
bounded edge multiplicity, pairwise *single-edge* intersections, and
2-connectivity do not make support-only rounding safe. The construction
works for every odd prime, and the verifier checks it for eight primes.

There is a complementary **all-half** version with pairwise intersections
at most two. Start with two disjoint `K_q` copies and the same `C_i` in
each. Delete `e_{01}=st` in each copy, and add cross edges `s_Ls_R` and
`t_Lt_R`. The resulting 2-connected graph has `n=2q`, degree `q-1` (even)
and `m=q(q-1)`. In each copy, `C_0-e_{01}` and `C_1-e_{01}` are `s`--`t`
paths. For `i=0,1`, splice the two copies of this path using both cross
edges into a cycle `D_i`; retain every `C_i` with `i>=2` in both copies.
Give every one of these `2q-2` cycles coefficient `1/2`. Each edge occurs
in exactly two support cycles, so the fractional deficit is zero. The
retained cycles have original mass 1, and each `D_i` has mass 2. The only
pair sharing two edges is `D_0,D_1`, which share the cross edges; all
other pairs share at most one.

This solution is extreme: in each clique the `q-2>=3` unbroken support
cycles pairwise meet, and their saturated shared edges force all their
coefficients to `1/2`; intersections with an unbroken cycle then force
both `D_i` coefficients to `1/2`. As before, zero coordinates stay zero
in any convex decomposition. The verifier also checks a full-rank active
minor of determinant 4. Each `D_i` conflicts with all other support
cycles, while unbroken cycles from different copies are disjoint. Thus a
support-only integral packing covers at most `2(q-1)` edges, attained
either by one `D_i` or one unbroken cycle per copy, leaving exactly
`(q-1)(q-2)=Theta(n^2)`. An unrestricted **full** heavy partition is
obtained from the Walecki factors: splice the two Hamilton factors
containing the deleted edges and retain all the other factors. This
all-half example works for every `c<=1`, again without being an
unrestricted packing counterexample.

### A sufficient rounding condition

For a general fractional packing `x`, the following sufficient rounding
criterion makes the missing estimate explicit. Define

\[
 Q(x)=\sum_{\substack{\{C,D\}:\,C\ne D\\E(C)\cap E(D)\ne\varnothing}}
        x_Cx_D\min(|C|,|D|).
\]

There is an integral heavy packing with residual at most
`p(x)+Q(x)`, where `p(x)` is the residual of this particular `x`. Indeed,
independently sample `C` with probability `x_C`, and for each conflicting
sampled pair still present delete a shorter cycle. The initial expected
sum of lengths is `|E|-p(x)`, and expected deletion cost is at most
`Q(x)`. Thus `p(x),Q(x)=O(n)` is a valid sufficient condition. In the
matching example, `p(x)=0` but `Q(x)=3kq/2=Theta(n^2)`. In the
two field-based examples, `Q(x)=q(q-1)^2/4=Theta(n^3)` despite `p(x)=0`.
Thus neither this criterion nor selecting the support proves general
rounding; nonlocal refactorization is essential in these examples.

If an unrestricted integral theorem `p_c^int(G)<=Kn` were proved for
all even graphs, the weight budget would give at most `n/(2c)` packed
cycles; the residual is even and needs at most `Kn/3` further cycles. A
parity-correcting spanning-forest subset of at most `n-cc(G)` edges
reduces arbitrary graphs to the even case, proving the original linear
cycle/edge decomposition statement. No such universal integral theorem is
obtained here, and an unrestricted fractional theorem alone does not
supply it.

## 7. Reproducibility and remaining question

From `/workspace/leanproject` run

```text
python3 -B -c 'import ast,pathlib; ast.parse(pathlib.Path("Submission/HeavyDual184ResearchVerify.py").read_text())'
python3 -B Submission/HeavyDual184ResearchVerify.py --exhaustive
sha256sum Submission/Spec.lean
```

The standard-library-only verifier uses exact `Fraction` arithmetic. It
checks the deletion example and the two-supported-edge family; actual
fractional cycles, edge loads, dual objectives, pointwise support and all
comparison cycles for representative guard families; actual private-padding
degrees; exact ring roundings; shared-padding dual violations and full
partitions; all three support-only gaps, including the two field-based
extreme-point families and their exact rank certificates; rooted clique
covers and Walecki partitions; and the 19-cycle merger counterexample.
With `--exhaustive`, it independently checks all **319,921** simple cycles
of the `N=32,h=2,d=2` core, of which **313,537** are `1/5`-heavy. Finite
checks do not establish universal claims; the symbolic proofs above do.

A second, independent *floating-point* LP cross-check is available when
`networkx`, `numpy` and `scipy` are installed:

```text
python3 -B Submission/HeavyDual184ResearchLPVerify.py
```

It does not import the exact checker. NetworkX enumerates all **136,826**
core cycles for `(c,N,h,d)=(6/25,26,2,2)`, including **132,653** heavy
ones; HiGHS solves the full signed dual, obtaining `52/3` for the graph
with `n=600`. Three more LPs optimize representative spoke and guard
coordinates on the optimal face, numerically confirming `y_spoke=1` and
`y_guard=-4/3`. Symmetry covers the other coordinates. These numerical
results are supplementary checks, not substitutes for exact certificates.

The SHA-256 of the unchanged `Submission/Spec.lean` is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

The remaining target is therefore precise: control the short-credit term
in (7) for arbitrary optimal duals, or find a different signed-dual
argument / a superlinear unrestricted fractional obstruction. If such a
fractional bound is proved, one still needs a global rounding or
refactorization argument beyond (16)--(18). A superlinear fractional
obstruction, if found, would refute this heavy-packing method only; it
would not by itself refute Erdős 184.
