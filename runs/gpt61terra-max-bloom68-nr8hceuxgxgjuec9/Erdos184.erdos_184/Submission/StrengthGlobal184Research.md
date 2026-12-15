# Erdős 184: a sharp global strength-degree budget and reservoir obstructions

## Status

This work **does not prove or disprove** the universal Erdős–Gallai
cycle/edge partition conjecture in `Submission/Spec.lean`. In particular, no
superlinear lower bound on the unrestricted optimum is claimed and neither
`sorry` is filled. The results below are paper proofs, not Lean proofs.
`Spec.lean` has not been altered.

Write `tau(G)` for the minimum number of edge-disjoint simple cycles and
singleton edges partitioning a finite simple graph `G`. Put `n=|V(G)|` and
`c=c(G)`, including isolated vertices. As in Section 1 of
`StrengthEntropySwitchResearch.md`, `kappa(e)` is the **original** strength of
`e`, `Pi_k` is the partition into maximal `k`-edge-connected components,

\[
 L_j=\{e:2^j\le\kappa(e)<2^{j+1}\},\qquad
 r_j=|\Pi_{2^{j+1}}|-|\Pi_{2^j}|.
\]

The cited note proves `sum_j r_j=n-c` and the per-level inverse-strength
budget. Its `Theta(n log n)` example already rules out independently
partitioning the `L_j`. The new findings are:

* A second **sharp linear global budget**, now for degree bottlenecks: the
  sum of the `q` largest level-degrees in *each strong parent, over all
  levels*, is at most `3q(n-c)`. This is not an edge count or a bound on a
  single global maximum. The constant 3 is asymptotically best for every
  fixed `q`. Combined with the original rank budget it bounds a normalized
  `l_p` degree energy globally for every `p>=1`, and it gives a tail bound
  inside every original strong component. A sharp spanning-forest
  distribution realizes **every** local hierarchy rank simultaneously,
  with edge marginals between `1/kappa(e)` and `2/kappa(e)`; it remains
  valid for labelled multigraph quotients. For any laminar edge groups
  with inverse-strength masses at least prescribed integer quotas, the same
  marginals can be realized by forests meeting all those quotas. An explicit
  one-level Eulerian family shows that one forest edge per sharp-heavy cycle
  is asymptotically the most a universal charging argument can force. The
  degree bound also gives an
  original-level-respecting partition into `O(n)` maximum-degree-two graphs;
  their connected components need not be `O(n)`. A separate density/scale
  criterion does yield actual cycle/edge clearing of selected cells across
  all levels in `O(n)` pieces; it does not cover arbitrary sparse levels.
* Every nontrivial `k`-strong component with `k>=2` contains a simple cycle
  of original inverse-strength mass greater than 1. A Bondy--Fan heavy-path theorem
  gives the sharp stronger result that each nonbridge edge `e` is a
  *minimum-strength* edge on a cycle `C` such that deleting **any** edge of
  `C` leaves mass at least 1. This gives an actual simple-cycle lift using
  only edges of strength at least `kappa(e)`, but supplies no compatible
  family of such lifts. Even choosing longest heavy cycles with recomputed
  strengths can cost `Theta(n log n)` on complete graphs.
* Explicit **obstructions to proposed methods**, not to `tau(G)=O(n)`:
  (i) forcing every lower-level incidence to use a stronger reservoir at its
  core endpoint can cost `Omega(n^2)` singleton edges even on a linearly
  vertex-connected graph with an optimal `(n-1)/2`-cycle partition;
  (ii) restricting cycles to a bounded number of visits to a contracted
  strong component forces quadratically many pieces even for covers;
  (iii) a single-level `O(r_j+Delta_j)` clearing lemma fails by an unbounded
  factor even for 4-vertex-connected graphs and even for covers; (iv) an
  exact fractional partition into very heavy cycles, with every edge used
  twice and conflict components of size three, can cost `Omega(n^2)` to
  round if the components are repaired independently; (v) an infinite
  one-strength-level Eulerian family has an exact sharp-heavy fractional
  partition but no all-sharp-heavy integral cycle partition at all. In (iv)
  every edge has the same original strength and the graph has linear
  edge-connectivity and minimum degree, so this is a genuine global-switching
  obstruction. The unrestricted optimum in each construction remains linear.
* A separate safe-lifting theorem proves `tau(H[2K_1])<=|V(H)|` for **every**
  simple base graph `H`, and yields a linear bound for graphs with bounded
  neighborhood-interval complexity. It requires all four edges in each
  blown-up base edge, and cannot be applied to an arbitrary contracted
  multigraph. The dyadic star example is at edit distance `Omega(n log n)`
  from every such twin graph despite being linearly decomposable.

The first result supplies an additional global charge, but the two
obstructions explain why it does not by itself clear all levels. No claimed
algorithm pays separately for levels and no quotient digon is silently
identified with an original simple cycle.

## 1. A sharp multilevel degree-bottleneck budget

For `P in Pi_(2^j)` let `d_(j,P)(v)` be the degree of `v` in `L_j`, for
`v in P`, and order these degrees as
`d_(j,P)^(1) >= d_(j,P)^(2) >= ...`, padding with zeros. All ends of an
`L_j` edge lie in one such `P`.

**Theorem 1 (global top-degree budget).** For every integer `q>=1`,

\[
 \boxed{\displaystyle
 \sum_{j\ge0}\sum_{P\in\Pi_{2^j}}
       \sum_{i=1}^{q}d_{j,P}^{(i)}
       \le 3q(n-c).}                                           \tag{1}
\]

In particular,

\[
 \sum_{j,P}\Delta(G[L_j][P])\le 3(n-c),\qquad
 \sum_{j,P}d_{j,P}^{(q)}\le 3(n-c).                            \tag{2}
\]

Both constants 3 in (1) and (2) are asymptotically best, for each **fixed**
`q`. If one selects at most `q` vertices independently in each original
level-parent and deletes all level edges incident to them, the union of
those deleted edges has size at most `3q(n-c)`. All levels and parent
partitions in this consequence are those of the original graph.

**Proof.** Two elementary strong-component facts are important.

1. Distinct members `A,B` of `Pi_K` have at most `K-1` edges between them.
   Otherwise, their union would be `K`-edge-connected: a cut splitting a
   nontrivial member already has `K` internal edges, while a cut separating
   the members has at least `K` joining edges. A singleton is allowed here
   as a vacuous part of this argument.
2. A non-singleton member `C` of `Pi_K` has `|C|>=K+1`, since the original
   graph is **simple** and every vertex of its witness has degree at least
   `K`.

Fix `j` and `P`, and let `S` be any at-most-`q` selected vertices of `P`.
Only parents containing an `L_j` edge need be considered. Let the children
of `P` be its `Pi_(2^(j+1))` parts. Every `L_j` edge crosses children. For
any particular child `C`, one selected vertex outside `C` has at most

\[
                 \min\{|C|,2^{j+1}-1\}                           \tag{3}
\]

neighbors in `C`: the first bound uses simplicity, the second uses fact 1.
Thus the selected degree sum is bounded by `q` times (3), summed over all
children. Charge this bound uniformly to the vertices of each child, even
if a child receives no selected edge. The charge per vertex of `C` is

\[
 q\min\{1,(2^{j+1}-1)/|C|\}.                                    \tag{4}
\]

We show that, in an original connected component of order `s>=2`, every
vertex gets total charge less than `3q(1-1/s)`. Refinement of the partitions
is essential. Once the child containing `x` becomes a singleton, its parent
at every higher level is a singleton, so no later level-parent containing
`x` is active.

If the last charged child of `x` is non-singleton at level `j`, all earlier
children containing `x` contain it and have size at least `2^(j+1)+1`.
The sum of the unscaled charges is strictly less than

\[
 {\sum_{i=0}^{j}(2^{i+1}-1)\over 2^{j+1}+1}<2.
\]

This case has `s>=3`, and `2<=3(1-1/s)`. If the last charged child is a
singleton at level `j`, its active parent is a nontrivial `2^j`-strong
component of size at least `2^j+1`. Every earlier child contains that
parent. The total unscaled charge is therefore at most

\[
 1+{\sum_{i=0}^{j-1}(2^{i+1}-1)\over 2^j+1}
 =3-{j+4\over 2^j+1}<3-{3\over s}.
\]

An isolated vertex gets zero. Summing over vertices and components proves
(1). Choosing the `q` largest degrees proves the stated form; the
order-statistic inequality in (2) follows because the first `q` degrees
sum to at least `q d^(q)`. Edges incident to selected vertices are charged
at least once, so the deletion consequence follows. ∎

In fact the proof gives a stronger, hierarchy-only **frontier-capacity**
charge. Call `P` active at level `j` when it contains an
`L_j` edge. With `C` ranging over its `Pi_(2^(j+1))` children,

\[
 \sum_j\ \sum_{P\text{ active}}\ \sum_{C\subseteq P}
       \min\{|C|,2^{j+1}-1\}\le 3(n-c).                         \tag{2f}
\]

The left side is precisely the total charge (4) with `q=1`, before it is
used to bound any selected degrees. It budgets every child's maximum possible
number of neighbors of one external vertex, not merely degrees that are
actually present. In fact, (2f) holds for **any** finite, eventually
singleton refining partition hierarchy with `c` initial blocks, provided
that every nonsingleton block at level `j` has at least `2^j+1` elements;
mark a parent active exactly when it has at least two children. The same
per-element charging proof applies without any graph. For strong components,
a parent has at least two children exactly when it contains an `L_j` edge.
The sharpness construction below has frontier sum `3k-1` and `n-c=k+h`, so
the constant 3 is also optimal in (2f).

### A hierarchy-respecting spanning-forest distribution

The rank charges can all be realized by the **same actual forest**, with
controlled edge marginals. This statement remains valid for loopless
multigraphs and therefore explicitly handles labelled parallel quotient
edges.

**Theorem 1A (sharp tree sandwich).** Take any finite increasing thresholds
`1=a_0<a_1<...<a_M` ending above the maximum original strength. For each
`P in Pi_(a_j)`, let `s` be the number of its children in `Pi_(a_(j+1))`.
There is a probability distribution on spanning forests `T` of the original
graph such that, simultaneously for every `j,P`:

1. the original edges of `T` with strength in `[a_j,a_(j+1))` and endpoints
   in `P` form a labelled spanning tree after the children are contracted;
   in particular there are exactly `s-1` of them;
2. for every such edge `e`,

\[
 \boxed{\displaystyle
 {1\over\kappa_G(e)}\le\Pr(e\in T)\le
 {2(s-1)\over s\,\kappa_G(e)}\le {2\over\kappa_G(e)}.}         \tag{2t}
\]

There is no edge to consider when `s=1`. For dyadic thresholds (2t) realizes
**every** local rank increment `r_(j,P)=s-1` deterministically, not just
in expectation. Taking all integer thresholds instead gives a distribution
on maximum-`kappa` spanning forests, still satisfying both marginal bounds
with universal upper factor 2 and realizing all dyadic ranks. The factor
`2(s-1)/s` in (2t) is best possible for every `s>=2`.

**Proof.** First let `Q` be any connected loopless `s`-vertex multigraph,
`s>=2`, and write `w_e=1/kappa_Q(e)`. Let `r(A)=s-c(V(Q),A)` be the
graphic-matroid rank. Applying the inverse-strength budget to the subgraph
with edge set `A` gives

\[
 w(A)\le r(A)\qquad(A\subseteq E(Q)),                            \tag{2t1}
\]

because strengths can only decrease on passing to a subgraph. On the other
hand, for any nontrivial vertex cut of size `d`, every crossing edge has
strength at most `d`, so the cut has `w`-mass at least one. If the spanning
subgraph `(V(Q),A)` has `b>=2` components, summing those `b` cuts gives
`w(E(Q)\A)>=b/2`; for `b=1` the required lower bound below is zero. Set
`u_e=2(s-1)w_e/s`. As `b<=s`,

\[
 u(E(Q)\setminus A)\ge b-1=r(E(Q))-r(A)\quad(A\subseteq E(Q)).   \tag{2t2}
\]

The graphic-matroid independent polytope is
`I={x>=0: x(A)<=r(A) for all A}`, and its rank-`s-1` face is the convex
hull of spanning-tree incidence vectors (this follows from Kruskal's
greedy theorem). We claim that `w` can be augmented inside `I` to a rank
`s-1` point `p` with `w<=p<=u`. Choose a feasible `p` maximizing `p(E)`.
The union `S` of all rank-tight sets is itself tight, by submodularity of
`r`. Every edge outside `S` is at its upper bound: otherwise it could be
increased slightly, since there are finitely many constraints and none
containing it is tight. Thus, using (2t2),

\[
 p(E)=r(S)+u(E\setminus S)\ge r(E).
\]

The reverse inequality follows from `p in I`. Hence `p` is a convex
combination of spanning trees, giving `w_e<=Pr(e in T)<=u_e`. For `K_s`,
all strengths are `s-1` and `sum_e w_e=s/2`; any upper factor `c` must
satisfy `s-1<=c s/2`, proving sharpness.

Now apply this construction independently to every connected quotient
`Q_(j,P)` formed by contracting the `Pi_(a_(j+1))` children of `P` and
retaining the labelled level edges. The proof of the level-rank theorem in
Section 1 of `StrengthEntropySwitchResearch.md` establishes that each
quotient edge has exactly its **original** strength, even for parallel
edges. Each sampled quotient tree therefore has the bounds (2t). Starting
from singleton high-level children and adding the selected quotient-tree
edges at each coarser parent gives an actual spanning forest: recursively,
each child is already joined by a tree and the quotient selection joins
those trees without a cycle. This proves both conclusions simultaneously.
With all integer thresholds, the forest spans every strength-threshold
subgraph and hence is maximum by the usual Kruskal rank count. ∎

There is also a useful **two-sided** local mass estimate. For an active
parent with `s=r_(j,P)+1` children, the singleton cuts of its quotient have
mass at least one, while the inverse-strength rank inequality gives the
upper bound. Thus, writing `Phi_(j,P)=sum_(e in L_j[P]) 1/kappa(e)`,

\[
 {r_{j,P}+1\over2}\le\Phi_{j,P}\le r_{j,P}.                    \tag{2t3}
\]

Both endpoints are attained, respectively by a clique quotient and a tree
quotient. If `A` is the total number of active original dyadic parents,
summing (2t3) and applying (1) gives the original-mass charging bound

\[
 \sum_{j,P}\sum_{i=1}^{q}d_{j,P}^{(i)}
 \le3q(n-c)\le 3q\bigl(2\Phi(G)-A\bigr)\le6q\Phi(G).          \tag{2t4}
\]

The constant `6q` is asymptotically sharp for fixed `q` by the core-and-hub
construction below: there `Phi=(k+1)/2+qh` and the top-degree sum is at
least `q(3k-h-2)`.

The theorem gives a genuine globally coupled hierarchy skeleton, not a cycle
partition. In particular, the unique tree path closing a non-tree edge need
not have original mass at least one. In `K_s`, `s>=4`, every spanning tree
has a two-edge path whose missing chord makes a triangle of mass
`3/(s-1)<=1`; by contrast (5a') supplies a different heavy cycle through
that chord. Tree paths and the separately supplied heavy lifts can overlap.
Thus neither (2t) nor contracting the quotient by itself supplies the
edge-disjoint routing demanded by Erdős 184.

There is a quantitative obstruction to using **one fixed forest as the
routing skeleton**. Let `T` be any spanning forest of any graph `G`, and
fix an integer `B>=1`. Suppose every cycle in a cycle/edge **cover** uses
at most `B` edges outside `T`. Each singleton uses at most one such edge,
so the cover needs at least

\[
   {|E(G)|-(n-c)\over B}                                      \tag{2t5}
\]

pieces, even if the pieces overlap. Fundamental cycles of `T` are the case
`B=1`: each contains exactly one non-tree edge. The same bound applies if
`T` is chosen from the distribution in Theorem 1A, and even if the choice of
`T` is optimized after seeing `G`.

For `G=K_n` with `n` odd, (2t5) is `(n-1)(n-2)/(2B)`, although all edges
have the same original strength `n-1` and Walecki's construction partitions
them into `(n-1)/2` Hamilton cycles. Indeed, for **any** spanning tree `T`,
those Hamilton cycles contain exactly `(n-1)(n-2)/2` non-tree edges in
total, an average of `n-2` per cycle. Thus even on a one-level clique a
linear-size partition must make unbounded use of non-tree edges: a single
hierarchy forest can record the ranks, but its fundamental cycles cannot
be the entire routing mechanism. This is a restriction on the method, not
on the unrestricted optimum. ∎

### Simultaneous forest charges for laminar massive groups

The tree sandwich can be correlated with an **entire given family** of
laminar edge groups, while keeping exactly the same edge marginals and all
hierarchy ranks. In a laminar family, any two sets are disjoint or one
contains the other. This includes disjoint cycles, their unions, and nested
level or parent charges.

**Theorem 1B (simultaneous group charging).** Use any thresholds in Theorem
1A, and let `A_1,...,A_t` be a laminar family of subsets of the original
labelled edges. For nonnegative integers `d_i`, suppose

\[
       \sum_{e\in A_i}{1\over\kappa_G(e)}\ge d_i\quad(1\le i\le t).  \tag{2g}
\]

There is a distribution on actual hierarchy-respecting spanning forests
such that **every** forest `T` in its support satisfies
`|T intersect A_i|>=d_i` for every `i`, and its edge marginals still obey
the full sharp sandwich (2t). In fact the marginal vector `p` can be chosen
*before* the groups are specified: for each admissible laminar family, the
correlations of the forest distribution can be changed while preserving
that same `p`. The theorem also holds for loopless multigraphs, with
parallel edges treated as labelled. In particular, take
`d_i=floor(sum_(e in A_i) 1/kappa(e))`.

**Proof.** Let `M` be the direct sum of the graphic matroids of all the
labelled hierarchy quotients from Theorem 1A. Its ground set is the
original edge set, partitioned by level and parent. A base of `M` chooses
one spanning tree in every quotient; lifting the choices recursively gives
an actual spanning forest with all the asserted local rank counts. The
marginal vector `p` constructed in Theorem 1A lies in the base polytope of
`M` and has `p_e>=1/kappa(e)`.

Set `q_e=1-p_e`. By matroid duality `q` lies in the base polytope of
`M*`. Define the laminar matroid `P` with capacity `|A_i|-d_i` on each
`A_i`, and no other restrictions. Its independent-set polytope is given by
`0<=x_e<=1` and those laminar capacity inequalities: the laminar incidence
matrix is totally unimodular. Since `p(A_i)>=d_i`, `q` lies in that
polytope. (If the same set is listed twice, retain the larger quota.)
Edmonds' matroid-intersection polytope theorem says that
the intersection of the independent-set polytopes of two matroids is the
convex hull of their common independent sets. Moreover `q(E)=rank(M*)`, so
every set used in such a convex combination is a **base** of `M*`. Taking
its complement gives a base of `M` that meets each `A_i` at least `d_i`
times. Complementing the convex combination recovers exactly the original
marginals `p`, including the upper bounds in (2t). This is an actual forest,
not a quotient cycle or a claimed lift of one. ∎

Thus every **already edge-disjoint** family of sharp-heavy cycles has one
hierarchy-forest edge charged to each cycle, simultaneously and with the
marginal sandwich intact. More generally it gets `floor(Phi(C))` forest
edges per cycle. The construction does **not** find such a packing, clear
its complement, or make overlapping prescribed cycles disjoint. The
forest distribution may depend on the chosen groups even though its
marginals do not. For example, in `K_n`, `n>=5`, the complement of any
spanning tree has mass `(n-2)/2>=1`, so no single forest meets *every*
possible massive group.

The following simple, one-strength-level family proves that one forest
edge per heavy cycle and the bound `n-c` are asymptotically sharp; even
charging a fixed factor `1+epsilon` tree edges per cycle is impossible.

**Sharpness construction.** Let `p=2h+1` be an odd prime. Take the core
`F_p=Z/pZ`. For every `lambda in {1,...,h}` and `t in F_p`, add a vertex
`z_(lambda,t)` joined to every core vertex except `t`; there are no edges
among these added vertices. The resulting simple graph `G_p` has

\[
 n=p(h+1)={p(p+1)\over2},\quad
 |E|=p^2h,\quad \kappa(e)=p-1\ (e\in E),\quad \Phi(G_p)={p^2\over2}.
                                                                   \tag{2g1}
\]

Indeed the core `K_p` is `(p-1)`-edge-connected, and attaching a vertex by
`p-1` edges preserves that connectivity. No witness of greater strength
can include an outside vertex, of degree `p-1`, or lie in the core. The
graph is Eulerian: outside degrees are `2h`, and every core degree is
`2h(h+1)`. It is also `(p-1)`-vertex-connected: after deleting fewer than
`p-1` vertices, at least two core vertices remain and every remaining
outside vertex is adjacent to one of them; deleting all core vertices but
`t` isolates `z_(lambda,t)`.

For each `lambda in {1,...,h}` and `x in F_p`, define

\[
 v_j=x+\lambda j^2\quad(0\le j\le h),\qquad
 t_j=x+{\lambda\bigl((j-1)^2+j^2\bigr)\over2}\quad(1\le j\le h),
                                                                   \tag{2g2}
\]

with arithmetic in `F_p`. Use the `p`-edge cycle

\[
 v_0,z_{\lambda,t_1},v_1,z_{\lambda,t_2},\ldots,
 z_{\lambda,t_h},v_h,v_0.                                         \tag{2g3}
\]

It is simple: the `v_j` are distinct; the `t_j` are distinct because
`t_j-t_l=lambda(j-l)(j+l-1)` is nonzero for `j!=l`; and `t_j` is the
midpoint of the two distinct core vertices it joins. For fixed
`lambda,t`, the incident core vertices appearing as `x,j` vary are
`t +/- lambda(2j-1)/2`, which run once through all nonzero offsets from
`t`. Hence every outside edge appears exactly once. The closing core edges
have differences `lambda h^2`; as `lambda` varies these represent all
nonzero differences up to sign, so every core edge also appears exactly
once. This is an explicit partition into

\[
 q=ph={p(p-1)\over2}\quad\text{sharp-heavy cycles, each of mass}
 {p\over p-1}=1+{1\over p-1}.                                    \tag{2g4}
\]

Here `q/(n-1)=p/(p+2) -> 1`. Any forest meeting all `q` cycles contains at
most `n-1`, and the cycles partition all edges; hence at most
`(n-1)-q=p-1` cycles can contain a second forest edge. Thus a fraction at
least `1-2/p` of these cycles receives **exactly one** edge from any such
forest. A matching explicit tree chooses the first outside edge in every
cycle and then adds a star on the core; the first edges use each outside
vertex once.

The prescribed packing is **not** optimal: a global refactorization gives
exactly `h(h+1)` cycles, which is optimal even among cycle/edge partitions
because a core vertex has degree `2h(h+1)`. For each fixed `lambda`, its
outside vertices and the core induce `K_(p,p)` minus the matching `x=t`.
For every `a=1,...,h`, the two matchings of differences `+a,-a` form a
Hamilton cycle: their two-step permutation of the core is translation by
`2a`, a nonzero element of the prime field. These give `h^2` cycles. The
core `K_p` contributes `h` Hamilton cycles of differences `+a,-a`.
All these cycles are also sharp-heavy. Thus the first decomposition uses
asymptotically twice as many cycles as the optimum; the construction is a
sharpness example for a chosen charge, not an Erdős 184 counterexample. ∎

There is a stronger obstruction to extending Theorem 1B from **laminar**
groups to all overlapping heavy cycles at once. Let `R` be any edge set
meeting every sharp-heavy cycle of `G_p`. Since all strengths are `p-1`, a
cycle is sharp-heavy exactly when it has at least `p` edges. The classical
Erdős--Gallai long-cycle theorem says that an `n`-vertex simple graph with
more than `p(n-1)/2` edges has a cycle of length at least `p`; this form is
quoted in Conlon--Fox--Sudakov, *Cycle packing*, arXiv:1310.0632,
`/corpus/src/1310.0632/1310.0632.tex:25`. Applying it to `G_p-R` gives

\[
 \boxed{\displaystyle |R|\ge |E(G_p)|-{p(n-1)\over2}
       ={p(p-1)(p-2)\over4}=\Theta(n^{3/2}).}                    \tag{2g5}
\]

For every `p>=5` this is larger than `n-1`, so **no spanning forest** can
meet every sharp-heavy cycle, and in fact no `O(n)`-edge set can do so
uniformly. The cycles in this universal hitting demand overlap; that is
precisely why the matroid-intersection group theorem cannot be applied.
Again this is a superlinear obstruction to a prescribed *hitting set*,
not to the unrestricted cycle/edge partition, whose optimum is `h(h+1)`.

In fact one scale of the same construction gives a **quadratic** obstruction
with *linear* vertex connectivity. Let `H_p` be the induced graph on the
core and the `p` vertices `z_(1,t)`. It has

\[
 n'=2p,\quad |E(H_p)|={3p(p-1)\over2},\quad
 \kappa(e)=p-1\ \text{for every edge},\quad
 \kappa_{\rm vertex}(H_p)=p-1.                                  \tag{2g6}
\]

It is Eulerian and has the `p-1`-cycle partition above: `h` Hamilton cycles
of the core and `h` Hamilton cycles of its bipartite complement of a
matching. This is optimal, since every core vertex has degree `2(p-1)`.
But if `R` meets **every** sharp-heavy cycle, the same long-cycle theorem
applied to `H_p-R` yields

\[
 \boxed{\displaystyle |R|\ge {p(p-2)\over2}
       ={n'(n'-4)\over8}=\Omega(n'^2).}                         \tag{2g7}
\]

For `p>=7` no spanning forest meets all these cycles. The example separates
an `O(n')` partition, even an optimal one, from the `Omega(n'^2)` cost of
hitting the entire overlapping family of individually valid heavy lifts.
It does not require any contraction, and is not an unrestricted
Erdős--Gallai obstruction. ∎

### Actual global clearing of scale-dense cells

There is a concrete class of level pieces that **can** be cleared at all
scales for linear total cost, even when their vertices overlap. This is a
partial cycle/edge decomposition theorem, not a substitute for clearing
arbitrary levels.

**Theorem 1C (dense-cell clearing).** Fix `alpha,beta>0`. Let
`F_1,...,F_t` be pairwise edge-disjoint nonempty simple subgraphs of `G`;
each `F_i` has no isolated vertices, all its edges belong to one original
level `L_(j_i)`, and

\[
 \delta(F_i)\ge\alpha 2^{j_i},\qquad
 |V(F_i)|\le\beta 2^{j_i}.                                    \tag{2d}
\]

Then the union of their edges has an actual edge-disjoint cycle/singleton
partition of at most `K_(alpha,beta)(n-c(G))` pieces. The cells need not
be vertex-disjoint or lie in different level-parents. In particular, if
all level edges can be assigned to such cells, apart from `O(n)` edges,
then `tau(G)=O_(alpha,beta)(n)`.

More generally, the first inequality in (2d) **alone** gives the global
support charge `sum_i |V(F_i)|<=4 Phi(G)/alpha`, without any size bound.
Thus any other uniform theorem `tau(F_i)<=C|V(F_i)|` also clears such
edge-disjoint cells at all scales for at most `4C(n-c)/alpha` pieces.

**Proof.** Set `k_i=2^{j_i}` and `s_i=|V(F_i)|`. Every edge in `F_i` has
original strength less than `2k_i`, so

\[
 \Phi_G(F_i)\ge {|E(F_i)|\over2k_i}
 \ge {\alpha s_i\over4}.                                      \tag{2d1}
\]

The `F_i` are edge-disjoint, hence the global inverse-strength inequality
gives `sum_i s_i<=4(n-c)/alpha`. Meanwhile
`delta(F_i)>= (alpha/beta)s_i`. The linear-minimum-degree theorem of
Conlon--Fox--Sudakov, *Cycle packing*, arXiv:1310.0632,
`/corpus/src/1310.0632/1310.0632.tex:43-45`, partitions each `F_i` into at
most `C(alpha/beta)s_i` cycles and edges, with a constant depending only on
`alpha/beta`. Combining those actual partitions and adding any exceptional
edges as singletons proves the claim. No quotient edge is used. ∎

The absolute level-degree hypothesis in (2d) is essential to this charge.
The dyadic core-and-stars example has `Theta(n log n)` level-separated
edges but low-level star components of minimum degree one while their scale
tends to infinity. Thus (2d) does not silently assume the false general
independent-level clearing lemma; the missing sparse-level/reservoir
interaction remains.

There is also a direct way to incorporate the degree budget. Fix `q` and
select at most `q` exceptional vertices in every original level-parent.
Delete all of their incident level edges as singletons; by (1) there are at
most `3q(n-c)` such edges in total, even if a vertex is selected at many
levels. If all remaining edges, apart from `O(n)` more, can be assigned to
cells satisfying (2d) **with the original strengths and levels**, Theorem 1C
clears them and proves a linear partition for that graph class. This permits
boundedly many local hubs per parent but does not dispose of arbitrarily many
sparse-level bottlenecks.

Indeed, the tempting universal claim that this hub-plus-dense-cell rule
always leaves only `O(n)` edges is false. In the dyadic star graph with
core `K_N`, `N=2^h`, one outside vertex for each aligned block of size
`2^j` at levels `1<=j<=h-2`, the order is `n=2N-4` and each low level
contains exactly `N` edges. Each low-level graph is a disjoint union of
stars. For every fixed `alpha>0` and all `j` with `alpha 2^j>1`, **no**
nonempty subgraph of that level can satisfy the minimum-degree condition in
(2d), even after edges are deleted. The exceptional-vertex rule removes
only `O_q(n)` edges globally by (1). Therefore at least
`N(h-O_alpha(1))-O_q(n)=Theta(n log n)` edges remain outside both methods.
The earlier note nevertheless gives a linear partition by switches using
the core. This is a structural obstruction to the restricted rule, not to
the conjecture.

### Global normalized degree energies

The new degree and the earlier rank budgets combine into bounds on **all**
level-parent degree moments. Write

\[
 r_{j,P}=|\{C\in\Pi_{2^{j+1}}:C\subseteq P\}|-1,\qquad
 D_{j,P}=\Delta(G[L_j][P]).
\]

For each real `p>=1`,

\[
 \boxed{\displaystyle
 \sum_{j,P}\left({\sum_{v\in P}d_{j,P}(v)^p\over 2^j}\right)^{1/p}
 \le 4^{1/p}\left(3-{2\over p}\right)(n-c).}                    \tag{2e}
\]

In particular the sum of the square roots of the normalized second moments
is at most `4(n-c)`. Another version is

\[
 \sum_{j,P:D_{j,P}+r_{j,P}>0}
 {\sum_{v\in P}d_{j,P}(v)^2\over 2^j(D_{j,P}+r_{j,P})}
 \le4(n-c).                                                      \tag{2e'}
\]

**Proof.** Set `k=2^j`, `D=D_(j,P)`, `r=r_(j,P)`, and
`m=|L_j[P]|`. The inverse-strength/rank inequality from the previous note
applied to this individual contracted parent gives
`m <= (2k-1)r`. Also `sum_v d(v)^p <= 2m D^(p-1)`. Therefore

\[
 \left({\sum_v d(v)^p\over k}\right)^{1/p}
 \le4^{1/p}D^{1-1/p}r^{1/p}
 \le4^{1/p}\bigl((1-1/p)D+r/p\bigr).
\]

The last step is weighted AM--GM. Summing uses `sum D<=3(n-c)` from (1) and
`sum r=n-c`, proving (2e). For (2e'), the same estimate yields
`sum_v d(v)^2/k <= 4Dr <= (D+r)^2`; summing the resulting `D+r` gives the
claim. Empty parents contribute zero. ∎

The normalizations cannot simply be dropped. In the two-level reservoir
graph of Section 3 with `t=4k`, its low level already has

\[
  {1\over k}\sum_v d_{j,P}(v)^2=t^2+kt=20k^2=\Theta(n^2).
\]

Thus neither a linear bound on the sum of these `1/k`-normalized second
moments **without** the square root or the extra `D+r` denominator, nor a
cycle-switch cost equal to that sum, follows from the rank and
maximum-degree budgets. Bounds (2e)--(2e') are numerical charges, not a
construction of sufficiently edge-disjoint connector paths.

### Local tails and a hierarchy-respecting 2-matching partition

The global inequality also holds on every subtree of the hierarchy. For
`P in Pi_(2^j)`,

\[
 \sum_{\ell\ge j}\ \sum_{Q\in\Pi_{2^\ell},\ Q\subseteq P}
       \sum_{i=1}^{q}d_{\ell,Q}^{(i)}
 \le 3q(|P|-1).                                                  \tag{2a}
\]

Indeed, all edges internal to `P` have strength at least `2^j`, and any
maximal strength witness for such an edge lies in `P`. Thus its strength in
`G[P]` is its original strength. `G[P]` is connected unless `P` is a
singleton, and its strong components at levels `ell>=j` are the original
ones contained in `P`. Applying (1) to `G[P]` proves (2a). This is a tail
bound for each original strong component, not a sum of the bounds for
arbitrarily nested parents.

There is a direct graph-theoretic consequence, deliberately stated weaker
than a cycle partition. Greedily edge-color each nonempty `G[L_j][P]` with
at most `2 Delta(G[L_j][P])-1` colors. Pair successive color classes. Every
pair is a subgraph of maximum degree at most two, and the pairs partition
all graph edges. Theorem 1 gives at most

\[
 \sum_{j,P}\Delta(G[L_j][P])\le3(n-c)                            \tag{2b}
\]

such subgraphs, each lying within one original level and parent. This is a
legitimate edge partition into `O(n)` **2-matchings**, not into `O(n)`
simple cycles and singleton edges: a 2-matching can have many components,
including long paths. In the dyadic star example from Section 4 of the
previous note, the `N` low-level edges at each of `h-2` levels form disjoint
stars. Any level-respecting maximum-degree-two partition has at least
`N(h-2)/2=Theta(n log n)` nontrivial connected components at those levels,
regardless of how its 2-matchings are chosen. Thus even (2b), by itself,
cannot circumvent the need to mix levels.

### Sharpness and the role of dyadic scales

Let `k=2^h`, take a core `K_(k+1)`, and for each `i=0,...,h-1` add one
outside vertex adjacent to any `2^(i+1)-1` core vertices and no other
outside vertices. Each outside edge has strength exactly that outside
degree: the core plus that vertex witnesses it, and the vertex degree is an
upper bound. Every core edge has strength exactly `k`: the core witnesses
`k`, and a `(k+1)`-edge-connected witness cannot contain an outside vertex
or lie within `K_(k+1)`.

There is one active parent at every occupied level, with maxima
`2^(i+1)-1` for `i<h` and `k` at level `h`. Hence

\[
 \sum_{j,P}\Delta(L_j[P])=3k-h-2,\qquad n-c=k+h,
\]

and the ratio tends to 3. Adding `q` outside vertices of each of the same
neighborhood sizes gives at least `q(3k-h-2)` in (1) and `n-c=k+qh`;
for fixed `q` this proves sharpness of (1) and, by taking the `q`-th largest
degree, of (2).

The geometric spacing matters. For integer thresholds `a_0=1` and
`a_(j+1)>=rho*a_j` with `rho>1`, the same proof gives the bound
`q(1+rho/(rho-1))n`; for an integral ratio `rho` its constant is sharp by
the analogous core construction. On the other hand, using **every integer
strength as a separate level** and a core `K_(k+1)` with one outside
vertex of each degree `1,...,k-1` gives `n=2k` and a sum of level-maxima
`Theta(k^2)`. Thus the arbitrary-threshold rank inequality from the earlier
note does not imply an analogous uniform degree bound.

The simple-graph hypothesis cannot be transferred to a contracted quotient:
two quotient vertices with `M` parallel edges have maximum degree `M` at
one level, with only two vertices. In the proof above both the `|C|`
neighbor bound and the strong-component size bound use simplicity **before**
contraction.

## 2. A heavy original-strength cycle exists, but greedy charging fails

The next lemma is useful independently of the hierarchy. Give a simple graph
nonnegative edge weights and assume every vertex has ordinary degree at
least two. A maximum-weight simple path `v_0,...,v_l`, chosen longest among
ties, has all neighbors of `v_0` on it. For each neighbor `v_i`, path
rotation implies

\[
 w(v_0v_i)\le w(v_{i-1}v_i).
\]

For `i>=2`, the rotated path is
`v_(i-1),...,v_0,v_i,...,v_l`; for `i=1` there is equality. Let `t>=2` be
the largest neighbor index. Summing the inequalities and closing the prefix
at `v_t` gives a simple cycle of weight at least the weighted degree of
`v_0`, strictly greater when `w(v_0v_t)>0`.

**Theorem 2 (original-strength heavy cycles).** Let `K>=2`. Every nontrivial
`P in Pi_K` contains a simple cycle `C` with

\[
       \sum_{e\in C}{1\over\kappa_G(e)}>1.                       \tag{5}
\]

Moreover, every nonbridge edge `e` of `G` belongs to a simple cycle `C_e`
with the sharp bound

\[
 \sum_{f\in C_e\setminus\{e\}}{1\over\kappa_G(f)}\ge1,\qquad
 \sum_{f\in C_e}{1\over\kappa_G(f)}\ge1+{1\over\kappa_G(e)}.     \tag{5a}
\]

If `e` is internal to a nontrivial `P in Pi_K`, `K>=2`, the cycle can be
chosen inside `P`. In particular, taking `K=kappa_G(e)` gives a cycle
`C_e` satisfying the stronger simultaneous statements

\[
 \boxed{\displaystyle
 \min_{f\in C_e}\kappa_G(f)=\kappa_G(e),\qquad
 \sum_{f\in C_e\setminus\{g\}}{1\over\kappa_G(f)}\ge1
 \quad\text{for every }g\in C_e.}                               \tag{5a'}
\]

Thus each nonbridge edge has an actual simple-cycle lift using only edges
of at least its **own** original strength, and that same lift meets (5a)
with every one of its edges as the prescribed edge. A bridge is a singleton
of mass 1. The edge-specific strengthening uses the Bondy--Fan heavy-path
theorem stated below; (5) has the elementary proof above.

**Proof.** Any strength witness for an edge of `G[P]` uses only edges of
strength at least `K`, hence lies within `P`. Therefore
`kappa_G(e)<=d_(G[P])(v)` for every incident edge, and every vertex of
`G[P]` has weighted degree at least one for the original weights
`w(e)=1/kappa_G(e)`. Its ordinary minimum degree is at least `K>=2`.
The preceding path rotation gives (5).

For the edge-specific statement, consider the ordinary 2-vertex-connected
block `B` containing a nonbridge edge `e=xy`. Strengths of its edges are the
same in `B` and in `G`: components outside `B` attach to at most one
vertex of `B`, so a cut of a purported `k`-connected witness inside `B`
can be extended over the outside branches without adding cut edges. Thus
`B` has weighted minimum degree at least one for the original weights.

Use the following published Bondy--Fan theorem: in a 2-connected weighted
simple graph with nonnegative weights, if every vertex other than specified
`x,y` has weighted degree at least `d`, then there is a simple `x-y` path
of weight at least `d`. It is stated as Theorem 1 of Li and Zhang, *On heavy
paths in 2-connected weighted graphs*, arXiv:1111.5756 (2011), available at
`/corpus/src/1111.5756/1111.5756.tex:66-70`, and attributed there to
Bondy and Fan.

Apply it to `B` with `d=1`. Since `e` is nonbridge, `kappa(e)>=2`, so the
one-edge path `e` has weight at most `1/2` and cannot be the returned path.
A simple `x-y` path other than `e` cannot contain `e` at all. Adding `e`
therefore gives the actual simple cycle (5a). If `e` is internal to a
nontrivial `K`-strong parent `P` with `K>=2`, all internal original strengths
are unchanged in `G[P]` and `e` is not a bridge there, so the same argument
applied inside `G[P]` keeps the cycle in `P`. Taking
`P in Pi_(kappa(e))` makes every edge `f` of the cycle satisfy
`kappa(f)>=kappa(e)`; hence `w(f)<=w(e)` and (5a) implies (5a') for every
`g` on the same cycle. For `K_n`, all edges have strength `n-1` and no
cycle weighs more than `n/(n-1)`, so the bound in (5a) is attained. ∎

The use of **subgraph strength**, not just pairwise local connectivity, is
essential to (5a'). For example, add edge `uv` to `K_(2,k)`, `k>=2`,
with `u,v` on the 2-side. The `u-v` local edge-connectivity is `k+1`,
whereas every edge from `u` or `v` to the other side has local connectivity
2. Every cycle containing `uv` is a triangle, and under reciprocal **local
connectivity** weights it has mass `1+1/(k+1)`, which becomes less than 1
after deleting either weight-`1/2` edge. For the actual subgraph strength,
however, *every* edge has strength 2 and the triangle satisfies (5a').
The high-local-connectivity class `{u,v}` is not a `(k+1)`-strong subgraph.

### A compatible fractional sharp-heavy partition in subcubic graphs

The pointwise cycles in (5a') are not asserted to be compatible in an
arbitrary graph. There is, however, a fractional compatibility theorem for
a restricted class.

**Proposition.** If `G` has maximum degree at most three, or if every edge
has strength at most two, then its nonbridge edges admit an exact fractional
partition into cycles satisfying (5a') for **every** edge on the cycle.
Assign weight one to each bridge. The total fractional weight of cycles and
bridges is at most `Phi(G)<=n-c(G)`. This is not an integral partition.

**Proof.** The uniform distribution on the binary cycle space (even edge
sets) of any loopless graph includes each nonbridge edge with probability
`1/2` and includes no bridge: translate the cycle space by a simple cycle
containing the edge. Decompose each even set into edge-disjoint simple
cycles, and give each cycle twice its occurrence probability. This is an
exact fractional partition of all nonbridges. If all strengths are at
most two, every edge on a cycle has strength exactly two, and a cycle of
length at least three satisfies (5a').

Now suppose `Delta(G)<=3`. If a connected component has an edge of strength
three, a 3-edge-connected witness containing it has minimum degree three.
Every witness vertex already has all of its graph-neighbors inside the
witness, so connectedness forces the witness to be the entire component.
It is cubic and 3-edge-connected, and all its edge strengths equal three.
Other components have all strengths at most two and were handled above.
For `K_4`, weight its three Hamilton cycles by `1/2` each.

In any other cubic 3-edge-connected component, triangles are vertex-disjoint.
Indeed, two intersecting triangles must share an edge. If their remaining
vertices are adjacent, their union is the entire `K_4` component; otherwise
their four-vertex diamond has only two edges to the rest, contradicting
3-edge-connectivity. Contract each triangle and discard its three internal
edges. The loopless labelled quotient `Q` is cubic and 3-edge-connected;
parallel edges and digons are allowed. Uniformly choose an even edge set of
`Q`. It has degree zero or two at every vertex, hence consists of disjoint
quotient cycles, and each quotient edge is present with probability `1/2`.

Lift a quotient cycle through a contracted triangle by replacing its visit
with the **two-edge** triangle path joining the original endpoints of the
chosen outside edges. The endpoints are distinct because each triangle
vertex has exactly one outside edge. A quotient digon yields an original
cycle of length at least four: it cannot join two uncontracted vertices
because the original graph is simple. A quotient triangle avoiding all
contracted vertices would have been an original triangle, so all lifted
cycles have length at least four and satisfy (5a') for all their edges.

At a contracted triangle, an even quotient edge set uses zero or two of its
three incident edges. Since each appears with probability `1/2`, each of
the three pairs appears with probability `1/4`. The two-edge path for a
pair uses each triangle edge in two of the three cases, so every internal
triangle edge is also lifted with probability `1/2`. Doubling the resulting
cycle probabilities is therefore an exact fractional partition. Finally,
since each selected cycle has mass greater than one and bridges have mass
one, its total coefficient is at most `Phi(G)`. ∎

### A balanced path theorem and a second fractional class

The sharp-heavy fractional question has a useful, nontrivial special case.
For a simple `r`-regular graph `H`, a **balanced fractional `ell`-path
partition** is a nonnegative weighting of its simple `ell`-edge paths such
that every edge has total weight one and every vertex has total weight
`r/ell` as an endpoint. The endpoint condition is part of the theorem, not
just the average endpoint count.

**Theorem 2A.** Every simple `r`-regular graph has a balanced fractional
`ell`-path partition whenever `1<=ell<=min(r,4)`. It also has one for any
`ell>=1` strictly smaller than its girth, for `r>=2`. No connectivity or
vertex-transitivity hypothesis is required. In addition, every connected
edge-transitive `r`-regular graph has a balanced fractional `r`-path
partition, for arbitrary `r>=1`.

The length-four case uses the following general pairing lemma, which also
makes the degree and parallel-edge bottlenecks explicit.

**Disjoint-edge pairing lemma.** Let `J` be a loopless multigraph with
`2t` labelled edges. Its edges can be partitioned into pairs of vertex-
disjoint edges if and only if every vertex is incident to at most `t`
edges and the total multiplicity of the three pairs of any triangle is at
most `t`.

**Proof of the pairing lemma.** Form the disjointness graph `D`: its
vertices are the labelled edges of `J`, with adjacency for disjointness.
The two conditions are necessary because each of the two indicated
families is pairwise intersecting. Conversely, if `D` has no perfect
matching, Tutte's perfect matching theorem gives a set `S` such that the
number `q` of odd components of `D-S` exceeds `|S|`. Since `D` has an even
number of vertices, `q>=|S|+2`; in particular `D-S` has at least two
components.

Every component `K` of `D-S` is bipartite. To see this for a nontrivial
component, select a labelled edge `ab` of `J` outside `K`. Every edge of
`J` represented inside `K` intersects `ab`. None is parallel to `ab`,
for such a label would be isolated in `D-S`. The labels inside `K` thus
split into those containing `a` and those containing `b`, and each class
is independent in `D`. Singleton components are bipartite as well.
Choosing a larger bipartition class in each component gives an independent
set of `D-S` of size at least

\[
   {2t-|S|+q\over2}>t.
\]

But a pairwise-intersecting family of two-element sets either has a common
vertex or is contained in the three edges of a triangle. Indeed, two
nonparallel members may be written `ab,ac`; if a member avoids `a`, it is
`bc`, and then every member lies in that triangle. The two stated
conditions exclude an independent set of size greater than `t`, a
contradiction. This also handles labelled parallel edges. ∎

In fact, if `J` has `m` edges and `a` is the maximum of its vertex degrees
and its triangle multiplicities, the maximum number of disjoint-edge
pairs in a partition is exactly

\[
    \min\{\lfloor m/2\rfloor,\ m-a\}.                         \tag{5p}
\]

Both terms are upper bounds. For the reverse direction, put their minimum
at `k` and add `m-2k` new edges, each on two fresh vertices. The augmented
multigraph has `2(m-k)` edges and no star or triangle larger than `m-k`;
the pairing lemma applies. Discarding pairs that use new edges leaves at
least `(m-k)-(m-2k)=k` original pairs. The empty case is immediate.

**Proof of Theorem 2A.** The case `ell=1` is immediate. For `ell=2`, give
every two-edge path the weight `1/[2(r-1)]`. Each edge occurs in `2(r-1)`
such paths, and every vertex is an endpoint of `r(r-1)` of them.

For `ell=3`, for each edge `uv` choose a bijection between
`N(u)\{v}` and `N(v)\{u}` that never pairs a common vertex with itself.
The two sets have size `r-1>=2`, and deleting the at-most-one forbidden
partner per element from their complete bipartite graph leaves a perfect
matching by Hall's theorem. Every matched pair gives a simple path
`a-u-v-b`. Give each such path weight `1/[3(r-1)]`. Any edge appears
`r-1` times as the middle edge, and `r-1` times in each of the two outer
orientations; it has total weight one. Each vertex is an endpoint of
`r(r-1)` such paths, of total weight `r/3`.

For `ell=4`, fix a vertex `v` and create a labelled auxiliary multigraph
`J_v` with one edge `ba` for every two-edge arm `v-b-a` of `H`. It has
`r(r-1)=2t` edges. A neighbor of `v` is incident to at most `2(r-1)` of
them, and a nonneighbor to at most `r`. Since `r>=4`, both bounds are at
most `t=r(r-1)/2`. Every pair of vertices supports at most two auxiliary
edges, so every triangle has multiplicity at most six, also at most `t`.
By the pairing lemma, pair all the arms into disjoint pairs. A pair
`v-b-a, v-c-d` gives the actual simple path `a-b-v-c-d`.

Do this at every center `v`, assigning every resulting path weight
`1/[4(r-1)]`. For a fixed edge, there are `r-1` uses in each orientation
as an edge adjacent to the center, and `r-1` uses in each orientation as
an outer edge; its total weight is one. For a fixed vertex, there are
`r(r-1)` uses as an endpoint, of total weight `r/4`. These counts use every
arm once and do not require the pairings at different centers to be
compatible.

Finally, if `ell` is smaller than the girth, every nonbacktracking
`ell`-edge walk is simple. Start uniformly at a vertex, choose a first
edge uniformly, then at each step choose uniformly among the `r-1` edges
other than the preceding one. At every step a directed edge is uniform
among the `nr` possibilities; both endpoints are uniform vertices. Scale
the resulting path distribution by `nr/(2ell)`. It has edge load one and
endpoint load `r/ell`.

For the edge-transitive case, a longest path starting at any specified
vertex has at least `r` edges, since all neighbors of its other endpoint
lie on it. Average an `r`-edge simple path over the automorphism group.
Edge transitivity makes its edge-inclusion probability `r/|E(H)|=2/n`.
If the graph is vertex-transitive, the endpoint probability is also `2/n`.
Otherwise its vertices have exactly two automorphism orbits `A,B`, each
edge joins the two orbits, and regularity gives `|A|=|B|`: choose a fixed
edge `uv`, and every vertex is the image of `u` or `v` because it belongs
to an edge. For odd `r`, every `r`-path has one endpoint in each orbit, so
averaging makes endpoints uniform. For even `r`, take the equal mixture of
an orbit-average of an `r`-path starting in `A` and one starting in `B`;
each has both endpoints in its starting orbit, and the mixture again makes
endpoints uniform. Scaling this distribution by `n/2` gives both required
loads one. ∎

Now let `G` be the **cone** over any simple `r`-regular graph `H` on `N`
vertices, with `r>=1`: add one new vertex adjacent to every vertex of `H`.
Every edge of `G` has original strength exactly `r+1`. For a cut not containing the
hub, its side `S subseteq V(H)` of size `s<=r` has at least
`s(r-s+2)>=r+1` crossing edges, and if `s>=r+1` its `s` spokes already
suffice. Conversely, every nonhub vertex has degree `r+1`, and a stronger
witness cannot consist of the hub alone. Thus a sharp-heavy cycle has
length at least `r+2`.

Suppose there is an exact fractional partition into sharp-heavy cycles.
The `N` spokes force total weight `N/2` on cycles through the hub. Each
such cycle uses at least `r` edges of `H`, and `H` has exactly `Nr/2` edges.
Equality forces every supported cycle to use the hub, to have length
exactly `r+2`, and to use a simple `r`-edge path in `H`; its spoke demands
say precisely that every vertex is an endpoint with total weight one.
Conversely, a balanced fractional `r`-path partition lifts by adding the
hub to an exact sharp-heavy cycle partition. Therefore:

* If `1<=r<=4`, or `girth(H)>r` with `r>=2`, or `H` is connected and
  edge-transitive, the cone has an explicit exact fractional partition into
  simple cycles of length `r+2`, of total coefficient `N/2`. Each cycle
  satisfies (5a') with **equality** after deleting any of its edges. This
  includes unbounded-degree cones with strength 4 or 5 and arbitrary-strength
  edge-transitive bases, beyond the preceding subcubic case.
* A universal sharp-heavy fractional theorem would, as a **necessary**
  condition, give a balanced fractional `r`-path partition for every
  regular graph, without the girth or `r<=4` restriction. That general
  path statement is not proved here. Even if it were, the theta family
  below shows that it would not itself give the integral conjecture.

The path question is related to, but is not the same as, the integral
regular-path conjectures. Botler and Talon, *Decomposing 8-regular graphs
into paths of length 4*, arXiv:1607.01456, state the Kouider--Lonc conjecture
for balanced **integral** `ell`-path decompositions of `2ell`-regular graphs
(`/corpus/src/1607.01456/4-paths.tex:7-22,63-75`). Our length-four result is
fractional, applies already at degree four, and uses a different argument;
no literature-priority claim is made.

### An intrinsic obstruction to clearing exclusively by heavy cycles

The fractional and integral versions are genuinely different even when the
fractional support is *not prescribed*. For every odd `r>=3`, construct a
simple `r`-regular graph `H_r` as follows. Let `B` be `K_(r+2)` with the two
edges of a path `a-p-b` and a perfect matching on its other `r-1` vertices
removed. Thus `p` has degree `r-1` and all other vertices have degree `r`.
Take `r` disjoint copies `B_i` and add a new vertex `z` adjacent to each
port `p_i`. All `r` edges at `z` are bridges. Let `G_r` be the cone over
`H_r`, with cone vertex `h`. Then

\[
 N:=|V(H_r)|=(r+1)^2,\quad |V(G_r)|=N+1,\quad
 |E(G_r)|={N(r+2)\over2},\quad \kappa(e)=r+1\quad(e\in E(G_r)). \tag{5i}
\]

The graph is Eulerian, 2-vertex-connected, and `(r+1)`-edge-connected. It
has only one original strength level, `r+1=sqrt(|V(G_r)|-1)`, and
`Theta(|V(G_r)|^(3/2))` edges. Nevertheless, it has **no edge partition
solely into sharp-heavy cycles** (equivalently here, cycles of length at
least `r+2`).

Indeed, the cone equality argument forces such a partition to give an
integral decomposition of `H_r` into `r`-edge paths. At each vertex the
number of path endpoints is odd, and the total number of endpoints is
`N`; hence every vertex is an endpoint exactly once and internal to exactly
`k=(r-1)/2` paths. Color the odd-positioned edges of every path red and the
even-positioned edges blue. At every vertex the two color degrees are
`k+1` and `k`. One color therefore induces a positive even-regular spanning
subgraph. Such a subgraph cannot contain an `H_r` bridge, so it contains no
edge at `z`, contradicting its positive degree there.

This is a genuine obstruction to **all-heavy integral clearing**, not
merely to rounding a selected fractional support. Remarkably, every `G_r`
**does** have an exact fractional partition into sharp-heavy cycles, as
shown by the explicit orbit certificate below. In particular, pointwise
heavy cycles and a globally compatible exact fractional solution cannot
simply be promoted to an all-heavy integral partition.

For `r=3`, `G_3` has 17 vertices and 40 edges, all of strength 4; its
minimum number of singleton edges in a sharp-heavy cycle/edge partition is
exactly three. Zero is impossible by the argument above; one or two are
impossible because in an Eulerian graph the singleton edges themselves have
even vertex degrees. The verifier gives seven sharp-heavy cycles and three
singleton edges.

#### Explicit fractional certificate for all odd `r`

For `r=3`, use the length-three construction in Theorem 2A. For the
remaining cases we give a finite orbit-averaged certificate of balanced
fractional `r`-paths in `H_r`. Put `m=r-1`; in each block write the two
nonneighbors of its port as `a,b`, and the `m` other vertices as
`c_0,...,c_(m-1)` in an order forming a Hamilton path in `K_m` minus its
missing perfect matching. Such an ordering is obtained by listing one
vertex of each missing pair, then the other vertices in the same order.
A symbol `p_i` denotes the port of block `i`, and `i!=j` below.

The automorphism group generated by permutations of blocks, by swapping
`a,b` within each block, and by swapping/permuting the missing `c`-pairs
is transitive on each of the following edge and vertex types. Their sizes
are

\[
 \begin{array}{c|ccccc|cccc}
 \text{type}&zp&p c&ab&Ac&cc&z&p&A&c\\
 \text{size}&r&r(r-1)&r&2r(r-1)&r(r-1)(r-3)/2&1&r&2r&r(r-1),
 \end{array}                                                   \tag{5i1}
\]

where `A={a,b}` and `cc` counts only edges that are present. Average each
listed simple path uniformly over this automorphism group; its displayed
weight is the **total** mass assigned to that averaged orbit, not a weight
per automorphism.

For odd `r>=7`, use the seven path types and masses

| type | representative `r`-edge path | orbit mass |
|:--|:--|:--|
| `I1` | `p c_0 a c_1 b c_2 ... c_(m-2)` | `(r+1)/2` |
| `I2` | `a b c_0 p c_1 ... c_(m-2)` | `2r/3` |
| `I3` | `a c_0 c_1 ... c_(m-1) b` | `2r/3` |
| `I4` | `c_0 p c_1 a c_2 b c_3 ... c_(m-2)` | `(3r^2-10r-3)/6` |
| `I5` | `c_0 a b c_1 c_2 ... c_(m-1)` | `r/3` |
| `Z` | `z p c_0 c_1 ... c_(m-1)` | `1` |
| `X` | `p_i z p_j c_0 c_1 ... c_(m-2)` | `(r-1)/2` |

All paths are simple; the `c` vertices in `X` are in block `j`. Every mass
is nonnegative. To check the orbit arithmetic, the numbers of edges of
types `(zp,pc,ab,Ac,cc)` and endpoints of types `(z,p,A,c)` on the
representatives are

| type | edge counts | endpoint counts |
|:--|:--|:--|
| `I1` | `(0,1,0,4,r-5)` | `(0,1,0,1)` |
| `I2` | `(0,2,1,1,r-4)` | `(0,0,1,1)` |
| `I3` | `(0,0,0,2,r-2)` | `(0,0,2,0)` |
| `I4` | `(0,2,0,4,r-6)` | `(0,0,0,2)` |
| `I5` | `(0,0,1,2,r-3)` | `(0,0,0,2)` |
| `Z` | `(1,1,0,0,r-2)` | `(1,0,0,1)` |
| `X` | `(2,1,0,0,r-3)` | `(0,1,0,1)` |

Multiplying these rows by their orbit masses and summing gives exactly the
nine orbit sizes in (5i1). Thus after orbit averaging every edge has load
one and every vertex has endpoint load one. The total orbit mass is
`(r+1)^2/2=N/2`.

For `r=5`, the following eight representatives, using `m=4`, have orbit
masses `3,1,3,1,4,3,1,2` respectively:

\[
 \begin{array}{l}
 p c_0 a b c_2 c_1,\quad a b c_0 c_1 c_2 c_3,\quad
 a c_0 p c_2 c_1 b,\quad a c_0 c_1 c_2 c_3 b,\\
 c_0 p c_2 c_1 a c_3,\quad c_0 a c_2 c_1 b c_3,\quad
 z p c_0 c_1 a b,\quad p_i z p_j c_0 a c_2.
 \end{array}                                                   \tag{5i2}
\]

The first and third listed `c` vertices are matched nonneighbors, but
never consecutive in these paths. The weighted orbit-type count is
`(5,20,5,40,20; 1,5,10,20)`, exactly (5i1). For every odd `r>=3`, lifting
the balanced `r`-paths through `h` gives the promised fractional partition
into cycles of length `r+2`, with total coefficient `N/2`. Every such cycle
satisfies (5a') with equality after *any* edge is deleted.

The unrestricted optimum is still linear for the whole infinite family.
Each block `G_r[V(B_i) union {h}]` has `M=r+3` vertices and differs in only
four edges from the complete two-clone graph on `M/2` clone pairs: choose
nonedges `{h,p_i}`, `{a_i,b_i}`, and the missing matching on the other
vertices. By the safe clone-lifting theorem in Section 5, that clone graph
has at most `M/2` cycles. Delete the two unwanted edges, singletonize the
at most two affected cycles, and add the other two edges as singletons.
This costs at most `M/2+2M+2` pieces for each block. The `r` edges `zp_i`
and the edge `zh` are further singletons. The total is less than
`4|V(G_r)|`. Thus (5i) does not disprove Erdős 184 and does not claim a
superlinear number of required singleton edges.

By the inverse-strength budget, any *edge-disjoint* collection of cycles
with mass greater than 1 has fewer than `n-c` members. But it need not
clear a graph. Take `n=3a` with `a` odd, initially `G=K_(3a)`, and split
its vertices into three `a`-sets. The crossing `K_(a,a,a)` partitions into
`a` Hamilton cycles. For `r in Z/aZ`, the cycle visits

\[
 A_x,\ B_{x+r},\ C_{x+2r}\quad(x=0,1,\ldots,a-1).
\]

The last `C` vertex returns to the next `A` vertex, so this is Hamiltonian;
all cross edges occur exactly once because `r` and `1-2r` permute `Z/aZ`.
Every removed cycle has original mass `3a/(3a-1)>1`. The residue is three
copies of `K_a`, containing `3a(a-1)/2=Theta(n^2)` edges, and every residual
cycle has **original** mass at most `a/(3a-1)<1`. Thus removing heavy
cycles and making the rest singletons can be quadratic.

Recomputing strengths instead is not a cure for arbitrary choices. For
`n=3^h`, repeat the same construction in every surviving clique at each of
`h` scales. This is a valid globally-longest-cycle sequence of exactly
`nh/3=Theta(n log n)` cycles. Each chosen cycle is Hamiltonian in its
current component and has current inverse-strength mass at least
`s/(s-1)>1`, where `s` is that component's order. Yet `K_n` has exactly
`(n-1)/2` Hamilton cycles in an optimal partition. This is a failure of the
greedy rule and of charging fresh residual potentials as though they were
the original one; it is not an `Omega(n log n)` lower bound on `tau`.

### A quadratic obstruction to rounding a prescribed heavy fractional support

The preceding prescribed-edge lemma suggests looking for an exact fractional
partition by original-strength heavy cycles. Even if such a fractional
partition existed universally, its support could not simply be rounded
component by component. The following explicit family has only one original
strength level, and every cycle in the given fractional support satisfies
(5a) simultaneously for **each** of its edges.

Take arbitrarily large `n=2^(2h+1)`, put `L=(n+1)/3` and
`t=floor(n/200)`, and work on the residue set `Z/nZ`. Let `T` be the theta
graph made of three internally disjoint paths of length `L` from `0` to
`n-1`. For `j=0,1,2`, its `j`-th path is

\[
 0,\quad 3(i-1)+j+1\ (i=1,\ldots,L-1),\quad n-1.                \tag{5b}
\]

These paths use all `n` vertices, and every edge difference modulo `n`
belongs to `D={-3,-2,-1,1,2,3}`. Choose `t` odd residues `a` greedily so
that the sets `aD` are pairwise disjoint, and take the dilated spanning
copies `T_a`. This choice is always possible. There are `n/2` odd residues;
for each chosen `a`, the congruence `eb=da (mod n)` with fixed `d,e in D`
has at most `gcd(e,n)<=2` solutions. Hence at most `6^2*2=72` odd `b` have
`aD` intersecting `bD`, and the greedy procedure selects at least `n/144`
residues. Distinct `T_a` have disjoint **edge sets**: a common edge would
have a signed difference in both `aD` and `bD`. Let `G` be their union.

Every `T_a` is spanning and 2-edge-connected, so `G` is `2t`-edge-connected.
Moreover `d_G(0)=3t`; the `t` distinct vertices `-a` have degree `2t+1`;
and all other vertices have degree `2t`. Thus `delta(G)=2t` and only
`t+1` vertices have degree greater than `2t`. A simple subgraph of minimum
degree at least `2t+1` would need at least `2t+2` such vertices, so no
`(2t+1)`-edge-connected witness exists. Consequently **every** edge has
original strength exactly `2t` and

\[
 |E(G)|=t(n+1),\qquad \Phi(G)={n+1\over2}.                       \tag{5c}
\]

There is one occupied dyadic strength level, with rank `n-1`; no
independent-level artifact is involved. Each theta has exactly three simple
cycles, each of length `2L`. Give each of the `3t` displayed cycles weight
`1/2`. Every edge belongs to exactly two of them, so this is an **exact
fractional edge partition** of total cycle weight `3t/2=O(n)`, with no
singletons. All support cycles are sharply heavy for every edge:

\[
 \sum_{f\in C\setminus\{e\}} {1\over\kappa_G(f)}
 = {2L-1\over2t}\ge1\qquad(e\in C).                             \tag{5d}
\]

The support's edge-conflict graph is a disjoint union of triangles: cycles
from distinct theta copies are edge-disjoint, while each pair within a copy
shares an entire length-`L` path. Any integral partition that uses only
cycles lying in individual `T_a`, plus singletons, takes at most one cycle
from each theta and must make the other path's `L` edges singletons. Hence
its exact cost is

\[
 \tau_{\rm separate}(G)=t(L+1)=\Theta(n^2).                     \tag{5e}
\]

This includes the more restrictive rule of selecting cycles from the given
fractional support and making every uncovered edge a singleton. On the
other hand `delta(G)=2t>=n/200` for sufficiently large `n`; the known
linear-minimum-degree theorem of Conlon--Fox--Sudakov, *Cycle packing*,
`/corpus/src/1310.0632/1310.0632.tex:43-45`, gives an unrestricted
`O(n)`-piece cycle/edge partition. It must mix edges of different theta
copies. Thus (5e) is a quadratic obstruction to **supportwise fractional
rounding**, not an unrestricted counterexample. In particular, individual
heaviness, an exact fractional partition, multiplicity two, tiny conflict
components, linear edge-connectivity, and one original strength level do
not by themselves construct the required edge-disjoint global cycles.

## 3. Quadratic obstruction to stronger-reservoir-only pairing

Fix even `k=2^j>=4` and even `t>=k`. Let `X` be a clique of order
`2k+1`, `A subset X` have `k` vertices, and let an independent set `Y` of
`t` vertices be joined completely to `A` and to no other vertices. The
crossing edges form `K_(k,t)`.

All cross edges have original strength exactly `k`; the clique plus one
`y in Y` is `k`-edge-connected and `d(y)=k`. Every clique edge has
strength exactly `2k`: the clique witnesses this, while no outside vertex
can occur in a `(2k+1)`-edge-connected witness, and the clique has only
`2k+1` vertices. Thus the graph has **only two** strength levels,

\[
 L_j=E(A,Y),\quad L_{j+1}=E(X),\quad r_j=t,\quad r_{j+1}=2k.
\]

Consider any edge-disjoint cycle/singleton partition in which, at each
`x in A`, no cycle uses two `L_j` edges incident to `x`. This condition
allows any number of outside vertices on a cycle and arbitrary-length,
intersecting **vertex paths** in the full stronger clique. It is not tied
to any particular routing algorithm, and is satisfied whenever every low
edge incidence at `x` is paired with a stronger edge incidence.

Every low edge in a cycle consumes a distinct stronger-edge **incidence**
at its `A` endpoint. Consequently at most

\[
 \sum_{x\in A}d_{G[X]}(x)=2k^2
\]

of the `kt` low edges lie on such cycles. At least `k(t-2k)` must be
singletons whenever `t>=2k`.

For `t=4k`, `n=6k+1`, the graph has minimum degree and vertex connectivity
`k=(n-1)/6`, but the restricted scheme requires at least

\[
        2k^2=(n-1)^2/18                                      \tag{6}
\]

singletons. This remains true with the entire `2k`-edge-connected clique
available as reservoir and with no restriction on connector path lengths.
If `t=k^2`, at most a `2/k` fraction of the low edges can be covered by
such separated cycles.

The actual optimum is linear and exact:

\[
 \boxed{\tau(G)=t/2+k.}                                          \tag{7}
\]

Indeed `K_(k,t)` partitions into `t/2` simple cycles when both sides are
even, and `K_(2k+1)` partitions into `k` Hamilton cycles. For the first
partition, write `k=2a`, `t=2b`, label the core vertices `A_0,...,A_(2a-1)`
and the outside vertices `Y_(r,0),Y_(r,1)` for `r in Z/bZ`. For every
`j in Z/bZ` take the cycle

\[
 A_{2i},\ Y_{j+i,0},\ A_{2i+1},\ Y_{j+i,1}
 \quad(i=0,\ldots,a-1),
\]

with indices on `Y` modulo `b` and on `A` modulo `k`, and close at `A_0`.
Since `a<=b`, each
cycle is simple; for fixed `Y_(r,s)`, its appearances as `j` varies pair
its neighbors as `(A_(2i),A_(2i+1))` for `s=0` and
`(A_(2i+1),A_(2i+2))` for `s=1`, covering every incident edge once.
Conversely, each `x in A` has degree `t+2k`, and a piece uses at most two
edges at `x`.
For `t=4k`, this is exactly `(n-1)/2` cycles. Its low cycles pass directly
from one outside vertex to another through `A`, using two low edges at that
core vertex. The quadratic bound (6) is therefore a barrier to the
**reservoir-separated rule**, not a lower bound for the original problem.

### A second obstruction: bounded visits to a contracted component

Contract the `2k`-strong component `X` to one quotient vertex, retaining
labelled low edges and deleting loops. The quotient is a star of
parallel-edge bundles. Any
original simple cycle using low edges projects to a closed walk through the
contracted vertex `b` times, where `2b` is the number of low edges in the
cycle. The cycle can visit distinct original vertices of `X` even though
the quotient repeats the same contracted vertex. In particular, the
`t/2` low cycles in the optimal partition above have `b=k`.

Fix `B>=1` and restrict each cycle used to `b<=B`. This is considerably
more permissive than demanding that the projected walk be a simple quotient
cycle or digon (`B=1`), and places **no** restriction on which core edges
are used or on vertex intersections between different cycles' core paths.
Each permitted
cycle covers at most `2B` of the `kt` low edges, and each singleton at most
one. Thus even an overlapping cover subject to this restriction needs at
least

\[
   {kt\over2B}={2k^2\over B}={(n-1)^2\over18B}
   \qquad(t=4k).                                                 \tag{7a}
\]

For every fixed `B`, this is quadratic on a linearly vertex-connected graph
whose unrestricted optimum is `(n-1)/2`. Consequently a proof cannot in
general handle each cycle as a lift of an ordinary quotient cycle, or even
as a walk visiting each strong child a bounded number of times. Repeated
quotient visits have to be lifted through distinct original vertices and
across levels in a globally compatible way. This, too, is a restriction on a
method, not a lower bound on unrestricted `tau(G)`.

## 4. A single-parent `r_j+Delta_j` lemma is false, even in 4-connected graphs

One might hope that the new degree bound plus `sum r_j=n-c` allows the
following isolated-level lemma: cover all level-`j` edges of one parent
using `O(r_j+Delta_j)` cycles and edges, freely borrowing all stronger
edges. This is false even if cycles may overlap and use **any** graph edges.

Let `k=2^j>=4` and `t>=2`. Take a common set `S` of four vertices. For
`i=1,...,t`, let `A_i` and `B_i` be cliques of order `2k+1`; the `A_i`
meet exactly in `S`, the `B_i` are pairwise disjoint, and there are no
other identifications. Choose four distinct anchors
`a_(i,1),...,a_(i,4) in A_i\S` and `k` distinct vertices of `B_i`. Join
`a_(i,1)` to `k-3` of those vertices and each remaining anchor to one of
the last three vertices. There are no other edges. The order is

\[
                    n=4+t(4k-2).                                 \tag{8}
\]

The graph is 4-vertex-connected: after at most three deletions, some vertex
of `S` remains and a matching of four cross edges ensures every surviving
`B_i` still connects to `A_i`. Deleting `S` disconnects the `t` lobes.
The union of the `A_i` is `2k`-edge-connected, as is every `B_i`. Joining
all `k` cross edges makes the whole graph `k`-edge-connected; the cut of
`B_i` shows each cross edge has strength exactly `k`. Every clique edge
has strength exactly `2k`: the clique gives the lower bound, while deleting
first the vertices of each `B_i` not incident to cross edges, then its
remaining vertices, then `A_i\S`, then `S` gives a `2k`-degeneracy order.
No `(2k+1)`-connected witness exists.

Hence `Pi_k` has one parent, `Pi_(2k)` has the `A`-core and the `t`
`B_i`'s, and

\[
 r_j=t,\qquad \Delta(L_j)=k-3.                                   \tag{9}
\]

Let `W_i=(A_i\S) union B_i`. No edge joins distinct `W_i`. A simple cycle
can meet at most four distinct `W_i`: if it meets two or more, each run
outside `S` consumes a distinct vertex of `S`. At `a_(i,1)` it covers at
most two of the `k-3` heavy cross edges. Thus a cycle covers at most eight
heavy edges in total, and a singleton covers at most one. **Even an
arbitrarily overlapping cover** of this level needs at least

\[
                  {t(k-3)\over 8}                                \tag{10}
\]

pieces. Taking `t=k` makes the ratio of (10) to `r_j+Delta(L_j)=2k-3`
unbounded. The sum of maxima at the *higher* level is
`3+t(4k-3)`, so the global budget of Theorem 1 can pay on this example;
what fails is charging its lower level in isolation.

Again this is not an Erdős 184 obstruction. The graph has an explicit
`<5n`-piece partition: make the `tk` cross edges singletons, partition every
`B_i` clique into `k` Hamilton cycles, and do likewise for the `A_i` except
that `E(K_S)` is retained only in `A_1`. In each other `A_i`, at most six
Hamilton cycles touch `E(K_S)`; replace their remaining edges by
singletons. This costs at most `(15t-12)k+6(t-1)<5n` pieces.

## 5. One safe lifting theorem, and its limitation

For a simple `p`-vertex graph `H`, let `H[2K_1]` replace each vertex by two
nonadjacent clones and each edge by all four clone-to-clone edges.

**Theorem 3 (exact two-clone lifting).** `H[2K_1]` has an edge partition
into at most `p` simple cycles.

**Proof.** Lovász's theorem partitions `H` into at most `p/2` paths and
cycles. Each blown-up base path or cycle can be partitioned into at most
**two** simple cycles, and distinct base pieces have disjoint lifted edge
sets. An edge lifts to one 4-cycle. For a path with bags
`0,1,...,L`, `L>=2`, write `i_b` for clone `b` of vertex `i`. The first
cycle is

\[
 0_0,1_0,\ldots,(L-1)_0,L_0,(L-1)_1,\ldots,1_1,0_0.
\]

The second uses `0_1,L_1`, and at internal bag `i` uses clone
`(i-1) mod 2` on its forward path and the other clone on its return. The
first cycle uses the identity matching on every internal interface and the
second uses its complement; the endpoint interfaces are also partitioned.

For a base cycle of length `L>=3`, one Hamilton cycle of its blow-up is

\[
 0_0,1_0,0_1,(L-1)_0,(L-2)_0,\ldots,2_0,
 1_1,2_1,\ldots,(L-1)_1,0_0.
\]

The unused graph is a single Hamilton cycle: its two edges between bags
`0,1` meet at `1_1`, its two edges between `1,2` meet at `1_0`, and every
other interface is a perfect matching. This covers even and odd base
cycles. The total is at most `p` cycles. ∎

This is a valid actual-graph lift, but not a lift of arbitrary quotient
cycles: it relies on a complete `K_(2,2)` for **each simple base edge**.
A labelled parallel quotient edge, a missing clone edge, or intersecting
reservoir paths cannot be handled by invoking Theorem 3.

A concrete consequence is the following matrix-variation certificate. Pair
vertices in an order, leaving at most one unpaired, and set

\[
 T=\sum_{\{u,v\}\text{ a pair}} |N_G(u)\triangle N_G(v)|.
\]

Delete the unpaired vertex's incident edges, each within-pair edge, and
all present edges of each nonconstant `2 x 2` off-diagonal pair block.
The graph left is exactly a two-clone blow-up. A mixed block has at most
three edges and at least two row/column discrepancies in `T`; an internal
pair edge contributes two discrepancies. Thus, if `d_*` is the unpaired
vertex degree (zero if none),

\[
 \tau(G)\le \lfloor n/2\rfloor+\tfrac32 T+d_*.                  \tag{11}
\]

In particular, if an ordering makes every open neighborhood a union of at
most `p` intervals, then `T<=2pn` and `tau(G)<=(3p+3/2)n`. This is a
restricted-class theorem, not an assumption about arbitrary graphs.

It also cannot replace the dyadic global switch of the earlier note. In its
full star example, `N=2^h`, `n=2N-4`, the outside neighborhoods are all
aligned dyadic blocks of sizes `2,...,2^(h-2)`, one outside vertex per
block. For two distinct outside vertices their neighborhood symmetric
difference is at least one third of the sum of their degrees, because the
blocks are disjoint or one has at least twice the size of the other. A
core/outside pair has symmetric difference at least one third of the outside
degree, since core degree is at least `N-1` and outside degree at most
`N/4`. Therefore **every** pairing has

\[
 T\ge {1\over3}\sum_{y\text{ outside}}d(y)
   ={N(h-2)\over3}=\Theta(n\log n).                            \tag{12}
\]

One edge insertion or deletion changes `T` by at most two, so turning this
graph into any two-clone graph on the same vertex set requires
`Omega(n log n)` edits. Nevertheless the earlier note constructs a linear
partition using switches across levels. Thus near-twin regularization is a
useful safe special case, not a universal global-reservoir theorem.

## 6. Verification and the remaining gap

The final checks were run with

```text
python3 Submission/StrengthGlobal184Verify.py --exhaustive9
python3 Submission/StrengthForestCharge184Verify.py
python3 Submission/StrengthBalancedPath184Verify.py
python3 Submission/StrengthFractional184Verify.py --max-n 9 --workers 20
python3 -m py_compile Submission/Strength*184Verify.py
sha256sum Submission/Spec.lean
```

They use NetworkX, python-igraph, SciPy, SymPy, and the nauty executable
`geng`. These are finite checks of the paper arguments, **not** Lean proofs
or substitutes for the infinite proofs.

* The global verifier independently compares recursive min-cut strengths
  with brute induced witnesses for all 1,253 atlas graphs on at most seven
  vertices, including 12,342 edge instances. It checks the per-vertex
  rational charge, two-sided local mass, (2t4), local tails for `q=1,2,3`,
  integer degree moments `1<=p<=4`, and explicit level-parent 2-matchings.
  It constructs rational hierarchy-tree marginals for all those graphs,
  checking 2,118 integer-level and 1,842 dyadic active parents, as well as
  labelled parallel quotients and sharp cliques. It checks 1,580 random
  abstract refining hierarchies, then the degree budget for every one of
  12,346 unlabeled 8-vertex and 274,668 unlabeled 9-vertex graphs.
* It checks the anchored sharp-heavy inequalities for 11,266 nonbridge
  edges and 12,604 edge instances in 1,291 strong components; exact
  fractional lifts in 254 subcubic atlas graphs and 620 connected cubic
  graphs through 14 vertices; the complete-graph greedy trap; the theta
  support construction; and 300 fixed spanning trees of odd cliques through
  31 vertices. It checks biclique partitions for even `2<=k<=14` and
  `k<=t<=k+20`. For the reservoir family, actual optimal partitions and
  counts are checked for `k=4,8,16,32`, while strengths, hierarchy ranks,
  and vertex connectivity are independently computed only for `k<=16`.
  The 4-connected obstruction is checked for `k=4,8,16` and `t=2,3,4`,
  including actual `<5n` partitions. Clone path/cycle lifts through length
  100, all 209 atlas base graphs on at most six vertices, and dyadic twin
  discrepancy for `h=4,5,6,7` are also checked.
* The forest-charge verifier checks 4,896 exact rational mixtures of
  hierarchy-respecting forests on 202 nonempty atlas graphs through six
  vertices and four labelled multigraphs. It checks 9,596 group constraints,
  including 5,154 multiunit quotas, and 5,468 nested pairs; the same
  rational marginal vector is verified after imposing each family.
  It checks the dense-cell support charge and actual finite partitions on
  all 1,253 atlas graphs and checks the dyadic residue after choosing one
  or two local hubs. For primes `3,5,7,11,13,17,23,31`, it checks both
  explicit prime-family partitions, their degree-optimality, the group
  charge counts, and the hitting-bound arithmetic. Strengths in the larger
  prime family are independently computed through `p=17`; in its dense
  one-scale subfamily they are computed through `p=31`, and vertex
  connectivity is independently computed through `p=13`.
* The balanced-path verifier checks the exact disjoint-edge matching
  formula on 51,766 labelled multisets, all 4,777 radius-two arm types,
  rational balanced path certificates on 188 connected regular graphs,
  high-girth and edge-transitive examples, and the unrestricted partitions
  for the intrinsic heavy obstruction at `r=3,5,7,9,11`. It checks the new
  fractional certificate at `r=5,7,9,11,13,21` using elementary automorphism
  generators and exact type loads, and verifies all nine general type-load
  identities symbolically. The `r=3` three-singleton certificate is checked
  directly. These finite instances support, but do not replace, the
  all-odd-`r` orbit proof.
* The fractional verifier enumerates every simple sharp-heavy cycle in
  every biconnected unlabeled graph on at most nine vertices. A numerical LP
  only suggests coefficients: each accepted support, edge equality, and
  sharp-heavy inequality is reconstructed and checked over the rationals.
  All 201,727 graphs pass, including 194,066 of order nine; the maximum
  reconstructed denominator is 59,606,598 and support size 35. Block
  decomposition extends this **finite** check to all simple graphs of
  order at most nine, with singleton bridges. It does not prove the
  universal fractional statement.

What remains is the requested universal global clearing/decomposition
statement. The dense-cell theorem clears a genuine subfamily across all
levels, but the dyadic stars show that fixed hub deletion plus such cells
cannot clear arbitrary sparse levels. Section 4 rules out charging one
parent only to its own `r_j` and maximum level-degree; Section 3 rules out
forcing every low-edge incidence to consume a stronger reservoir; and the
quadratic all-heavy hitting example rules out a fixed small transversal of
all candidate lifts. The laminar forest coupling applies only after an
appropriate compatible family is known. No theorem here finds a globally
compatible selection of cycles and reservoir uses, and neither a proof nor
a disproof of the original conjecture has been obtained.

`Submission/Spec.lean` has SHA-256
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`,
unchanged from before this work; neither `sorry` has been filled.
