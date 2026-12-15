# Simultaneous heavy cycles: split cells, a rounding gap, and random-support barriers

## Status and results

All graphs in this note are finite and simple, all cycles are **simple**, and
`D_v` always means the degree in the **original** graph. In particular, no
cycle is declared heavy using degrees recomputed after deletions. No result
here proves or disproves the Erdős–Gallai cycle/edge partition conjecture. I do
**not** prove that a fixed positive threshold gives `O(n)` fractional deficit
for all even graphs, nor do I prove a universal `O(n)`-additive integral
rounding theorem. I have no superlinear unrestricted counterexample.
`Submission/Spec.lean` is unchanged. The arguments are mathematical proofs,
not Lean formalizations; no claim of literature novelty is intended.

The new results, with their scopes separated, are:

1. **A universal average statement, not the requested per-cycle statement.**
   Every graph whose nonisolated vertices have degree at least 2 has a
   fractional cycle/edge partition with edge deficit at most `n-cc(G)` and
   cycle-coefficient-weighted *average* original mass greater than `1/2`.
   This follows from Pyber's cover theorem and the **signed** LP dual. An
   explicit partition of an even complete graph has this property and at most
   `n-1` cycles, yet throwing away its light cycles leaves a maximal heavy
   packing with `Theta(n^2)` uncovered edges. A different partition of the
   same graph covers every edge by heavy cycles. Thus this average theorem
   does not itself provide a universal heavy fractional packing.
2. **A new exact fractional split-cell theorem.** Every complete split graph
   `K_a join I_b`, with `a>=2,b>=1`, has an exact fractional cycle partition
   into locally `1/2`-heavy cycles. Their harmonic mean degree is at most
   three times their minimum local degree, even when the degree ratio is
   unbounded. A transfer lemma for edge-disjoint, possibly overlapping cells
   gives original-`c`-heavy deficit at most
   `|E_0|+3I/(1-2c)`, where `I=sum_v(D_v-max_i d_i(v))`. Hence, for example,
   arbitrary block trees with split nonbridge blocks have `O(n)` fractional
   heavy deficit for every fixed `c<1/2`. This is a restricted-class theorem,
   not a universal one.
3. **An actual whole integral packing for an overlapping class.** If each
   split cell `K_a join I_b` has at most `q` independent-side vertices
   incident to edges outside that cell, and
   `a>=2(q+1), b>=(a-1)^2`, then all cell edges have an exact
   original-`1/2`-heavy fractional partition, and there is an
   original-`1/2`-heavy **edge-disjoint** cycle packing leaving at most
   `6n+|E_0|` edges. There is no restriction on the external degree of the
   clique-side vertices, or on the number of cells meeting at a vertex. An
   explicit even, 2-connected, non-edge-transitive family with
   `m=Theta(n^(4/3))` has fractional deficit 0 and an explicit integral
   packing with `O(n)` residual. A complementary integral theorem handles
   balanced split cells with `I+|E_0|=O(n)` and every `c<1/3`, including
   2-connected, even examples with `Theta(n^2)` edges.
4. **Unrestricted rounding has an unavoidable linear additive loss.** For
   every fixed `0<c<=5/16`, there are connected, dense, even graphs with
   `p_c=0` but optimal integral heavy deficit exactly `3k=Theta_c(n)`.
   Every edge is supported, the fractional residual is zero, and cycles not
   in the displayed fractional support are allowed in the integral optimum.
   The obstruction uses a cubic graph without a perfect matching. It rules
   out multiplicative-only and `o(n)`-additive rounding even after arbitrary
   global switching, but it is compatible with `O(n)`-additive rounding.
5. **Very small pairwise codegrees do not justify a growing-uniformity
   nibble.** For odd `n`, there is a support of `T=n^9` distinct Hamilton
   cycles of `K_n` with an exact fractional edge partition, all coefficients
   `Theta(n^-8)`, and maximum weighted pair codegree `(2+o(1))/n`,
   asymptotically the smallest possible for such a partition. Nevertheless
   *any integral selection from this support* covers only `O(n log n)` of
   the `Theta(n^2)` edges. The proof is probabilistic but rigorous; a
   lexicographically first good tuple is a deterministic, albeit inefficient,
   specification. The whole graph has a full Hamilton decomposition after
   changing support. Moreover any nondegenerate random Hamilton-cycle law
   necessarily has a positively correlated pair of disjoint edge indicators;
   full pairwise negative correlation cannot be assumed.
6. **A first-collision walk is too short.** The ordinary nonbacktracking walk
   on even `K_n`, stopped at its first repeated vertex, produces an exact
   fractional partition after symmetric scaling, but retains only an
   exponentially small edge fraction when thresholded at any fixed `c>0`.
   This is not a criticism of the different self-avoiding path in
   `/corpus/src/1911.07778/`, which deliberately waits much longer.

The split and walk constructions, the linear-gap witness, and finite exact
instances of the random covariance correction are checked by
`RandomCycle184ResearchVerify.py`. The infinite claims are proved below; a
finite computation is not substituted for their proofs. The cubic cone in
§4 adapts a matching obstruction in `StrengthGlobal184Research.md`, but pads
all its core degrees to make its threshold an **original-degree** threshold
for every fixed `c<=5/16`. The earlier `HeavyDual184Research.md` and
`HeavySwitch184Research.md` should be consulted for the signed-credit and
unsupported-edge obstructions already known there.

## 1. LP signs and what a universal average can and cannot do

Put `n=|V(G)|`, let `cc(G)` include isolated vertices, and let
`r(G)=n-cc(G)`. Let `n_+` be the number of nonisolated vertices and `cc_+`
the number of nontrivial components. For a simple cycle `C`, define

\[
 W_G(C)=\sum_{v\in C}D_v^{-1},\qquad
 a_{uv}=\tfrac12(D_u^{-1}+D_v^{-1}).
\]

Then `a(C)=W_G(C)` and `sum_e a_e=n_+/2`. A `c`-heavy cycle has
`W_G(C)>=c`. Define the fractional and integral edge deficits by

\[
 p_c(G)=\min\left\{\sum_e z_e:\quad
   \sum_{C\ni e}x_C+z_e=1,\quad x_C,z_e\ge0,\quad
   W_G(C)\ge c\text{ whenever }x_C>0\right\},
\]

and let `p_c^int(G)` minimize the number of uncovered edges over edge-disjoint
`c`-heavy simple cycles. Finite LP duality gives

\[
 \boxed{\quad p_c(G)=\max\left\{\sum_e y_e:\quad
 y_e\le1,\quad \sum_{e\in C}y_e\le0\ (C\text{ $c$-heavy})\right\}.\quad}
 \tag{1}
\]

There is **no lower bound** on `y_e`: negative credits are allowed. Imposing
`y_e>=0` would change the LP and only see individually unsupported edges.
For any feasible packing,

\[
 c\sum_C x_C\le\sum_C x_C W_G(C)
 =\sum_e a_e(1-z_e)\le n_+/2.                              \tag{2}
\]

Thus a universal integral theorem with `p_c^int(G)=O(n)` for even graphs
would give a linear cycle/edge partition: the selected cycles number `O(n)`
and the residual edges can be made singleton pieces. Removing at most
`r(G)` forest edges first makes an arbitrary graph even, so such a theorem
would suffice for Erdős–Gallai. We do not establish its hypothesis.

### 1.1. A universal fractional partition with average mass above `1/2`

**Theorem 1.** If every nonisolated vertex has degree at least 2, there are
nonnegative weights on all simple cycles and singleton edges such that

\[
 \sum_{C\ni e}x_C+z_e=1,\qquad
 X+Z:=\sum_Cx_C+\sum_ez_e\le r(G),                          \tag{3}
\]

and, for every nonempty such graph,

\[
 \sum_Cx_C\bigl(W_G(C)-\tfrac12\bigr)\ge cc_+/2>0.          \tag{4}
\]

In particular `Z<=r(G)` and `sum_C x_C>0`; the cycle-coefficient-weighted
average of `W_G(C)` is strictly above `1/2`. This applies to every even graph.
It does **not** say that the support cycles individually have mass `>=1/2`.

**Proof.** We use Pyber's cycle/singleton **cover** theorem: a graph on `v`
vertices has an edge cover by at most `v-1` cycles and singleton edges. It is
stated, for example, in Conlon–Fox–Sudakov, *Cycle packing*, arXiv:1310.0632,
and is not an assumed edge-disjoint decomposition.

For the ordinary fractional piece-count partition LP, the signed dual has
`y_e<=1` and `y(C)<=1` for every simple cycle. Apply Pyber componentwise to
the subgraph of edges with `y_e>0`. Every covering piece has value at most 1,
and the positivity means that summing over an overlapping cover only
increases the sum of positive edge values. Therefore every dual objective is
at most `r(G_+)<=r(G)`. LP duality gives (3). This use of positivity on the
*selected subgraph* does not impose a false nonnegativity constraint on the
dual.

Since every nonzero degree is at least 2, `a_e<=1/2`. Hence

\[
 \begin{aligned}
 \sum_Cx_C(W_G(C)-\tfrac12)
 &=\tfrac{n_+}{2}-\sum_e a_ez_e-\tfrac X2\\
 &\ge\tfrac{n_+-X-Z}{2}
 \ge\tfrac{n_+-r(G)}2=\tfrac{cc_+}2.
 \end{aligned}
\]

The right side is positive for a nonempty graph, so `X>0`. ∎

### 1.2. Exact complete-graph trap for thresholding an average solution

Fix `0<c<=1/4`. Take arbitrarily large odd `n`, choose odd `a` with
`a/(n-1) -> 3c/4`, and put `b=n-a` (even). Write the vertex set of the even
graph `K_n` as `S union B`, with `|S|=a`, `|B|=b`, and fix `s_0 in S`.
For large `n`, `2(a-1)>=c(n-1)`, `b+1>=c(n-1)`, and `a-1<=b`.
Partition **all** edges into the following edge-disjoint cycles:

* a Walecki Hamilton decomposition of `K_S` into `(a-1)/2` cycles;
* a Walecki Hamilton decomposition of `K_{B union {s_0}}` into `b/2` cycles;
* a decomposition of `K_{S\{s_0},B}` into `b/2` cycles of length `2(a-1)`.

The last decomposition is the explicit bipartite factorization proved in
§3.2. The total number of cycles is `b+(a-1)/2=n-(a+1)/2<=n-1`, and the
sum of their original masses is exactly `n/2`. Each `K_S` cycle is light,
while every other displayed cycle is `c`-heavy. If the light cycles are
removed, the exact residual is `K_S`, of size `binom(a,2)=Theta_c(n^2)`.
Since no cycle in this residual can be heavy, the retained heavy packing is
maximal. On the other hand, the Walecki Hamilton decomposition of the whole
`K_n` is an original-`c`-heavy full edge partition. Thus neither the average
in (4), nor an `O(n)` cycle count, makes an arbitrary solution safe to
threshold or a maximal packing good.

## 2. Exact split-cell LP and harmonic overlap transfer

Write `F=K_a join I_b` for a clique of size `a`, an independent set of size
`b`, and all `ab` cross edges. For a cycle in a subgraph `F` without isolated
cycle vertices, write

\[
 W_F(C)=\sum_{v\in C}1/d_F(v),\qquad h_F(C)=|C|/W_F(C).
\]

### 2.1. Exact local fractional partition

**Theorem 2.** For every `a>=2,b>=1`, `F=K_a join I_b` has an exact
fractional partition of every edge into cycles satisfying

\[
 W_F(C)\ge\tfrac12,\qquad h_F(C)\le3\min_{v\in C}d_F(v).    \tag{5}
\]

The same conclusion holds for a clique `K_a`, `a>=3`, with harmonic factor
1. The factor 3 in (5), for this kind of exact partition, is asymptotically
best possible over split graphs.

**Proof.** The local degrees on the two sides are `a+b-1` and `a`. For
`1<=j<=min(a,b)`, let `Q_j` be a cyclic ordering of all `a` clique vertices
with `j` distinct independent vertices inserted into distinct gaps. It is an
actual simple cycle, with `a-j` clique edges, `2j` cross edges, and

\[
 W_F(Q_j)=\frac{a}{a+b-1}+\frac ja.                         \tag{6}
\]

For `a=2`, the two gaps of the cyclic ordering are distinguished; inserting
at least one independent vertex gives a triangle or a 4-cycle, not a
2-cycle. Average each representative uniformly over `S_a x S_b`; the total
coefficient of an orbit is the sum of the coefficients of its cycle images.
Symmetry makes the loads equal within each of the two edge types.

* If `b<a`, give the `Q_b` orbit total coefficient `a/2`. It fills every
  cross edge and the fraction `(a-b)/(a-1)` of every clique edge. Fill the
  remaining clique load with the orbit of a clique Hamilton cycle, of total
  coefficient `(b-1)/2`. If `b=1` this coefficient is zero, so it is not
  necessary to define a 2-vertex clique cycle.
* If `b>=a`, set
  \[
    j=\begin{cases}
       a/2,&a\text{ even},\\
       (a+1)/2,&a\text{ odd and }b\ge a+1,\\
       (a-1)/2,&a=b\text{ odd}.
      \end{cases}
  \]
  Then `1<=j<a` and
  `rho=(a-1)j/[b(a-j)]<=1`. Give the `Q_j` orbit total coefficient
  `binom(a,2)/(a-j)`, filling all clique edges and fraction `rho` of the
  cross edges. Give the alternating `Q_a` orbit total coefficient
  `b(1-rho)/2`, filling the remaining cross load.
* For `b=0,a>=3`, use a clique Hamilton orbit with total coefficient
  `(a-1)/2`.

In every case the loads are exactly 1. Equation (6) gives the `1/2` mass
bound. It also gives (5): if `b<=a`, then
`W_F(Q_j)>=1/2+j/a`, so `|Q_j|=a+j<=3a W_F(Q_j)`; if `b>a`, all selected
`j` satisfy `j>=a/2`, so `W_F(Q_j)>=j/a` and
`a+j<=3j<=3a W_F(Q_j)`. The minimum local degree of a mixed cycle is `a`.
A clique-only support cycle has equal degrees on all its vertices and
harmonic ratio 1.

For sharpness, in `K_2 join I_b` every cycle using the clique edge is a
triangle. Its local mass is `1/2+2/(b+1)` and its minimum degree is 2, so
`h_F(C)/2 -> 3`. Any exact partition must use such a triangle. ∎

### 2.2. A general harmonic transfer inequality

Partition `E(G)` into edge-disjoint cyclic cells `F_i` and optional exceptional
singleton edges `E_0`. Cells may meet arbitrarily at vertices. Treat each
exceptional edge as a singleton cell when defining

\[
 d_i(v)=d_{F_i}(v),\qquad
 I=\sum_{v:D_v>0}\left(D_v-\max_i d_i(v)\right).             \tag{7}
\]

**Theorem 3.** Suppose each cyclic cell has a fractional packing with total
local edge deficit `R_i`, supported on cycles with `W_{F_i}(C)>=s` and
`h_{F_i}(C)<=K d_i(v)` for every `v in C`. For `0<c<s`, retaining only
cycles with original `W_G(C)>=c` gives

\[
 \boxed{\quad p_c(G)\le |E_0|+\sum_i R_i+\frac{K I}{1-c/s}.\quad} \tag{8}
\]

If the local packings are integral, the retained cycles are edge-disjoint,
so the same bound holds for `p_c^int(G)`. The residual is the sum of the
local residual vectors, the exceptional singleton indicators, and a
nonnegative combination of discarded simple-cycle vectors. In particular,
when every `R_i=0`, the nonexceptional residual lies in the cycle cone.

**Proof.** Put `p_{iv}=1-d_i(v)/D_v` and `lambda=1-c/s`. If a cell cycle is
discarded, then

\[
 \sum_{v\in C}\frac{p_{iv}}{d_i(v)}
 =W_{F_i}(C)-W_G(C)>\lambda W_{F_i}(C).
\]

The harmonic hypothesis says `1/d_i(v)<=K W_{F_i}(C)/|C|`. Therefore
`|C|<(K/lambda) sum_{v in C}p_{iv}`. If `x_C` is a local packing, then
`sum_{C contains v}x_C<=d_i(v)/2`, since every cycle has degree 2 at a used
vertex and every incident edge has load at most 1. In addition to the
original local deficits `sum_i R_i`, the total discarded edge weight is at
most

\[
 \frac{K}{2\lambda}\sum_v\sum_i d_i(v)p_{iv}.
\]

Let `M_v=max_i d_i(v)`. Since `sum_i d_i(v)=D_v`,

\[
 \sum_i d_i(v)p_{iv}
 =D_v-\frac{\sum_i d_i(v)^2}{D_v}
 \le D_v-\frac{M_v^2}{D_v}\le2(D_v-M_v).
\]

This proves (8); adding singleton cells to the last sum can only weaken the
estimate. The stated residual description follows by adding the local
residuals, discarded cycle vectors, and the indicator vector of `E_0`. ∎

For split cyclic cells, Theorem 2 has `s=1/2,K=3`, hence

\[
 p_c(G)\le |E_0|+\frac{3I}{1-2c}\qquad(0<c<1/2).           \tag{9}
\]

As a concrete global corollary, suppose every nonbridge block of `G` is a
complete split graph (cliques allowed). Use those blocks as cells and put
bridges in `E_0`. Root each block–vertex incidence tree at a vertex. For
nonroot `v`, compare the maximum local degree with its degree in the parent
block. Then `I` is at most the sum, over blocks, of the degree at the parent
vertex. This is at most `sum_B(|V(B)|-1)=r(G)`; the same inequality includes
bridge blocks. There are at most `r(G)` bridges. Thus (9) is `O_c(n)` for
this entire block class. If `G` is even, it has no bridges and the first
`r(G)` term disappears. The result also applies to overlapping split cells
whenever their quantity `I` is `O(n)`; arbitrary edge-disjoint cells need not
have this property.

## 3. A simultaneous integral packing with highly overlapping split cells

### 3.1. Statement

Let `E(G)` be the disjoint union of exceptional edges `E_0` and split cells
`F_i=K_{a_i} join I_{b_i}`, where `a_i>=2,b_i>=1`. For cell `i`, let `q_i`
be the number of vertices on its independent side that are incident to *any*
edge of `G` outside `F_i`. All other independent-side vertices are called
private. Assume, independently in every cell,

\[
 a_i\ge2(q_i+1),\qquad b_i\ge(a_i-1)^2.                     \tag{10}
\]

**Theorem 4.** Under (10), the cell edges have an exact fractional partition
into original-`1/2`-heavy cycles. There is also a whole edge-disjoint
original-`1/2`-heavy cycle packing in `G` with at most `6n+|E_0|` uncovered
edges.

The theorem allows arbitrary overlap through clique-side vertices and does
not assume `I=O(n)`. For fixed `|E_0|=O(n)` it gives a genuine linear
cycle/edge partition for this graph class, not just local fractional
solutions or a support-only selection.

### 3.2. Proof, including the explicit bipartite factorization

First consider one cell and suppress its index. Average `Q_{a-1}` over its
split automorphism group with total coefficient `binom(a,2)`. Each such cycle
has one clique edge, so it fills the clique edges. Its cross-edge load is
`(a-1)^2/b`. Fill the remaining cross load with the `Q_a` orbit, of total
coefficient `[b-(a-1)^2]/2`. If `a=2,b=1`, this last coefficient is zero
and `Q_a` need not exist. Otherwise `b>=a` whenever it is needed. Every
`Q_{a-1}` contains at least `a-1-q>=a/2` private independent vertices, each
of original degree exactly `a`; every `Q_a` has at least as many. Thus every
support cycle has original mass at least `1/2`. Edge-disjoint cells can be
combined without capacity conflicts, proving the exact fractional claim.

For the integral claim use the following explicit fact. If `p,q` are even,
`2<=p<=q`, `A=(A_0,...,A_{p-1})` and `B=(B_0,...,B_{q-1})`, then

\[
 C_t=(A_0,B_{2t},A_1,B_{2t+1},\ldots,A_{p-1},B_{2t+p-1}),
 \quad 0\le t<q/2,                                        \tag{11}
\]

with `B` indices modulo `q`, are simple `2p`-cycles and partition the
edges of `K_{p,q}`. For a fixed `A_i`, its two `B` neighbors in the cycles
run through the two parity classes of the `q` indices. For `i=0`, the
predecessor uses `2t+p-1`, which has the required odd parity because `p` is
even. Each `B` occurs at most once within a cycle because `p<=q`.

Round `a,b` down to even `a',b'`; discard all clique edges and all cross
edges incident with a deleted parity vertex. Except for `(a,b)=(2,1)`,
condition (10) implies `b'>=a'>=2`, so apply (11). The exceptional cell is
a triangle and we simply leave its three edges. Each constructed cycle
contains `a'` independent-side vertices, at least `a'-q>=a/2` of them
private. Hence its original mass is at least `1/2`.

For a nonexceptional cell the number of discarded edges is at most

\[
 \binom a2+\mathbf 1_{a\text{ odd}}b+
             \mathbf 1_{b\text{ odd}}a\le3b.              \tag{12}
\]

Indeed `binom(a,2)<=b` by `b>=(a-1)^2`, and `b>=a` except for `(2,1)`;
that exception also leaves exactly `3=3b` edges. From (10),
`2q<=a-2<=b`, so at least `b/2` independent-side vertices of each cell are
private. Private sets of different cells are disjoint: membership in a
second nonempty cell would supply an outside edge. Thus `sum_i b_i<=2n`.
Summing (12) and adding `E_0` proves the integral bound. ∎

### 3.3. An even, 2-connected overlapping example

For every even `a>=6`, take `a` split cells, each with clique side of size
`a` and independent side of size `b=a^2+1`. The clique sides are disjoint;
all independent sides share exactly the two vertices `x,y`, and their other
vertices are private. The cells are edge-disjoint and `q=2` in each. The
resulting graph is even and 2-connected, with

\[
 n=a^3+a^2-a+2,\qquad
 m=a^4+\frac{a^3+a^2}{2}.
\]

Clique-side degrees are `a^2+a`, the degrees of `x,y` are `a^2`, and all
other degrees are `a`. Theorem 4 gives zero fractional deficit at threshold
`1/2`. More explicitly, discard each cell's clique edges and the `a` edges
at one private independent vertex, then apply (11) to
`K_{a,a^2}`. This uses `a^3/2` edge-disjoint cycles, covers `a^4` edges,
and leaves exactly `a^2(a+1)/2=O(n)` edges. Each selected cycle has at least
`a-2` private independent vertices, so its mass is at least
`(a-2)/a>=1/2`. Removing any one vertex leaves the other common vertex to
connect the remaining cells, proving 2-connectivity. This is a nonregular,
non-edge-transitive `Theta(n^(4/3))`-edge example; it does not represent all
graphs.

### 3.4. Balanced split cells: a dense whole-packing theorem

There is a complementary whole-packing result when the two split sides have
comparable sizes. Here no independent-side privacy assumption is needed.

**Theorem 5.** Suppose the cyclic cells `F_i` are cliques of size at least
3, or split graphs `K_{a_i} join I_{b_i}` with
`a_i>=2, b_i>=1, a_i/2<=b_i<=2a_i`. Let `I` be as in (7), including any
exceptional singleton edges as cells. For every `0<c<1/3`, there is an
edge-disjoint original-`c`-heavy cycle packing with

\[
 \boxed{\quad p_c^{\rm int}(G)\le |E_0|+\frac32 n+
 \left(\frac34+\frac{2}{1-3c}\right)I.\quad}                 \tag{12a}
\]

Consequently this is `O_c(n)` whenever `I+|E_0|=O(n)`, including arbitrary
block trees whose nonbridge blocks are balanced split graphs or cliques. In
that block case `I<=r(G)` and `|E_0|<=r(G)`; for even graphs `E_0` is empty.
Unlike the sparse-private-side example in §3.3, this class includes dense
even graphs with `Theta(n^2)` edges.

**Proof.** First we need an integral local packing with deficit at most
`3|V(F)|/2`, local mass at least `1/3`, and harmonic ratio at most 2. For a
clique of order `a`, take Hamilton cycles covering all edges except possibly
one perfect matching, leaving at most `a/2` edges. For odd `a` this is the
usual Walecki decomposition. For even `a=2m`, label the vertices by
`infinity` and `Z_{2m-1}`. The one-factors

\[
 M_t=\{\{\infty,t\}\}\cup
     \{\{t+j,t-j\}:1\le j\le m-1\},\quad t\in\mathbb Z_{2m-1},
\]

partition the clique edges. Pair `M_1` with `M_2`, `M_3` with `M_4`, and
so on, leaving `M_0`. Each pair is one Hamilton cycle. Indeed, a component
not containing infinity would be closed under alternating the two factor
reflections, whose composition translates finite labels by 2. This
translation generates the odd cyclic group, so the component would contain
both labels matched to infinity, a contradiction. This also handles `a=2`
by leaving its single edge. In a clique cell the selected Hamilton cycles
have local mass greater than 1 and harmonic ratio 1.

For a balanced split cell, use the same clique-side construction, whose
selected cycles have local mass
`a/(a+b-1)>1/3` and harmonic ratio 1. Round `a,b` down to even `a',b'`.
If `p=min(a',b')>=2`, apply (11) to the two rounded sides, swapping their
roles when necessary. Each such cycle has `p` vertices on each side. For
`a>=3` and `a/2<=b`, one has `p>=a/3`: this follows from
`a'>=a-1`, `b'>=a/2-1` when `a>=6`, and directly for `a=3,4,5`. For
`a=2`, either `p=0` in the triangle `(a,b)=(2,1)`, or `p=2`. Therefore
every selected bipartite cycle has local mass at least `p/a>=1/3` and
harmonic mean at most `2a`, twice the minimum local degree. The clique
residual has at most `a/2` edges and the rounded cross graph misses at most
`1_{a odd} b+1_{b odd} a`; thus the whole local deficit is at most
`3(a+b)/2`. The triangle with `p=0` is included in this bound.

Each cyclic cell has local minimum degree at least 2. If `s_v` cyclic cells
contain `v`, then `D_v-max_i d_i(v)>=2(s_v-1)` whenever `s_v>=1`. Hence

\[
 \sum_i |V(F_i)|\le n+I/2.                                 \tag{12b}
\]

Combining the local deficit bound with Theorem 3, with `s=1/3,K=2`, gives
(12a). Every local packing used here is integral, so the output is a whole
edge-disjoint packing, not a fractional or support-only statement. ∎

A concrete dense even example is `G=K_a join I_{a-1}` for even `a>=4`.
It is 2-connected, has `n=2a-1` and `m=3a(a-1)/2`, and has even degrees
`2a-2` on the clique side and `a` on the independent side. The clique
Hamilton cycles leave a matching of `a/2` edges. Factor
`K_{a,a-2}` using (11), leaving the `a` edges incident to one independent
vertex. Every selected cycle is in fact original-`1/2`-heavy: a clique
Hamilton cycle has mass `a/(2a-2)>1/2`, and each bipartite cycle contains
`a-2>=a/2` independent vertices of degree `a`. Thus an explicit simultaneous
packing leaves exactly `3a/2=O(n)` edges, while Theorem 2 gives exact
fractional coverage at the same threshold. The theorem asserts only the
restricted cell class, not arbitrary dense graphs.

## 4. Zero fractional deficit but a linear unrestricted integral gap

### 4.1. Cubic core and original-degree padding

Let `H` have vertices `0,...,15`. For each `i=0,1,2`, take `K_5` on
`5i,...,5i+4` and remove its local edges `01,02,34`; add the bridge from
`5i` to vertex `15`. It is cubic with 24 edges. It has no perfect matching:
each 5-vertex block has odd order and only one outgoing edge, so a perfect
matching would use all three bridges at vertex 15.

Add a hub `h=16` adjacent to all 16 vertices of `H`. The resulting 17-vertex
core has 40 edges, core degrees 4 at the base vertices and 16 at the hub.
Fix `0<c<=5/16` and choose the even integer

\[
 D=\max\!\left\{16,\ 2\bigl(\lfloor2/c\rfloor+1\bigr)\right\},\qquad
 4<cD\le5.                                                 \tag{13}
\]

Indeed, if the second term is used then `4<cD<=4+2c<5`; otherwise
`c>2/7`, so `4<16c<=5`. Equality `cD=5` is allowed because heaviness uses
`>=`. Attach `(D-4)/2` private triangles to each base vertex, and `(D-16)/2`
private triangles to the hub, each meeting the core in only its attachment
vertex. The original degree of each core vertex is then `D`, and a core
cycle is `c`-heavy **exactly** when its length is at least 5. Each padding
triangle has two other vertices of degree 2 before the optional connection
below, so it is heavy.

### 4.2. Exact fractional solution

For every edge `uv` of the cubic graph `H`, take the two neighbors of `u`
other than `v` and the two neighbors of `v` other than `u`, and match these
pairs bijectively, avoiding equal paired vertices. Such a matching always
exists: the only forbidden pairs are equality pairs, at most one per row
and column of a 2-by-2 matrix. The two matches give two simple 3-edge paths
`x-u-v-y`. Across the 24 choices of middle edge there are 48 paths. Each
base edge occurs twice as a middle edge and four times as an outer edge;
each base vertex occurs six times as an endpoint. Close every path through
`h` to obtain a simple 5-cycle, and give each coefficient `1/6`. Every core
edge then has load exactly 1. Give each private triangle coefficient 1.
All of these cycles are original-`c`-heavy by (13).

### 4.3. Integral lower and upper certificates

Suppose heavy cycles partitioned the core. Its 16 hub edges force eight
hub cycles. Each is the hub plus a simple base path of at least three edges,
so those eight paths use at least the 24 base edges; equality holds. Thus all
eight paths have exactly three edges, with no base-only cycle. Every base
vertex is an endpoint of exactly one path (its unique hub edge), and, since
it has degree 3 in `H`, an internal vertex of exactly one path. The middle
edges of the eight paths therefore form a perfect matching of `H`, a
contradiction. Any residual after edge-disjoint core cycles is an even
subgraph of the even core, so a nonempty residual has at least three edges.

The following seven heavy cycles attain residual exactly the triangle with
edges `{10,13},{10,16},{13,16}`:

```text
0 3 1 2 16 4
0 15 5 9 16
1 4 2 3 16
5 8 6 7 16
6 9 7 8 16
10 14 12 11 16 15
11 13 12 16 14
```

### 4.4. Dense connected family and the exact gap

For `k>=1`, take `k` disjoint padded cores and a new `K_{2k+1}`. In each
copy identify one degree-2 padding-triangle vertex attached to base vertex
0 with the *same* distinguished vertex of the clique. The core degrees
remain `D`; the distinguished vertex has degree `4k`, the other clique
vertices degree `2k`, and all degrees in the new connected graph are even.
The clique has a Walecki Hamilton decomposition, and each of those cycles
has original mass `1+1/(4k)>1`. The triangle meeting the clique still has
mass at least `1/2+1/D`, so all padding triangles remain heavy.

Every simple cycle lies in a single core, padding-triangle, or clique block,
since the attachments meet at articulation vertices. Thus no unrestricted
cycle switch can evade the core matching argument. Combining the displayed
fractional solution with the clique Hamilton decomposition gives deficit 0;
combining the seven-cycle core witnesses with all triangles and the clique
cycles leaves precisely three core edges per copy. Counting vertices and
edges gives

\[
 \boxed{\begin{aligned}
 n&=(17D-62)k+1,\\
 m&=2k^2+(51D/2-79)k,\\
 p_c(G)&=0,\qquad p_c^{\rm int}(G)=3k.
 \end{aligned}}                                           \tag{14}
\]

For fixed `c`, these are connected dense graphs with `m=Theta_c(n^2)` and
integral deficit `Theta_c(n)`. All edges are individually heavy-supported,
and the zero residual obeys every parity or cycle-cone inequality. This is
an **unrestricted** integral lower bound, not merely a bad chosen support;
its order is still allowed by the desired `O(n)` additive bound.

## 5. Tiny codegrees and many tiny coefficients still do not round one support

### 5.1. Statement and covariance repair

Let `n` be odd and sufficiently large, `m=binom(n,2)`, and `T=n^9`. There
exist `T` distinct Hamilton cycles of `K_n` and positive coefficients
`x_i=Theta(n^-8)` such that

\[
 \sum_{i:e\in C_i}x_i=1\quad(\text{every }e),\qquad
 \max_{e\ne f}\sum_{i:e,f\in C_i}x_i\le(2+o(1))/n,         \tag{15}
\]

but every pairwise edge-disjoint subfamily has at most `400 log n` members.
Each support cycle has original mass `n/(n-1)>1`. Thus even this exact,
very spread-out and pairwise optimally balanced fractional packing cannot be
rounded using only its own support: it covers only `O(n log n)` edges
integrally. Walecki's decomposition of `K_n` shows that unrestricted new
cycles cover everything.

To prove existence, sample `T` independent uniform Hamilton cycles. Let
`p=2/(n-1)`, and let `z_i=1_{C_i}-p 1` be vectors indexed by edges. They lie
in

\[
 S=\{z:\sum_{e\ni v}z_e=0\text{ for each }v\}.
\]

For distinct edges, the exact single-cycle probabilities are

\[
 \Pr(e\in C)=p,\qquad
 \Pr(e,f\in C)=\begin{cases}
  2/[(n-1)(n-2)],&e,f\text{ adjacent},\\
  4/[(n-1)(n-2)],&e,f\text{ disjoint}.
 \end{cases}                                               \tag{16}
\]

They follow by contracting the prescribed path or two disjoint edges in a
uniform cyclic ordering. For any `z in S`, the sum of coordinates adjacent
to `e` is `-2z_e`, the sum disjoint from `e` is `z_e`, and `sum_e z_e=0`.
It follows from (16) that the population covariance `E[z_i z_i^T]` is
exactly `p I` on `S`.

Let `bar z=T^-1 sum_i z_i` and

\[
 M=T^{-1}\sum_i(z_i-\bar z)(z_i-\bar z)^T.
\]

Hoeffding's inequality and a union bound over `O(n^4)` coordinates and
second-moment entries show that, with probability `1-O(n^4 e^{-n/2})`, every
coordinate of `bar z` and every entry of the empirical uncentered second
moment error has magnitude at most `n^-4`. Thus `||bar z||<=n^-3`, and on
`S` the operator error from `pI` is at most `m n^-4+n^-6<p/2` for large
`n`. Hence `M` is invertible on `S` and `||M^-1||<=2/p`. Define

\[
 w_i=\frac1T\left[1-(z_i-\bar z)^T M^{-1}\bar z\right],
 \qquad x_i=w_i/p.                                          \tag{17}
\]

Here the inverse is on `S`. Since `||z_i||<=sqrt(n)`, every bracket is
`1+O(n^-3/2)>0`, uniformly in `i`. Also `sum_i w_i=1`, and
`sum_i w_i z_i=bar z-M M^-1 bar z=0`. Therefore every edge load in (15) is
exactly 1, not merely approximately 1. The same entrywise concentration and
(16) imply the codegree bound in (15). The samples are distinct with
probability tending to 1 because `T^2/((n-1)!/2)->0`, and (17) gives
`x_i=Theta(n^-8)`.

The codegree bound is asymptotically best possible for **any** exact
fractional Hamilton partition: for each `e`,

\[
 \sum_{f\ne e}\sum_{C\ni e,f}x_C
 =(n-1)\sum_{C\ni e}x_C=n-1,
\]

so some pair has codegree at least `(n-1)/(m-1)=(2+o(1))/n`.

### 5.2. No large edge-disjoint subfamily

Let `F` be the union of `t` edge-disjoint Hamilton cycles, so `F` is
`2t`-regular. A uniformly random Hamilton cycle yields a uniform random
near-perfect matching: delete a uniformly chosen vertex and take the unique
perfect matching of the remaining path. Uniformity follows by vertex
permutation symmetry. A Hamilton cycle avoiding `F` yields such a matching
avoiding `F`.

Expose the uniform matching by repeatedly choosing its next unordered pair
uniformly among pairs of remaining vertices. While at least `3n/4` vertices
remain, their set `R` satisfies

\[
 e_F(R)\ge t(2|R|-n)\ge tn/2,
\]

so the next pair is an `F`-edge with conditional probability at least
`t/n`. For at least `n/16` exposures this bound holds, whence

\[
 \Pr(C\cap F=\varnothing)\le e^{-t/16}.                    \tag{18}
\]

For any fixed `k` sampled Hamilton cycles, sequential conditioning gives
pairwise edge-disjointness probability at most `exp[-k(k-1)/32]`. Taking
`k=ceil(400 log n)` and a union bound over at most `T^k=n^{9k}` choices
shows that the probability of even one such subfamily tends to zero. This
and the covariance event occur simultaneously with probability tending to
one. If a fully deterministic specification is desired, order all Hamilton
cycles lexicographically and choose the lexicographically first `T`-tuple
satisfying the finite moment bounds, distinctness, and this matching bound;
the proof establishes that such a tuple exists for every sufficiently large
odd `n`. This is not an efficient construction claim.

This example specifically rules out a support-only nibble justified merely
by small coefficients and pair codegrees when the hyperedge size grows with
`n`. It does not rule out absorption using **new** cycles or stronger
multiway structural hypotheses.

### 5.3. Why full negative correlation cannot be the missing assumption

Let `X_e` indicate whether edge `e` is in any random Hamilton cycle, with
no symmetry assumption. For any edge `e=uv`, the Hamilton cycle has exactly
two edges at each vertex and exactly `n` edges in total. Consequently

\[
 \sum_{f\sim e}\operatorname{Cov}(X_e,X_f)
 =-2\operatorname{Var}(X_e),\qquad
 \sum_{f\ne e}\operatorname{Cov}(X_e,X_f)
 =-\operatorname{Var}(X_e),
\]

where `f~e` means a distinct edge sharing an endpoint. Subtracting gives

\[
 \boxed{\sum_{f\cap e=\varnothing}\operatorname{Cov}(X_e,X_f)
       =\operatorname{Var}(X_e).}                           \tag{19}
\]

Thus any nondegenerate Hamilton-cycle law has a positively correlated
pair of disjoint edge indicators, and cannot have all edge indicators
pairwise negatively correlated or negatively associated. In the uniform law,
(16) exhibits the positive correlation explicitly. Other kinds of negative
dependence, or a distribution on nonspanning cycles, are not excluded.

## 6. Nonbacktracking first collision: an exact failure on complete graphs

Take odd `n` so `G=K_n` is even. Start at a uniformly random vertex, choose
a uniformly random first neighbor, and then perform a simple nonbacktracking
walk: at each step choose uniformly from the `n-2` vertices other than the
current and previous vertices. Stop at the first repeated vertex at time
`tau`. The segment between the two occurrences is a simple cycle of length
`L>=3`.

Before the first repeat, at time `j` there are `j-2` previously visited
allowable choices. Therefore, for `2<=t<=n-1`,

\[
 \Pr(\tau>t)=\prod_{j=2}^{t}\frac{n-j}{n-2}
 \le\exp\!\left[-\frac{(t-2)(t-1)}{2(n-2)}\right].        \tag{20}
\]

Conditional on `tau=t`, the repeated earlier index is uniform, so `L` is
uniform on `{3,...,t}` and `E[L|tau=t]=(t+3)/2`. The Gaussian upper tail
and a matching elementary lower bound at times `O(sqrt(n))` give
`E L=Theta(sqrt(n))`.

By complete-graph symmetry, each edge has inclusion probability
`E L/m`. Scale the output distribution by `m/E L`; this is an **exact**
fractional cycle partition, with total coefficient `Theta(n^(3/2))`.
For fixed `0<c<=1` set `r=ceil(c(n-1))`. A cycle is original-`c`-heavy
exactly when `L>=r`. For sufficiently large `n`, the heavy edge-load
fraction after discarding light output cycles is

\[
 \frac{E[L\mathbf1_{L\ge r}]}{E L}
 \le\frac n3\Pr(\tau\ge r)
 \le\frac n3\exp\!\left[-\frac{(r-3)(r-2)}{2(n-2)}\right]
 =e^{-\Omega_c(n)}.                                        \tag{21}
\]

Thus the deficit is `(1-e^{-Omega_c(n)})m`, despite an exact unthresholded
fractional partition and perfect symmetry. For `c>1` no cycle of `K_n` is
heavy once `n` is sufficiently large, so the conclusion is even simpler.
This is a limitation of stopping at the **first** collision, not of the
self-avoiding path in `/corpus/src/1911.07778/easy_version.tex`, which
continues until a substantial part of a neighborhood has already been
visited and proves a different heavy-cycle result.

## 7. Verification and remaining gap

Run from the project root:

```sh
python3 -B Submission/RandomCycle184ResearchVerify.py
python3 -B Submission/RandomCycle184ResearchLPVerify.py  # optional SciPy + OR-Tools
sha256sum Submission/Spec.lean
```

The first checker uses only standard-library exact rational arithmetic. It
checks full split-group orbits in small cells and the general orbit formulas
for 9,900 parameter pairs; 54 fractional overlapping-cell transfers; 328
balanced local integral packings and 60 overlapping integral transfers;
explicit packings of four even 2-connected overlapping graphs and 63 further
odd/even boundary cases with an exceptional edge; exact core fractional
loads, the 3-edge integral witness, degree padding and parity;
all 1,833 simple cycles of the core; Hamilton moments on `K_5,K_7,K_9`;
an exact finite covariance tilt; explicit average traps; and exact
first-collision walk probabilities. The optional second checker enumerates
all 1,746 length-at-least-5 core cycles, solves the full fractional LP with
HiGHS and the full integral packing with CP-SAT, and checks coverage 40 and
37 respectively. The independent combinatorial proof, rather than a
floating-point LP or finite enumeration, establishes (14) for all `k` and
all stated `c`.

**Open step.** None of the universal average, support sparsity, local split
factorizations, or linear-gap examples proves a fixed-`c` universal
original-heavy fractional packing with `O(n)` residual, nor an `O(n)`
rounding of such a packing. The random support construction shows why
single-support pairwise pseudorandomness alone is insufficient; the exact
linear gap shows why one must allow a linear additive loss even with all
new cycles available. A successful general argument must obtain the whole
compatible packing or an equivalent global switching/absorption principle,
while preserving original degrees and the signed constraints (1).
