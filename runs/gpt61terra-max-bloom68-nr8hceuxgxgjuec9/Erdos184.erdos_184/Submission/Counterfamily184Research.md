# Counterfamily 184: substitutions, clone lifts, cyclic geometry, and girth

## Status and scope

**No counterexample to Erdős–Gallai was found.** In particular, nothing here
constructs graphs for which the optimum number of pieces divided by the number
of vertices tends to infinity. The results below are positive decomposition
bounds and explicit obstacles to several independent counterfamily proposals.
All bounds concern **edge partitions** and explicitly allow, and account for,
singleton edges. Finite computations are checks of certificates, not evidence
of an asymptotic lower bound.

For a finite simple graph, write

\[
 \tau(G)=\min\{\text{number of pieces in a partition of }E(G)
       \text{ into simple cycles and singleton edges}\}.
\]

Isolated vertices cost nothing. Write \(n=|V(G)|\) for the graph under
discussion, unless another order is specified. A genuine negative answer
would require a sequence \(G_i\) with \(\tau(G_i)/|V(G_i)|\to\infty\).
The main findings are:

* A forest parity correction reduces a counterfamily to even graphs. Any
  feasible packing of odd-cut constraints for singleton edges is worth at most
  \(n-c(G)\). Even adding a single global cycle-length cap to the optimal
  singleton requirement yields a lower-bound certificate of at most \(2n\).
* Even-graph 2-sums and private-interior cycle-port substitutions have
  explicit *upper* bounds; bounded-cost seeds over a linear base cannot
  amplify to a counterfamily. A 10-vertex example shows that the corresponding
  naive additive lower bound is false even for even seeds.
* For **every** base graph \(F\) and even \(s\ge2\), the uniform independent-twin
  blowup \(F[s\overline K_1]\) has a cycle-only partition of size at most
  \(s\lfloor |V(F)|/2\rfloor\le |V(F[s\overline K_1])|/2\). This is sharp
  asymptotically. It uses the proved Lovász path/cycle theorem and the proved
  4-regular abelian Cayley Hamilton-decomposition theorem. An elementary
  variant avoids the latter and still gives \(3n/4\).
* Two unequal orbits of *any* cyclic automorphism admit a linear cross-edge
  partition by a Chinese-remainder reduction and square biclique lifts.
  The earlier `GlobalExchange184Research.md`, §6, already treated free/equal
  orbits and circulants; the unequal-orbit reduction here is the extension.
* If maximum pair codegree is at most \(\mu\ge1\), then
  \(\tau(G)\le(120\mu+2)n\). In particular all \(C_4\)-free graphs,
  including all projective-plane incidence graphs, have \(\tau\le122n\).
  The locally-sparse decomposition principle is already in Conlon–Fox–Sudakov;
  a direct proof with explicit constants is given below.
* If \(G\) is even and has girth at least \(g\ge5\), a Moore-bound/long-cycle
  argument gives the stronger, girth-sensitive estimate
  \(\tau(G)\le88n/g\). For arbitrary \(G\), it gives
  \(\tau(G)\le n-c(G)+88n/g\). The order \(n/g\) in the even estimate is
  necessary, already for disjoint \(g\)-cycles.
* Cyclic Singer incidence graphs have explicit random-matching upper bounds.
  For Desarguesian planes of odd order \(q\), \(\tau/n\to0\); for even
  \(q\), \(\tau/n\to1/2\), with the leading \(n/2\) forced by singleton
  parity. A concrete multiscale example shows how summing isolated layer
  optima can falsely suggest a superlinear lower bound.

We make no claim of priority for these deductions. The scripts and the
workspace notes listed at the end document the provenance and limitations.

### External inputs used, not conjectures

1. **Lovász.** Every \(N\)-vertex graph has an edge partition into at most
   \(\lfloor N/2\rfloor\) nontrivial simple paths and simple cycles. See the
   theorem quoted in Conlon–Fox–Sudakov, *Cycle packing*, arXiv:1310.0632,
   `/corpus/src/1310.0632/1310.0632.tex:10-16`.
2. **Bermond–Favaron–Mahéo (BFM).** Every connected 4-regular Cayley graph on
   a finite abelian group decomposes into two Hamilton cycles. A precise
   statement appears in Burgess–Danziger–Traetta, arXiv:1801.07638,
   `/corpus/src/1801.07638/1801.07638.tex:165-169`. This is a proved
   restricted theorem, not the general Cayley Hamilton-decomposition conjecture.
3. **Pósa rotation/extension lemma**, in the form stated by
   Conlon–Fox–Sudakov, `/corpus/src/1310.0632/1310.0632.tex:53-59`: if a
   graph with a cycle has no cycle longer than \(3t\), there is a **nonempty**
   set \(S\) with \(|S|\le t\) and \(|N(S)|\le2|S|\), where \(N(S)\) is
   the external neighborhood. We use it only when \(t\ge1\). Their local
   sparsity and cycle-peeling argument is at lines 204–234 of that source.

No form of the Erdős–Gallai conjecture is assumed.

## 1. Singleton edges, parity, and odd cuts

Let \(T\) be the set of odd-degree vertices of \(G\), and let \(c=c(G)\)
include isolated components. Root a spanning tree in every component. Select
a tree edge when the subtree below it contains an odd number of vertices of
\(T\). The selected forest-edge set \(S_0\) has boundary \(T\), and
\[
 |S_0|\le n-c,\qquad G-S_0\text{ has even degrees}.                 \tag{1}
\]
The root parity follows from the handshaking lemma in each component.

In *any* cycle/edge partition, the singleton set \(S\) has boundary \(T\),
since cycles have even degree at every vertex. Conversely, the edges of an
even graph decompose into simple cycles by repeatedly extracting a cycle.
Thus any \(T\)-join can serve as the singleton set of a partition, and the
minimum singleton count equals the minimum \(T\)-join size. If an even graph
is partitioned using \(s\) singletons, those singletons
form an even graph and can be replaced by at most \(s/3\) cycles. Thus an
optimum for an even graph can be chosen cycle-only. By (1),
\[
 \tau(G)\le |S_0|+\tau(G-S_0)\le n-c+\tau(G-S_0).                \tag{2}
\]
Consequently, an unbounded normalized counterfamily would yield an unbounded
normalized **even** counterfamily on the same vertex sets. This reduction
is also in `Original184Research.md`; it is included here because singletons
are essential to every lower-bound claim.

There is a useful cut-only barrier. Let \(\mathcal U\) be any family of cuts
with \(|\delta_G(U)|\) odd, and choose \(\alpha_U\ge0\) such that, for
every edge \(e\),
\[
 \sum_{U:e\in\delta_G(U)}\alpha_U\le1.
\]
Every \(T\)-join, in particular \(S_0\), crosses each such cut oddly and
at least once. Hence
\[
 \sum_{U\in\mathcal U}\alpha_U
 \le \sum_{e\in S_0}\sum_{U:e\in\delta_G(U)}\alpha_U
 \le |S_0|\le n-c.                                                \tag{3}
\]
Thus no lower bound consisting solely of a capacity-feasible nonnegative
packing of odd-cut singleton requirements can be superlinear. This does not
rule out cut constraints involving how cycles traverse several cuts or
nonlinear integrality effects.

A general bookkeeping inequality used later is: if \(m=|E(G)|\), every
cycle has at most \(L\ge1\) edges, and every partition has at least the
integer \(s_0\ge0\) singleton edges, then
\[
 \tau(G)\ge s_0+\left\lceil\frac{m-s_0}{L}\right\rceil.          \tag{4}
\]
Indeed, for the actual \(s\ge s_0\) singleton edges, there are at least
\(\lceil(m-s)/L\rceil\) cycles, and the resulting integer expression is
nondecreasing in \(s\). Independently, each piece uses at most two edges
incident with a given vertex, so a vertex of degree \(d\) forces at least
\(\lceil d/2\rceil\) pieces, **even when singletons are allowed**.

There is another general barrier: a lower bound using only (4), a global
upper bound \(L\) on cycle length, and a forced singleton count can never
be superlinear. In fact its right-hand side is at most \(2n\). The empty
graph is trivial, so suppose \(n>0\). Any valid \(s_0\) is at most \(n-c\),
since the forest correction \(S_0\) plus a cycle partition of \(G-S_0\)
gives an actual partition with at most \(n-c\) singletons. If \(m<2n\),
the right-hand side of (4) is at most \(m<2n\).
If \(m\ge2n\), put \(d=m/n\) and prune vertices of degree less than \(d\).
A nonempty core remains, as otherwise fewer than \(dn=m\) edges would be
deleted. The endpoint of a longest path in this core has at least \(d\)
neighbors, all on the path; its farthest neighbor closes a simple cycle of
length at least \(d+1\). Therefore \(L>d=m/n\), and
\[
 s_0+\left\lceil\frac{m-s_0}{L}\right\rceil
 \le n+\lceil m/L\rceil\le2n.
\]
This limits that **particular lower-bound method**, not \(\tau(G)\) itself;
constraints involving many cycles or cuts may be stronger.

## 2. Eulerian 2-sums and simultaneous port substitutions

### 2.1 Splicing and its limitation

Suppose even simple graphs \(J_1,J_2\) meet in exactly \(u,v\), each has
an edge \(uv\), and \(G\) is formed by identifying the terminals and
removing both port edges. The resulting graph is simple and even. Take
optimum cycle-only partitions of the two seeds. Delete \(uv\) from the cycle
containing it in each seed, and splice the resulting internally disjoint
\(u\)-\(v\) paths. This is a simple cycle. Therefore
\[
 \tau(G)\le\tau(J_1)+\tau(J_2)-1.                               \tag{5}
\]
For sequential 2-sums of \(t\) even seeds, using an existing edge as each
new port,
\[
 n=2+\sum_{i=1}^t(n_i-2),\qquad
 \tau(G)\le\sum_{i=1}^t\tau(J_i)-(t-1).                          \tag{6}
\]
If every seed satisfies \(\tau(J_i)\le(n_i-1)/2\), then
\(\tau(G)\le(n-t)/2\). More generally, a fixed finite set of even seeds
has bounded cost per new vertex and cannot yield unbounded \(\tau/n\) by
this operation.

The inequality is **not** a lower bound. Here is an exact strict example.
Let \(J_1=K_5\) on \(u,v,a,b,c\), and let \(J_2=K_2\vee C_5\), with
universal vertices \(x,y\) and rim \((u,p,q,r,v)\). Both are even. The
cycles \((u,v,a,b,c),(u,a,c,v,b)\) partition \(J_1\), and the following
three partition \(J_2\):
\[
 (x,y,r),\quad(x,u,p,y,v,r,q),\quad(x,p,q,y,u,v).
\]
The vertex-degree lower bound from §1 gives \(\tau(J_1)=2\) and \(\tau(J_2)=3\).
After the port 2-sum, the 10-vertex, 24-edge result has the following three
cycles:
\[
 (a,u,p,q,x,y,v,b,c),\quad
 (a,b,u,x,p,y,r,v),\quad
 (u,c,v,x,r,q,y).
\]
Since \(x\) has degree 6, \(\tau(G)=3<2+3-1\). All displayed cycles are
checked edge by edge by the verifier. They mix the two seeds in a way that
local optimality cannot forbid.

Evenness in (5) cannot be dropped: the same port operation applied to
\(K_2\) and a triangle leaves a 2-edge path, for which
\(2=\tau(G)>\tau(K_2)+\tau(C_3)-1=1\).

A related separator statement is sometimes useful. If an even graph is split
into two edge-disjoint sides meeting only at \(u,v\), the side-degrees at
\(u,v\) have the same parity, and that parity agrees between the two sides.
If it is odd, add a **private** two-edge dummy path \(u-w_i-v\) to side
\(i\), making an even simple graph \(J_i\). The two dummy edges in a
cycle-only partition of \(J_i\) lie on the same cycle; delete them and
splice the resulting paths. Thus again \(\tau(G)\le\tau(J_1)+\tau(J_2)-1\).
This is a local upper bound, not a global linear proof for arbitrary
recursive separators: repeated dummy/separator vertex mass must still be
controlled.

### 2.2 Many private ports, including singleton base edges

Let \(H\) be any simple base graph. For each \(e=uv\in E(H)\), let \(J_e\)
be a simple port graph with terminals \(u,v\), port edge \(uv\), and a
private interior \(W_e=V(J_e)\setminus\{u,v\}\); these interiors are
pairwise disjoint and disjoint from \(V(H)\). Suppose a specified partition
of \(J_e\) has \(p_e\) pieces, with \(uv\) on a distinguished simple cycle
\(C_e\). Replace every base edge with \(J_e-uv\), obtaining \(G\).

Choose an optimum partition of \(H\), and let \(S_H\) be its singleton
edges. Replacing each edge of a base cycle by \(C_e-uv\) gives one simple
cycle because the base cycle is simple and the interiors are private. A
singleton base edge instead gives a path of \(|C_e|-1\) **singleton**
edges. Keeping all non-port seed pieces proves
\[
 \tau(G)\le\tau(H)+\sum_e(p_e-1)
             +\sum_{e\in S_H}(|C_e|-2).                           \tag{7}
\]
The final sum cannot be silently omitted. Because \(|C_e|-2\le|W_e|\),
if \(p_e-1\le B|W_e|\) for every port, then
\[
 \tau(G)\le\tau(H)+(B+1)(|V(G)|-|V(H)|).                          \tag{8}
\]
Thus these substitutions, also iterated with the new-vertex cost summed at
each stage, cannot amplify a linearly decomposable base into a
superlinear counterfamily. No assertion is made for gadgets without the
specified cycle-port partitions, shared interiors, or lower-bound gadgets
that exploit interactions beyond (7).

## 3. Independent-twin blowups

For a simple base \(F\), the uniform blowup \(F[s\overline K_1]\) replaces
each base vertex by \(s\) independent clones, and every base edge by a
complete bipartite graph between the corresponding clone bags. The core
construction is a lift for *paths*, not merely for cycles.

### 3.1 Two cycles for a paired-matching path factor

**Path-factor lemma.** Let \(P\) have \(L\ge1\) edges, and put \(s\ge2\)
clones labelled \(\mathbb Z_s\) in each bag. On every interface retain the
two matchings with offsets \(r,r+1\), measured from an even-indexed bag to
an odd-indexed bag. The resulting factor is one simple cycle for \(L=1\)
and a union of two edge-disjoint simple cycles for \(L\ge2\).

**Proof.** Subtract \(r\) from the labels in every odd bag, reducing to edges
\(A_xB_y\) with \(y=x\) or \(y=x+1\), modulo \(s\). The one-interface
factor is the alternating Hamilton cycle \(C_{2s}\).

For a two-interface block \(A-B-A'\), color the two edges at \(A_0\) red
and those at \(A_x\), \(x\ne0\), blue; at \(A'_x\), reverse these colors.
Each color is one simple \(2s\)-cycle. Indeed, in the underlying \(C_{2s}\)
on \(A'\cup B\), deleting \(A'_0\) leaves a path whose endpoints are joined
through \(A_0\); this is the red cycle, and the blue case is symmetric.
For even \(L\), concatenate these two-interface blocks. At a shared even
bag with labels \(0,1\), let the neighboring odd-bag vertices on its left
and right both have label \(1\). Their four edges form an alternating
red/blue 4-cycle. Swap the colors on those four edges. Before the swap, the
two red cycles use disjoint vertices in the shared bag, as do the two blue
cycles; after the swap, each pair has been joined into one simple cycle.
Proceed left to right. The next shared endpoint still has the original
color pattern, so the induction applies.

For odd \(L\ge3\), start with three interfaces
\(A_0-B_1-A_2-B_3\). Color an allowed edge red exactly under these rules:
\[
\begin{array}{ll}
 A_{0,x}B_{1,y}:&x\ne0,\\
 A_{2,x}B_{1,y}:&(x,y)=(0,0)\text{ or }(1,1),\\
 A_{2,x}B_{3,y}:&y\ne1.
\end{array}                                                       \tag{9}
\]
All other edges are blue. The red edges on \(A_0B_1\) form a path from
\(B_{1,1}\) to \(B_{1,0}\); those on \(A_2B_3\) form a path from
\(A_{2,0}\) to \(A_{2,1}\). The two red \(A_2B_1\) edges join the paths
into one cycle. For blue, the \(A_2B_1\) matching-pair cycle with the two
red edges deleted has two paths; the two blue edges through \(A_{0,0}\)
and the two through \(B_{3,1}\) join them into one cycle. This includes
\(s=2\).

At the last bag of this start, all clones except label 1 occur in red, and
label 1 occurs in blue. Append a two-interface block
\(B_i-A_{i+1}-B_{i+2}\), coloring its first interface red iff the
\(B_i\)-label is 1, and its second red iff the \(B_{i+2}\)-label is not 1.
Each color in the new block is a cycle, with complementary support on the
shared bag. Swap colors on the alternating diamond through
\(B_{i,0},A_{i-1,0},B_{i,1},A_{i+1,0}\). This simultaneously joins both
pairs of cycles, and the desired color pattern persists at \(B_{i+2}\).
Repeating finishes the odd case. Every switch preserves a degree-2 simple
subgraph and joins two cycles, so no closed walk or repeated vertex is being
counted as a simple cycle. ∎

When \(s\) is even, pair the \(s\) perfect matchings of every
\(K_{s,s}\) interface into consecutive offset pairs. Applying the lemma
to each pair gives **at most \(s\) cycles for the complete blowup of any
base path**. The decomposition is cycle-only, including when the base path
is just one edge.

### 3.2 Cycle lifts and the uniform theorem

For a base cycle of length \(\ell\ge3\), orient its interfaces cyclically
and, for each even \(d\in\{0,2,\ldots,s-2\}\), retain offsets \(d,d+1\)
on every interface. The factor is the Cayley graph of
\(\mathbb Z_\ell\times\mathbb Z_s\) with generators
\((1,d),(1,d+1)\) and their inverses. It is simple and 4-regular, and it is
connected because the generators have difference \((0,1)\). By BFM it is
the edge-disjoint union of two Hamilton cycles. Pairing all offsets yields
exactly \(s\) Hamilton cycles for the complete blowup of any base cycle.

Lovász now partitions the base \(F\) into at most
\(\lfloor |V(F)|/2\rfloor\) paths and cycles. Lift each base piece
independently. Their blown-up edge sets are disjoint, and the path lemma
and the cycle factorization give
\[
 \boxed{\tau(F[s\overline K_1])\le
 s\left\lfloor\frac{|V(F)|}{2}\right\rfloor
 \le\frac{|V(F[s\overline K_1])|}{2},\qquad s\ge2\text{ even}.}   \tag{10}
\]
This partition has no singleton edges. For \(F=K_{2t+1}\), each clone has
degree \(2st\), so the vertex-degree bound gives the matching lower bound
\(st\). Thus (10) is exact for these graphs and its constant \(1/2\) is
asymptotically sharp.

A self-contained **weaker cycle lift**, avoiding BFM, is also useful for
the tests and for checking the scope. On a directed base cycle, assign an
offset \(p_i(r)\) to interface \(i\) for each \(r\in\mathbb Z_s\),
where each \(p_i\) is a permutation. The associated factors partition all
edges, and a factor has \(\gcd(s,\sum_i p_i(r))\) cycles. For even \(\ell\),
choose \((r+1,-r,r,-r,\ldots)\); the sum is 1 and the result is exactly
\(s\) Hamilton cycles, for **any** \(s\ge1\). For odd \(\ell\) and
even \(s=2h\), choose \((r,r,\gamma(r),r,-r,\ldots)\), where
\[
 \gamma(r)=\begin{cases}1-2r,&0\le r<h,\\2-2r,&h\le r<2h,\end{cases}
 \quad\pmod s.                                                     \tag{11}
\]
The first branch runs through the odd residues, the second through the even
residues. The monodromy sums are respectively 1 and 2, giving
\(h+2h=3s/2\) cycles. Together with Lovász and the path lemma this proves
\(\tau(F[s\overline K_1])\le3n/4\) without BFM.

**Important limitation.** \(\tau\) is not monotone under taking subgraphs.
For \(L\ge3\), the induced base path \(P_{L+1}\) has \(\tau=L\), whereas
its two-clone blowup has exactly two cycles by the path-factor lemma and
the maximum-degree lower bound. Thus (10) does not extend to arbitrary
subgraphs of a twin blowup and does not resolve the general conjecture.

### 3.3 Even rectangular and bounded-type blowups

For positive \(A,B\), the Euclidean algorithm partitions the edges of
\(K_{A,B}\) into square complete bipartite graphs \(K_{s_j,s_j}\) with
\[
 \sum_j s_j=A+B-\gcd(A,B)=:D.                                    \tag{12}
\]
At each step take a square of side equal to the smaller part, subtract that
side from the larger part, and continue; the sum telescopes. If \(A,B\)
are even, all \(s_j\) are even.

For a bipartite base \(F=(L,R)\), clone each left vertex \(A\) times and
each right vertex \(B\) times, where \(A,B\) are even. Apply the same square
blocks (12) on every interface. Each base path lifts through a square of
side \(s_j\) to at most \(s_j\) cycles by §3.1, and each base cycle is even
and lifts to exactly \(s_j\) cycles by the monodromy-one construction above.
Lovász gives
\[
 \boxed{\tau(F(A,B))\le
 (A+B-\gcd(A,B))\left\lfloor\frac{|L|+|R|}{2}\right\rfloor.}    \tag{13}
\]
All pieces are cycles. In particular, if \(|L|=|R|\), then
\(\tau(F(A,B))\le |V(F(A,B))|\).

As a corollary, suppose an arbitrary base has at most \(r\) distinct
**even** clone sizes and their maximum/minimum ratio is at most \(K\).
Partition base edges by the unordered pair of clone-size types. Use (10)
inside a type and (13) between two types. If \(n_i\) is the total number
of clones of type \(i\), the inside cost is at most \(n_i/2\), and the
cost for types \(i,j\) is at most \((K+1)(n_i+n_j)/2\). Hence
\[
 \tau(G)\le\left(\frac12+\frac{(r-1)(K+1)}2\right)|V(G)|.         \tag{14}
\]
The constant depends on both parameters; (14) gives no uniform answer for
unboundedly many types or unbounded size ratios.

### 3.4 An odd-clone obstruction, including singletons

The evenness hypothesis is real. Let a path of \(L\ge2\) interfaces have
alternating bag sizes \(A,B\), both odd, and endpoint bag sizes \(a_0,a_L\).
Every interface cut has \(AB\) edges, an odd number, so the singleton set
of any partition crosses each interface oddly. Every endpoint clone has odd
degree and hence requires a singleton incidence. Since the first and last
interfaces are distinct,
\[
 \#\{\text{singleton edges}\}\ge a_0+a_L+L-2.                    \tag{15}
\]
This is exact for the **minimum possible singleton count**: choose one
fixed clone in each internal bag, join each endpoint clone to the fixed
clone in its neighboring bag, and put one edge between the chosen clones
in each of the \(L-2\) remaining middle interfaces. For \(L=2\), both
endpoint bags use the same chosen clone in their common neighboring bag.
At every internal vertex the selected degree is even, and every endpoint
has selected degree one. The even remainder has a cycle decomposition.
In particular, \(A=B=3\) forces \(L+4\) singletons, so a constant-cost
path lift cannot simply be carried over from even clones. This is not a
counterfamily: the number of vertices is already \(\Theta(L)\).

## 4. Arbitrary cyclic orbits and explicit multiscale mixing

### 4.1 Equal orbits: the sorted-gap rule

Let \(B(v,D)\) have two copies of \(\mathbb Z_v\), with edges
\(M_d=\{L_xR_{x+d}:x\in\mathbb Z_v\}\) for \(d\in D\subseteq\mathbb Z_v\).
For distinct \(a,b\), \(M_a\cup M_b\) is a 2-regular graph with
\(\gcd(v,a-b)\) simple-cycle components.

If \(|D|\) is even and nonzero, sort the offsets cyclically and consider
the two alternating pairings of adjacent offsets. The sums of their positive
cyclic gaps total \(v\), and each pair costs at most its gap. One pairing
therefore has at most \(\lfloor v/2\rfloor\) cycles. If \(|D|\) is odd,
leave one whole matching as \(v\) singleton edges and apply the rule to the
rest. This sorted-gap construction was already proved for free cyclic
orbits in `GlobalExchange184Research.md`, §6; it need not produce an optimum.

We also need the following square-biclique bound from the Euclidean
construction, already in `Original184Research.md`, §2:
\[
 \tau(K_{A,B})\le\tfrac32(A+B-\gcd(A,B)).                        \tag{16}
\]
For \(K_{s,s}\), each pair of consecutive offsets is one Hamilton cycle;
if \(s\) is odd, make the last matching into \(s\) singleton edges. This
costs at most \(3s/2\), and (12) proves (16), including \(s=1\).

### 4.2 Unequal orbit lengths

Let a graph automorphism have two vertex orbits of lengths \(a,b\). Label
them \(\mathbb Z_a\) and \(\mathbb Z_b\), so the automorphism increments
both labels. Put \(g=\gcd(a,b)\), \(A=a/g\), \(B=b/g\). The diagonal
translation orbit of a cross pair \((x,y)\) is characterized exactly by
\(y-x\pmod g\), by the Chinese remainder theorem. Hence the cross graph has
edges precisely when \(y-x\pmod g\in S\) for some
\(S\subseteq\mathbb Z_g\).

This is the \((A,B)\)-blowup of \(B(g,S)\): all vertices of a given
residue modulo \(g\) form a clone bag. Set \(D=A+B-1\), since
\(\gcd(A,B)=1\). Each base cycle is even; by (12) and the even-cycle lift
of §3.2, its blowup has a cycle-only partition using exactly \(D\) cycles.
A base singleton lifts to \(K_{A,B}\), costing at most \(3D/2\) by (16).
The equal-orbit sorted-gap rule therefore gives
\[
 \boxed{\tau(\text{cross graph})\le
 \begin{cases}
 D\lfloor g/2\rfloor,&|S|\text{ even},\\[2mm]
 D(\lfloor g/2\rfloor+3g/2),&|S|\text{ odd},
 \end{cases}
 \quad\le 2(a+b).}                                                \tag{17}
\]
The even case is cycle-only. This also covers \(g=1\), where the only
nonempty cross graph is \(K_{a,b}\). Unlike the free-action result, the two
orbits may have different sizes and the cyclic action need not be free.

For completeness, the induced graph on one orbit of length \(a\) is a
circulant and has \(\tau\le a\). This follows from the stronger bound in
`GlobalExchange184Research.md`, §6; here is the short argument needed for
the weaker bound. If the connection set has an involution, remove its
\(a/2\) edges as singletons. The remaining connection set is negation
symmetric with even size. Both alternating adjacent pairings in its cyclic
order are negation invariant. A fixed pair \(\{p,-p\}\) costs
\(\gcd(a,p)\) cycles. A nonfixed pair together with its negative gives a
4-regular Cayley graph with \(\gcd(a,p,q)\) components; BFM supplies two
Hamilton cycles per component, giving cost \(\gcd(a,p,q)\) per paired
connection. Each such cost is at most the associated circular gap. The two
pairings' gaps sum to \(a\), so the even part costs at most \(a/2\). The
removed involution matching adds at most \(a/2\). For \(a=1\), the induced
graph has no edges.

Now let an arbitrary automorphism have orbit lengths \(a_i\), and let \(Q\)
be the simple support graph whose edges correspond to nonempty cross-orbit
edge sets. Partition all intra-orbit and cross-orbit edges separately. Then
\[
 \boxed{\tau(G)\le n+2\sum_{ij\in E(Q)}(a_i+a_j)
       =n+2\sum_i a_i\deg_Q(i).}                                  \tag{18}
\]
In particular, \(q\) orbits give \(\tau(G)\le(2q-1)n\), and any family
with bounded weighted average quotient degree has a uniform linear bound.
Taking the identity automorphism makes \(q=n\), so this is a restricted
family result, not a general linear bound.

### 4.3 A false multiscale lower bound

Let \(v=2^k\), \(k\ge2\), and consider all matchings \(M_0,\ldots,M_{v-1}\)
between two copies of \(\mathbb Z_v\). For \(j=0,\ldots,k-2\), pair the
offsets
\[
 \{2^j(4t+1),\,2^j(4t+3)\},\qquad 0\le t<2^{k-j-2},
\]
and pair \(\{0,v/2\}\) last. These pairs partition all offsets. Treat
**each pair factor separately** as a layer. At level \(j\), there are
\(2^{k-j-2}\) such factors, each has \(2^{j+1}\) cycle components, and
its optimum is exactly that number because a 2-regular component is a
simple cycle. Thus the sum of factor optima at that level is \(v/2\). The
last factor also costs \(v/2\), so
\[
 \sum_{\text{individual pair factors }H}\tau(H)=kv/2
       =\tfrac n4\log_2 v,\qquad n=2v.                            \tag{19}
\]
The union, however, is \(K_{v,v}\). Pair offsets \((0,1),(2,3),\ldots\)
to obtain \(v/2\) Hamilton cycles; (4), with no forced singleton count and
at most \(2v\) edges per piece, gives the matching lower bound. Therefore
\[
 \tau(K_{v,v})=v/2=n/4.                                          \tag{20}
\]
Equation (19) is an upper bound obtained by honoring the factors, not a
lower bound for their union. No assertion is made that the union of all
factors at one level has optimum \(v/2\). Mixed cycles across the factors
can destroy the entire apparent logarithmic gain.

## 5. Bounded codegree and high girth

### 5.1 A linear bound when codegree is bounded

Suppose every two distinct vertices have at most \(\mu\ge1\) common
neighbors. For an induced subgraph on \(u\) vertices with \(m_U\) edges,
counting length-two paths gives
\[
 \sum_{x\in U}\binom{d_U(x)}2\le\mu\binom u2,\qquad
 m_U\le\frac u4\left(1+\sqrt{1+4\mu(u-1)}\right)
      \le\sqrt\mu\,u^{3/2}.                                       \tag{21}
\]
The final inequality also holds for \(u=1\). These bounds are inherited by
all subgraphs, including graphs remaining after cycle removal.

We recall the local-sparsity/long-cycle mechanism from
Conlon–Fox–Sudakov, with explicit constants. The empty graph is trivial; take
\(n>0\). Consider a remaining graph on the original \(n\) vertices with
\(m=dn\ge2n\). Repeatedly delete a vertex of current degree less than
\(d\); not all vertices can be deleted,
because that would remove fewer than \(dn=m\) edges. The remaining core
has minimum degree at least \(d\) and has a cycle. Let \(T\ge3\) be its
longest cycle length. The quoted Pósa lemma, with
\(t=\lceil T/3\rceil\), gives nonempty \(S\) with
\(|N(S)|\le2|S|\). Put \(U=S\cup N(S)\), \(u=|U|\). Then
\[
 u\le3\lceil T/3\rceil\le T+2\le5T/3,\qquad
 e(U)\ge d|S|/2\ge du/6.                                         \tag{22}
\]
Combining (21) and (22) yields
\[
 T\ge d^2/(60\mu).                                               \tag{23}
\]
Greedily remove such cycles. While the current number of edges is in the
phase \(2^j n\le m<2^{j+1}n\), \(j\ge1\), every removed cycle has at
least \(2^{2j}/(60\mu)\) edges, so that phase contains at most
\(120\mu n/2^j\) removals. Summing the geometric series and making the
fewer than \(2n\) remaining edges singleton pieces gives
\[
 \boxed{\tau(G)\le(120\mu+2)n.}                                  \tag{24}
\]
No claimed lower bound is based on taking a cycle-only optimum when degrees
are odd: the residual edges here are explicitly singletons.

If \(G\) is \(C_4\)-free then two vertices have at most one common
neighbor, so \(\tau(G)\le122n\). In particular this applies to incidence
graphs of finite linear spaces, including **all** finite projective planes,
not just cyclic or Desarguesian ones. It also gives a necessary condition:
if \(\tau(G_i)/n_i\to\infty\), their maximum codegrees must tend to
infinity. Thus such graphs eventually have pairs with arbitrarily many
common neighbors, and hence arbitrarily many 4-cycles through those pairs.
A union of separate high-girth layers can create many 4-cycles, so this
does not rule out all multiscale unions.

### 5.2 A stronger girth-sensitive result

**Theorem.** If \(G\) is even and has girth at least the integer \(g\ge5\),
then
\[
 \boxed{\tau(G)\le 88n/g.}                                       \tag{25}
\]
For arbitrary \(G\) of girth at least \(g\ge5\),
\[
 \boxed{\tau(G)\le n-c(G)+88n/g.}                                \tag{26}
\]
Consequently even families whose girth tends to infinity have
\(\tau/n\to0\); arbitrary high-girth families satisfy
\(\tau/n\le1+o(1)\). Disjoint \(g\)-cycles have \(\tau=n/g\), so the
order in (25) cannot be improved in general. For a path, \(\tau=n-1\),
showing the leading \(n-c(G)\) in (26) is also necessary in general.

**Proof.** Put \(r=\lfloor(g-1)/2\rfloor\ge2\). First, every graph \(J\)
of girth at least \(g\), on \(u\ge1\) vertices with \(m_J\) edges, obeys
\[
 m_J\le u(1+u^{1/r}).                                           \tag{27}
\]
If \(m_J/u<2\) this is immediate. Otherwise prune vertices of degree
less than \(m_J/u\) to get a nonempty core of minimum degree
\(\delta\ge m_J/u\ge2\). From any root, the breadth-first search through
depth \(r\) has at least \(\delta(\delta-1)^{i-1}\) vertices at each
level \(1\le i\le r\): a collision or an edge preventing a forward branch
at an earlier level would form a cycle of length at most \(2r<g\). Edges
between vertices already at level \(r\) need not be excluded. Thus
\(u\ge(\delta-1)^r\), yielding (27). The same estimate holds in every
subgraph and every induced set.

Let a residual graph have \(m=dn\ge48n\). Apply the minimum-degree-core
and Pósa construction of (22). Using (27),
\[
 d/6\le e(U)/u\le1+u^{1/r},\quad
 u\ge(d/6-1)^r\ge(7d/48)^r,
\]
where the last inequality uses \(d\ge48\). Since \(T\ge3u/5\), this
residual graph contains a simple cycle of length at least
\[
 T\ge\tfrac35(7d/48)^r.                                         \tag{28}
\]
Peel cycles while at least \(48n\) edges remain. In phase
\(48\cdot2^j n\le m<96\cdot2^j n\), each removed cycle has at least
\((3/5)(7\cdot2^j)^r\) edges. The entire phase therefore uses at most
\(160n\,7^{-r}2^{j(1-r)}\) cycles. Summing over \(j\ge0\), the number
peeled is at most
\[
 \frac{160n}{7^r(1-2^{1-r})}\le\frac{40n}{g}.                   \tag{29}
\]
For the inequality, \(1-2^{1-r}\ge1/2\),
\(g\le2r+2\), and \(7^r\ge16(r+1)\) for \(r\ge2\), the last by
induction from \(49\ge48\).

If \(G\) is even, the graph remaining after cycle removal is even, has
fewer than \(48n\) edges, and decomposes into cycles, each of length at
least \(g\). It needs at most \(48n/g\) cycles, proving (25). For general
\(G\), first remove the forest \(T\)-join from (1), leaving an even graph
of girth at least \(g\); add its at most \(n-c(G)\) singleton edges to
(25), proving (26). If \(G\) has no cycles, (26) also follows directly
from the forest partition. ∎

## 6. Cyclic projective-plane incidence graphs

The generic codegree bound already excludes every projective plane as a
counterfamily. The following gives a much sharper symbolic estimate for the
cyclic Desarguesian ones, including the forced singleton contribution.

### 6.1 Random matching of offsets

For \(v\ge2\) and nonempty \(D\subseteq\mathbb Z_v\), let \(k=|D|\) and
\[
 \mu(D)=\max_{t\ne0}\#\{(a,b)\in D^2:a-b=t\},\qquad
 T(v)=\sum_{t=1}^{v-1}\gcd(v,t).
\]
Writing \(\mathfrak d(v)\) for the number of positive divisors of \(v\),
grouping the sum by \(r=v/\gcd(v,t)\) gives
\[
 T(v)=v\sum_{\substack{r\mid v\\r>1}}\frac{\phi(r)}r
       <v(\mathfrak d(v)-1).                                      \tag{30}
\]
For any offset set,
\[
 \sum_{\{a,b\}\subseteq D}\gcd(v,a-b)
 \le\frac{\mu(D)T(v)}2.                                         \tag{31}
\]
Indeed, the two ordered differences of an unordered pair contribute equally
to the sum, and each nonzero difference occurs at most \(\mu(D)\) times.

For even \(k\), take a uniformly random perfect matching on the \(k\)
offsets. Each pair is chosen with probability \(1/(k-1)\); using each
paired factor as cycles gives the first line below. For odd \(k\), choose a
uniform near-perfect matching, leave its unmatched offset as \(v\) singleton
edges, and note that a given pair is chosen with probability \(1/k\). Thus
\[
 \boxed{\tau(B(v,D))\le
 \begin{cases}
 \left\lfloor\dfrac{\mu(D)T(v)}{2(k-1)}\right\rfloor,
       & k\text{ even},\\[3mm]
 v+\left\lfloor\dfrac{\mu(D)T(v)}{2k}\right\rfloor,
       & k\text{ odd}.
 \end{cases}}                                                     \tag{32}
\]
For \(k=1\), the second line simply gives \(v\). The empty-offset graph
has optimum 0. The probabilistic argument proves that at least one matching
achieves the stated integer bound; no independence of pair events is needed.

Both complementary lower bounds apply to partitions with singletons:
\[
 \boxed{\tau(B(v,D))\ge
 \begin{cases} k/2,&k\text{ even},\\ v+(k-1)/2,&k\text{ odd}.
 \end{cases}}                                                     \tag{33}
\]
Each cycle has at most \(2v\) edges. If \(k\) is odd, all \(2v\) vertices
have odd degree, so the singleton set has at least \(v\) edges. Apply (4)
to \(m=vk\), \(L=2v\), and \(s_0=v\). The even case uses \(s_0=0\).

### 6.2 Singer construction and asymptotics

Let \(q\) be a prime power and \(v=q^2+q+1\). The quotient
\(\mathbb F_{q^3}^{\!*}/\mathbb F_q^{\!*}\) is cyclic of order \(v\);
let \(\alpha\) be a primitive element and put
\[
 D=\{i\in\mathbb Z_v:\operatorname{Tr}_{\mathbb F_{q^3}/\mathbb F_q}
 (\alpha^i)=0\}.
\]
The trace is a nonzero \(\mathbb F_q\)-linear map: the polynomial
\(X+X^q+X^{q^2}\) has degree less than \(q^3\) and is not the zero
polynomial. Its kernel is a 2-dimensional vector subspace, representing a
projective line with \(q+1\) points; hence \(|D|=q+1\).

The \(v\) translates of this line are all distinct. If a scalar
\(\beta\notin\mathbb F_q\) preserved its 2-dimensional kernel, then,
since \([\mathbb F_{q^3}:\mathbb F_q]=3\) has no intermediate degree,
\(\mathbb F_q[\beta]=\mathbb F_{q^3}\); the kernel would be an ideal of
the field, impossible. Distinct projective lines meet in exactly one point.
Therefore every nonzero cyclic difference occurs exactly once in \(D\):
\(\mu(D)=1\). The graph \(B(v,D)\) is precisely the point-line incidence
graph of the Desarguesian projective plane, with \(n=2v\) vertices.

Combining (32) and (33) gives
\[
 \begin{array}{ll}
 \displaystyle \frac{q+1}{2}\le\tau\le
             \left\lfloor\frac{T(v)}{2q}\right\rfloor,
       & q\text{ odd},\\[3mm]
 \displaystyle v+\frac q2\le\tau\le
             v+\left\lfloor\frac{T(v)}{2(q+1)}\right\rfloor,
       & q\text{ even}.
 \end{array}                                                       \tag{34}
\]
If \(v\) is prime then \(T(v)=v-1=q(q+1)\), so both bounds are equal.
In general the elementary divisor estimate
\(\mathfrak d(v)=O_\epsilon(v^\epsilon)\) holds for every \(\epsilon>0\):
for each fixed \(\epsilon\), the finitely many small primes contribute a
bounded product of factors \((a+1)/p^{\epsilon a}\), while for sufficiently
large primes \(a+1\le2^a\le p^{\epsilon a}\). Consequently the cycle
contribution in (34) is \(O_\eta(q^{1+\eta})\) for every \(\eta>0\). Thus
\[
 \frac{\tau}{2v}\longrightarrow0\quad(q\text{ odd}),\qquad
 \frac{\tau}{2v}\longrightarrow\frac12\quad(q\text{ even}).       \tag{35}
\]
The odd/even distinction matters: when \(q\) is even, the lower bound
\(v\) singletons is compulsory, not an artifact of the construction.

### 6.3 Exact diagnostics and two pitfalls

The field script constructs the actual difference sets; the verifier checks
every nonzero difference has multiplicity one, finds a minimum-gcd pairing
by exact dynamic programming, constructs the actual cycles/singletons, and
checks (33). In the following tested cases those partitions meet the lower
bound, so the last column is a *proved finite optimum*:

| \(q\) | \(v\) | \(k=q+1\) | \(\mathfrak d(v)\) | \(T(v)\) | exact \(\tau\) |
|---:|---:|---:|---:|---:|---:|
|2|7|3|2|6|8|
|3|13|4|2|12|2|
|4|21|5|4|44|23|
|5|31|6|2|30|3|
|7|57|8|4|128|4|
|8|73|9|2|72|77|
|9|91|10|4|234|5|
|11|133|12|4|348|6|
|13|183|14|4|422|7|
|16|273|17|8|1352|281|

There is no assertion that the exact lower bound is attained for all prime
powers. A perfect matching, or for odd \(k\) a near-perfect matching, in
the graph on \(D\) joining offsets with unit difference modulo \(v\) would
suffice for equality in (33), but it is **not necessary** in a general
cyclic bipartite graph. For \(v=6,D=\{0,1,2,4\}\), the
unit-difference graph has only \(0\! -\!1\) and \(1\! -\!2\), and no
perfect matching. Nevertheless these two Hamilton cycles partition all 24
edges (\(L_i,R_i\) are the two copies of residue \(i\)):
\[
\begin{split}
 &(L_0,R_0,L_2,R_2,L_1,R_1,L_5,R_3,L_3,R_5,L_4,R_4),\\
 &(L_0,R_1,L_3,R_4,L_2,R_3,L_1,R_5,L_5,R_0,L_4,R_2).
\end{split}                                                       \tag{36}
\]
The edge bound proves \(\tau=2\).

Even for Singer sets, a naive universal minimum-degree proof of a
unit-difference perfect matching fails. Take the prime \(q=919\). Then
\[
 v=845481=3\cdot7\cdot13\cdot19\cdot163,\quad
 \phi(v)=419904,\quad k=920,\quad 2\phi(v)<k^2.
\]
Each nonzero difference appears once, so the unit-difference graph on any
Singer \(D\) has average degree \(\phi(v)/k<k/2\), and its minimum degree
cannot meet the standard \(k/2\) sufficient threshold. This is only a
barrier to that proof; it does **not** show that a perfect matching fails.

## 7. What remains open and how to reproduce the checks

The results do **not** prove a universal \(O(n)\) bound and do not disprove
it. In light of (2), (24), (25), (10), (14), (17), and (18), a remaining
counterfamily search must go beyond at least the following easy cases:

* it can be assumed even, but its maximum codegree must grow without bound;
* individual high-girth layers, projective planes, or their isolated cycle
  optima cannot simply be summed; interactions among layers must themselves
  be constrained and proved for *every* partition;
* even uniform clones, bounded-type/bounded-ratio even clones, and a bounded
  or weighted-sparse cyclic quotient are already linear;
* private cycle-port gadgets with bounded cost per new vertex over a linear
  base cannot amplify the ratio, and 2-sum lower bounds must survive the
  mixing exhibited in §2.1;
* odd singleton parity alone is compatible with a forest \(T\)-join of at
  most \(n-c(G)\) edges. Any stronger cut-based argument must constrain the
  cycles jointly rather than count only independent odd-cut requirements.

Possible remaining directions include high-codegree graphs with genuinely
unbounded clone-size scales, nonprivate ports, or globally interacting
cut constraints. These are research directions, not claims that any such
family works. In particular, the nonmonotonicity example in §3.2 prevents
using the even-clone theorem by merely embedding an arbitrary graph.

From `/workspace/leanproject`, run:

```sh
python3 -u Submission/Counterfamily184ResearchVerify.py
python3 Submission/Counterfamily184ResearchField.py
```

The scripts use only the Python standard library. Run them without `-O`,
since the verifier uses assertions. It checks actual edge sets, absence of
repeated vertices in each cycle, disjointness, and full coverage. Its main
diagnostics are:

* 503 small path/cycle-square lifts and bicliques, 380 longer path factors
  through 102 interfaces, and eight independently searched small
  two-Hamilton factorizations; the latter are finite certificates, not a
  substitute for BFM;
* 4,096 actual even-clone partitions, covering all 1,024 five-vertex base
  graphs at each uniform clone size \(s=2,4\), and all 512 subgraphs of
  \(K_{3,3}\) with four even rectangular size pairs;
* 2,386 unequal cyclic-orbit examples, exhausting all cross-offset sets
  for orbit lengths \(a,b\le10\);
* the multiscale construction materialized for \(k=2,\ldots,7\) and its
  counting identities checked exactly through \(k=80\);
* all 1,024 five-vertex graphs for local codegree sparsity, the parity of
  the forest correction across every cut, and the exact \(T\)-join plus
  circumference certificate in §1; exact integer checks of the girth
  constants in (29) for \(5\le g\le2000\); and disjoint-cycle and forest
  examples for the sharp orders in (25)–(26);
* Singer difference sets, actual girth-six witnesses and common-neighbor
  checks, gcd matching, and the finite optimum certificates in the table;
  the \(q=919\) degree barrier and the two cycles in (36);
* the strict 2-sum example, the singleton-port counterexample, four
  simultaneous port substitutions with a base singleton, and 36 odd-clone
  path parity examples (including small exact \(T\)-join checks).

The tested finite range is not used to infer any of (1)–(35); those claims
have the separate proofs above or are explicitly identified external
theorems. `Amplification184Research.md`, `LPGapResearch.md`,
`Product184Research.md`, `SplitTensor184Research.md`, and
`HierarchyRouter184Research.md` contain further no-go and LP/tensor
analysis not repeated here. The equal-orbit/circulant pairing, parity
reduction, and biclique facts overlap prior work as credited in the text.

`Submission/Spec.lean` was not modified. Its SHA-256 at verification is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
