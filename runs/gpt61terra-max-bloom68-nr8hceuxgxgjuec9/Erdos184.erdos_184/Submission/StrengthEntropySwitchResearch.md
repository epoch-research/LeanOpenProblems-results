# Erdős–Gallai: strength-level entropy and amortized cycle switches

## Status and scope

Let `tau(G)` be the minimum number of **edge-disjoint simple cycles and
singleton edges** in a partition of the edges of the finite simple graph
`G`. This is the combinatorial quantity in `Spec.lean`. No proof or
disproof of the universal `tau(G)=O(|V(G)|)` statement is obtained here;
in particular, no `sorry` in that file is filled. The results below are
paper proofs, not Lean formalizations. `Spec.lean` is unchanged.

The main points are:

1. Edge-strength levels have a **linear total rank budget**. At each level,
   the sum of inverse original edge strengths is at most the number of new
   strong components created at that level; these component increments
   telescope to `n-c(G)`. Thus an `O(n)` *mass* is available without paying
   `O(n)` separately at every scale. This is closely related to the known
   edge-strength budget from graph sparsification; no claim of literature
   priority is made.
2. The Shannon entropy of those levels is a different quantity. A precise
   tail identity and useful geometric-tail conditions give `O(n)` entropy,
   but an explicit linearly decomposable family has both global and
   vertex-conditional entropy `Theta(n log log n)`. It even has `O(n)`
   cycles whose removal leaves **maximum degree two**. Thus a universal
   `O(n)` entropy bound is false and is not necessary for clearing.
3. A deterministic switch and a randomized Hamilton-factorization give the
   concrete bound

   ```text
   tau(G) <= tau(S) + tau(G[I]) + u + s - 1
             + (sum_{v in I} t_v^2)/(s - 1),
   ```

   for an even clique core `X`, subject to explicit edge-disjoint pairing
   hypotheses on `S` and `t_v` below. The last term is a **second-moment
   switch budget**, not one linear charge per level. A simple dyadic
   Carleson condition makes it `O(s)` even when there are `Theta(s log s)`
   paired cross edges.
4. The switch proves a nontrivial clearing theorem for an arbitrary
   subfamily of dyadic star attachments to a clique: at most `435n` cycles
   leave at most `n/2` vertices of degree greater than `1740`. For the full
   attachment family there is an elementary construction with at most
   `4N/3` cycles leaving **maximum degree at most one**, where `N` is the
   core order. Yet separating its original edge-strength levels requires
   `Theta(n log n)` singleton pieces. The core clique has low-degree
   outside vertices, so a linear *minimum-degree* theorem does not apply to
   the entire graph.

The only non-elementary input used in the arbitrary-subfamily version is
the Pósa-type lemma cited precisely in Section 5. The full-family
construction, the entropy examples, and the switch inequalities use only
an explicit Walecki factorization and elementary counting. These restricted
results do not establish the missing universal clearing lemma.

## 1. A telescoping strength-level budget

For an edge `e` of a graph `G`, define its **strength** `kappa_G(e)` as the
largest integer `k` for which some subgraph containing `e` is
`k`-edge-connected. Here a graph with at least two vertices is
`k`-edge-connected if each of its nontrivial cuts has at least `k` edges;
we allow labelled parallel edges in temporary quotient graphs. Every edge
has strength at least one, and in a simple `n`-vertex graph its strength is
at most `n-1`.

**Lemma 1 (inverse-strength budget).** For every loopless finite multigraph,

\[
        \Phi(G):=\sum_{e\in E(G)}\frac1{\kappa_G(e)}
        \le |V(G)|-c(G).                                      \tag{1}
\]

**Proof.** Start with each connected component. In every current connected
subgraph `H` with at least two vertices, choose a minimum cut of size
`lambda(H)` and split its vertex set along that cut. Every cut edge `e`
has original strength at least `lambda(H)`, because `H` itself is a
witness. Thus the inverse-strength sum of that cut is at most one. Continue
inside the two induced sides, treating disconnected sides componentwise.
There are at most `|V(G)|-c(G)` nonzero binary splits. Each edge is charged
exactly once, at the first split separating its ends. This proves (1). ∎

For each integer `k>=1`, let `Pi_k` be the partition of `V(G)` into the
connected components of the subgraph formed by all edges of strength at
least `k`, with isolated vertices included. Each nontrivial member of
`Pi_k` is itself `k`-edge-connected. To see this, the union of two
`k`-edge-connected subgraphs with a common vertex remains
`k`-edge-connected; join all witnesses for the high-strength edges along
component paths. Moreover, every original edge whose endpoints lie in one
member of `Pi_k` also has strength at least `k`: add it to that member's
witness.

Write

\[
 L_j=\{e:2^j\le\kappa_G(e)<2^{j+1}\},\qquad
 r_j=|\Pi_{2^{j+1}}|-|\Pi_{2^j}|.
\]

**Theorem 2 (level-by-level rank inequality).** For each `j`,

\[
 \boxed{\quad
 \sum_{e\in L_j}\frac1{\kappa_G(e)}\le r_j,
 \qquad \sum_{j\ge0}r_j=n-c(G).\quad}                         \tag{2}
\]

**Proof.** Put `k=2^j` and `K=2k`. Contract each member of `Pi_K`, retain
the labelled edges of `L_j`, and discard loops. There are no loops:
otherwise an `L_j` edge would have both ends in a `K`-strong component and
would itself be `K`-strong. The resulting multigraph `Q_j` has
`|Pi_K|` vertices and `|Pi_k|` components: within each `k`-strong parent,
the retained edges connect its `K`-strong children.

Crucially, each quotient edge has the **same** strength in `Q_j` as its
original edge. For one direction, contract a strength-witnessing original
subgraph for `e`. Its every edge has strength at least `k`; the edges of
strength at least `K` are contracted and all others survive in `Q_j`.
Contraction does not decrease cut connectivity, and the image of `e` is
not a loop. For the reverse direction, lift a connectivity witness in
`Q_j` by replacing each quotient vertex with its full `K`-strong component
(singletons are permitted). A cut splitting one lifted component has at
least `K` internal edges; otherwise it is a cut of the quotient witness.
A quotient witness of connectivity at least `K` would therefore make `e`
`K`-strong, a contradiction. For its actual connectivity `ell<K`, the
lift is `ell`-edge-connected. Hence strengths agree.

Apply (1) to `Q_j`, giving the first inequality. Since `Pi_1` is the
ordinary component partition and `Pi_k` is the singleton partition for
large `k`, the `r_j` telescope exactly to `n-c(G)`. ∎

The argument also works for any increasing sequence of integer strength
thresholds, not just powers of two. It is important that all strengths in
(2) are those of the **original** graph; deleting cycles can decrease
strengths and increase the remaining inverse weights.

## 2. When is level entropy `O(n)`?

Let

\[
 a_{v,j}=\sum_{\substack{e\ni v\\ e\in L_j}}\frac1{\kappa_G(e)},
 \qquad a_v=\sum_j a_{v,j}.
\]

Define the vertex-conditional and global edge-level entropies by

\[
 \mathsf H_V(G)=\sum_{v,j:a_{v,j}>0}
     a_{v,j}\log\frac{a_v}{a_{v,j}},\qquad
 \mathsf H_E(G)=\sum_{j:\Phi_j>0}
     \Phi_j\log\frac{\Phi}{\Phi_j},                            \tag{3}
\]

where `Phi_j=sum_{e in L_j} 1/kappa_G(e)`, `Phi=sum_j Phi_j`, and
`0 log 0` is zero. The logarithm is natural. These are **not** the same
as the mass (1). If `n>=2`, there are at most `ceil(log_2 n)` nonempty
levels. Shannon's maximum-entropy inequality and (1) give

\[
 \mathsf H_V(G)\le 2(n-c(G))\log\lceil\log_2 n\rceil,\qquad
 \mathsf H_E(G)\le (n-c(G))\log\lceil\log_2 n\rceil.           \tag{4}
\]

There is a useful exact condition, not just the upper bound (4). For `t>=0`
put

\[
 M_G(t)=\sum_{\substack{v,j:a_{v,j}>0\\a_{v,j}\le a_v e^{-t}}}a_{v,j}.
\]

Then the layer-cake identity is

\[
 \boxed{\quad \mathsf H_V(G)=\int_0^\infty M_G(t)\,dt.\quad}  \tag{5}
\]

Indeed, each summand contributes its weight for exactly
`log(a_v/a_{v,j})` units of `t`. Thus a graph family has uniformly `O(n)`
conditional entropy **if and only if** the normalized integrals in (5) are
uniformly bounded. For example, any uniform bound
`M_G(t) <= C n/(1+t)^(1+epsilon)` gives `H_V <= Cn/epsilon`. Analogous
statements hold for `H_E` with `Phi_j` in place of `a_{v,j}`.

A readily checkable sufficient condition is a bounded number of locally
geometric modes. Suppose fixed `A>=1`, `0<rho<1`, and integer `q>=1` work
for every vertex `v` with `a_v>0`: there are level indices
`j_{v,1},...,j_{v,q}` for which

\[
 a_{v,j}\le A a_v\sum_{b=1}^q\rho^{|j-j_{v,b}|}.               \tag{6}
\]

Then `H_V=O_{A,rho,q}(n)`. To prove this, compare the distribution
`a_{v,j}/a_v` to the probability distribution on all integer levels

\[
 p^*_{v,j}=\frac{1-\rho}{q(1+\rho)}
             \sum_{b=1}^q\rho^{|j-j_{v,b}|}.
\]

Nonnegativity of relative entropy bounds `H(a_{v,*}/a_v)` by

\[
 \log\frac{q(1+\rho)}{1-\rho}
 +\log(1/\rho)\sum_j\frac{a_{v,j}}{a_v}
                    \min_b|j-j_{v,b}|.
\]

By (6) the last moment is at most
`2 A q rho/(1-rho)^2`. Sum with weights `a_v` and use
`sum_v a_v=2 Phi <=2n`. This condition is sufficient, not necessary:
even two very distant occupied levels have bounded entropy.

The next construction shows that neither (1), nor (2), nor actual strong
clearing implies `H_V=O(n)` or `H_E=O(n)`.

### A sharp entropy counterexample which is easy to clear

Let `N=2^h`, `h>=4`, `t=h-2`, and let the core `X` be a clique `K_N`.
For every `j=1,...,t`, partition `X` into aligned blocks of size `2^j`.
For each block add `2^(j-1)` new independent outside vertices, each
adjacent to **every** core vertex of that block and to no other vertex.
Different blocks and levels use different outside vertices. The total order
is

\[
 n=N+Nt/2=N(1+t/2).                                             \tag{7}
\]

An outside vertex at level `j` has degree `2^j`; each of its edges has
strength exactly `2^j`. The upper bound is its degree. For the lower bound,
the induced graph on `X` and that one outside vertex has minimum cut
`2^j`: a cut splitting the clique has at least `N-1` edges, and a cut
isolating the outside vertex has exactly `2^j`. Every core edge has
strength exactly `N-1`: the clique witnesses the lower bound, while a
subgraph of minimum degree at least `N` can contain no outside vertex
(their degrees are at most `N/4`) and cannot lie in `K_N`.

There are `N/2` outside vertices per level, so every low level has
`Phi_j=N/2`; the core level also has mass `N/2`. Therefore

\[
 \mathsf H_E(G)=\frac{N(t+1)}2\log(t+1).
\]

At each core vertex the core mass is 1 and each of the `t` low-level masses
is 1/2. Each outside vertex sees only one level. Consequently

\[
 \mathsf H_V(G)=N\left[\log(1+t/2)+\frac t2\log(t+2)\right]
               =\Theta(n\log\log n).                           \tag{8}
\]

The same order holds for `H_E`. The rank increments are `r_j=N/2` at
each low level and `r_(h-1)=N-1` at the core level, so even their Shannon
entropy is `Theta(n log log n)`. (At threshold `2^j`, the core and all
outside vertices of degree at least `2^j` form one strong component; the
remaining outside vertices are isolated.) Nevertheless the graph clears
very easily. For `j>=2` each level is a disjoint union of copies of
`K_{2^j,2^(j-1)}`, both sides even. Each copy partitions into `2^(j-1)`
cycles; hence each such level costs `N/2` cycles. At `j=1` use the `N`
star edges as singletons. Partition `K_N` into `(N-2)/2` Hamilton cycles
and a perfect matching. All residual degrees are at most 2: every core
vertex has one `j=1` singleton and one clique-matching singleton, every
`j=1` outside vertex has degree two, and all other outside vertices are
cleared. The number of cycles is `Nt/2-1 < n`, and

\[
 \tau(G)\le n+N/2-1.                                           \tag{9}
\]

The biclique partition just used is elementary. For even `a<=b`, label
one side `a_0,...,a_(a-1)` and the other `b_0,...,b_(b-1)`. For each
`j=0,...,b/2-1`, cycle through

\[
 a_{2i},\ b_{2(j+i)},\ a_{2i+1},\ b_{2(j+i)+1}
 \quad(i=0,...,a/2-1),
\]

with the `b`-pair index modulo `b/2`, and close the cycle. These `b/2`
cycles are simple and partition all edges.

## 3. An exact edge-preserving switch and a second-moment bound

The basic operation does not assume a clique. Let `X,I` be disjoint,
let `H=G[X]`, and let `B` consist of the edges between them. Suppose the
edges of `H` have a partition into a family `C` of simple cycles and a
singleton edge set `F`. For each `v in I`, choose a matching `M_v` of
edges **of H** with endpoints in `N_B(v)`. The `M_v` must be pairwise
edge-disjoint as sets of core edges. Put

\[
 S=\bigcup_{v\in I}M_v,\quad t_v=|M_v|,\quad
 u=\sum_{v\in I}(d_B(v)-2t_v),
\]

and

\[
 R=\sum_{v\in I}\sum_{C\in\mathcal C}
             (|M_v\cap E(C)|-1)_+.                              \tag{10}
\]

**Theorem 3 (deterministic switch).** Under these hypotheses,

\[
 \boxed{\begin{aligned}
 \tau(G)\le{}&\tau(G[I])+\tau(S)+u+|\mathcal C|\\
              &+|F\setminus S|+2|F\cap S|+R.
 \end{aligned}}                                                 \tag{11}
\]

In particular, if `F` is disjoint from `S` and `u=0`, **every** cross
edge is contained in one of the output cycles.

**Proof.** In each core cycle replace every edge `xy in M_v` by the
2-edge path `x-v-y`. Matching disjointness ensures that all replaced core
edges are distinct and all new cross edges are distinct. The result is a
closed trail: core vertices occur once, but an outside vertex `v` may
occur `|M_v intersect E(C)|` times. Split this edge-simple closed trail at
repeated vertices into simple cycles. It produces at most
`1+sum_v (|M_v intersect E(C)|-1)_+` cycles; each split decreases the
repeated-vertex surplus by at least one. No new graph edge is introduced.

The replaced original core edges are precisely the `S` edges on core
cycles; decompose **all** of `S` separately. If `xy in F intersect S`,
omit the base singleton `xy` and make the two cross edges through its
owner `v` singletons. Keep every `F\S` edge as a singleton, and make all
`u` unpaired cross edges singletons. Finally partition `G[I]` independently.
These pieces are edge-disjoint and cover every edge. Their count is (11).
In the stated special case no cross edge was left out of the modified
core cycles. ∎

Now take `H=K_s`, where `s>=4` is **even**. Walecki's factorization gives
`(s-2)/2` Hamilton cycles and one perfect matching `F`, and random
permutation of its vertices gives

\[
 \Pr(e\in F)=\frac1{s-1},\qquad
 \Pr(e,f\text{ lie in the same Hamilton cycle})=\frac2{s-1}      \tag{12}
\]

for distinct disjoint core edges `e,f`. The second identity follows by
counting: a Hamilton cycle contains `s(s-3)/2` unordered pairs of disjoint
edges, while `K_s` has `3 binom(s,4)` such pairs overall. A concrete
Walecki factorization is given in Section 4.

Since `(q-1)_+ <= binom(q,2)`, averaging (11) and using (12) yields

\[
 \boxed{\quad
 \tau(G)\le\tau(G[I])+\tau(S)+u+s-1
           +\frac{\sum_{v\in I}t_v^2}{s-1}.
 \quad}                                                        \tag{13}
\]

The expectation of the extra matching term is `|S|/(s-1)` and the
expectation of the collision bound is
`2 sum_v binom(t_v,2)/(s-1)`; together they equal the last term in (13).
Thus one factorization satisfies the displayed bound. This is a genuine
partition, not an overlapping cover.

For a concrete multiscale consequence define

\[
 T_j=\sum_{v:\,2^j\le t_v<2^{j+1}}t_v.
\]

If `T_j<=A s` for every `j`, then, because `t_v<=s/2`,

\[
 \frac{\sum_v t_v^2}{s-1}
 \le\frac{2As}{s-1}\sum_{2^j\le s/2}2^j
 \le 2As.                                                       \tag{14}
\]

So (13) is linear whenever `tau(S)`, `tau(G[I])`, and `u` have linear
budgets. The important point is that every level can carry `Theta(s)`
paired edges, giving `Theta(s log s)` in total, while the switch cost
sums **geometrically**, not as `Theta(s)` per level. An equivalent
square-tail test is
`sum_v t_v^2 = sum_{k>=1} (2k-1)|{v:t_v>=k}|`.

A more general conditional version may be useful for nonclique reservoirs:
if a distribution on core cycle/singleton partitions has expected base
cost at most `K|X|`, each `e in S` is a singleton with probability at most
`beta/|X|`, and each pair of distinct disjoint edges in the same `M_v`
shares a cycle with probability at most `alpha/|X|`, then (11) gives the
additional expected cost at most
`(beta |S| + alpha sum_v binom(t_v,2))/|X|`. The existence of suitable
reservoirs, edge-disjoint pairings, and a linearly decomposable `S` in
arbitrary graphs is **not** proved.

## 4. A linear-entropy example where strength-local decomposition fails

Let `N=2^h`, `h>=4`, and `t=h-2`. Take a clique `X=K_N`. For each
`j=1,...,t` and each aligned block of `2^j` core vertices add **one**
outside vertex adjacent to all vertices in that block. Outside vertices
are independent. There are `N/2^j` outside vertices at level `j`, and

\[
 n=2N-4,\qquad |E(L_j)|=N,\qquad \Phi_j=r_j=N/2^j.             \tag{15}
\]

The strength assertions follow exactly as in Section 2. In particular the
core has strength `N-1` and is not in a low level. Each `G[L_j]` is a
vertex-disjoint union of stars. It has no cycles and needs exactly `N`
singleton pieces if treated independently. Therefore a level-local
partition costs `Nt=Theta(n log n)`. The obstruction is not just an
artifact of forbidding mixed cycles: at the largest low level `r_t=4`, but
one outside vertex has degree `N/4`, so **any** cycle/edge partition
covering that level needs at least `N/8` pieces. No `O(r_j)` per-level
piece guarantee, even allowing other levels as connectors, is possible.

Both entropies are nevertheless `O(n)`. For each core vertex,
`a_core=1` and `a_j=2^(-j)` at the low levels, so its local entropy is at
most `4 log 2`; each outside vertex has entropy zero. Globally the level
masses are geometric, plus the core mass `N/2`. Thus neither the linear
inverse-strength budget nor its bounded entropy permits levelwise
singletonization. We now show that switching across levels repairs this
particular obstruction.

### An elementary global switch for the full family

For each star `v` at level `j`, choose a perfect matching `M_v` on its
`2^j` core neighbors. At every level these matchings must cross the two
halves of each aligned `j`-block. Edges at different levels then have
different highest differing binary coordinate and are disjoint. Choose
matchings as follows.

* For odd `j`, choose any crossing perfect matching in each block.
* For even `j`, consider a `j`-block with left and right halves. Enumerate
  the `j-1` matching edges in the left half as `(a_i,b_i)` and in the
  right half as `(c_i,d_i)`, for `i=0,...,2^(j-2)-1`. Put in the `j`
  matching the crossing edges `b_i c_i` and `d_i a_(i+1)`, with the
  index cyclic.

The `j-1` and `j` matchings together form the single cycle
`a_0 b_0 c_0 d_0 a_1 b_1 c_1 d_1 ...` on that `j`-block. Thus
`S=union_v M_v` partitions into

\[
 \sum_{r=1}^{\lfloor t/2\rfloor}\frac{N}{4^r}<\frac N3
 \quad\text{cycles},
\]

plus one perfect matching `M_t` if `t` is odd.

Let `F'` be the perfect matching that flips binary coordinate `t`. It joins
different `2^t` blocks, so it is disjoint from `S`; every star block is a
transversal of `F'` (contains at most one vertex of each `F'` edge).
Factor `K_N-F'` into `(N-2)/2` Hamilton cycles. For completeness, label
core vertices by `infinity` and `Z/(N-1)`. The `N-1` perfect matchings

\[
 F_i=\{\{\infty,i\}\}\cup
     \{\{i+x,i-x\}:1\le x<N/2\}
\]

partition the clique; pair consecutive matchings to get Hamilton cycles
and leave one matching. For the Hamilton claim, the two matchings act on
finite vertices by reflections in `i` and `i+1`. Any alternating component
not containing `infinity` would be closed under their composition, translation
by 2 modulo the odd number `N-1`; it would therefore contain every finite
vertex, including a neighbor of `infinity`, a contradiction. Relabel to make
the leftover matching `F'`.

Randomize the factorization by a uniformly random permutation preserving
`F'`: permute its `N/2` pairs and independently swap their endpoints. If
`e,f` have endpoints in four distinct `F'` pairs, this group is transitive
on such unordered pairs of edges. There are
`48 binom(N/2,4)` choices. Each base Hamilton cycle contains at most
`N(N-3)/2` unordered disjoint edge pairs. Consequently

\[
 \Pr(e,f\text{ share a base cycle})
 \le \frac{2(N-3)}{(N-4)(N-6)}\le\frac4N \quad(N\ge16).      \tag{16}
\]

All pairs within one `M_v` satisfy the transversality requirement. Since

\[
 \sum_v\binom{t_v}{2}
 =\frac N4(2^t-1-t)\le\frac{N^2}{16},                            \tag{17}
\]

some factorization has collision count at most `N/4`. Apply the switch
from Section 3. It uses all cross edges in cycles and costs at most
`(N-2)/2+N/4` modified core cycles, in addition to the `<N/3` cycles of
`S`.

If `t` is even, only `F'` remains: maximum residual degree is one and the
number of cycles is `<13N/12`. If `t` is odd, `F' union M_t` is a
2-regular simple graph, a union of at most `N/4` even cycles; adding those
clears **every** edge in fewer than `4N/3` cycles. Thus uniformly

\[
 \boxed{\text{at most }4N/3\text{ cycles leave max degree }1,
 \qquad \tau(G)\le19N/12.}                                     \tag{18}
\]

This is an explicit example of cross-level switch amortization; it is not
a universal theorem. The only random choice is a finite permutation, so the
expectation argument is an existence proof.

## 5. Arbitrary subfamilies of the dyadic attachments

Retain the clique `K_N`, `N=2^h>=16`, but choose **any subset** of the
outside star vertices from Section 4. The neighborhoods of selected vertices
remain their full aligned blocks; there is at most one selected vertex per
block and level. The graph order is denoted `n`.

For the selected star at level `j`, pair core neighbors by flipping bit
`j-1`. These matchings are edge-disjoint and their union `S` is a subgraph
of the hypercube `Q_h`. The fixed matching `F'` that flips bit `t=h-2` is
disjoint from `S`, and each star's matched vertices occupy distinct `F'`
pairs. The collision calculation (16)–(17) still gives `R<=N/4` for some
factorization of `K_N-F'`. All cross edges then lie in modified cycles.

It remains to bound `tau(S)`. Every `U` of size `u` in a hypercube satisfies

\[
 e_{Q_h}(U)\le\tfrac12u\log_2 u\le u^{3/2}.                    \tag{19}
\]

For a proof, let `Z` be uniform on `U`. Conditional on all other
coordinates, coordinate `i` has entropy `log 2` exactly when the
coordinate-`i` neighbor is also in `U`, and zero otherwise. The sum of
these conditional entropies is at most `H(Z)=log u`. This proves the first
inequality; the second is elementary. Hence (19) also holds for all
subgraphs of `Q_h`.

Use the standard Pósa lemma: if a graph has no cycle longer than `3r`, it
has a nonempty `A` with `|A|<=r` and `|N(A)|<=2|A|` (CFS14,
`/corpus/src/1310.0632/1310.0632.tex`, Lemma at lines 53–59). For any
residual `H subset S` with `m>N` edges, pruning vertices of degree below
`d=m/N` leaves a nonempty subgraph of minimum degree at least `d`. If `L`
is its circumference, Pósa applied with `r=ceil(L/3)` yields
`U=A union N(A)`, with `|U|<=L+2<=3L` and

\[
 d|U|/6\le e_H(U)\le |U|^{3/2},\qquad L\ge d^2/108.           \tag{20}
\]

Greedily remove longest cycles. In the band
`2^i N < m <= 2^(i+1)N`, each removed cycle has length greater than
`4^i/108`. Total edges removed by cycles starting in that band are at most
`2^i N+N <= 2^(i+1)N`, allowing for the last cycle's overshoot. Thus
there are at most `216N/2^i` such cycles. Summing costs at most `432N`;
make the final at-most-`N` edges singletons. Hence

\[
                       \tau(S)\le433N.                          \tag{21}
\]

Combining the modified core cycles, (21), and the reserved matching `F'`
gives fewer than `435N` total pieces. In that partition all outside edges
are on cycles. Removing the cycles leaves at most `435N` singleton edges,
so for `B=1740` the number of vertices with degree greater than `B` is at
most `870N/1741<N/2<=n/2`. We have proved:

> **Theorem 4 (restricted fixed-fraction clearing).** For every graph in
> this arbitrary-subfamily class, at most `435n` edge-disjoint cycles
> leave at most `n/2` vertices of residual degree greater than `1740`.
> In fact `tau(G)<435N<=435n`, and the outside vertices can all be cleared
> completely before processing the residual core.

This is a real, hereditary-in-the-star-selection class theorem, but it is
not the requested statement for arbitrary graphs: the full clique core and
the special block pairings are essential hypotheses.

## 6. What is still missing

* The universal inverse-strength mass and rank budgets do not pay for a
  cycle merely because its edges have one strength level. The forest
  example has finite entropy and `sum_j r_j=O(n)`, yet already one level
  requires `Omega(n)` pieces while its `r_j` is 4. Cycles must be allowed to
  share the cost of several levels, or a different congestion potential is
  needed. The deterministic switch provides such an amortization only
  when its concrete reservoir and pairing hypotheses are met.
* The raw entropy hypothesis is **not universal**, even for graphs with a
  very strong clearing. Thus a proof cannot silently assert that every
  graph has `O(n)` entropy, and an entropy-charging proof has to explain how
  it avoids or pays for the high-entropy biclique family in Section 2.
* The second moment and edge-disjoint-matching hypotheses in (13) are
  sufficient, not necessary. For a clique of even order `s` joined
  completely to `s` independent vertices, perfectly pairing all outside
  vertices would require `s^2/2` distinct core matching edges, more than
  the `binom(s,2)` available. Even if one outside vertex is discarded and
  the remaining `s-1` use a 1-factorization of `K_s`, the second-moment
  term is `s^2/4`, while a direct partition of `K_s` and `K_{s,s}` uses
  only `3s/2-1` pieces. A proof for arbitrary graphs must adapt the
  reservoir/pairings or use another switch; the displayed random bound
  alone is insufficient.
* An arbitrary graph need not contain a large clique core. Adding missing
  clique edges and later deleting them is invalid without an additional
  overlap-to-partition argument: deleting those edges can break cycles into
  many paths. A useful generalization would need an **actual** core with a
  suitable factorization distribution and a controlled, edge-disjoint
  auxiliary graph `S`, with total cost amortized over all cores.
* CFS14's `O(n)` cycles leaving at most `n^1.9` edges do not imply the
  desired fixed-fraction bounded-degree conclusion. A `2 floor(n^0.9/2)`-
  regular circulant already has `O(n^1.9)` edges while every degree tends
  to infinity; the empty packing meets that edge-count condition. This is
  a gap in the guarantee, not a counterexample to finding a better packing.

In particular, no assertion is made that the bounded-entropy condition or
the switch hypotheses hold for every graph. The universal statement in
`Spec.lean` remains unresolved by this work. CFS14 gives the general
`O(n log log n)` upper bound; no claim is made here that it is the latest
known bound, since the cited Bucić–Montgomery article was not available in
the local corpus.

## Verification

Run from `/workspace/leanproject`:

```text
python3 Submission/StrengthEntropySwitchVerify.py
```

The standard-library script exhausts all 1,100 labelled graphs on at most
five vertices, checks the inverse-strength and per-level rank inequalities
with rational arithmetic, and independently recomputes all 5,325
contracted quotient edge strengths. It exhausts relabelled Walecki
factorizations on 4, 6, and 8 vertices and fixed-matching automorphisms on
8, 10, and 12 vertices. It checks (19) for every nonempty subset of `Q_4`
using integer arithmetic. For 80 further random clique-core switch
instances, including unmatched and outside edges, it checks all 720
factorization relabellings, the exact average in (13), and an actual edge
partition. It constructs the entire switched partition, checks every edge
exactly once, and checks the claimed residual degrees for full and randomly
chosen partial star families with `h=4,5,6,7`. It also materializes the
high-entropy biclique family, its cycle partition, and its maximum-degree-two
residual for the same `h`. In a separate NetworkX check,
`k_edge_subgraphs` independently confirms all 152 strengths in the
28-vertex full-star example: 16 edges each have strengths 2 and 4, and 120
core edges have strength 15. These are finite checks; the infinite statements
are the proofs above.

Separately, `lake env lean Submission/GreedyUpper184.lean` succeeds and its
printed axioms are the usual `propext`, `Classical.choice`, and `Quot.sound`.
That checks an existing unconditional `O(n log n)` result, **not** the new
paper proofs or the conjectured linear bound.

The original file's SHA-256, both before and after this work, is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
