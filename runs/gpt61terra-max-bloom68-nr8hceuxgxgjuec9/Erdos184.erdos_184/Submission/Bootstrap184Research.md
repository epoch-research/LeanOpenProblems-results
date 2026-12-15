# Bootstrap 184: Boolean-product saturation and induced-obstruction barriers

## Status and scope

**The global Erdős–Gallai cycle/edge partition conjecture is not resolved.**
No superlinear family is constructed, and no universal linear bound is
proved. `Submission/Spec.lean` is untouched. Throughout, all graphs are
finite and simple, and

\[
 \tau(G)=\min\{\text{number of simple cycles and singleton edges in an
 edge partition of }G\},\qquad r(G)=\tau(G)/|V(G)|
\]

for nonempty vertex sets. A cycle is vertex-simple. Isolates cost zero. All
estimates below are about literal edge partitions, not covers, Euler tours,
or sums of possibly overlapping local optima.

The principal results are:

* **A weaker amplification would already suffice.** Under CFS, if an
  operation grows order at most by a fixed power per iteration and raises
  the normalized optimum by a positive, nondecreasing, unbounded function
  of that optimum, then the original linear conjecture follows. A slowly
  growing, ratio-preserving local-obstruction lemma is also sufficient;
  neither hypothesis is proved here.
* **Two new product obstructions.** For both the OR product and the XOR
  product, powers of *every fixed seed*, including seeds with isolates, have
  a linear partition uniformly in the exponent. More strongly, there is
  one absolute `C0` such that products of `t >= 8M^2` factors, each with
  at least one edge and order at most `M`, have at most `C0 N` pieces,
  where `N` is the product order; the factors may vary and may have
  isolates. Arbitrarily many edgeless factors may also be added, provided
  at least `8M^2` factors have an edge: an explicit independent-clone lift
  costs at most `3s/2` pieces per original piece for clone multiplicity
  `s`. In particular, every `m`-vertex seed has both `t`th powers bounded
  by `C0 m^t` for `t >= 8m^2`. The uniform statement uses the previously proved
  anchored-core lemma from `DenseCore184Research.md`, in addition to CFS.
  No analogous uniform bound is asserted at **all** exponents: at `t=1`
  it would be the conjecture.
* **Exact power limits for every seed.** For any fixed seed with an edge,
  the normalized OR optimum tends to `1/2` or `1`. For isolate-free XOR
  seeds, the limit is `1/4`, `1/2`, or `3/4`, depending on parity and a
  precisely identified complete-bipartite exception. Isolated seed
  vertices can change the XOR limit: with `m` vertices and maximum degree
  `D`, the limit is `max(1/2,D/m)/2`, plus `1/4` exactly when `m` is odd
  and the seed has an odd-degree vertex. For instance, the all-odd seeds
  `K_{a,a^2}`, `a` odd, start arbitrarily close to `3/2`; their OR powers
  tend to `1` and their XOR powers to `1/4`. These limits use the proved
  dense Eulerian and weak-quasirandom theorems of
  Girão–Granet–Kühn–Osthus, not the general conjecture.
* **Finite exact controls.** `tau(P4 OR P4)=10<12=4 tau(P4)`, with six
  explicitly checked cycles and four singles. For `t>=2`,
  `K2 XOR ... XOR K2` has exact optimum `2^t/4`; all its partition pieces
  can be Hamilton cycles. These are actual optimum calculations, including
  the singleton alternative.
* **Induced-obstruction and deletion no-go.** Every `n`-vertex graph is an
  induced subgraph of an even graph obtained using at most `n/2` new vertices
  and at most `n` new edges, which itself has at most `n/2` cycles in an
  edge partition. Any induced-subgraph-monotone lower invariant is therefore
  at most `floor(n/2)`. More strikingly, deleting two degree-2 vertices,
  equivalently deleting the edges of one `C4`, can change the true optimum
  from 2 to an arbitrarily large `k` **even when both graphs are even**.
  The ambient graph is 2-connected. All mixed cycles and singleton edges
  are accounted for in the proof.
* A restricted statement saying that these especially easy even
  supergraphs remain linearly decomposable after deleting their private
  degree-2 helpers is **equivalent to the full conjecture**, not a free
  compactness step.

`Bootstrap184ResearchVerify.py` independently checks the displayed finite
partitions, exact combinatorial identities, and small base graphs. The
companion `Bootstrap184Research.lean` kernel-checks three **arithmetic**
lemmas only; it does not formalize the graph theorems or prove the
specification. No claim of literature priority is made.

## 1. Inputs and what CFS really bootstraps

We use the following already established results.

1. **CFS general bound.** For some absolute `A`, every `h`-vertex graph
   satisfies
   \[
      \tau(G)\le A h\bigl(1+\ln\ln\max\{e^e,h\}\bigr).             \tag{1}
   \]
   This is the order form of Conlon–Fox–Sudakov, *Cycle packing*,
   arXiv:1310.0632, `/corpus/src/1310.0632/1310.0632.tex:25-30`; their
   stronger form is in terms of average degree. The harmless truncation and
   added 1 handle small graphs.
2. **CFS minimum-degree bound.** There is an absolute `K` such that every
   `h`-vertex simple graph of minimum degree at least `alpha h` has
   `tau <= K alpha^(-12) h`; see the same source, lines 40–45. This includes
   singleton edges.
3. **Lovász path/cycle theorem.** Every `h`-vertex graph has an edge
   partition into at most `floor(h/2)` nontrivial simple paths and simple
   cycles. It is stated in CFS, lines 10–14. A one-edge path is allowed.
4. **Dense Eulerian theorems.** For every fixed `alpha,eta>0`, all
   sufficiently large `h`-vertex even graphs of minimum degree at least
   `alpha h` have an edge partition into at most `(1/2+eta)h` simple cycles.
   Moreover, for fixed `alpha,eta,p>0`, if such a graph is also weakly
   `(alpha/2,p)`-quasirandom, then it has at most `Delta/2+eta h` simple
   cycles. Weak quasirandomness here means that every vertex partition
   `S,T` with `|S|,|T|>=alpha h/2` has `e(S,T)>=p|S||T|`. These are
   Girão–Granet–Kühn–Osthus, *Path and cycle decompositions of dense
   graphs*, JLMS 104 (2021), theorems at
   `/corpus/src/1911.05501/Introduction.tex:110-143`. They are used only
   in Section 4.
5. **Anchored-core lemma.** For fixed `nu,kappa>0`, there is a constant
   `D(nu,kappa)` such that if a graph `J` on `N` vertices has a set `W` with
   `|W|>=kappa N`, `J-W` independent, and
   `delta(J[W])>=nu |W|`, then `tau(J)<=D(nu,kappa)N`.
   This is proved from CFS routing and cut-density results in
   `Submission/DenseCore184Research.md`, Lemma 2.1. Briefly, CFS partitions
   the actual dense core into boundedly many linearly large cut-dense parts;
   the bipartite endpoint lemma handles edges leaving each part, its short
   path/congestion lemmas close their paths in the corresponding core, and
   the residual core remains cut-dense. If a closing path meets its original
   path internally, their union is split into at most the closing-path length
   many **simple** cycles. All remaining edges, including singles, are
   explicitly included. The proof is not a consequence of simply applying
   the minimum-degree theorem to `W` and ignoring the periphery.

The basic fixed-seed product obstruction below uses only inputs 1–2; the
stronger seed-uniform eventual bound uses input 5 as well.

### 1.1 A lower-amplification criterion with only additive gain

Put `v(G)=max(e^e, |V(G)|)`. Let `a>=1`, `R>=0`, and let
`psi:[R,infinity)->(0,infinity)` be nondecreasing and unbounded. Suppose
that **for every** graph `G` with `r(G)>R`, one can find a graph `T(G)` with

\[
 v(T(G))\le v(G)^a,\qquad
 r(T(G))\ge r(G)+\psi(r(G)).                                      \tag{2}
\]

Then `r(G)<=R` for every graph, so the conjecture holds. This is a
conditional criterion, **not** a construction of `T`.

Indeed, if `r(G_0)>R`, iterate (2). The ratios are nondecreasing and
`r(G_j)>=r(G_0)+j psi(r(G_0))`, so they tend to infinity; the gains
`psi(r(G_j))` are consequently nondecreasing and unbounded. Their partial
sums grow faster than every linear function of `j`. But iteration of the
order bound and (1) gives

\[
 r(G_j)\le A\bigl(1+\ln\ln v(G_0)+j\ln a\bigr),                 \tag{3}
\]

a contradiction. Even `psi(x)=log log log x`, after a suitable positive
truncation, is enough; multiplicative growth is not necessary. In fact,
unboundedness is stronger than needed: if `psi` is positive and
nondecreasing and exceeds `A ln(a)` at even one value, the iteration
reaches that value and then has a constant gain contradicting (3). Thus a
constant gain `delta>A ln(a)` suffices, and for `a=1` any `delta>0`
suffices. The Lean file checks the final real-sequence contradiction for
the unbounded-gain version.

The example in the question follows as a separate, easier corollary: for a
fixed seed `G`, if `|V(F_t)|<=K_G |V(G)|^(b t)` and
`r(F_t)>=(r(G)/C)^t`, then `r(G)<=C`. The CFS upper bound on `r(F_t)` is
`O_G(log(t+2))`; the proposed lower bound is exponential when `r(G)>C`.

### 1.2 A precise local-obstruction scale (conditional)

Fix `c>0`. Suppose there is `R0` and a function `L(R)>=e^e` such that
for every graph `G` with `r(G)>=R0` there is an **induced subgraph** `H`
with

\[
 r(H)\ge c\,r(G),\qquad |V(H)|\le L(r(G)),\qquad
 \ln\ln L(R)=o(R).                                                \tag{4}
\]

Then the conjecture follows: if ratios `R=r(G)` were unbounded, (1) applied
to the witnesses would give `cR <= A(1+ln ln L(R))=o(R)`. More generally,
`ln ln L(R)<=theta R` eventually is sufficient whenever `theta<c/A`.
Conversely, CFS forces any witness of ratio at least `cR` to have order at
least `exp(exp(cR/A-1))` for all sufficiently large `R`. Thus a proposed
witness scale has to interact with that double-exponential threshold.

No assertion that (4) exists is proved here. Section 5 rules out an
important **persistent/monotone** way of trying to obtain such witnesses;
it does not rule out the one-way, high-global-ratio-to-local-witness
principle (4).

## 2. OR and XOR products: a no-go theorem

For finite simple graphs `F_i`, put `n_i=|V(F_i)|>=1` and
`N=product_i n_i`. Their **OR product** has vertex set `product_i V(F_i)`
and distinct words `x,y` are adjacent when at least one coordinate pair is
an edge of its factor. Their **XOR product** uses the same vertex set, but
requires an **odd** number of coordinate pairs to be edges. Both are simple:
there are no loops, and an unordered pair is included only once. Both
products are associative, so `F^{OR t}` and `F^{XOR t}` are unambiguous.
They are neither the ordinary tensor product nor, in general, the
Cartesian product.

**Theorem 2.1 (bounded-factor saturation).** If `n_i<=M` for all `i`, then
both products satisfy

\[
 \boxed{\tau(F_1 {\rm\ OR\ or\ XOR\ }\cdots F_t)
       \le K M^{12}N.}                                            \tag{5}
\]

If all factors are edgeless the product is edgeless. The bound remains
valid when factors have isolates and their sizes and edge sets vary.

**Proof.** Let `d_i(v)` be degree in `F_i`. For each word `x`, direct
counting over all words `y` gives

\[
 \begin{aligned}
 d_{\rm OR}(x)&=N-\prod_i(n_i-d_i(x_i)),\\
 d_{\rm XOR}(x)&=\frac12\left(N-\prod_i(n_i-2d_i(x_i))\right).     \tag{6}
 \end{aligned}
\]

For XOR, the difference between the numbers of even- and odd-parity
choices of `y` is the product of the factors `n_i-2d_i(x_i)`. The word
`y=x` is counted as a nonneighbor, as it should be.

A word all of whose coordinates are isolated in their factors is itself
isolated. Conversely, if `d_i(x_i)>=1` for some `i`, the OR degree is at
least `N/n_i`. For XOR,
`|n_i-2d_i(x_i)|<=n_i-2`, while every other absolute factor is at most its
order; (6) again gives degree at least `N/n_i`. Hence exactly the remaining
words are nonisolated, and the induced graph on them has minimum degree at
least `N/M`, at least `1/M` of its **own** order. Apply the CFS
minimum-degree theorem to that graph and restore its isolated vertices.
This proves (5). The theorem covers all singletons, and it constructs an
upper partition without assuming cycles stay in individual coordinate
layers. ∎

For a fixed seed `F` of order `m`, (5) says

\[
 \tau(F^{\rm OR\,t}),\ \tau(F^{\rm XOR\,t})
       \le K m^{12}m^t\quad(t\ge1).                              \tag{7}
\]

Consequently, if a nonnegative graph invariant `I` satisfies `I<=tau` and is
supermultiplicative for **either** product on all finite graphs, then
`I(F)^t<=K m^(12+t)` and taking `t`th roots gives

\[
 \boxed{I(F)\le |V(F)|\quad\text{for every }F.}                  \tag{8}
\]

This is not a universal linear upper bound for `tau`: the factor `m^12`
depends on the seed.

### 2.1 A uniform bound once the exponent is large

**Theorem 2.2 (uniform eventual saturation).** There is an absolute constant
`C0` such that the OR product and the XOR product of any graphs
`F_1,...,F_t`, each having **at least one edge** and at most `M` vertices,
satisfy

\[
 \boxed{\max\!\left\{\tau(F_1\mathbin{\rm OR}\cdots\mathbin{\rm OR}F_t),
        \tau(F_1\mathbin{\rm XOR}\cdots\mathbin{\rm XOR}F_t)\right\}
        \le C_0N,\qquad N=\prod_i|V(F_i)|,\quad t\ge8M^2.}        \tag{9}
\]

The factors may vary and may have isolated vertices. In particular, for
any `m`-vertex seed `F`, both `t`th powers satisfy `tau<=C0 m^t` for
`t>=8m^2`: the case of an edgeless seed is trivial. The theorem as stated
does not cover mixtures including edgeless factors; Section 2.2 extends it
when sufficiently many factors have an edge. Theorem 2.1 covers all such
mixtures with its `K M^12` factor.

**Proof.** Each factor has order `2<=n_i<=M`. For a word, call a
coordinate **active** if its entry is nonisolated in its own factor. Every
factor has at least two nonisolated vertices. Let `W` be the words with at
least `M` active coordinates, and let `B` be the other words. For a
uniformly chosen word, the number `X` of active coordinates is a sum of
independent Bernoulli variables, with mean `mu>=2t/M`. Since `t>=8M^2`,
`M<=mu/2`, so the multiplicative Chernoff bound gives

\[
 |B|/N=\Pr(X<M)\le e^{-\mu/8}\le e^{-t/(4M)}.                   \tag{10}
\]

Each active factor in (6) contributes at most `1-1/M` to the normalized
OR nonneighbor product and at most `1-2/M` to the absolute normalized XOR
signed product. Hence a word in `W` has OR degree at least
`[1-(1-1/M)^M]N>N/2`, and XOR degree at least
`[1-(1-2/M)^M]N/2>N/3`. Put `x=t/(4M)>=2M>=4`. In particular
`|B|<N/6`. Remove all edges internal to `B` and call the remaining graph
`J`. Then `B=V(J)\W` is independent, `|W|>=5N/6`, and

\[
 \delta(J[W])\ge N/3-|B|\ge N/6\ge |W|/6.
\]

The anchored-core lemma with `(nu,kappa)=(1/6,5/6)` gives
`tau(J)<=D(1/6,5/6)N`. It remains to pay for the **actual** induced graph
on `B`, not assume its optimum is monotone. CFS gives at most

\[
 A|B|\bigl(1+\ln\ln\max\{e^e,|B|\}\bigr)
 \le ANe^{-x}\bigl(1+\ln\ln N\bigr).                              \tag{11}
\]

Here `N>=2^t>=e^e`, `N<=M^t`, and, since `x>=2M`,
`t ln M <= tM=4M^2 x<=x^3`. Thus
`1+ln ln N <= 1+3 ln x <= e^x`: the last inequality follows from
`ln x<=x-1` and `e^x>=1+x+x^2/2`. So (11) is at most `AN`.
The edge sets of `J` and the exceptional induced graph partition the
product edges; combining their cycle/singleton partitions proves (9). ∎

A shorter bound, needing only the CFS minimum-degree theorem and not the
anchored-core lemma, applies when **every factor is isolate-free**: if
`t>=M`, then (6) gives minimum degree above `N/2` for the OR product and
above `N/3` for the XOR product. Consequently both have at most
`K 3^12 N` pieces, with an absolute constant. Unlike Theorem 2.2, this
isolate-free corollary does not require `t` as large as `8M^2`.

### 2.2 Arbitrary edgeless padding via an explicit clone lift

For `s>=1`, let `G[s]` be the independent `s`-clone blowup: every vertex is
replaced by `s` independent clones, and every original edge by a complete
bipartite graph between its two clone bags. We have the following lift for
**all** graphs and all clone multiplicities, even or odd:

\[
 \boxed{\tau(G[s])\le\tfrac32 s\,\tau(G).}                       \tag{11a}
\]

This does not give a universal linear bound for `G[s]`: the right-hand side
still contains `tau(G)`. It does show that arbitrary independent-clone
padding changes a known linear bound by only an absolute factor.

**Proof of (11a).** Lift an optimal edge partition of `G` piece by piece;
the resulting blown-up edge sets remain disjoint, although their vertex
sets can overlap. We explicitly lift each cycle or singleton to at most
`3s/2` simple cycles and singleton edges.

First consider a base cycle of length `ell>=3`, with clone labels in
`Z_s` and its interfaces directed cyclically. For each `r in Z_s`, choose
an offset `p_i(r)` on interface `i`, with each map `p_i` a permutation of
`Z_s`. For fixed `r` retain all edges from clone `x` in bag `i` to clone
`x+p_i(r)` in the next bag. All factors together partition the blown-up
cycle edges. The `r`th factor has precisely
`gcd(s, sum_i p_i(r))` vertex-simple cycles: each traversal of the base
cycle translates the clone label by the sum, and its orbits yield the
cycles.

* If `ell` is even, take offsets `(r,1-r,r,-r,...)`, the later entries
  being pairs `(r,-r)`. The sum is 1, so there are `s` cycles.
* If `ell` and `s` are odd, take `(r,r,1-2r,r,-r,...)`. Multiplication by
  2 is invertible modulo `s`, so these are permutations and there are
  again `s` cycles.
* If `ell` is odd and `s=2h` is even, take `(r,r,gamma(r),r,-r,...)`,
  where
  \[
    \gamma(r)=\begin{cases}1-2r,&0\le r<h,\\
                              2-2r,&h\le r<2h.\end{cases}
  \]
  The first branch runs through all odd residues, the second through all
  even residues, so `gamma` is a permutation. The sums are 1 and 2,
  respectively: the total is `h+2h=3s/2` simple cycles.

For a singleton edge, its blowup is `K_{s,s}`. Pair consecutive cyclic
perfect matchings; each pair is one Hamilton cycle. If `s` is even this
uses `s/2` cycles; if `s` is odd, singletonize the remaining matching,
using `(s-1)/2` cycles and `s` singleton edges. Thus the cost is at most
`3s/2` in either case, including `s=1`. Combining the lifted partitions
proves (11a). ∎

**Corollary (padding-stable saturation).** In either Boolean product,
suppose at least `8M^2` factors have an edge and each such factor has at
most `M` vertices. Arbitrarily many additional edgeless factors of
**arbitrary positive orders** are allowed. If `N` is the full product
order, the product has at most `(3C0/2)N` pieces.

Indeed, let `P` be the product of the edge-bearing factors and let `s` be
the product of the edgeless factors' orders. In an OR or XOR product an
edgeless coordinate contributes no adjacency bit, so the full product is
exactly `P[s]`. Apply (9) to `P` and then (11a). The result is a literal
edge partition, including the lifts of singleton edges, and bounds the
optimum regardless of mixed cycles in other partitions. In contrast, a
blanket version of (9) with `t` counting **all** factors of order at most
`M`, regardless of edge content, would already imply the conjecture: pad an
arbitrary `M`-vertex graph by `8M^2` one-vertex edgeless factors, which do
not change it.

In particular, for either operation and any `C>0`, the suggested lower
bound `r(F^{product t}) >= (r(F)/C)^t` cannot hold for all `t` when a seed
has `r(F)>C`. The upper partition bounds the optimum regardless of any
mixed cycles; it is not a claimed lower bound from local copies. For every
`0<C<3/2`, such an actual seed exists: Section 4.2 proves
`r(K_{a,a^2})->3/2` for odd `a`. For `C>=3/2`, the existence of a seed
above `C` is precisely part of the
unresolved global question. These are bounds for the **full** products,
not arbitrary subgraphs or edited products: `tau` is not edge-monotone,
and Section 5 exhibits an unbounded absolute effect from four deletions.

## 3. Explicit small product controls

### 3.1 XOR of edges

Let `F=K2`. The XOR power has vertices in `{0,1}^t`, with two words adjacent
exactly when their Hamming distance is odd. Therefore it is
`K_{2^(t-1),2^(t-1)}`. At `t=1`, its only piece is a singleton edge. For
`t>=2` the side size `s=2^(t-1)` is even. Pair consecutive cyclic perfect
matchings in this balanced biclique; each pair is a Hamilton cycle. Hence

\[
 \boxed{\tau(K_2^{\rm XOR\,t})=2^t/4\quad(t\ge2).}              \tag{12}
\]

The lower bound is `|E|/N`, since every cycle or singleton uses at most `N`
edges. Thus `r(K2 XOR K2)=1/4<1/2=r(K2)`. There is no unaccounted parity
cost: all degrees in (12) are even and the displayed partition is cycle-only.

### 3.2 An exact OR-square with singles

Let `F=P4` on `0,1,2,3` with consecutive edges. It is a forest, so
`tau(F)=3`. Label `(i,j)` by `4i+j` in `F OR F`; this graph has `16`
vertices and `78` edges. The following six cycles and four singleton edges
partition **all** its edges:

```text
0 6 15 11 12 8 7 9 10 5 14 13 4 2 1
1 7 14 8 4 9 2 11 5 12 13 10 6
1 5 9 8 15 2 13 11 6 7 10 3 4
0 9 14 10 4 5 2 3 6 13
1 8 6 9 15 14 3 7 11 10
0 7 2 6 5 8 13 9 12 1 14 11 4
singles: 0-5, 3-5, 10-12, 10-15
```

Each line is cyclic. For the lower bound, the four vertices
`{0,3,12,15}` have odd degree and form an independent set, so every
partition has at least four singleton edges. With at most nine pieces, if
there are at least five singles, at most `4*16+5=69` edges can be covered;
in general the bound is `16(9-s)+s<=69`, contradicting 78. Thus only
`s=4,c=5` could remain. The vertices `{5,6,9,10}` each have degree 12;
five cycles supply at most 10 incidences at each, so they collectively
need at least eight singleton incidences. Every one of the four singleton
edges must touch a different odd vertex, and the odd set is disjoint from
these four vertices, so they supply at most four such incidences. This is
impossible. The certificate therefore proves

\[
 \boxed{\tau(P4\ {\rm OR}\ P4)=10<12=|V(P4)|\tau(P4).}          \tag{13}
\]

This explicitly refutes normalized monotonicity under an OR square, not
only a hypothetical product inequality. The verifier checks every edge and
cycle in the display independently.

## 4. Sharp asymptotics for OR and XOR powers

### 4.1 Joint lower bounds and a near-complete-core lemma

For any `N`-vertex graph `Q` with `N>=1` and `p` odd vertices, let an edge
partition have `s` singletons and `c` simple cycles. Parity gives `2s>=p`;
each cycle has at most `N` edges, so

\[
 s+c\ge |E(Q)|/N+(1-1/N)p/2.                                    \tag{14}
\]

There is also a **joint degree/parity bound** that will be essential when
rare vertices have unusually high degrees:

\[
 \boxed{\tau(Q)\ge(\Delta(Q)+p-1)/2.}                             \tag{14a}
\]

Indeed, fix a maximum-degree vertex `v` and let `s_v` count the singles
incident with it. Every odd vertex other than `v` needs a singleton
incidence. Singles through `v` cover at most one such odd vertex; all
other singles cover at most two. Thus `p-1<=2s-s_v`. Also
`Delta(Q)<=2c+s_v`, since a simple cycle uses at most two edges at `v`.
Adding these inequalities proves (14a), even if cycles mix all parts of
`Q`. If `v` is even, replace `p-1` by `p`. The arithmetic in (14) and
(14a) is kernel-checked in the Lean companion; their graph-theoretic
hypotheses are proved here, not formalized there.

**Near-complete-core lemma.** Let `Q_N` be a sequence of `N`-vertex graphs
with a set `W_N` of `N-o(N)` vertices, each having degree at least
`N-q_N`, where `q_N=o(N)`. Suppose, in addition, that every nonisolated
vertex has degree at least `alpha N` for some fixed `alpha>0`. If `p_N` is
the number of odd vertices, then

\[
 \boxed{\tau(Q_N)=\tfrac12(N+p_N)+o(N).}                          \tag{15}
\]

**Proof.** The degree condition on `W_N` implies
`|E(Q_N)|=(1/2+o(1))N^2`, so (14) gives the required lower bound. For the
upper bound let `T` be the odd set, `p=|T|`, `W=W_N`, and choose a maximal
matching in `Q_N[T intersect W]`. Its unmatched vertices inside `W` are
independent, and each vertex of `W` has at most `q_N` nonneighbors, so
there are at most `q_N+1` of them. Let `U` consist of these vertices and
all odd vertices outside `W`. Then `u=|U|=o(N)`, and `u` is even.

Pair `U` arbitrarily. We join each pair by a length-3 path with all
internal vertices in `W`, mutually distinct and outside `U`, and avoiding
the matching edges. Each endpoint is nonisolated and has at least `alpha N`
neighbors; after excluding `V\W`, `U`, and the previously used internal
vertices, each has at least `alpha N/2` available neighbors. Choose
disjoint subsets of size at least `alpha N/10` in their neighborhoods.
Every vertex of `W` has only `o(N)` nonneighbors, so there are `Omega(N^2)`
edges between the subsets; one avoids the `O(N)` matching edges. Since
endpoints in `U` are unmatched and all internal vertices are private, the
paths and matching are edge-disjoint, and their union has maximum degree
at most 3.

The union has odd set exactly `T` and has `p/2+u` edges. Remove it as
singletons, and remove the isolated vertices, of which there are `o(N)`.
The remaining graph is even and has minimum degree at least `alpha N-3`,
a fixed positive fraction of its order. For each `eta>0`, the dense
Eulerian theorem gives at most `(1/2+eta)N` simple cycles. Restoring the
singletons and letting `eta` tend to zero proves (15). ∎

### 4.2 The OR parity table, including isolated seeds

Let `F` be a fixed `m>=2`-vertex graph with at least one edge; it may have
isolates. Write `o,e` for the numbers of odd- and even-degree vertices,
`z` for the number of isolates, and `N=m^t`. A uniformly random word has a
binomial number of active coordinates with mean `((m-z)/m)t`. By Chernoff,
all but `o(N)` words have at least half that many active coordinates. By
(6), each such word has OR degree at least

\[
 N\left(1-(1-1/m)^{(m-z)t/(2m)}\right)=N-o(N).
\]

Every nonisolated word has degree at least `N/m`, by Theorem 2.1. Thus the
near-complete-core lemma applies even when `z>0`. Moreover, exactly,

\[
 |T_t|=\begin{cases}o^t,&m\text{ even},\\ N-e^t,&m\text{ odd}.
       \end{cases}                                                 \tag{16}
\]

For example, when `m` is even, the OR degree is odd exactly when every
factor `m-d_F(x_i)` is odd, i.e. every `x_i` has odd degree. The odd-order
case is analogous. By (15),

| Seed parity condition | `lim_t tau(F^{OR t})/m^t` |
|:---|:---:|
| `m` even, every seed degree odd | `1` |
| `m` even, at least one seed degree even | `1/2` |
| `m` odd, every seed degree even | `1/2` |
| `m` odd, at least one seed degree odd | `1` |

The table holds for every fixed seed with at least one edge, including
seeds with isolates; edgeless seeds have optimum zero in every power.
For example `F=K2 disjoint union K1` has `r(F)=1/3`, but its OR-power
limit is 1. Its square already has `tau=6`: label `(i,j)` by `3i+j`, with
seed edge `0-1` and isolated seed vertex `2`. The square has 16 edges and
8 odd vertices. Parity forces at least four singles, so at most five
pieces could cover at most `9*(5-4)+4=13` edges. Equality at six is
witnessed by these two simple cycles and four singles:

```text
0 1 5 2 4 3
0 4 6 1 3 7
singles: 0-5, 1-4, 2-3, 6-7
```

Thus `r(F OR F)=2/3`, while the `P4` example in (13) decreases: normalized
monotonicity fails in both directions.

For a concrete high-ratio family, take `F=K_{a,a^2}` for odd `a>=3`.
All its vertices have odd degree, `m=a+a^2` is even, and

\[
 \tau(F)=\frac{3a^2-a}{2},\qquad
 \frac{\tau(F)}m=\frac{3a-1}{2(a+1)}\longrightarrow\frac32.       \tag{17}
\]

Indeed, the `a^2` vertices on the large side each require a singleton
incidence; each singleton touches exactly one of them. Every simple cycle
has length at most `2a`. Thus `s>=a^2` and
`s+c>=a^2+(a^3-a^2)/(2a)`, allowing **all** possible mixed cycles and extra
singletons. For the matching upper bound, divide the large side into `a`
blocks of size `a`; in each `K_{a,a}`, pair `a-1` cyclic matchings into
`(a-1)/2` Hamilton cycles and take the last matching as `a` singles.
By the first row of the table, `r(F^{OR t})->1`. In particular, for each
odd `a>=5` the normalized optimum eventually falls strictly below its
seed value. No unknown counterexample is used.

### 4.3 The exact XOR-power limit: parity plus weak quasirandomness

Let `F` be a fixed `m>=2` vertex graph with no isolates, and write `e,o`
for its numbers of even- and odd-degree vertices. Then

| Seed condition | `lim_t tau(F^{XOR t})/m^t` |
|:---|:---:|
| `m` even | `1/4` |
| `m` odd and every seed degree even | `1/4` |
| `m` odd, some seed degree odd, and `F` is not complete bipartite | `1/2` |
| `m` odd and `F` is complete bipartite | `3/4` |

The last two conditions are disjoint: a nonempty complete bipartite graph of
odd order has both even and odd degrees. **All singleton costs and all
mixed cycles are included.** The proof uses the `Delta/2+eta N` weakly
quasirandom Eulerian theorem stated in input 4, not an unproved Hamilton
decomposition assertion.

**Parity and edge count.** Write `X_t=F^{XOR t}`, `N=m^t`, and `p_t` for
its number of odd-degree vertices. From (6), if `m` is even, every degree of
`X_t` is divisible by `2^(t-1)`; in particular `p_t=0` for `t>=2`. If
`m` is odd, modulo 4 we have
`m-2d_F(v) == m*(-1)^d_F(v)`. Thus a word has odd degree in `X_t` exactly
when an odd number of its coordinates have odd seed degree, and

\[
 p_t=\frac{N-(e-o)^t}{2}\qquad(m\text{ odd}).                     \tag{18a}
\]

If `o=0`, `p_t=0`; otherwise the handshaking lemma makes `o` positive and
even, while `e>=1`, so `p_t/N->1/2`. Summing (6) also gives

\[
 |E(X_t)|=\frac{N^2-(m^2-4|E(F)|)^t}{4},\qquad
 |E(X_t)|/N^2\longrightarrow\frac14.                              \tag{18b}
\]

Indeed `0<4|E(F)|/m^2<2`. Since `F` has no isolates, the minimum and maximum
degrees both equal `N/2+o(N)`.

**A cut estimate, including the rank-one exception.** Let `A` be the seed
adjacency matrix, `J` the all-ones matrix, and `B=J-2A`. Thus `B` is a
symmetric `+1/-1` matrix with diagonal 1, and the actual adjacency matrix of
`X_t` is

\[
 A(X_t)=\tfrac12(J_{N}-B^{\otimes t}).                             \tag{18c}
\]

The diagonal is zero, so this is an ordinary simple graph, not a looped
one. The Frobenius norm of `B` is `m`. If its spectral norm `lambda` is
strictly less than `m`, the tensor spectral theorem gives, for disjoint
`S,T`,

\[
 e_{X_t}(S,T)\ge\tfrac12\bigl(|S||T|-\lambda^t\sqrt{|S||T|}\bigr).\tag{18d}
\]

If `lambda=m`, equality of spectral and Frobenius norms forces rank one.
Since the diagonal is 1, `B=ss^T` for signs `s_v in {+1,-1}`. Therefore
`F` is complete bipartite between the two sign classes, both nonempty.
Conversely every such graph has this rank-one form. If the class sizes are
`a,b`, then `X_t` is complete bipartite between the words of sign product
`+1` and `-1`, with sizes `(N+(a-b)^t)/2` and `(N-(a-b)^t)/2`. For a
partition `S,T`, put `u=sum_{x in S}s_x` and `v=sum_{x in T}s_x`. Since
`u+v=(a-b)^t`, we have `uv<=((a-b)^t)^2/4`, and hence

\[
 e_{X_t}(S,T)\ge |S||T|/2-(a-b)^{2t}/8.                         \tag{18e}
\]

In both cases, for every fixed `epsilon>0` and all large `t`, every
partition with `|S|,|T|>=epsilon N` has cut density at least `1/3`.
Deleting `O(N)` edges changes these cut densities by `o(1)`. Thus, after
such a deletion provided the remaining minimum degree is at least `N/3`,
the GGKO theorem applies with fixed `alpha=1/3` and `p=1/5`.

**Even powers.** If `m` is even, or if `m` is odd and `o=0`, the graph is
even for large `t`. Apply GGKO directly, obtaining at most
`Delta(X_t)/2+eta N=(1/4+eta+o(1))N` cycles. The edge count (18b), with
every piece using at most `N` edges, gives the matching lower limit `1/4`.

**Odd order, mixed parity, non-rank-one.** Now `m` is odd, `o>0`, and
`lambda<m`. Take a maximal matching in `X_t[T_t]`, and let `U` be its
unmatched vertices. They form an independent set. From (18c),
`|U|^2=1_U^T B^{\otimes t}1_U<=lambda^t|U|`, so `u=|U|<=lambda^t=o(N)`.
Both `p_t` and `u` are even. Pair the vertices of `U` arbitrarily. We
connect each pair by a length-3 path, with all internal vertices distinct
and outside `U`, and avoiding the matching edges. To see this, at each
step exclude `U` and all previously used internal vertices, only `o(N)`
vertices. The two endpoints each still have at least `N/4` available
neighbors; choose disjoint subsets of size at least `N/10` from their
neighborhoods. Inequality (18d) gives `Omega(N^2)` edges between these
subsets, so one avoids the `O(N)` matching edges. The endpoints are
unmatched, so their two attachment edges are not matching edges. All
resulting paths and the matching are edge-disjoint, and the combined
correction has maximum degree at most 3.

The correction has odd-degree set exactly `T_t` and contains
`(p_t-u)/2+3u/2=p_t/2+u` edges. Remove it, apply GGKO to the even remainder,
and restore its edges as singletons. This gives
`tau(X_t)<=(1/4+eta+o(1))N+p_t/2+u`. Conversely, parity forces `2s>=p_t`
in every partition, and the cycle-length capacity inequality gives
`tau(X_t)>=|E(X_t)|/N+(1-1/N)p_t/2`. With `p_t/N->1/2`, the limit is `1/2`.

**Odd order, rank one.** Here `X_t` is the complete bipartite graph in
(18e), and its two parts have opposite parity. Its odd-degree set is the
**even-sized part** `T_t`; it is independent and has `p_t/N->1/2`. Every
singleton touches at most one vertex of `T_t`, so `s>=p_t` and the same
capacity count gives the lower limit `1/4+1/2=3/4`. For the upper bound,
pair the `p_t` odd vertices and choose a different center in the other part
for each pair; this is possible for all sufficiently large `t` because the
parts are asymptotically equal. The resulting length-2 paths have `p_t`
edges, maximum degree 2, and odd-degree set exactly `T_t`. Remove them,
apply GGKO to the even remainder, and restore them as singletons. The cost
is `(1/4+eta+o(1))N+p_t`, proving the limit `3/4`.

In particular, every all-odd `K_{a,a^2}` seed of (17) has even order and
XOR-power limit `1/4`, a factor tending to six below its seed ratio. The
rank-one exception is not cosmetic: `P3 XOR P3=K_{5,4}` has exact
`tau=6`, with four forced singles and two cycles, while the all-even
non-rank-one example `K3 XOR K3` has exact `tau=2`, with two Hamilton
cycles. The odd-order, mixed-parity, non-rank-one seed `P5` has
`tau(P5 XOR P5)=12`: its 136 edges and 12 odd vertices force at least six
singles, and at most 11 total pieces would cover at most
`25*(11-6)+6=131` edges. Six cycles and six singles attain 12. The verifier
checks these literal partitions and the rank-one classification on all
labelled seeds through five vertices.

### 4.4 Exact XOR-power limits for seeds with isolates

Now let `F` be a fixed `m`-vertex graph with at least one edge and at
least one isolate. Put `D=Delta(F)`, let `o` count the odd-degree seed
vertices, and define

\[
 d_*:=\max\{1/2,D/m\},\qquad
 \rho:=\begin{cases}1/2,&m\text{ odd and }o>0,\\
                      0,&\text{otherwise}.\end{cases}
\]

Then the exact limit is

\[
 \boxed{\lim_{t\to\infty}\frac{\tau(F^{\rm XOR\,t})}{m^t}
        =\frac{d_*+\rho}{2}.}                                    \tag{18f}
\]

In particular, the isolates cannot simply be dismissed as an `o(N)`
exceptional set: although the all-isolate words are rare, a word with one
high-degree seed coordinate and all other coordinates isolated can have
degree strictly above `N/2`.

**Proof.** Write `N=m^t`, `X_t=F^{XOR t}`, and let `z>=1` be the number
of seed isolates. By (6), the `z^t=o(N)` all-isolate words are exactly the
isolated vertices of `X_t`, and every other vertex has degree at least
`N/m`. Let `H_t` be the graph obtained by removing those isolated words.

Put `beta=1-2D/m`. The normalized factors in the XOR degree formula lie in
`[beta,1]`, with 1 achieved at an isolate. If `beta<=0`, their product is
at least `beta`: a negative product has magnitude at most the magnitude
of one negative factor. Equality is achieved by one maximum-degree
coordinate and `t-1` isolated coordinates. If `beta>0`, the smallest
product is `beta^t`, achieved using only maximum-degree coordinates. Thus

\[
 \frac{\Delta(X_t)}{N}=
 \begin{cases}D/m,&2D\ge m,\\
 \bigl(1-(1-2D/m)^t\bigr)/2,&2D<m,\end{cases}
 \quad\longrightarrow d_*.                                        \tag{18g}
\]

By (18a) and the even-order parity observation in Section 4.3, the fraction
`p_t/N` of odd vertices tends to `rho`. The rank-one classification in
Section 4.3 also applies here: an edge-bearing rank-one seed is complete
bipartite with both sides nonempty, so it has no isolates. Therefore
`lambda<m`, and (18d) gives density `1/2-o(1)` between any two fixed
linear-size disjoint sets of words. It follows that `H_t`, and the graph
obtained from it after deleting any `O(N)` edges, are weakly quasirandom
on the complementary cuts required by GGKO.

If `p_t=0`, no correction is needed. Otherwise, take a maximal matching in
`H_t[T_t]`; the unmatched set `U` is independent, and the spectral
argument of Section 4.3 gives `u=|U|<=lambda^t=o(N)`. Pair its vertices.
Every endpoint has at least `N/m` neighbors; after excluding `U` and the
`o(N)` previously used internal vertices, choose disjoint sets of at
least `N/(10m)` available neighbors for each pair. Inequality (18d) gives
`Omega(N^2)` edges between these sets, so a length-3 path can be chosen
avoiding the matching and all earlier paths. Its internal vertices are
private. As in Section 4.3, the matching plus these paths has odd set
`T_t`, at most `p_t/2+u` edges, and maximum degree 3.

Remove those edges as singletons. The remaining graph is even, has order
`N-z^t`, minimum degree at least `N/m-3`, maximum degree at most
`Delta(X_t)`, and the required weak quasirandomness. GGKO, with fixed
`alpha=1/(2m)`, gives at most `Delta(X_t)/2+eta N` simple cycles for each
fixed `eta>0` and sufficiently large `t`. Hence

\[
 \tau(X_t)\le\Delta(X_t)/2+p_t/2+o(N)+\eta N.
\]

The matching lower limit follows from the joint bound (14a):
`tau(X_t)>=(Delta(X_t)+p_t-1)/2`. Letting `eta` tend to zero and using
(18g) proves (18f), including every singleton and every possible mixed
cycle. ∎

For example, the XOR powers of `K5 disjoint union K1` have limit `1/3`,
not `1/4`. For `K_{1,4} disjoint union 2K1`, the limit is `15/28`: here
`m=7`, `D=4`, and `rho=1/2`. Its square has 49 vertices, 328 edges, 24
odd vertices, and maximum degree 28 attained at an even vertex. The
stronger even-vertex form of (14a) therefore gives `tau>=26`; no claim of
finite-square equality is needed. Together with the isolate-free table
and the trivial edgeless case, (18f) gives a sharp XOR limit for every
fixed seed. Equivalently, define `d_*=1/2` for isolate-free seeds and
`d_*=max(1/2,D/m)` otherwise, and retain the definition of `rho`. Every
edge-bearing seed has limit `(d_*+rho)/2` **except** an odd-order complete
bipartite seed, for which the limit is `3/4`.

## 5. Induced completion, mixed cycles, and a compactness barrier

### 5.1 Every graph hides induced inside a cheap even graph

**Theorem 5.1 (private-hub completion).** For every `n`-vertex graph `G`,
there is an even simple graph `H` with `G` as an induced subgraph, at most
`floor(n/2)` new vertices, at most `n` new edges, and a cycle-only edge
partition with at most `floor(n/2)` cycles.

**Proof.** Use Lovász to partition `G` into `c` cycles and `p` nontrivial
paths, `c+p<=floor(n/2)`. For each path `P_i`, add a fresh vertex `w_i`
adjacent to its two distinct ends and no other vertices. The old cycles and
`P_i+w_i` are simple, pairwise edge-disjoint, and cover exactly `H`.
Different helpers are private, so their new edges cannot collide even if
different old paths share endpoints or interior vertices. A one-edge path
becomes a triangle. Every vertex now has even degree. The stated vertex and
edge counts follow from `p<=n/2`. ∎

If `G` is already even, the new-edge graph is itself even: at each old
vertex, the number of path ends is even, while every helper has degree 2.
It is also bipartite between old vertices and helpers. This fact will be
used in Section 5.3; it is not needed for general `G`.

An especially sharp one-vertex version illustrates the singleton issue.
If all `n` vertices of `G` have odd degree, then `n` is even. In a Lovász
partition each vertex must occur an odd, hence positive, number of times as
a path endpoint. There are at least `n` endpoint occurrences, but at most
`n` because `p+c<=n/2`. Consequently `p=n/2`, `c=0`, and **every vertex
is an endpoint exactly once**. Add one universal vertex `z` and close all
paths through it. Their new edges are disjoint, so

\[
 \boxed{\tau(K_1\vee G)=n/2,\quad K_1\vee G\text{ is even}.}       \tag{18h}
\]

The matching lower bound follows because the apex has degree `n` and any
cycle or singleton uses at most two of its incident edges. If `G` is
connected, the cone is 2-connected. For `G=K_{a,a^2}`, (17) and (18h) show
that adding just one vertex, without changing any old adjacency, reduces
`tau` by a factor tending to 3. For `a=3` the verifier gives six explicit
closed paths in the cone: `tau(K_{3,9})=12`, but its 13-vertex even cone
has exact `tau=6`.

**Monotone-invariant corollary.** If `I(G)<=tau(G)` and `I` is monotone
under induced supergraphs, then by Theorem 5.1

\[
 \boxed{I(G)\le\lfloor |V(G)|/2\rfloor\quad\text{for every }G.}   \tag{19}
\]

No additivity assumption is needed. In particular, such a lower invariant
cannot approximate `tau` within a factor strictly below 3 on all graphs,
by (17). The corollary also holds on the even-graph domain if monotonicity
is assumed only between even graphs. It is a restriction on **persistent
lower certificates**, not a proof that the one-way witness condition (4)
is false.

### 5.2 A `C4` deletion destroys two global cycles, with no parity escape

For each `k>=1` construct the even graph `G_k` from a chain of triangles.
Its vertices are `x_0,...,x_k,y_1,...,y_k`; triangle `i` has vertices
`x_{i-1},x_i,y_i`. Adjacent triangles meet only at a cut vertex. Add two
new vertices `a,b`, each adjacent to `x_0` and `x_k`, and no other new
edges. Call the resulting graph `H_k`. The new edges form the single cycle

\[
 D=(x_0,a,x_k,b,x_0).                                             \tag{20}
\]

There are two edge-disjoint simple cycles in `H_k`:

\[
 \begin{aligned}
 C_1&=(x_0,x_1,\ldots,x_k,a,x_0),\\
 C_2&=(x_0,y_1,x_1,y_2,\ldots,y_k,x_k,b,x_0).
 \end{aligned}                                                    \tag{21}
\]

They partition `E(H_k)`. The degree of `x_0` is 4, so even allowing
singletons, `tau(H_k)>=2`; equality follows from (21). The cycle
`x_0,x_1,...,x_k,a,x_0` is 2-connected, and adding each `y_i` and `b` with
two distinct neighbors on it preserves 2-connectivity. Thus `H_k` is
2-connected and even.

Deleting `a,b` gives the connected even graph `G_k`; equivalently,
`H_k-E(D)` is `G_k` plus two isolates. Every simple cycle in `G_k` lies in
one triangle block, and every singleton edge also lies in one block. Every
block needs a piece, and its triangle gives one, so

\[
 \boxed{\tau(H_k)=2,\qquad \tau(D)=1,\qquad
        \tau(H_k-E(D))=\tau(G_k)=k.}                              \tag{22}
\]

This proves there is no upper bound on `tau(H-E(D))` in terms of
`tau(H)`, `tau(D)`, and `|E(D)|` alone, even for even `H`, even residual,
2-connected `H`, and `D=C4`. The two cycles in (21) mix all `k` local
triangles; deleting just the four edges destroys both global connections.
This is not a superlinear counterexample: `|V(G_k)|=2k+1` and
`tau(G_k)=k`.

Moreover, for an induced-subgraph-monotone `I<=tau` defined only on even
graphs, (22) gives `I(G_k)<=I(H_k)<=2` while `tau(G_k)=k`. Thus no such
invariant has a uniform multiplicative approximation guarantee, even
within connected even graphs. The example does **not** rule out an
additional `O(n)` error term.

### 5.3 A seemingly local repair theorem is equivalent to the conjecture

Consider the following restricted statement:

> There is a universal `C` such that whenever an even graph `H` has an
> independent set `W` of degree-2 vertices, `|W|<=|V(H)|/3`, `H-W` is even,
> and `H` has a cycle-only edge partition of at most `|V(H)|/2` cycles,
> each containing at most one vertex of `W`, then
> `tau(H-W)<=C|V(H)|`.

This statement is **equivalent** to Erdős–Gallai. The conjecture immediately
implies it. Conversely, take any even `n`-vertex graph `G` and use the
private-hub completion. The helpers form `W`, `H-W=G`, every displayed
cycle contains at most one helper, and `|W|=p<=n/2`, hence
`|W|<=|V(H)|/3` and `|V(H)|<=3n/2`. The restricted statement gives
`tau(G)<=3Cn/2`. For an arbitrary graph, select a spanning-forest `T`-join
of at most `n-1` edges as singletons; its deletion makes the residual even.
Thus the restricted statement gives the full linear bound.

This equivalence accounts for every singleton and mixed cycle. It explains
why one cannot infer a linear decomposition for `G` merely by embedding it
induced in a cheap even `H` and deleting `O(n)` helper edges. The `C4`
example rules out a repair bound depending only on the number of deleted
edges and original pieces; allowing an `O(n)` repair is exactly the
unresolved global content in this restricted form.

## 6. Verification and remaining gap

From `/workspace/leanproject`:

```text
python3 Submission/Bootstrap184ResearchVerify.py
lake env lean Submission/Bootstrap184Research.lean
```

The standard-library verifier checks the OR/XOR degree, parity, isolate,
edge-count, and isolated-seed XOR maximum-degree formulas on 4,546 power
instances from all labelled seeds through five vertices, with 4,872 further
exact integer checks of the isolated-seed degree extremum; and 2,662 product
cases from 1,331 mixed-factor triples with factors of order at most three,
including the good-core degree bounds; 36 exact exceptional-word counts
for powers and 54 for varying factors via the Poisson-binomial generating
function; 135 literal independent-clone lift partitions, 15 overlapping-
support compositions, and 726 edgeless-padding identities. It checks the
exact six-piece isolated-seed OR square and the two isolated-seed XOR
examples, without asserting an optimum for their finite squares. An exact
cycle/singleton subset DP tests the joint degree/parity bound on all 1,099
labelled graphs on one through five vertices. It also checks the rank-one
classification on 1,099 labelled seeds, its complete bipartite squares,
and 131,592 exact complementary cuts; actual partitions of `P3 XOR P3`,
`K3 XOR K3`, and `P5 XOR P5`; and explicit length-3 unmatched-pair parity
corrections for `(K2 disjoint union K1)^{XOR 3}` and `P5^{XOR 3}`. Their
residuals are merely split into cycles, not optimized, so they do not
finite-test the asymptotic GGKO bound. The script also checks Hamilton
partitions of `K2` XOR powers through `t=8`; the six-cycle/four-singleton
`P4 OR P4` certificate and its lower bounds; the
`C4`-deletion partitions for `k=1,...,100` and 2-connectivity through
`k=25`; and private-hub completions for all 1,100 labelled graphs through
five vertices using an exact path/cycle subset DP. It also checks the
`K_{a,a^2}` partitions for `a=3,5,7,9,11` and the six explicit apex cycles
for `K_{3,9}`. Finite checks are not proofs of the infinite theorems.

The Lean file has no `sorry` or custom axioms. Its printed axiom dependencies
are only `propext`, `Classical.choice`, and `Quot.sound`. It verifies the two
singleton/cycle-capacity inequalities and the final linear-envelope versus
unbounded-gains contradiction; none of the graph theory is claimed
formalized there. The uniform theorem (9) depends on the earlier workspace
proof of the anchored-core lemma, not just on the cited external theorems.

The missing step is still a genuine operation or local lemma satisfying
(2) or (4), or a different global argument. The OR/XOR operations and
persistent induced-obstruction certificates studied here cannot provide
that step. **No global resolution of Erdős–Gallai is claimed.**
