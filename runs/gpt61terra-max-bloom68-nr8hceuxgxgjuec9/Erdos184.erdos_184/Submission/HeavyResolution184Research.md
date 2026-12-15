# Fractional heavy cycles: endpoint counterexamples, cut bounds, and global switches

## Status and principal conclusions

**The universal small-threshold fractional question is still open in this
investigation.** I do not prove that every even graph has `p_c(G)=O(n)`
for any fixed sufficiently small positive `c`, and I do not construct an
unrestricted superlinear fractional deficit for any fixed small `c`.
There is also no universal integral-rounding theorem here. At the boundary
`c=1` there is, however, an explicit **3-connected even graph in which
every edge is individually heavy-supported**, yet the unrestricted
fractional deficit is quadratic, with matching exact integral and fractional
values. The same family gives quadratic deficit for every `c>1`, still with
every edge individually supported. Consequently any universal positive
threshold would have to be strictly below 1. `Submission/Spec.lean` was not
altered. The results below are mathematical proofs, not Lean formalizations,
and I do not claim literature novelty. The follow-up
`HeavyResolution184ResearchExtensions.md` strengthens several group constants,
proves a half-heavy `O(n log_p m)` integral refactorization with a zero-
remainder condition, and gives an exact fractional theorem for arbitrary-core
joins and overlapping cells. The further follow-up
`HeavyResolution184ResearchHeisenberg.md` proves `p_1=0` and an unrestricted
`p^{int}_{1/2}<=n` refactorization for **all** Cayley graphs on each odd-prime
three-dimensional Heisenberg group. The third follow-up
`HeavyResolution184ResearchLexicographic.md` proves fractional Hamilton
closure under complete-fiber switches and applies it to conjugacy-invariant
Cayley graphs on Heisenberg groups of arbitrary dimension. The fourth
follow-up `HeavyResolution184ResearchTranspositions.md` handles arbitrary
transposition-generated symmetric-group Cayley graphs: their fractional
1-heavy deficit is always `O(n)` and is exactly zero for sufficiently large
degree. It also gives an unrestricted integral 1-heavy refactorization when
the transposition graph has sufficiently small maximum degree relative to
its size. The fifth follow-up `HeavyResolution184ResearchJoin.md` sharpens
the arbitrary-core join hypothesis from `a>=3k` to `a>=k-1` (apart from one
trivial tree), gives an original-degree transfer for overlapping cells, and
proves near-1 results for complete split graphs and split-block graphs. The
sixth follow-up `HeavyResolution184ResearchTripartite.md` establishes
`p_1<=2n` for every complete tripartite graph, sharp-range original-degree
bounds for mixed split/multipartite block classes, and a full integral
1-heavy refactorization of every even `K_{a,a,c}`. It also proves a global
rounding lemma under an explicit bounded-whole-block-template hypothesis.
The seventh follow-up `HeavyResolution184ResearchManyCuts.md` gives a
constant-tail many-cut comparison that cancels arbitrary signed credits, and
an independent integral refactorization for bounded groups of large
equipartite parts. The eighth follow-up
`HeavyResolution184ResearchSplitIntegral.md` gives a simultaneous-detachment
refactorization of every even complete split graph into original-half-heavy
cycles, an `O(n)` integral 1-heavy remainder for every complete split graph,
and original-degree transfer through arbitrary overlap under a harmonic
condition, private-side overlap, and block cuts. It relies on the explicitly
cited Bahmanian--Rodger detachment theorem. The ninth follow-up
`HeavyResolution184ResearchMerger.md` compares an optimal signed packing
dual with a fractional heavy-cycle cover, proves linear cover cost for a
new anchor-cycle intersection class, and refutes every simultaneous
merger constant greater than `1/3` even for original-degree weights on an
even host. Its balanced external-route comparison charges weak signed
negative mass across graph cuts without a fixed negative gap, and works
with globally overlapping paths when an explicitly balanced route family
exists. It also records a conditional merger-to-cover reduction; no
positive uniform merger constant is established. The tenth follow-up
`HeavyResolution184ResearchProducts.md` proves non-Hamilton long-cycle
Cartesian and odd-prism closure, plus an exact integral product construction
with a globally overlapping Petersen example. The eleventh follow-up
`HeavyResolution184ResearchSubcubes.md` removes all factor cycle or matching
assumptions for exact fractional packing of sufficiently balanced regular
products, and gives an unrestricted `O_{B,c}(n)` integral remainder even for
products of **arbitrary nonregular** factors of maximum degree at most `B`.
It also gives exact integral refactorization with unbounded base degrees and
sufficiently many hypercube axes. The twelfth follow-up
`HeavyResolution184ResearchBipartiteProducts.md` proves exact fractional
2-heavy coverage for a Cartesian product of any `h>=2` bipartite factors
with the same two side degrees. Factors can be nonregular, nonisomorphic,
disconnected, and non-edge-transitive; a local double-star averaging argument
replaces global group symmetry. Its harmonic-degree bound transfers to
arbitrarily vertex-overlapping product cells with fractional deficit at most
`|E_0|+2I/(1-c/2)` for `0<c<2`, where
`I=sum_v(D_v-max_j d_{F_j}(v))`; an integral counterpart applies to
odd-star-square cells. It also gives an unrestricted 4-heavy integral `2n`
remainder when star degree `b>=h^2`, and an exact integral optimum for two
star factors. A 2-connected even family with two globally overlapping cells
has `m=Theta(n log n/log log n)`, fractional `p_1=0`, and integral
`p_4=O(n)`.
Its even star family has a superlinear fractional deficit
on the support of **all** heavy Hamilton-subcube cycles, but zero
unrestricted fractional deficit and an unrestricted `o(n)` integral
remainder. This is a support obstruction, not a counterexample. That follow-up
uses elementary constructions and exact local-embedding averaging. The earlier
integral product arguments cite the classical product-of-cycles
Hamilton-decomposition theorem; the optional high-girth corollary cites
Seymour's cycle-cone theorem.
All follow-ups retain the same unresolved universal gap.

The following concrete results address the requested difficulties.

1. **A magnitude-sensitive, cut-localized structural reduction.** For
   `0<c<1/8`, every feasible signed dual `y` obeys
   \[
   \sum_e y_e\le 4r(G-F)+\tfrac32 X(y)-N_-(y),                 \tag{A}
   \]
   where `F={e:y_e<0}`, `N_-(y)=sum_{e in F}(-y_e)`, and
   \[
   B=\{v:d_{G-F}(v)<8c\,d_G(v)\},\qquad
   X(y)=2e_{G-F}(B)+|\delta_{G-F}(B)|.
   \]
   A stronger version retains an additional nonnegative slack and permits
   any `4c<rho<1`. Thus if `X=O(n)`, or if the average negative magnitude
   on incidences at `B` is at least `24c/(1-8c)`, the dual objective is
   `O(n)` **even with arbitrarily many individually weak negative entries
   elsewhere**. For a superlinear dual objective, the bad vertices must have
   negative support on more than a `(1-8c)` fraction of their original
   incident edges, `X=omega(n)`, and their incidence-weighted mean negative
   magnitude must be at most `24c/(1-8c)+o(1)`. An optimality-sensitive
   refinement cuts only negative edges of magnitude at least
   `1/(n_i-1)` or the original-degree scale `a_e/M_i`: if either cut of an
   optimal dual has `O(n)` edges, the deficit is `O(n)` regardless of weaker
   entries. It also gives an explicit charge by negative magnitude,
   albeit with a growing degree factor. These are genuine localizations of
   the remaining obstruction, not a proof that it cannot occur.
2. **Exact global negative-credit cancellation on finite-group graphs.**
   Every simple Cayley graph on `F_2^d` of degree at least 2, and every
   Cayley graph on `F_p^d` for any odd prime `p`, has an exact fractional
   partition into Hamilton cycles of its connected components. A component
   of order `N` and degree `D` has cycle mass `N/D>1`, so `p_1=0`. This
   includes disconnected graphs and odd binary degree. In the signed dual,
   `sum y_e<=0` for *every* feasible `y`, with no lower bound or gap on
   negative entries. The proof uses deletion/averaging of redundant generators
   and new fractional Hamilton switches in Cartesian products; it assumes
   neither edge transitivity nor a Hamilton decomposition of the whole graph.
   The switches also show that **arbitrary Cartesian products** preserve
   exact fractional Hamilton partitions, a fractional analogue of the
   Bermond product question; mixed-prime axis-generated group products follow.
   An independent matroid-union comparison is also retained below. The
   Heisenberg follow-up extends `p_1=0` to every Cayley graph on the odd-prime
   nonabelian Heisenberg group, and proves a uniform `1/2`-heavy integral
   remainder of at most `n` by globally switching generator classes. The
   lexicographic follow-up gives another fractional Hamilton closure theorem,
   including all conjugacy-invariant higher-dimensional Heisenberg graphs.
   The transposition follow-up handles **arbitrary** transposition-generator
   sets of `S_k`: at degree `m>=2^16` it balances star, matching, and
   overlapping star-prism patterns to prove `p_1=0`; at smaller degree the
   trivial deficit gives `p_1<2^15 n`.
3. **Unrestricted integral refactorization in substantial subclasses.**
   Every even-degree `F_2^d` Cayley graph has a full integral
   original-`1/16`-heavy cycle partition. For odd prime `p`, every
   `F_p^d` Cayley graph has a full integral original-`1/p^2`-heavy cycle
   partition; the constant is uniform in `d` and the generators, but not in
   `p`. For odd `p`, an additional divisibility condition gives a full
   integral original-`1/2`-heavy partition. These constructions discard the
   original fractional support and repartition all generator edges globally.
   The transposition follow-up gives a further exact integral 1-heavy
   refactorization under a quantitative maximum-degree condition on the
   generator graph, including all sufficiently large even-degree permutohedral
   graphs. These are not a general rounding theorem.
4. **Arbitrary vertex overlap, without `I=O(n)` or degree balance.**
   Edge-disjoint elementary-abelian cells can overlap on arbitrary vertices.
   Apart from binary degree-one matching components, a cell component `K`
   is fully fractionally packable at threshold `c` as soon as
   `sum_{v in K}1/d_G(v)>=c`: every local Hamilton cycle has exactly that
   original-degree mass. There is no bound on the number of cells
   meeting a vertex. The earlier degree-balance hypothesis is only a
   sufficient corollary. A dense relabeled two-cell family with
   `I=Theta(n^2)` has `p_2=0` and `p^int_{1/32}=0`.

   An additional even family has `Theta(n/log n)` spanning, mostly
   odd-degree cells, unbounded degree-imbalance, and `I=Theta(n^2)`. Every
   cell has an exact original-1-heavy fractional Hamilton partition, but
   any cell-restricted integral packing leaves `Omega(n^2/log n)` edges by
   parity. Unrestricted Walecki switches cover **all** edges by original-1-
   heavy Hamilton cycles. This is a global rounding construction in the
   family, not a counterexample or a general rounding theorem.
5. **Exact cut comparisons and near-1 block classes.** For a host with a
   complete multipartite cross graph, the many-cut follow-up proves an exact
   original-`theta`-heavy fractional partition whenever the tail probability
   in its (2) is `<(2 sqrt(3)-3)/15`, a little more than `1/33`. The proof
   uses a one-sided quadratic-sign fourth-moment inequality and applies to
   arbitrary inside edges and arbitrarily signed
   duals; it does not assume a negative gap. A separate bounded-group
   construction refactorizes these edges integrally with `O(n)` remainder
   under its explicit equal-part grouping and size hypotheses. For every
   `0<theta<1`, if every block is a complete split graph, complete bipartite
   graph, complete tripartite graph, or bridge, then the original-degree
   deficit is at most `8r(G)/(1-theta)`, without an evenness assumption.
   The endpoint is sharp for this block class. For every complete tripartite
   graph, `p_1<=2n`; the bound need not be zero. Every even `K_{a,a,c}`,
   `a>=c>=1`, has a full integral 1-heavy partition. The split-integral
   follow-up proves that every even complete split graph has a full integral
   original-`1/2`-heavy partition, and every complete split graph has an
   integral 1-heavy remainder at most `9(n-1)/2`. It also establishes
   `p^{int}_theta<=8r(G)/(1-theta)` for `0<theta<1` when every block is
   split, bipartite, symmetric tripartite, or a bridge, without evenness.
   A harmonic condition permits edge-disjoint split cells' side and core
   vertices to overlap without restriction; a private-side corollary gives
   a linear remainder under its even-core and size hypotheses. These are
   special-class statements, not a universal rounding theorem.
6. **Two limitations are explicit.** Two-edge-cut/series classes can be
   normalized so that they create only `O(n)` weak-credit terms, leaving
   singleton series classes as the genuinely dense case. Conversely, a
   feasible *nonoptimal* dual on an even complete graph has `X=Theta(n^2)`
   but `N_-=o(1)`. Hence an all-feasible-dual inequality bounding `X` by
   `O(n+N_-)` is false: optimality or a more magnitude-sensitive argument
   is indispensable. This graph itself has a full heavy partition, and is
   not a counterexample.
7. **Heavy covers and a tested merger barrier.** If `h_c(G)` is the
   minimum cost of a fractional cover by original-heavy cycles and singleton
   edges, and `T_c(y)` is the maximum negative magnitude on one heavy cycle,
   every optimal signed dual satisfies
   `p_c(G)<=h_c(G) max(1,T_c(y))`. The merger follow-up proves `h_c(G)=O(n)`
   for an explicit block class with a robust anchor cycle meeting every
   light cycle in at most two vertices. This includes dense even examples
   with **no** vertex or edge whose containing cycles are all heavy. The
   comparison handles negative entries `O(1/n_i)` in that class even when
   their total magnitude is `Theta(n)`. It does not establish the cover or
   negative-scale hypotheses universally. An explicit even-host construction
   rules out any two-weight merger constant above `1/3`, including for the
   original reciprocal-degree weight.
8. **Long subcubes and unrestricted product rounding.** Let `G` be the
   Cartesian product of positive-degree regular factors, with original degree
   `D=sum d_i`, `B=max d_i`, and `k=max{2,ceil(log_2(cD))}`. If `kB<=D`,
   actual `2^k`-cycles in overlapping subcubes give an exact fractional
   `c`-heavy partition, so every signed feasible dual has sum at most zero.
   No factor needs to be bridgeless, Hamiltonian, even, or to have a perfect
   matching. Independently, every Cartesian product of **arbitrary** finite
   factors of maximum degree at most fixed `B` has an unrestricted integral
   `c`-heavy remainder `O_{B,c}(n)`, with a constant independent of `c` for
   `0<c<=1`. Balanced edge colors, concentration, and hypercube Hamilton
   decompositions yield cycles using the original, possibly nonregular,
   degrees. A separate construction gives zero integral remainder for even
   products with unbounded regular base degrees and enough `K_2` axes, under
   the stated perfect-matching hypothesis in odd base factors. Explicit
   bridged cubic powers and nonregular star powers have `Theta(n log n)`
   edges and hopeless cell-restricted supports, yet global switches succeed;
   neither is a counterexample. The product follow-up also establishes
   `P_alpha` closure for `alpha>=1/2` and a near-spanning odd-prism switch.
   None of these results is a universal rounding theorem.
9. **Exact biregular products and a tested support trap.** Let `h>=2` and
   `1<=a<=b`. If each bipartite factor `F_i` has degree `b` on its high
   side and `a` on its low side, then `G=square_i F_i` has an exact fractional
   partition into original-2-heavy simple cycles, so `p_2(G)=0` and every
   signed feasible dual has nonpositive sum. Factors may be nonisomorphic,
   disconnected, nonregular, and non-edge-transitive; no evenness is assumed.
   Edge-disjoint product cells may overlap arbitrarily at vertices: their
   local partitions give `p_c(G)<=|E_0|+2I/(1-c/2)` for `0<c<2` with
   `I=sum_v(D_v-max_j d_{F_j}(v))`, and the same integral bound holds for
   odd-star-square cells. In an even graph whose blocks are such products,
   `I<=r(G)` and the fractional bound is linear regardless of `b/a`. This
   is not universal: even projective-plane incidence graphs have
   `Theta(n^{3/2})` edges and no 4-cycle, hence contain no such product cell,
   though edge-transitive averaging gives them `p_1=0`.
   For star powers with `b>=h^2`, an explicit unrestricted 4-heavy packing
   leaves at most `2n` edges, or `n` when `h` is even. For two star factors,
   the exact 2-heavy integral remainder is 0 for odd `b` and `2b` for even
   `b` (the latter host is not even). A separate 2-connected even graph
   family with `Theta(n log n/log log n)` edges and overlapping star-product
   cells has `p_1=0` and unrestricted `p_4^int=O(n)`. For even `h` and
   `b=2^{h/2}-1`, the host is even and the fractional deficit restricted to
   **all** heavy Hamilton cycles of **all** binary subcubes is at least
   `(1/2-o(1))|E|=Omega(n sqrt(log n))` for every fixed `0<c<=2`.
   Nonetheless its unrestricted fractional deficit is zero and an explicit
   global integral repacking leaves only `o(n)` edges. The restricted dual
   is directly violated by an actual heavy non-subcube cycle. This is not a
   disproof of the unrestricted bound; it limits the subcube-support method.

The supporting exact finite checks are in sixteen
`Submission/HeavyResolution184Research*Verify.py` scripts (three for this
note, one for the first follow-up, two for the Heisenberg follow-up, and one
each for the lexicographic, transposition, balanced-join, tripartite,
many-cut, split-integral, merger, product, subcube, and bipartite-product
follow-ups). A fixed-support packing failure is never used below as an
unrestricted lower bound.

## 1. Definitions, signs, and the actual target

All graphs are finite and simple; isolated vertices are allowed. Write
`D_v=d_G(v)`, `r(H)=|V(H)|-cc(H)` with isolated vertices included, and
`n_+` for the number of nonisolated vertices. On an actual simple cycle,
\[
 W_G(C)=\sum_{v\in C}1/D_v,\qquad
 a_{uv}=\tfrac12(D_u^{-1}+D_v^{-1}).
\]
Weights always use the **original** graph `G`; `a(C)=W_G(C)` and
`sum_e a_e=n_+/2`. For `c>0`, let
\[
 p_c(G)=\min\left\{\sum_e z_e:\quad
 \sum_{C\ni e}x_C+z_e=1,\quad x_C,z_e\ge0,\quad W_G(C)\ge c\right\}.
\]
The finite LP dual is
\[
 p_c(G)=\max\left\{\sum_e y_e:\quad y_e\le1,\quad
 y(C):=\sum_{e\in C}y_e\le0\text{ for every $c$-heavy simple cycle}\right\}.
                                                                    \tag{1}
\]
There is **no** lower bound on `y_e`. Write
`p_c^int(G)` for the minimum number of edges left by an edge-disjoint heavy
cycle packing. A packed family has at most `n_+/(2c)` cycles. Thus the
universal integral `O(n)`-remainder assertion would imply a linear
cycle/edge partition after the usual forest parity correction; (1) alone
would not provide that rounding.

**Endpoint counterexample, `c=1`.** Let `a>=3` be odd. Start with a
core `K_a` and, for each core vertex `v`, add two private vertices and
the triangle through `v` and those two vertices. All degrees are even:
core degrees are `a+1` and private degrees are 2. Each simple cycle lies
wholly in the core or in a private triangle, since the triangles meet the
rest of the graph at a single articulation vertex. A core cycle has mass
at most `a/(a+1)<1`, while a private triangle has mass
`1+1/(a+1)>1`. Hence, for `n=3a`,
\[
 \boxed{p_1(G)=p^{\rm int}_1(G)=\binom a2
       =n^2/18-n/6.}                                             \tag{1a}
\]
The explicit dual certificate is 1 on core edges and 0 on the triangle
edges. Packing the private triangles attains the same value. This is
an unrestricted quadratic fractional deficit, not a support-restricted
example. For every fixed `c>1`, odd `K_n` with `n/(n-1)<c` gives the
simpler deficit `p_c(K_n)=binom(n,2)`. These examples establish a negative
answer for every `c>=1`; they do **not** settle any fixed `0<c<1`, since
`a/(a+1)` tends to 1.


### 1.1. An all-supported 2-connected counterexample at `c=1`

The endpoint failure persists even if every edge is individually supported
and the graph has no articulation vertex. The following construction gives
matching **unrestricted primal and signed-dual certificates**, not merely a
fixed-support obstruction.

Let `a>=7` be odd, `N=a+1=2k`, and take a core `K_a` with distinguished
vertices `r,s`. Build two disjoint `N`-vertex sides `L,R`. On either side
label the vertices `T_0,...,T_{k-1},B_0,...,B_{k-1}`, and include the
following edges:

* the `2k`-cycle with rails `T_i T_{i+1}, B_i B_{i+1}` for `0<=i<k-1`
  and twists `T_{k-1}B_0, B_{k-1}T_0`;
* the `k-1` rungs `T_i B_i`, `1<=i<k`, omitting the rung `T_0 B_0`.

Join `r` to every vertex of `L`, and `s` to every vertex of `R`. Finally
add exactly two cross edges `T_0^L T_0^R` and `B_0^L B_0^R`. The graph is
simple, connected and even, with
\[
 n=3a+2,\quad D_r=D_s=2a,\quad D_v=a-1\ (v\in K_a-\{r,s\}),
 \quad D_v=4\ (v\in L\cup R).
\]
It is also 2-connected: the side cycles remain connected after removal of
any side vertex; if `r` or `s` is removed, a cross edge joins the detached
side to the other one and thence to the remaining core. Removing any other
core vertex leaves the complete core and both attached sides connected.

First, every core cycle is light, since its mass is at most
\[
 \frac{a-2}{a-1}+\frac1a=1-\frac1{a(a-1)}<1.                    \tag{1b}
\]
Set the signed dual `y=1` on core edges, `y=-(a-1)` on each cross edge,
and `y=0` elsewhere. A simple cycle using a core edge but no cross edge
must lie entirely in the core: without the cross edges, each side meets the
core at only one vertex. A simple cycle using a cross edge has at most
`a-1` core edges, because it contains a noncore vertex and its core edges
form a union of paths. Thus every 1-heavy cycle has `y(C)<=0`, and
\[
 p_1(G)\ge\binom a2-2(a-1).                                     \tag{1c}
\]
This is a valid signed dual for **all** heavy cycles, including mixed
ones; the two negative entries cannot be discarded.

We now attain (1c) by an explicit integral packing. Label the ordinary
core vertices `v_1,...,v_ell`, where `ell=a-2` is odd and at least 5. The
following two Hamilton paths from `r` to `s` have no common edge:
\[
 \begin{aligned}
 P&=(r,v_1,v_2,\ldots,v_\ell,s),\\
 Q&=(r,v_2,v_4,\ldots,v_{\ell-1},v_1,v_3,\ldots,
     v_{\ell-4},v_\ell,v_{\ell-2},s).
 \end{aligned}
\]
Indeed consecutive indices in `Q` differ by at least 2, and its first and
last core edges differ from those of `P`. Close `P` with the outside path
`r-T_0^L-T_0^R-s` and `Q` with `r-B_0^L-B_0^R-s`. Each resulting simple
cycle uses all `a` core vertices and two degree-4 vertices, so its original
mass is `3/2-1/[a(a-1)]>1`.

The remaining edges of each side, including its remaining root spokes, have
a heavy cycle decomposition. For `2<=i<=k-1` take the paths
\[
 (T_{i-1},T_i,B_i,B_{i-1}),
\]
and take the additional path
\[
 (T_{k-1},B_0,B_1,T_1,T_0,B_{k-1}).
\]
Close each path through the appropriate root, `r` or `s`. These paths
partition all side rails and rungs; their endpoints are exactly the side
vertices other than `T_0,B_0`, each once. The two omitted root spokes
were used by the mixed cycles. Every side cycle has at least four vertices
of original degree 4 and therefore is 1-heavy. Hence all noncore edges and
exactly `2(a-1)` core edges are covered, proving
\[
 \boxed{\quad p_1(G)=p_1^{\rm int}(G)
 =\binom a2-2(a-1)=\frac{(n-5)(n-14)}{18}=\Theta(n^2).\quad}   \tag{1d}
\]

Moreover **every edge is on a 1-heavy simple cycle**. All noncore edges
are covered by the displayed packing. Any chosen core edge lies on a simple
`r`--`s` path in `K_a` (use `rs`, `r-v-s`, or `r-u-v-s`). Close that path
with
`r-T_3^L-T_2^L-T_1^L-T_0^L-T_0^R-s`. The five outside vertices alone have
original mass `5/4`, so the resulting cycle is heavy. Thus even simultaneous
individual support and 2-connectivity do not save the threshold `c=1`.

### 1.2. Exact all-supported 3-connected counterexamples at and above `c=1`

The endpoint failure can be made **3-vertex-connected and 4-edge-connected**,
with every edge individually `c`-supported for every fixed `c>=1`. At
`c=1` we again have matching unrestricted fractional and integral values.

Let `a>=13` be odd, `N=a+1=2k`, and start with the core and the two sides
of §1.1. Take distinct core vertices `u,v` in addition to `r,s`. Delete
the two side-to-side cross edges, but retain the original side rings,
rungs `T_i B_i` for `1<=i<k`, and all root spokes. Add only the four
**gateway** edges
\[
 uT_0^L,\quad vB_0^L,\quad uT_0^R,\quad vB_0^R.
\]
The resulting graph is simple and even, with
\[
 n=3a+2,\quad D_r=D_s=2a,\quad D_u=D_v=a+1,\quad
 D_{\rm other\ core}=a-1,\quad D_{\rm side}=4.                   \tag{1f}
\]
It is 3-vertex-connected: after deletion of any two vertices the remaining
core is connected. If a side's root survives, all its surviving vertices
are adjacent to that root. If the root is deleted, at most one side vertex
is deleted, so the ring remains connected, and at least one gateway through
`u` or `v` survives to the core. An even graph has only even cuts; since
3-connectivity implies edge connectivity at least 3, this graph is
4-edge-connected. Thus all its series classes from §3 are singletons.

The original mass of the entire core is strictly below 1:
\[
 \sigma=\frac{a-4}{a-1}+\frac1a+\frac2{a+1}
 =1-\frac{5a+1}{a(a^2-1)}<1.                                    \tag{1g}
\]
Put `y=1` on core edges, `y=-(a-1)` on each of the four gateways, and zero
elsewhere. With the gateways removed, each side meets the core only at its
root, so a cycle using core edges but no gateway is light. A cycle using a
gateway contains a noncore vertex and hence at most `a-1` core edges; its
signed sum is nonpositive. Consequently for every `c>=1`,
\[
 \boxed{\quad p_c(G)\ge\binom a2-4(a-1)
 =\frac{(n-5)(n-26)}{18}=\Theta(n^2).\quad}                       \tag{1h}
\]
The lower bound is an unrestricted feasible signed dual, with no prescribed
cycle support. The graph has `binom(a,2)+5(a+1)+2` edges, so (1h) also gives
`p_c(G)=n^2/18+O_c(n)`.

At `c=1`, an integral packing attains (1h). To construct the four needed
edge-disjoint core Hamilton paths, use Walecki's Hamilton decomposition of
`K_a` with vertices `infinity` and `Z/(2h)`, where `a=2h+1` and `h>=6`:
\[
 H_j=(\infty,j,j-1,j+1,j-2,j+2,\ldots,
       j-(h-1),j+(h-1),j-h,\infty),\quad 0\le j<h,
\]
with finite entries modulo `2h`. Label `r=infinity`, `s=0`, `u=2`, `v=5`.
The edges `ru,rv,su,sv` lie respectively in the distinct Hamilton cycles
`H_2,H_5,H_1,H_3`. Deleting each designated edge gives four pairwise
edge-disjoint Hamilton paths with endpoint pairs `ru,rv,su,sv`. Close them
with the two-edge outside paths through `T_0^L,B_0^L,T_0^R,B_0^R`,
respectively. Each mixed cycle has original mass `sigma+1/4>1` for
`a>=13`. Then apply the root-closed side paths from §1.1 to both sides;
they partition all remaining side edges, and each contains at least four
vertices of original degree 4. All noncore edges and exactly `4(a-1)` core
edges are covered, so
\[
 \boxed{\quad p_1(G)=p^{\rm int}_1(G)=\binom a2-4(a-1)
       =\frac{(n-5)(n-26)}{18}.\quad}                             \tag{1i}
\]

If `k>=4c`, every edge is individually `c`-supported. A side ring has mass
`N/4`; each rung lies on a ring-arc cycle with `k+1` degree-4 vertices;
each spoke lies on a cycle through the root and the whole ring. Each
gateway lies on a cycle using its root, the core edge to `u` or `v`, and
a half-ring of `k` degree-4 vertices. Finally, any core edge lies on some
simple `r`--`u` core path through that edge; close it with the left-side
path `r-T_{k-1}-T_{k-2}-...-T_0-u`, whose `k` degree-4 vertices alone
have mass at least `c`. All are actual simple cycles in the original graph.
For fixed `c` the condition holds along the infinite family. Formula (1i)
is asserted only at `c=1`; (1h) is the result for larger thresholds.


### 1.3. A linear lower bound for every fixed `0<c<1`

For the simpler private-triangle family above, attach `t` private triangles
to **each** core vertex, with
` t=floor((a/c-(a-1))/2)+1`. The original core degree is
`a-1+2t`, so every core cycle has mass `<c`; the private triangles have
mass `>1` and cover all noncore edges. Thus `p_c=binom(a,2)` and
`n=a(2t+1)`. For fixed `0<c<1` and odd `a` tending to infinity,
\[
 \frac{p_c(G)}n\longrightarrow \frac{c}{2(1-c)}.                 \tag{1j}
\]
This is only a **linear** deficit for fixed `c<1`, not a counterexample to
the requested small-threshold `O(n)` bound. It shows, however, that any
universal linear coefficient must diverge at least as `1/(1-c)` near 1.


The reviewed `HeavyDual184Research.md` proves, for `c<1/4`, a deletion
bound involving the number of deleted negative edges and an optimal-dual
estimate with a remaining term for weak negative values. Its exact examples
show that a uniform gap below zero cannot simply be imposed. The cut estimate
below is independent of the negative values at most vertices, and quantifies
where such a gap, or an averaged replacement, is actually needed.

## 2. A cut-localized signed-dual theorem

For `J=G-F`, let `U_c(J;G)` be the edges in no `J`-cycle of original mass
at least `c`. Let `0<c<1/4` and choose
\[
 4c<\rho<1,\quad
 B=\{v:D_v>0,\ d_J(v)<\rho D_v\},\quad
 X=\sum_{v\in B}d_J(v).
\]
Thus `X=2e_J(B)+|delta_J(B)|`; both the inside and the cut are measured in
`J`, not in a graph with recomputed original weights. Put
\[
 \kappa=1-\frac{4c}{\rho}>0,\qquad
 \beta=1-\frac{2c}{\rho}>0.
\]

### Theorem 2.1: localized unsupported edges

For every simple `G` and every `F subset E(G)`, without an evenness
assumption,
\[
 \boxed{\quad \kappa\,|U_c(G-F;G)|\le
          2r(G-F)+\beta\bigl(2e_{G-F}(B)+|\delta_{G-F}(B)|\bigr).\quad}
                                                                    \tag{2}
\]
In particular, if every nonisolated vertex retains at least a `rho`
fraction of its original incident edges, then `|U_c|<=2r(G-F)/kappa`,
independently of the *number* of deleted edges.

**Proof.** We first record the light-subgraph fact used in the proof. If
`H` is a subgraph of `G` all of whose cycles have original mass `<t`, then
\[
 |E(H)|\le r(H)+t\sum_{v\in V(H):d_H(v)>0}D_v.                 \tag{3}
\]
Indeed remove the bridges of `H`, at most `r(H)` edges. The remaining
`K` is bridgeless. Every nonempty edge-subgraph `L` of `K` has a
nonisolated vertex of degree in `L` less than `tD_v`: choose a leaf block
of a component of `L`. If it is a bridge, it lies on a `<t`-mass cycle of
`K`, and a nonarticulation endpoint has `1/D_v<t`. If it is 2-connected,
Bondy--Fan with the original edge weights gives
`sum_{v in block} d_B(v)/D_v<t(|B|-1)`, so one of its at least `|B|-1`
nonarticulation vertices has the desired ratio. Peeling these vertices
orients `K` acyclically with outdegree `<tD_v`, giving (3). The Bondy--Fan
statement and the same leaf-block argument are recorded in
`HeavyDual184Research.md`, §2; it is important that the degrees stay `D_v`.

Now use the 2-vertex-connected and bridge blocks of `J`. At each nonisolated
vertex select a block of largest local degree. Root each block--vertex
incidence forest. Comparing with the parent block and charging child blocks
at their parent vertex gives
\[
 \sum_v\bigl(d_J(v)-\max_{B'\ni v}d_{B'}(v)\bigr)
 \le\sum_{B'}d_{B'}(p(B'))\le r(J).                             \tag{4}
\]
Let `R` be the number of `J` edges for which at least one end did not choose
its block. Each is charged in (4), so `R<=r(J)`.

Call a block light if it contains no cycle of original mass at least `2c`.
If a block contains such a cycle, every edge in it lies on a cycle of mass
at least `c`: two disjoint connecting paths from the endpoints of the edge
to the cycle, or their chord/one-endpoint variants, split that cycle into
two arcs, and one of the two resulting cycles retains at least half its
nonnegative vertex mass. Therefore every unsupported edge is nonretained
or is in a light block. Let `H` be all **retained** edges in light blocks.
Any `H`-cycle is contained in one `J` block, so it has original mass `<2c`.

Set `H'=H-B`, and let `h=|E(H')|`. At most `X` edges are removed from `H`
when forming `H'`. For every nonisolated `v` in `H'`, the chosen block of
`v` is light. Thus every `J` edge at `v` not in `H` is nonretained. Since
`v notin B`,
\[
 \rho D_v\le d_J(v)
 =d_{H'}(v)+d_H(v,B)+d_{\rm nonret}(v).
\]
Summing only over nonisolated vertices of `H'`, the second term has sum at
most `X`, and the last at most `2R`. Hence
\[
 \sum_{v\in V(H'):d_{H'}(v)>0}D_v
 \le\frac{2h+X+2R}{\rho}.
\]
Apply (3) to `H'` with `t=2c`:
\[
 \kappa h\le r(H')+\frac{2c}{\rho}(X+2R).
\]
Since `|U_c|<=R+X+h`, multiplying by `kappa` gives
\[
 \kappa|U_c|\le R+r(H')+\beta X\le2r(J)+\beta X,
\]
as claimed. The proof covers isolates and empty graphs. ∎

### Corollary 2.2: actual weak-negative charging

Let `y` satisfy (1), let `F={e:y_e<0}`, `J=G-F`, and define `B,X` using
this `F`. Put
\[
 N_-=\sum_{e\in F}(-y_e),\qquad
 \Delta_+=\sum_{e:y_e>0}(1-y_e)\ge0.
\]
Every positive edge is unsupported in `J`: a heavy cycle of `J` containing
one would have positive signed value. Consequently
\[
 \boxed{\quad
 \sum_e y_e\le\frac{2r(J)+\beta X}{\kappa}-N_- -\Delta_+.
 \quad}                                                           \tag{5}
\]
The nonnegative-degree loss at the saturated vertices can itself be compared
with a **negative cut/inside volume**. Write
\[
 V_F(B)=2e_F(B)+|\delta_F(B)|,
 \qquad N_B=2\sum_{e\in F[B]}(-y_e)+
                   \sum_{e\in\delta_F(B)}(-y_e).
\]
At every `v in B`, `(1-rho)d_J(v)<rho d_F(v)`, so
\[
 X\le\frac{\rho}{1-\rho}V_F(B),\qquad N_B\le2N_-.              \tag{6}
\]
If `V_F(B)=0`, then `X=0`. Otherwise, if `N_B>=eta V_F(B)` for some
`eta>0`, (5) yields
\[
 \sum_e y_e\le\frac{2r(J)}{\kappa}+
 \left(\frac{2\beta\rho}{\kappa(1-\rho)\eta}-1\right)N_- -\Delta_+.
                                                                    \tag{7}
\]
In particular the negative term pays for the cut-localized positive error
whenever
\[
 \eta\ge \frac{2\beta\rho}{\kappa(1-\rho)}.                   \tag{8}
\]
If `F[B]` is empty, then `N_B<=N_-` and the threshold in (8) improves by a
factor of two. These are **average** assumptions only on negative incidences
at `B`; other negative entries can be arbitrarily close to zero.

For the especially simple choice `rho=8c`, valid for `c<1/8`,
\[
 \sum_e y_e\le4r(J)+\tfrac32X-N_- -\Delta_+,\qquad
 \eta\ge\frac{24c}{1-8c}\quad\Longrightarrow\quad
 \sum_e y_e\le4r(J).                                             \tag{9}
\]
For example, at `c=1/100` the sufficient bad-set average is `6/23`.
This condition is incomparable with requiring *every* negative value to
be at most the much smaller fixed negative threshold from the earlier note.

### 2.3. What a superlinear counterexample would have to do

Suppose for some fixed `c<1/8` a sequence of even graphs has `p_c(G)/n ->
infinity`, and choose an optimal signed dual on each. Use `rho=8c` above.
By (9),
\[
 X\ge\frac23\bigl(p_c(G)+N_- -4r(J)\bigr)=\omega(n).
\]
Every vertex of `B` has more than `(1-8c)D_v` incident negative edges. Also
`V_F(B)>=(1-rho)X/rho` and `N_B<=2N_-`; (9) implies
\[
 \frac{N_B}{V_F(B)}\le\frac{24c}{1-8c}+o(1).                  \tag{10}
\]
The `o(1)` is along the proposed sequence, since `X=omega(n)`. Thus a
superlinear signed witness must have **many nonnegative incidences at
negative-saturated vertices**, and their negative cut/inside incidences must
be weak on average. Neither the existence of many weak entries by itself nor
one poorly rounded support is enough.

### 2.4. A tested false strengthening

It is tempting to try to prove `X<=K(n+N_-)` for every feasible dual and
then close (9). This is false, even for connected even `G` and even with
positive entries. Fix `0<c<1/8`, let `rho=8c`, choose a fixed odd integer
`q>1/c`, and let odd `k -> infinity`. Put `n=qk` and `G=K_n`, with original
degree `n-1`. Let `J` be `q` disjoint `K_k` subgraphs, and `F` all other
edges. For sufficiently large `k`, every `J`-cycle is light because
`k/(n-1)<c`, and every vertex is in `B`. Choose `epsilon=n^-3` and set
\[
 y_e=\frac{\epsilon}{k-1}\quad(e\in J),\qquad
 y_e=-\epsilon\quad(e\in F).
\]
Every heavy cycle uses at least one `F` edge. Between successive `F` edges
it uses at most `k-1` `J` edges, so its signed value is at most zero. Thus
`y` is feasible and `y_e<=1`. But
\[
 X=n(k-1)=\Theta(n^2),\quad
 |\{e:y_e>0\}|=\Theta(n^2),\quad
 N_-=\epsilon |F|=\Theta(n^{-1}).
\]
This feasible dual has negative objective and is **not optimal**: Walecki's
Hamilton decomposition of the even complete graph covers all its edges by
cycles of mass `n/(n-1)>1`, so `p_c(G)=0`. The example therefore refutes
only the overly strong all-dual charging lemma, not the conjectured packing
bound. In particular an argument selecting an optimal dual, or replacing
`X` by a genuinely magnitude-sensitive quantity, remains necessary.

### 2.5. Optimality-sensitive comparison at the original-degree scale

Complementary slackness provides a further, independent restriction on an
optimal dual. It does **not** resolve the remaining weak-credit regime.
Let `0<c<1/4`, let `y` be any feasible signed dual, and consider each
nontrivial connected component `G_i` of the **original** graph separately.
Write
\[
 n_i=|V(G_i)|,\quad M_i=\sum_{v\in V(G_i)}\frac1{D_v},\quad
 a_{uv}=\tfrac12\left(\frac1{D_u}+\frac1{D_v}\right).          \tag{10a}
\]
Choose arbitrary `lambda_i in [0,1]` and define a negative-edge cutoff
\[
 \tau_e=\frac{\lambda_i}{n_i-1}+
        (1-\lambda_i)\frac{a_e}{M_i}\quad(e\in E(G_i)),\qquad
 F_\lambda=\{e:y_e<0,\ -y_e\ge\tau_e\}.                       \tag{10b}
\]
Let `J_lambda=G-F_lambda`. Then every edge with `y_e=1` is unsupported
in `J_lambda` with **original** degrees. To see this, suppose a
`c`-heavy simple cycle `C` in `J_lambda` contained such an edge `e`. Its
negative edges satisfy `-y_f<tau_f`. Since `C` has at most `n_i` vertices
and `sum_{f in C}a_f=W_G(C)<=M_i`,
\[
 \sum_{\substack{f\in C\\y_f<0}}(-y_f)
 <\sum_{f\in C\setminus\{e\}}\tau_f\le1,
\]
with the strict inequality also clear when there are no negative edges.
Thus `y(C)>0`, contradicting dual feasibility. This unsupported-edge
statement itself holds for every feasible dual, not only for an optimum.
More generally, in component `i` replace `a_e/M_i` in (10b) by
`(pi_u+pi_v)/2`, where `pi_v>=0` and `sum_{v in G_i}pi_v<=1`. Its sum
around any simple cycle is at most 1, so the same argument and the bounds
(10d)--(10f) below remain valid. If no negative edge remains on the cycle,
then `y(C)>=1` directly, including when some generalized cutoffs vanish.
The later degree charge (10g)--(10h) uses
the specific cutoff (10b). Equation (10b) is the original-degree choice
`pi_v=1/(D_v M_i)`. This permits the cut to be optimized over a whole
unit vertex-credit distribution; no such optimization is assumed to be
small in arbitrary graphs.

Now assume `y` is **optimal**, and take any optimal primal `(x,z)` in (1).
The primal--dual gap is
\[
 \sum_e z_e-\sum_e y_e
 =\sum_e z_e(1-y_e)+\sum_C x_C(-y(C)).                         \tag{10c}
\]
All terms are nonnegative, so `z_e>0` implies `y_e=1`. Hence
`p_c(G)=sum z_e<=|{e:y_e=1}|`. Combining this with the
original-degree deletion theorem of `HeavyDual184Research.md`, §2, gives
\[
 \boxed{p_c(G)\le
 \frac{2r(J_\lambda)+4c|F_\lambda|}{1-4c}.}                    \tag{10d}
\]
The localized theorem (2) also applies to this different deletion set:
for `4c<rho<1`, define
`B_lambda={v:d_{J_lambda}(v)<rho D_v}` and
`X_lambda=sum_{v in B_lambda}d_{J_lambda}(v)`. Then
\[
 \boxed{p_c(G)\le
       \frac{2r(J_\lambda)+\beta X_\lambda}{\kappa}.}          \tag{10e}
\]
In particular, for `c<1/8` and `rho=8c`,
`p_c(G)<=4r(J_lambda)+(3/2)X_lambda`.

These are **optimality-sensitive** bounds: (10d)--(10e) are not asserted
with `p_c(G)` on the left for a nonoptimal `y`. For fixed `c`, an optimum
with only `O(n)` negative edges above any one of the thresholds (10b)
therefore certifies `p_c(G)=O(n)`. In particular, if all negative values
satisfy `-y_e<1/(n_i-1)` in their components, take `lambda_i=1` and get
`p_c(G)<=2r(G)/(1-4c)`, even if there are quadratically many negative
entries. A different sufficient condition uses the generalized vertex
credits above: put `q_v=max({-y_e:e incident to v,y_e<0} union {0})` and
`S_i=sum_{v in G_i}q_v`. If every `S_i<1`, choose `lambda_i=0` and
`pi_v=q_v/S_i` when `S_i>0` (otherwise any unit-budget credits). Every
negative edge is then strictly below its cutoff, so `F_lambda=empty` and
the same linear bound follows. This permits locally concentrated weak
credits and does not assume that `S_i<1` for arbitrary optimal duals.
Taking `lambda_i=1` in (10d) also gives the direct magnitude bound, with
`N_-^{(i)}=sum_{e in E(G_i),y_e<0}(-y_e)`,
\[
 \boxed{p_c(G)\le
 \frac{2r(G)+4c\sum_i(n_i-1)N_-^{(i)}}{1-4c}.}                \tag{10d'}
\]
Thus an optimal dual with total negative magnitude `O(1)` suffices for an
`O_c(n)` deficit; any superlinear deficit forces `N_-=omega(1)` for every
optimum. Conversely, a superlinear deficit forces, for **every** optimal
`y` and every choice of the `lambda_i`, both
\[
 |F_\lambda|=\omega(n),\qquad X_\lambda=\omega(n),             \tag{10f}
\]
and every vertex of `B_lambda` has more than a `(1-rho)` fraction of its
original incident edges in `F_lambda`. Thus the remaining obstruction
must have many negative entries at least of the component-size or
original-degree scale; their magnitudes can nevertheless tend to zero.
The feasible nonoptimal complete-graph example in §2.4 has no values near
this scale and does not contradict the optimality-dependent conclusion.

There is also an explicit magnitude charge when every `lambda_i=0`. Put
`Delta_i=max_{v in G_i}D_v`, and let
`N_i=sum_{e in F_lambda intersect E(G_i)}(-y_e)`. The defining threshold
and the half-edge potential give
\[
 N_i\ge\frac1{2M_i}\sum_{v\in B_lambda\cap V(G_i)}
                 \frac{d_{F_\lambda}(v)}{D_v}.                 \tag{10g}
\]
Since `(1-rho)d_J(v)<rho d_F(v)` on `B_lambda`, (10e) yields
\[
 \boxed{p_c(G)\le\frac{2r(J_\lambda)}{\kappa}
       +\frac{2\beta\rho}{\kappa(1-\rho)}
         \sum_i \Delta_i M_i N_i.}                              \tag{10h}
\]
For `rho=8c` this becomes
`p_c(G)<=4r(J_lambda)+[24c/(1-8c)] sum_i Delta_i M_i N_i`.
On a `d`-regular component, `Delta_i M_i=n_i`. This charge is a genuine
original-degree and negative-magnitude comparison, but the factor
`Delta_i M_i` may grow with `n`; no universal `O(n)` bound follows without
an additional estimate. Neither (10f) nor (10h) rules out weak negative
entries of order `1/n`, so the small-`c` question remains open.

## 3. Two-edge cuts cannot carry a superlinear series obstruction

In an even graph every nonisolated component is bridgeless. Declare
`e~f` when every simple cycle contains either both or neither. For distinct
edges this is equivalent to `{e,f}` being a 2-edge cut: one direction is
cut parity; in the other, deleting `f` makes `e` a bridge, whose separating
cut in the original bridgeless graph is `{e,f}`.

For each equivalence class `A` of size `k`, choose one representative.
The union of all *other* class edges is a forest: any cycle meeting a class
would contain its omitted representative as well. Therefore
\[
 \sum_A(|A|-1)\le r(G),\qquad
 \#\{A:|A|>1\}\le r(G),\qquad
 \sum_{|A|>1}|A|\le2r(G).                                      \tag{11}
\]
For any feasible signed dual, replace the values in `A` by `1` on the
`k-1` nonrepresentatives and by `sum_{e in A}y_e-(k-1)` on the
representative. The new representative is at most 1, every cycle sum is
unchanged, and the total objective is unchanged. Thus there is a normalized
optimal dual with at most one negative edge in each nontrivial class.

For example, let `b=4c/(1-4c)` and `0<c<1/4`. Combining this normalization
with the deletion-sensitive weak-credit inequality in
`HeavyDual184Research.md` gives, for a normalized optimum,
\[
 p_c(G)\le\left(\frac{2}{1-4c}+b\right)r(G)
 +\sum_{\substack{e\text{ in a singleton series class}\\-b<y_e<0}}
       (b+y_e).                                                   \tag{12}
\]
The remaining singleton term is not bounded here. Formula (11) also makes
clear that merely elongating two-edge-cut gadgets cannot provide the
required superlinear density.

## 4. A balanced matroid comparison lemma

The following general lemma is the mechanism behind the group examples; it
is also a direct comparison of positive and negative signed edge sums.

Let the edges of `G` be partitioned into nonempty classes `E_s`, `s in S`,
where `m=|S|`, and let `M` be a matroid on `S` with rank function `r_M`.
Assume for some `1<=t<=m` that
\[
 t|X|\le m\min\{t,r_M(X)\}\qquad(X\subseteq S),                \tag{13}
\]
and that, for each independent `t`-set `T`, the graph with edges
`union_{s in T} E_s` has an exact fractional partition into cycles that are
`c`-heavy **in the original `G`**. Then `p_c(G)=0`. More strongly, every
signed vector satisfying the heavy-cycle inequalities obeys
`sum_{e in E(G)}y_e<=0`, regardless of the values or signs of its entries.

**Proof.** Take `t` parallel indexed copies of every element of `S`, and
partition them among `m` copies of the rank-`t` truncation of `M`. The
matroid-union criterion requires `|X'|<=m r_t(X')` for every subset of the
copies. With `X` its projection to `S`, this follows from
`|X'|<=t|X|` and (13). Since the total is `mt` and each group has size at
most `t`, every group has size exactly `t`; parallel copies force each
generator to occur in `t` different groups. Give the exact local partition
for each group coefficient `1/t`. Every original edge gets load exactly 1.

Equivalently, summing the heavy-cycle constraints against any exact local
partition gives `sum_{e in union_{s in T}E_s}y_e<=0`. Sum over the `m`
balanced groups. Each edge class is counted `t` times, so the total signed
sum is nonpositive. This latter proof does not even use `y_e<=1`. ∎

The matroid-union rank criterion used here is the standard theorem stated,
for example, in `/corpus/src/1302.3811/1302.3811.tex:47-55`; the finite
checks find the partitions by independent-set exchanges.

## 5. Exact fractional Hamilton partitions of elementary-abelian Cayley graphs

An **exact fractional Hamilton partition** of a graph with at least one
edge means nonnegative coefficients on its actual simple Hamilton cycles
with edge load exactly 1. It is stronger than having a Hamilton cycle. It
also implies regularity:
if the degree is `d`, the total coefficient is `d/2`. We first prove two
product switches, without assuming an integral Hamilton decomposition or
edge transitivity of either factor.

### 5.1. Cartesian-product switch: fractional Hamilton closure

**Lemma.** Let `H,K` be simple graphs of respective orders `N,M>=3`, each
with an exact fractional Hamilton partition. Then `H square K` also has
one. No parity hypothesis or integral Hamilton decomposition is required.
In particular, the Cartesian product of two graphs whose edges decompose
entirely into Hamilton cycles has an exact *fractional* Hamilton partition.
This is a fractional analogue of the product question; it does not prove
the integral Bermond conjecture.

**Proof.** The factors are regular, of degrees `2<=d<=N-1` and
`2<=e<=M-1`. Fix Hamilton cycles in them and regard their product as a
torus `C_N square C_M`. First suppose `N,M` have the same parity. We
construct a torus Hamilton cycle `A` with vertical-to-horizontal edge-count
ratio at most `2/(N-1)`:

* If `M` is even, traverse alternating Hamilton paths in the `M` horizontal
  layers, joined cyclically by `M` vertical edges. The ratio is `1/(N-1)`.
* If `M` is odd and `M-1<=N`, in each layer alternately traverse the path
  on columns `1,...,N-1`, join successive paths by `M-1` vertical edges,
  and close by the path along column 0. There are `2(M-1)` vertical edges;
  the inequality
  `2(M-1)/(NM-2(M-1))<=2/(N-1)` is exactly `M-1<=N`.
* If `M` is odd and `M-1>N`, the same-parity hypothesis makes `N` odd.
  Take a closed length-`M` walk in `C_N`: go once around the `N`-cycle and
  add `(M-N)/2` backtracks. In layer `j`, use the long Hamilton path of
  `C_N` between consecutive walk vertices, then a vertical edge to the
  next layer. This is a simple Hamilton cycle with `M` vertical edges and
  ratio `1/(N-1)`.

Averaging `A` over all cyclic translations of the two coordinates gives
uniform inclusion probabilities `h_A>0,v_A>0` for individual horizontal and
vertical torus edges. Therefore
\[
 \frac{v_A}{h_A}\le\frac2{N-1}\le\frac ed.                       \tag{13a}
\]
Interchanging the factors constructs `B` with
`h_B/v_B<=2/(M-1)<=d/e`.

If the orders have different parity, take `N` even and `M` odd by swapping
factors if necessary. When `H` is not complete, `d<=N-2`. The same
column-0 snake works for **all** odd `M`, and its vertical/horizontal
ratio is
\[
 \frac{2(M-1)}{M(N-2)+2}<\frac2{N-2}\le\frac ed.
\]
For the opposite extreme, interchange the factors: the number `N` of layers
is even, giving a ratio `h_B/v_B=1/(M-1)<=d/e`. Thus in both the same-parity
and noncomplete mixed-parity cases, mix the translation averages to obtain
positive probabilities `h,v` with
\[
 dv=eh.                                                          \tag{13b}
\]
Let `x_C,z_D` be the factor coefficients. Their sums are `d/2,e/2`. For
each pair `(C,D)`, take the mixed torus Hamilton cycles with total
coefficient `lambda x_C z_D`, where `lambda=2/(eh)`. Every horizontal edge
of the whole product has load `lambda h(e/2)=1`; every vertical edge has
load `lambda v(d/2)=1` by (13b).

It remains to handle mixed parity when the even-order factor is complete:
`H=K_N`, `N` even, `M` odd. Fix a Hamilton cycle `D` of `K`. First take a
closed length-`M` walk in `K_N` consisting of a triangle and backtracks.
In layer `j` of `K_N square D`, traverse a Hamilton path between the
consecutive walk vertices; completeness supplies such a path for every
pair. Join consecutive layers by one vertical edge. This is a Hamilton
cycle with exactly `M` vertical edges. Averaging over all permutations of
`K_N` and cyclic translations of `D` gives uniform edge probabilities
\[
 h_A=2/N,\qquad v_A=1/N,\qquad v_A/h_A=1/2.
\]
For the opposite extreme, use any Hamilton `N`-cycle in `K_N` and the
alternating-path torus construction with `N` layers. It has `N` horizontal
edges and `N(M-1)` vertical edges. The same averaging gives
\[
 h_B=\frac{2}{M(N-1)},\quad v_B=\frac{M-1}{M},\quad
 \frac{v_B}{h_B}=\frac{(N-1)(M-1)}2.
\]
Since `2<=e<=M-1`, these ratios straddle `e/2`. Mix to obtain
`v/h=e/2`, and for each Hamilton `D` use this mixed distribution with total
coefficient `z_D/v`. A horizontal edge has total load
`(h/v) sum_D z_D=(h/v)(e/2)=1`; a vertical edge over `f in E(K)` has total
load `sum_{D contains f}z_D=1`. All output cycles span the product. This handles
the exceptional case and proves the lemma. ∎


### 5.2. Even-order prism switch

**Lemma.** If a simple `d`-regular graph `H` of even order `N>=4` has an
exact fractional Hamilton partition, then `H square K_2` has one.

**Proof.** Fix a Hamilton cycle `C` of `H`. Use two types of Hamilton
cycle in its prism.

* Type A deletes the same edge of `C` in both layers and joins the resulting
  paths with the two corresponding matching edges. Uniformly averaging the
  deleted edge gives horizontal and vertical inclusion probabilities
  `h_A=(N-1)/N` and `v_A=2/N`.
* Type B uses all `N` matching edges and alternate horizontal perfect
  matchings in the two layers. Alternating between the two possible choices
  gives `h_B=1/2` and `v_B=1`. Evenness of `N` ensures this is one spanning
  cycle.

Since `2<=d<=N-1`, type A satisfies `dv_A<=2h_A` and type B satisfies
`dv_B>=2h_B`. Mix them to get `dv=2h`. If `x_C` is a coefficient in the
partition of `H`, give this mixed prism construction coefficient `x_C/h`.
Each horizontal edge has load 1, and each matching edge has load
`(v/h) sum_C x_C=(v/h)(d/2)=1`. ∎

The even-order hypothesis cannot simply be dropped. In the pentagonal prism
`C_5 square K_2`, every Hamilton cycle has exactly two matching edges: an
odd number is impossible, and using four forces the same two horizontal
path components in both rims and hence two separate circuits. An exact
Hamilton partition would have coefficient sum `3/2` and therefore total
matching load 3, rather than 5. This is not a heavy-packing counterexample:
the five side squares and two rim cycles, each with coefficient `1/2`,
cover every edge exactly and have original mass at least `4/3`.

### 5.3. Generator deletion and the full group theorem

**Theorem.** Let `G` be a simple Cayley graph on an elementary-abelian
prime group. If the group is binary, suppose its generator set has size at
least 2; for an odd prime allow any symmetric set of nonzero generators.
Every nontrivial connected component of `G` admits an exact fractional
Hamilton partition. Consequently
\[
 \boxed{\quad p_1(G)=0.\quad}                                      \tag{13c}
\]
A binary degree-one graph is a matching and is excluded; an edgeless graph
is vacuous. Neither connectedness of the whole graph nor even binary degree
is required.

**Proof.** Work in one component, which is a coset of the span of its
generators. Each generator or antipodal pair defines its own edge class.
Induct on the number `m` of these classes. Call a class a *coloop* if
removing its representative decreases the linear span.

For a binary group, two distinct generators give a 4-cycle, the base case.
If a coloop exists, deleting it leaves at least two generators unless we
are in the base case. The component is `H square K_2`, where `H` is the
connected Cayley graph on the remaining span. The even-order prism lemma
applies to its inductive Hamilton partition. If there is no coloop, every
generator deletion leaves the same component connected. Add the `m`
inductive partitions, each with coefficient `1/(m-1)`: every edge class is
present in exactly `m-1` of them, so its load is 1.

For an odd prime `p`, choose one representative of each antipodal pair. In
rank one, each pair is itself a Hamilton `p`-cycle; the cycles for the
pairs partition the edges. In higher rank, a coloop gives a direct sum of
its cyclic span and the span of the other representatives. Thus the graph
is `H square C_p`; the product lemma applies. With no coloop, average all
`m` deletion partitions exactly as in the binary case. This completes the
induction.

If a component has `N` vertices and degree `D>0`, its Hamilton cycles have
original mass `N/D>1`, because the graph is simple and `D<=N-1`. Combining
all component partitions therefore proves (13c). In signed-dual form, for
any `y` satisfying the Hamilton-cycle inequalities, summing them with the
exact coefficients gives `sum_e y_e<=0`; no lower bound on `y_e` is used.
∎

**Product and mixed-prime corollary.** Any Cartesian product of finitely
many connected nontrivial graphs with exact fractional Hamilton partitions
has one itself by §5.1, hence has `p_1=0` using its own original degrees.
In particular let the group be a direct product of elementary-abelian
groups for **distinct** primes, and let each generator be supported in a
single prime factor. If the binary generator set has size either 0 or at
least 2, then every nontrivial component is a Cartesian product of the
components from the theorem, after omitting singleton factors, and again
`p_1=0`. This includes mixed prime orders and need not be even. A binary
degree-one factor is not covered by this corollary; the odd-prism example
shows why it cannot simply be treated as another Hamilton-partitioned factor.

### 5.4. Independent-subgroup matroid certificates: binary

The two independent-subgroup certificates below give weaker numerical
thresholds than (13c), but use only the general matroid comparison (13).
They isolate a different comparison mechanism and will also be useful for
the integral refactorizations in §6.

Let `S subset F_2^d\{0}` consist of `m>=2` distinct generators, and let
`G=Cay(F_2^d,S)`; it has degree `m`. It need not be connected or even. Let
`t>=2` be minimal subject to `2^t>=4m/5`. For any `X subset S` of binary
rank `s`, `|X|<=2^s-1`. We verify (13).

* If `t=2`, rank-one sets have size at most 1 and `m>=2`.
* If `t=3`, `m>5`; for ranks 1 and 2 use sizes at most 1 and 3.
* If `t=4`, `m>10`; for ranks 1,2,3 use sizes at most 1,3,7.
* If `t>=5`, then `2^(t-1)<4m/5` and
  `(2^s-1)/s` increases with `s`. For `s<t`,
  \[
   \frac{t|X|}{s}\le
   \frac{t(2^{t-1}-1)}{t-1}
   <\frac{4t}{5(t-1)}m\le m.
  \]
For rank at least `t`, (13) is automatic. The inequality also ensures
`rank(S)>=t`.

For every independent `t`-set, its generator graph is a disjoint union of
copies of `Q_t`. The binary reflected Gray code is a Hamilton cycle of
`Q_t`, and the cube is edge-transitive under translations and coordinate
permutations. Averaging its images and scaling produces an exact fractional
Hamilton-cycle partition of each cube, including for odd `t`. Each cycle
has original mass `2^t/m>=4/5`. Lemma 4 therefore proves
\[
 \boxed{\ p_{4/5}(G)=0\quad\text{for every binary Cayley graph of degree
 at least 2}.\ }                                                  \tag{14}
\]
Degree 1 is a matching and is excluded; degree 0 is trivial. The statement
at any smaller threshold follows immediately. A fully explicit orbit uses
only cyclic coordinate rotations and translations: in each `Q_t` the
`t2^t` resulting Gray cycles cover every edge exactly `2^(t+1)` times.

### 5.5. Independent-subgroup matroid certificates: odd prime

Let `p` be odd, and choose one representative from each antipodal pair of
generators; suppose there are `m>=1` representatives. The original graph
has degree `2m`. Set `t` to be the least positive integer with `p^t>=m`.
A rank-`s` subset has at most `(p^s-1)/2` representatives. If `t=1`, the
rank condition is immediate. If `t>=2`, `p^(t-1)<m` and, for `s<t`,
\[
 \frac{t|X|}{s}\le
 \frac{t(p^{t-1}-1)}{2(t-1)}
 <\frac{t}{2(t-1)}m\le m.
\]
The rank-`t` truncation therefore satisfies (13).

An independent `t`-set induces cosets of the Cartesian product `C_p^t`.
It has a Hamilton cycle and is edge-transitive, so a uniform Hamilton orbit
is an exact fractional partition. Its cycles have original mass
`p^t/(2m)>=1/2`. Hence
\[
 \boxed{\ p_{1/2}(\operatorname{Cay}(F_p^d,S\cup-S))=0\quad
 \text{for every odd prime $p$ and every $S$.}\ }              \tag{15}
\]
For the Hamiltonicity/decomposition of products of cycles see the
Kotzig--Foregger--Aubert--Schneider results summarized in
`/corpus/src/1905.10114/1905.10114.tex:107-111`. The proof does not use a
Hamilton decomposition of the **whole** Cayley graph.

The comparison of (14)--(15) with (1) is exact: within these families the
positive signed edge mass is at most the negative mass, however small
individual negative entries are. No integrality conclusion follows from
this comparison alone.

## 6. Integral global refactorization for group graphs

These constructions make no reference to, or selection from, an input
fractional support. The Hamilton-decomposition input used below is the
classical result that even-dimensional hypercubes and Cartesian products of
cycles have Hamilton decompositions; see the same corpus source above.

### 6.1. Binary: a uniform `1/16` threshold

Let `m=|S|` be even. If `m<32`, decompose the even graph into simple cycles
in any way; each has mass at least `3/m>1/16`. The empty graph is trivial.
For `m>=32`, let `t` be the largest **even** integer with `2^t<=m`, so
`t>=4` and `m<2^(t+2)`. Set
\[
 k=\lceil m/t\rceil,\quad b=(kt-m)/2,\quad a=k-b.
\]
The numbers are nonnegative integers: `b< t/2`, and
`k>=m/t>=2^t/t>=t/2`. We will partition the generators into `a` independent
sets of size `t` and `b` independent sets of size `t-2`.

The matroid-union criterion holds. For a subset of rank `s>=t`, the total
truncated rank is `at+b(t-2)=m`. For `s<=t-2` it is `ks`; since
`(2^s-1)/s` is increasing,
\[
 k\ge\frac{2^t}{t}\ge\frac{2^{t-2}-1}{t-2}.
\]
For `s=t-1`, the total is `m-a>=m-k`, and
\[
 m-k\ge m(1-1/t)-1\ge2^{t-1}-1.
\]
These bounds dominate the maximum `2^s-1` generators of rank `s`. Thus
matroid union gives the desired partition; the capacity sum being `m`
forces every group to have its specified size.

Each group induces disjoint even-dimensional cubes, with an integral
Hamilton decomposition. Every resulting cycle has at least `2^(t-2)`
vertices, and
\[
 \frac{2^{t-2}}{m}>\frac1{16}.
\]
The edge sets of different groups are disjoint, giving
\[
 \boxed{\ p_{1/16}^{\rm int}(\operatorname{Cay}(F_2^d,S))=0
 \quad\text{for every even $|S|$}.\ }                            \tag{16}
\]
When `b=0`, all groups have size `t` and the stronger threshold
`2^t/m>1/4` is available. The universal constant `1/16` is not claimed sharp.

### 6.2. Odd prime: full partition, with prime-dependent threshold

Let `p` be odd and `m` the number of antipodal generator pairs. Choose
\[
 t=\max\{1,\lfloor\log_p(2m+1)\rfloor\}.
\]
For `t=1`, separately use the `p`-cycle factors of every generator; because
`2m+1<p^2`, their mass `p/(2m)>1/p^2`.

For `t>=2`, put `k=ceil(m/t)`, `b=kt-m`, and `a=k-b`. Since
`m>=(p^t-1)/2>=(3^t-1)/2`, one has `k>=t-1>=b`, so the capacities are
nonnegative and `at+b(t-1)=m`. For a rank-`s<t` set the total truncated
rank is `ks`. The function `(p^s-1)/s` increases, and
\[
 k\ge\frac{p^t-1}{2t}
 \ge\frac{p^{t-1}-1}{2(t-1)}.
\]
For rank at least `t`, the total rank is `m`. Matroid union therefore
partitions the generators into independent groups of sizes `t` and `t-1`.
Their cosets have Hamilton decompositions as products of `p`-cycles. Since
`2m+1<p^(t+1)`, even the smaller groups give
\[
 \frac{p^{t-1}}{2m}>\frac1{p^2}.
\]
Thus, for all `d` and all generators,
\[
 \boxed{\ p_{1/p^2}^{\rm int}(\operatorname{Cay}(F_p^d,S\cup-S))=0.
 \ }                                                              \tag{17}
\]
For primes bounded by a fixed `P`, (16)--(17) give a uniform positive
threshold, independent of the dimension. For unbounded `p`, (17) alone does
**not** give a universal fixed threshold.

There is also a higher-threshold subcase. In §5.5 let
`t=ceil(log_p m)` (with `t=1` when `m=1`). If `t` divides `m`, the uniform
density inequality gives, by matroid union, `m/t` disjoint independent
`t`-sets. Their torus Hamilton decompositions give a full integral
original-`1/2`-heavy partition. This applies for example whenever `m<=p`.

## 7. Harmonic cell transfer with unrestricted vertex overlap

### 7.1. Fractional and integral transfer

Partition `E(G)` into exceptional edges `E_0` and edge-disjoint cells
`F_1,...,F_h`. Their vertex sets may overlap arbitrarily. Suppose every
nontrivial connected component `K` of every cell has an exact fractional
Hamilton partition, and define its **original-degree harmonic mass**
\[
 \sigma_G(K)=\sum_{v\in V(K)}\frac1{D_v}.
\]
Components are indexed by their cells, even when their vertex sets coincide.
Then, for every `c>0`,
\[
 \boxed{\quad p_c(G)\le |E_0|+
 \sum_{\substack{K\text{ a cell component}\\\sigma_G(K)<c}}|E(K)|.
 \quad}                                                           \tag{18}
\]
If the good components have **integral** Hamilton decompositions, the same
bound holds for `p_c^int(G)`.

**Proof.** Every Hamilton cycle of a component `K` has exactly original mass
`\sigma_G(K)`, irrespective of how the original degrees vary across `K`.
Use its exact Hamilton partition when `\sigma_G(K)>=c`, and leave all edges
of the other components and `E_0` uncovered. Components and cells are
edge-disjoint, so their packings are compatible even when all their vertex
sets coincide. The same construction is integral when the local partitions
are. ∎

Theorem 5.3 supplies the hypothesis for elementary-abelian Cayley cells of
any odd prime and for binary cells of degree at least 2. Binary degree-one
components are matchings and must be charged as exceptional, unless other
cells or global cycles cover them. Cauchy's inequality supplies the simple
sufficient condition
\[
 \sigma_G(K)\ge\frac{|V(K)|^2}{\sum_{v\in V(K)}D_v}.              \tag{18a}
\]
For a component with `\sigma_G(K)<c`, every cycle *contained in that
component* is light, since its vertices form a subset of `V(K)`. But a
cycle mixing several cells can be heavy and cover its edges: the right side
of (18) is an upper bound, **not** a lower bound or a counterexample.

As a corollary, suppose each `F_i` is a Cayley graph of local degree `d_i`,
each binary cell has degree at least 2, and for some fixed `Lambda>=1`
\[
 D_v\le\Lambda d_i\qquad(v\in V(F_i)).                            \tag{18b}
\]
Each component has at least `d_i+1` vertices, so
`\sigma_G(K)>1/Lambda`. Thus
\[
 \boxed{\quad p_{1/\Lambda}(G)\le |E_0|.\quad}                   \tag{18c}
\]
This includes arbitrarily many overlapping cells and imposes no bound on
the overlap budget `I`; balance is sufficient but is not required by (18).

For an **integral** balanced-cell corollary, let all odd primes used be at
most `P`. If all binary cell degrees are even, §6 gives
\[
 p_{\min\{1/16,1/P^2\}/\Lambda}^{\rm int}(G)\le |E_0|.
\]
Ignore the `1/P^2` term if there are no odd-prime cells. For an odd-degree
binary cell, instead discard one generator matching; a degree-one cell is
discarded entirely. Since the local degrees at a vertex sum to at most
`D_v`, (18b) implies `sum_i |V(F_i)|<=Lambda n_+`, and all discarded
matchings have at most `Lambda n_+/2` edges. In a surviving odd binary
cell `(d_i-1)/d_i>=2/3`, yielding
\[
 p_{\min\{1/24,1/P^2\}/\Lambda}^{\rm int}(G)
       \le |E_0|+\Lambda n_+/2.                                 \tag{19}
\]
These are sufficient hypotheses, not an assertion that every graph has
such cells. The graph `G` need not be even for the constructions; if it is
even, an integral residual is even because only cycles were deleted.

### 7.2. Dense 2-connected relabeled two-cell family

Let `q=2^d>=8`, and take vertices `F_2^2 x F_2^d`, four layers of size
`q`. Choose subsets `A,B subset F_2^d`, each of size `q/2`, containing
`0` and the `d` standard basis vectors. Let
\[
 S_1=\{(1,0,a):a\in A\},\qquad
 S_2=\{(0,1,b):b\in B\}.
\]
Independently apply **arbitrary** permutations within each of the four
layers to the two Cayley graphs before taking their union. Cell 1 only
joins pairs of layers differing in the first bit; cell 2 only joins pairs
differing in the second bit. Thus their edge sets remain disjoint, each
cell has degree `q/2` at every vertex, and the union `G` has even degree
`D=q`. Writing `I=sum_v(D-max_i d_{F_i}(v))`,
\[
 n=4q,\qquad |E(G)|=2q^2=n^2/8,\qquad
 I=2q^2=n^2/8.                                                    \tag{20}
\]
The chosen generators make each cell component span exactly two layers,
with `2q` vertices. Therefore its original Hamilton mass is exactly
`2q/q=2`. Theorem 5.3 and the integral balanced-cell bound give
\[
 \boxed{\quad p_2(G)=0,\qquad p_{1/32}^{\rm int}(G)=0.\quad}     \tag{21}
\]
The graph is 2-connected: each cell component is a connected
vertex-transitive graph of degree at least 4, so it has no cut vertex
(every finite connected graph has a non-cut vertex, and transitivity then
makes all vertices non-cut). After removing any one vertex these four
components remain connected and their layer-incidence graph is a 4-cycle.
Arbitrary layer-preserving relabeling does not change the reasoning.

The verifier also contains a **finite** static Hamilton-decomposition
certificate for a relabeled `q=16` instance: 16 integral cycles of original
mass 2 partition its edges. This establishes `p_2^int=0` for that instance
only; (21) does not assert it for every choice of `q,A,B`.

### 7.3. A many-cell parity barrier defeated by unrestricted Walecki cycles

Let `d>=5` be odd, `n=2^d`, and let `alpha` be a primitive element of
`F_{2^d}`. It has degree `d` over `F_2`, so
`1,alpha,...,alpha^(d-1)` is a basis. Take all nonzero binary generators
except `alpha^(n-2)`. Their Cayley graph is
\[
 G=K_n-M,\qquad D=n-2,
\]
where `M` is one perfect matching; in particular `G` is even. Write
`n-2=Qd+R` with `0<=R<d`. Divide the first `Qd` powers into the `Q` sets
\[
 S_i=\{\alpha^{id},\alpha^{id+1},\ldots,\alpha^{id+d-1}\},
 \qquad 0\le i<Q.
\]
Each is a basis, being an invertible scalar multiple of the power basis.
For `d>=5`, `2^d-2>=d(d-1)`, so `Q>=d-1>=R`; assign one of the remaining
`R` generators to each of `R` different cells. The resulting `Q` cells
are edge-disjoint, connected and spanning, of degrees `d` or `d+1`.

* Every cell has an exact fractional Hamilton partition by §5.3. Every
  such Hamilton cycle has original mass `n/(n-2)>1`, so together they give
  an exact original-1-heavy partition.
* At least `Q-R` cells have **odd** degree `d`. If an integral packing is
  constrained to use only cycles wholly inside individual cells, its
  residual has odd degree at every vertex of every odd cell. It therefore
  leaves at least
  \[
   (Q-R)n/2=\Omega(n^2/\log n)                                   \tag{22}
  \]
  edges. This is solely a **cell-restricted** barrier.
* Unrestricted globally switched cycles eliminate it completely. Walecki's
  decomposition of `K_n-M` consists of `n/2-1` Hamilton cycles, all of
  original mass `n/(n-2)>1`. Consequently
  \[
   \boxed{\quad p_1^{\rm int}(G)=0.\quad}                         \tag{23}
  \]
  Explicitly, for `n=2k`, label the vertices by `infinity` and
  `Z/(2k-1)`. For `j=0,...,k-2`, use the cycle
  \[
   (\infty,j,j-1,j+1,j-2,j+2,\ldots,j-(k-1),j+(k-1),\infty),
  \]
  with finite entries modulo `2k-1`. These cycles are edge-disjoint and
  their complement is a perfect matching; relabel that matching as `M`.

The number of cells is `Q=Theta(n/log n)`, their degree-imbalance factor
is `Theta(n/log n)`, and
\[
 I=n\bigl(n-2-d-\mathbf 1_{R>0}\bigr)=\Theta(n^2).
\]
Thus neither bounded cell overlap nor the degree-balance hypothesis (18b)
is available uniformly, yet the harmonic transfer and the explicit global
refactorization work. The verifier checks `d=5,n=32`: six spanning odd
cells, `I=800`, a cell-restricted residual of at least 96, and **15** global
Hamilton cycles covering all 480 edges. The lower bound (22) is never
claimed for unrestricted cycles.


## 8. What remains, and reproducibility

The new inequality (5) leaves precisely the dense, negative-saturated
cut-volume `X`. Section 2.4 proves that this volume cannot be charged to
negative magnitude for **all** feasible duals; it remains open here whether
one can choose an optimal dual, or a better magnitude-sensitive cut
potential, for which the required charging holds. The exact examples in
`HeavyDual184Research.md` show that a fixed lower gap on all negative values
is not an admissible replacement.

The group and cell theorems genuinely use special structures; the general
harmonic transfer needs no balance, but its Hamilton-partition hypothesis
is not known for arbitrary cells or graphs. The subcube constructions avoid
that hypothesis, but require independent Cartesian coordinates and do not
provide a corresponding comparison for arbitrary graphs. Conversely, the
prior linear unrestricted integral gap in `RandomCycle184Research.md`, §4, shows that
zero fractional deficit can coexist with a `Theta(n)` optimal integral
remainder. Thus one cannot ask for multiplicative-only or `o(n)` additive
rounding, even with arbitrary switches. The boundary-1 examples in §1 are
genuine unrestricted counterexamples, but neither they nor any fixed-support
barrier disproves the fractional `O(n)` bound for a small fixed `c`.

From `/workspace/leanproject` run

```text
python3 -B Submission/HeavyResolution184ResearchVerify.py
python3 -B Submission/HeavyResolution184ResearchHamiltonVerify.py
python3 -B Submission/HeavyResolution184ResearchEndpointVerify.py
python3 -B Submission/HeavyResolution184ResearchExtensionVerify.py
python3 -B Submission/HeavyResolution184ResearchHeisenbergVerify.py
python3 -B Submission/HeavyResolution184ResearchHeisenbergIntegralVerify.py
python3 -B Submission/HeavyResolution184ResearchLexicographicVerify.py
python3 -B Submission/HeavyResolution184ResearchTranspositionsVerify.py
python3 -B Submission/HeavyResolution184ResearchJoinVerify.py
python3 -B Submission/HeavyResolution184ResearchTripartiteVerify.py
python3 -B Submission/HeavyResolution184ResearchManyCutsVerify.py
python3 -B Submission/HeavyResolution184ResearchSplitIntegralVerify.py
python3 -B Submission/HeavyResolution184ResearchMergerVerify.py
python3 -B Submission/HeavyResolution184ResearchProductsVerify.py
python3 -B Submission/HeavyResolution184ResearchSubcubesVerify.py
python3 -B Submission/HeavyResolution184ResearchBipartiteProductsVerify.py
sha256sum Submission/Spec.lean
```

All sixteen scripts passed. The first checks the rank inequalities for binary
degrees `2..30000` and six odd primes up to `m=10000`; materializes
independent-subgroup fractional and integral partitions; checks the
relabeled overlapping cells; tests (2) on all 118,098 five-vertex
`(G,F,c,rho)` cases and on padded degree-40 examples; checks (10b)--(10h)
against exact optimal primal/dual certificates and 423,960 literal
cycle/edge cutoff budgets using degree, maximal-negative-incidence, and
concentrated vertex-credit profiles; checks series normalization in the 1,024 even
six-vertex graphs; and enumerates all
62,823 actual cycles of the simple `a=9` endpoint example. The second
verifies exact Hamilton-product and prism loads, actual binary/odd-prime
generator-induction cycles, the odd-prism limitation, a static relabeled
cell certificate, and the 15-cycle global Walecki partition in §7.3. The
third checks the exact primal cycles, dual cut structure, 2-connectivity,
original weights, and heavy support of **every edge** in five instances of
§1.1 up to `a=51`. It also checks the exact `c=1` primal and dual values,
all two-vertex deletions, and every-edge support in five §1.2 checks at
thresholds 1, 2, 3 and 5. The fourth checks all small arbitrary-core joins,
overlapping cells, and the sharpened group constructions in the first
follow-up. The next two check the fractional Heisenberg distributions,
nonabelian triple switches, and all 8,192 Heisenberg Cayley graphs at `p=3`,
together with larger-prime examples. The lexicographic script checks
complete-fiber switches, a non-integrally-decomposable fractional base, and
connected and disconnected higher-dimensional Heisenberg examples. The next
checks actual symmetric-group cycle partitions, an infeasible coarse support
that disappears under unrestricted switching, the large shared-star
comparison, and integral matching regrouping. The balanced-join script checks
4,583 exact partitions, including all small cores, and overlapping even
cells using original host degrees. The tripartite script checks actual
three-cut partitions and explicit even/odd cyclic refactorizations. The
many-cut script checks the strengthened one-sided fourth-moment inequality,
pairwise sign marginals, 265,920 actual cycle occurrences in an unequal even
host, and 30,240 cycle occurrences for a tail probability between the old
`1/60` and the new `1/33` criteria, plus grouped refactorizations. The
split-integral script checks 8,000 balanced schedules,
50,000 1-heavy rounding arithmetic cases, actual cycles found by a
solver-free exact-cover search, private-side overlaps, and original-degree
block charging. The merger script checks 14,738 exact small-intersection
comparisons, cover/dual certificates, four even clique rings with literal
Hamilton partitions and light-triangle obstructions, four original-degree
counterexamples to constants above one-third, and 2,208 actual Hamilton
occurrences in two balanced overlapping-route certificates. The latter
also check all 396 possible core/outside cut-size combinations and the weak
signed-dual equality. The product script checks torus and odd-prism marginals,
64,800 actual non-Hamilton Petersen-product cycle occurrences, exact integral
refactorizations including all 60,000 edges of `P^{square 4}`, and 4,661
finite degree schedules. The subcube script checks 602,112 actual heavy
8-cycle occurrences and exact loads in a product with a bridged cubic factor,
matching colorings on 176 regular and 204 nonregular graphs, finite
Chernoff-tail and scheduling cases, literal nonregular even-product cycles,
and both parities of the exact hypercube amplification. The bipartite-product
script checks exact local-embedding loads without automorphisms, including
nonisomorphic factors and a non-edge-transitive subdivided triangular prism;
one three-factor test verifies all 10,800 edges across 248,832 embeddings of
each template. It also checks 11,025 two-factor degree pairs and their
harmonic ratios, literal exact integral star optima, the overlapping-cell
transfer, and a 4-heavy integral packing of 9,248 cycles on a 793,152-edge
even overlap host. It checks all 1,377 binary cubes of another even host and
the signed support dual's violation by an unrestricted heavy cycle. The scripts
use NetworkX and exact certificates from `Amplification184Verify.py` where
applicable, with `Fraction` or integer arithmetic for the asserted loads,
weights, degrees, cuts and ranks. Finite checks are aids to falsification,
not proofs of the asymptotic statements.

The initial and final `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
