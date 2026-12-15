# Independent audit of RainbowRounding184Research.md

## Verdict and scope

I checked the proof symbolically, not by relying on the companion numerical tests. I found **no gap in the claimed universal bipartite bound**. With the cited Pyber cover theorem and the product-of-permutations lopsided LLL, its arguments establish the following paper theorem, with an absolute constant `C`: if `G` is simple bipartite with parts of sizes `k >= 2` and `n`, then

\[
 \tau(G)\le C\{n+k[\log_2(2k)]^5[\ln(2\log_2(2k))]^6\}.
\]

For `k <= 1`, `tau(G) <= n`. Here `tau` is an **edge partition** into simple cycles and individual edges. The proof uses freedom to choose the auxiliary pairings; it does not prove the stronger fixed-coloring conjecture or the Erdős–Gallai conjecture. This is a mathematical audit, not a Lean verification.

All line references to the audited note below are to `/workspace/leanproject/Submission/RainbowRounding184Research.md`. The note was not edited. `Submission/Spec.lean` was not edited.

## External inputs and their hypotheses

* **Pyber**, invoked at lines 81–85 and 120–130: CFS `/corpus/src/1310.0632/1310.0632.tex:18-22` states that every simple `v`-vertex graph has an edge **cover** by at most `v-1` cycles and edges. The proof applies this to each nontrivial component of the simple graph `Q_j`, not to the colored multigraph. All dual weights on `Q_j` are positive, so overlap in the cover goes in the needed direction. No cover-to-partition conversion is assumed.
* **Permutation lopsided LLL**, lines 81–88 and 412–445: Harris–Srinivasan `/corpus/src/1612.02663/lllperm-journal3-arxiv.tex:53-73` allows independent uniform permutations of different sizes, canonical atomic events, and the closed adjacency relation consisting of **any common domain or range position**, including identical assignments and the event itself. The note uses exactly that stronger relation and criterion. Dummy domain positions extend every injection to a uniform permutation. The two coordinates of an event involve distinct pair-permutations, so its probability is `1/(w_e w_f)`.
* The other main inputs are finite LP strong duality, Hall's theorem, Kruskal's algorithm, standard Chernoff bounds and the hypergeometric bound. Their hypotheses are met in the locations checked below. Tomon's theorem and Wang's work (lines 89–92, 177–179) are only contextual: no no-rainbow-cycle theorem is substituted for the proved long-cycle statement.
* The **optional** reference to the earlier quadratic-additive bound at line 58 refers to `BipartitePairingResearch.md:198-262`. Its sharper `O(k^2 log log k)` version additionally invokes CFS's general cycle-and-edge partition theorem (`/corpus/src/1310.0632/1310.0632.tex:25-30`) and König's bipartite edge-coloring theorem. This optional comparison is not used in the bipartite proof in the audited note. The earlier proof's incidence graph really is bipartite, with left degree at most `3k` and right degree at most `k/2`, and its simple layers are globally rainbow.
* The reservoir application below also uses Lovász's edge-partition theorem, stated at CFS `:10-16`, and, for one example, the CFS sparse-graph corollary at `:212-216,230-234`. These are separate from the two inputs used for (5).

## Line-located audit of the proof

### Forest LP and dependent rounding, lines 94–173

1. **Threshold rank identity, 96–104.** A decreasing-weight Kruskal forest is maximal at every positive integer threshold, so the sum of threshold ranks is exactly `T(a)`.
2. **LP and signed dual, 106–131.** The singleton identity columns give feasibility, full row rank and an optimal basic solution with at most `m = binom(k,2)` positive variables. The dual is free in sign. Restricting to positive-weight dual edges before applying Pyber is essential and is done correctly: for each threshold, the sum of the positive dual weights is at most the graphic rank. The nonpositive terms can then be discarded in an upper bound. Summing over integer thresholds proves `LP(a) <= T(a)`; it is not an application of Pyber as a partition theorem.
3. **Rounding, 133–173.** The pair move preserves each expectation and the sum, and fixes at least one coordinate. The last Bernoulli makes the final sum a floor or ceiling of the original sum. Both products of any chosen coordinates and products of their complements are supermartingales; the usual upper and lower Bernoulli moment bounds therefore apply to each row. The fractional mean of row `e` is at most `a_e`. Bernstein with parameter `10 ell` gives failure probability at most `2 exp(-10 ell)` for the displayed `10(sqrt(a_e ell)+ell)` tolerance. The union bound over fewer than `k^2/2` rows is strictly below 1. Zero rows stay zero. No independence between rows is needed.

### Long rainbow cycle, lines 175–332

4. **Log-maximal selection and local density, 181–190, 309–314.** Maximizing over induced subgraphs is enough to dominate all subgraphs. The induced-set edge bound and `delta(J) >= d(J)/2` follow. Because `L = log_2 j <= log_2 k < Lambda(k)` and the logarithmic factor is nondecreasing, the threshold on `d(G)` implies (10) for `J`; the large lower bound on `d(J)` forces `j >= 64`.
5. **Connector constants, 201–226.** For every real `L >= 6`, `R <= 8192 L ln(2L)`, `1/(3R) <= q <= 1/R`, `D <= 3 q^{-1} ln(200R)`, and `ln(200R) <= 10 ln(2L)`. In particular
   \[
   qd/D\ge d/[27R^2\ln(200R)]\ge 10^{12}/(270\cdot8192^2)>1/16.
   \]
   For the first inequality of (11), write `t=ln(2L)>=1`: `2R+1 <= 16384 L t+1 <= 7d/(512L)` using the stated degree bound. For the third, `qd/(32L) >= 10^12 t^2/(96*8192) >= 10t >= ln(100R)`. Finally `D >= 2q^{-1}ln(200R)` gives `2 exp(-qD) <= 1/(100R)`. These hold for all real `L>=6`, not just sampled values.
6. **Round growth, 228–291.** Proper coloring and simplicity give at most `d/(64L)` forbidden crossing edges per reached vertex. In the many-high-degree-targets case, properness at each target makes its incident colors distinct; Markov on the number missed needs no independence between targets. In the other case, the three named edge sets do cover `E(J)`. The logarithmic-density estimate yields (12), and subtracting forbidden edges leaves at least `db xi/(4L)` permissible edges. Each sampled color has weight at most `b`, so weighted Bernoulli Chernoff gives the stated exponent `-qd xi/(32L)`. The `D`-bound on target degree and `qd/D >= 1/16` give at least `g` new vertices. The growth rates use at most `512L+1` successful rounds below `sqrt(j)` and `512(L+3) ln L+1` thereafter; the union of conditional failure probabilities is at most `1/100`.
7. **Disjoint half-samples and cycle closure, 295–322.** The union of the `R` independent `q`-samples has the product half-sample law. Reachability with a suitable witness is a property of this union, so two complementary half-samples have the stated marginal success probabilities and succeed jointly with positive probability. First-intersection truncation makes the concatenation simple, and the half-samples make it rainbow. The greedy path has `s=floor(d(J)/(1024L)) >= 2`; forbidding its internal vertices and all its colors meets the connector budget. The connector contains at least one edge, hence the cycle has length `s+1 >= d(J)/(1024L)` despite the floor.
8. **Dyadic sum, 324–332.** While a phase has between `M/2` and `M` edges, each removed cycle has at least `M/(1024 k Lambda)` edges. Thus the phase costs `O(k Lambda)` cycles. There are `O(Lambda)` phases and the terminal singleton contribution is `O(k Psi)`; `Psi >= Lambda^2` absorbs the cycle sum.

### Layering and bounded-color iteration, lines 334–404

9. **Layering, 336–343.** Each simple layer inherits the proper coloring. Its nontrivial connected components have `r+1 <= 2r` vertices; summing their costs over layers and the threshold-rank identity gives `rho(H) <= P(k)T(H)`. Isolates cost zero.
10. **High-multiplicity support, 345–352.** Parallel copies have distinct colors, so pairing them creates rainbow digons. If high support is partitioned into `a` forests, its total weight is at most `aT(H)`, giving at most `aT(H)/2` digons. Every remaining multiplicity is at most `R` and the `R` simple layers give the stated residual cost.
11. **Comonotone functions and Hall, 356–383.** The square-root derivative is at most `1/2`, so the integer increment of `eta` is 0 or 1. Both `r(w)` and `v(w)` are nondecreasing functions of `w`; a common Kruskal ordering proves `T(w)=T(r)+T(v)`. If `v_e>0`, rounded total demand is at most `w_e-p`; every active list therefore has at least `p` distinct colors, and each color occurs in at most `p` lists. Hall's condition holds for every subfamily. Cycles and then singleton demands can be executed without reusing copies.
12. **Stage summation, 385–404.** On a forest, Cauchy–Schwarz gives (15). For `T=T(w)>10000k(p+ell)`, its first line even gives
   \[
   T(h)/T\le 240/10000+20/100<1/2.
   \]
   The `2[T(w)-T(h)]` terms telescope; square-root errors form a geometric series because the forest weight halves. The `k ell` errors are absorbed by those square roots on active stages. The terminal `P(k)B` has the advertised order. Young's inequality gives (3).

### Permutation LLL and random pairings, lines 406–585

13. **LLL domain and range counts, 412–445.** For one coordinate `(e,slot,c)`, range-overlap events use at most `w_e` slots and at most `r-1` other pairs per slot, each of probability at most `1/(w_e W)`; their total is at most `r/W`. Domain overlaps have at most `w_e` colors and at most `r-1` partners each, with the same total. Count both coordinates, including coincident assignments and the event itself: the closed-neighborhood probability sum is at most `4r/W <= 1/16`. With `mu(A)=2 Pr(A)`, the product is at most `exp(1/8)<2`, satisfying exactly the cited LLL criterion. Slot injections enforce the pair-copy capacities globally, not just cycle by cycle.
14. **Lifting and expected forest, 449–468.** A rainbow auxiliary cycle, including a digon, lifts to a simple original cycle because its `A` vertices and its colors `b` are distinct. Auxiliary singleton edges cost two original singleton edges; odd `B`-vertices contribute at most `n` more. For degree `d_b`, a specified pair occurs with probability `1/(d_b-1)` if `d_b` is even and `1/d_b` if odd. A forest induces at most `d_b-1` edges on the neighbors, so `T(mu) <= n`. This is a bound on `T(Ew)`, not on `E T(w)`: for `G=K_{4,1}`, `T(Ew)=1` but `E T(w)=2`. The note does not make that false interchange.
15. **Matching moments, 470–497.** For `j` prescribed disjoint matching edges the probability is the reciprocal of `prod_{i=0}^{j-1}(D-1-2i)`. With at most `D-1` candidate edges,
   \[
   j!\frac{\binom{D-1}{j}}{\prod_i(D-1-2i)}
   =\prod_{i=0}^{j-1}\frac{D-1-i}{D-1-2i}\le2^{j-1},
   \]
   since the product decreases with `D` and at `D=2j` equals `2^{j-1}`. Summing the binomial expansion of `2^{|M intersect F|}` gives `Q=(1+e^2)/2`. After conditioning on any realizable pair, the remaining matching is uniform; the restricted support cycle loses at most one edge to become a forest. A factor 2 for the conditioned edge and a factor 2 for that possible deletion prove `4Q`, including when the conditioned pair is not on the cycle, when a dummy is present, and when the remainder is empty.
16. **Fixed support list and concentration, 499–544.** The target, LP basic solution, and rounded schedule are fixed **before** sampling. The list contains at most `m <= k^2` cycle types even if a type has many instances. The conditional moment and union bound give `q_* <= delta/16`. For each fixed pair, bad-copy indicators and ordinary-copy indicators are independent across `b` (not across pairs); `E B_e <= q_* mu_e`. The bound `E 2^{B_e} <= exp(q_* mu_e)` gives failure probability at most `exp(-20 ln(2) ell)`. Along with the usual `2 exp(-10 ell)` bound for `w_e`, the union over all pairs is strictly below 1.
17. **Capacity and residual, 546–571.** If `v_e>0`, substitution of the floor, the rounded demand, and both concentrations gives
   \[
   w_e-B_e-D_e\ge(\delta-2q_*)\mu_e+20(\sigma_e-\ell)+W\ge W.
   \]
   If `v_e=0`, nonnegativity of the LP forces all scheduled variables using `e` to vanish. Thus the good-color pools meet both `W >= 64r` and all cycle **and singleton** capacity requirements. Bad copies are kept in the residual, not charged as individual edges. The lower bound on `v_e` also holds when it is zero; this gives `h_e <= delta mu_e+60 sigma_e+W+1`. On a forest, `sum sqrt(mu_e ell) <= sqrt(k n ell)`, yielding (27).
18. **Final sum, 573–585.** The actual cost is at most `n+2n+P T(h)`. Since `P delta=1`, this is at most
   \[
   4n+60P\sqrt{kn\ell}+Pk(60\ell+W+1)
   \le 5n+CkP^2\ell,
   \]
   using `60P sqrt(kn ell) <= n+900P^2 k ell` and `W=O(ell+ln P)=O(P ell)`. Since `P=O(Lambda^2[ln(2Lambda)]^3)` and `ell=O(Lambda)`, the additive term is exactly of order `k Lambda^5[ln(2Lambda)]^6`.

### Examples and scope, lines 587–727

The forest/digon formula is exact; globally unique-colored complete multigraphs attain the claimed edge-count lower bound. The coordinate-colored hypercube has no rainbow cycle because each coordinate is used an even number of times on a closed walk. The translated doubled-hypercube cycles partition the copies because each coordinate-label base edge has one even endpoint, and even translations act regularly on even vertices. The Hadamard construction's objective is optimal because of its shortcut row, and the displayed norm identity follows from `H_t^T 1 = t e_1` and `H_t^T H_t=tI`. The theta-graph replication example and the subdivision contraction argument have the stated scope. None is a counterexample to the universal bipartite bound or to Erdős–Gallai.

## What the bipartite theorem really gives a reservoir

Put
\[
 f(t)=[\log_2(2t)]^5[\ln(2\log_2(2t))]^6\quad(t\ge2),
 \qquad f(0)=f(1)=1.
\]

**Hereditary vertex-cover consequence.** If an `N`-vertex simple graph `R` has a vertex cover `U` of size `t >= 2`, then
\[
 \tau(R)\le C_1\{N+t f(t)\}. \tag{A}
\]
The same bound holds for every edge-subgraph of `R`. Split its edges into the bipartite graph between `U` and `V\U` and the graph inside `U`. Apply the audited theorem to the former. The elementary longest-cycle peeling estimate gives `O(t log(2t))` pieces for the latter, and `t log(2t)=O(t f(t))`. For completeness, when `m>=2t` edges remain, iterated low-degree deletion produces a subgraph of minimum degree at least `m/t`, and a longest path gives a cycle of length at least `m/t`; at most `O(t)` cycles are removed in each dyadic edge-count phase. At most `2t` singleton edges remain. The cases `t=0,1` are trivial. Consequently, if `t f(t) <= N`, *every* leftover subgraph of the graph of edges touching `U` costs `O(N)`, even after arbitrary routing deletions.

A precise deterministic routing certificate is now immediate. Suppose `t f(t) <= N`; `G[V\U]` is partitioned into `c` cycles, `p` nontrivial paths and `z` singleton edges; every outside vertex is an endpoint of at most `d` of those paths; and, for all distinct `x,y` outside `U`, all `W subset U` of size at most `2d`, and all `F subset E(G[U])` of size at most `pL`, there is an `x`–`y` path of length at most `L` with a **nonempty** set of internal vertices in `U\W` and with no internal edge in `F`. Then
\[
 \tau(G)\le c+p+z+C_2 N. \tag{B}
\]
Greedily route each path: `W` consists of the `U`-neighbors already used at its two endpoints, and `F` consists of all previously used internal `U`-edges. Each route is edge-disjoint from earlier routes, and its internal vertices are disjoint from the original outside path, so their union is one **simple** cycle. Apply (A) to the residual reservoir. Merely knowing `tau(R)=O(N)` before deletion would not suffice; the hereditary form is what is used.

Lovász plus endpoint trimming automatically supplies `c+p <= N/2`, `z <= N`, and `d <= ceil(sqrt(N))`: if a vertex has more than `d` path ends, its distinct first-edge neighbors cannot all already have `d` ends, because `(d+1)^2 > 2p`. Move one end to a nonfull neighbor by making its first edge a singleton. The total excess endpoint load decreases, so at most `2p` edges are trimmed. A one-edge path can simply disappear as a singleton.

**CFS technical caveat.** CFS's reservoir lemma `/corpus/src/1310.0632/1310.0632.tex:127-130` permits an `x`–`y` path of length 1, with no internal vertex in `U`. Such an edge lies in `G[V\U]` and may already be used by the Lovász partition. Its stated form alone cannot be substituted for the nonempty-internal-`U` route required above. The high-expansion theorem below explicitly repairs this, by choosing a single reservoir that works after deletion of every possible endpoint edge.

## Rigorous application: highly expanding graphs

**Theorem.** There is an absolute constant `C_3` such that every `N`-vertex simple graph satisfying
\[
 e(S,V\setminus S)\ge 8N^{8/9}|S|
 \quad\text{for every }1\le |S|\le N/2 \tag{C}
\]
has `tau(G) <= C_3 N`.

**Proof.** It suffices to consider sufficiently large `N`; the finitely many smaller orders can be covered by an absolute constant using singleton edges. Set
\[
 s=4N^{8/9},\quad u=\lceil4N^{8/9}\rceil,
 \quad L=\lceil2N^{2/9}\rceil.
\]
For each `f in E(G) union {empty}`, the graph `H=G-f` has every cut of smaller side `S` of size at least `s|S|`. We prove that one uniformly sampled `u`-set `U` simultaneously works for all these graphs.

For each `H` and each anchor `x`, define `N_1={x} union N_H(x)`, and for `i>=1`,
\[
 M_i=\{z\notin N_i: d_H(z,N_i)\ge s|N_i|/(2N)\},
 \qquad N_{i+1}=N_i\cup M_i.
\]
All `|N_i| >= s`. The cut bound gives
\[
 e_H(N_i,M_i)\ge(s/2)\min(|N_i|,N-|N_i|).
\]
Indeed, vertices outside `N_i union M_i` contribute fewer than `s|N_i|(N-|N_i|)/(2N)` crossing edges, at most half the cut lower bound. If the complement has at least `s/2` vertices, `|M_i| >= s^2/(4N)`; otherwise minimum degree at least `s` makes all remaining vertices enter `M_i`. Hence all vertices are reached in at most `ceil(4N^2/s^2)+1=O(N^{2/9})` layers. For `z in M_i`, `d_H(z,N_i) >= s^2/(2N)=8N^{7/9}`.

For a uniformly chosen `U` of size `u`, each such fixed neighbor set has expected intersection at least `32N^{2/3}`. Hypergeometric Chernoff bounds the probability of intersection below `16N^{2/3}` by `exp(-4N^{2/3})`. Each `z` occurs in at most one `M_i` for fixed `(f,x)`, so there are at most `N^4` relevant triples `(f,x,z)`; thus with positive probability all the required intersections hold, simultaneously for all `f` and anchors. Fix that `U`.

Given distinct `x,y` outside `U`, choose `H=G-xy` if `xy` is an edge and otherwise `H=G`. Thus `y` is not in `N_1`. For any `W subset U` with `|W| <= 4 sqrt(N)` and any `F subset E(G[U])` with `|F| <= N^{4/3}`, let `T` be `W` together with the vertices incident to more than `2N^{2/3}` edges of `F`. The handshake bound gives `|T| <= 4 sqrt(N)+N^{2/3} <= 2N^{2/3}` for large `N`. Starting at `y`, repeatedly choose a neighbor in an earlier layer inside `U\T`, avoiding `F`. At least `16N^{2/3}` sampled earlier-layer neighbors are available, at most `2N^{2/3}` lie in `T`, and at most another `2N^{2/3}` edges of `F` are incident to the current internal vertex. The layer index strictly decreases. On reaching `N_1 intersect U`, take the edge to `x`. The resulting simple path has nonempty internal `U` vertices, avoids `W` and `F`, and has length at most `L`.

Apply Lovász and the endpoint trimming described above to `G[V\U]`. There are at most `N/2` cycles and paths, at most `N` trimmed singleton edges, and endpoint load at most `ceil(sqrt(N))`. At every routing step the forbidden-neighbor set has size at most `2ceil(sqrt(N)) <= 4sqrt(N)` and the already used internal edges number at most `(N/2)L <= N^{4/3}` for large `N`. Thus the routes exist and close the paths to simple, edge-disjoint cycles. The unused edges all touch `U`. Since
\[
 u f(u)=O\bigl(N^{8/9}(\log N)^5(\log\log N)^6\bigr)=o(N),
\]
(A) decomposes this residual in `O(N)` pieces. Together with the original and closed cycles and trimmed edges, the total is `O(N)`. ∎

## Exact obstruction to the proposed universal recursion

Let `d` tend to infinity through odd integers, `N=2^d`, and `G=Q_d`. For **every** `U` satisfying the reservoir-size condition `u f(u) <= N`, almost every vertex has no neighbor in `U`. Indeed, if `u <= sqrt(N)`, at most `(d+1)sqrt(N)=o(N)` vertices lie in `U` or its neighborhood. If `u > sqrt(N)`, then `f(u) >= (d/2)^5`, so `u <= 32N/d^5` and at most `32(d+1)N/d^5=o(N)` vertices lie in `U` or its neighborhood. Let the remaining set be `Z`; then `|Z|=N-o(N)`.

Every `z in Z` has odd degree `d` in `G[V\U]` and no route from `z` can have a nonempty interior in `U`. In **every** path-and-cycle partition of `G[V\U]`, parity therefore forces at least one path endpoint at each `z`, so at least `|Z|/2` paths cannot be closed through `U`. If singleton edges are allowed before closing **and every remaining path must be closed through `U`**, parity instead forces at least `|Z|/2` singleton edges incident to `Z`. This is only linear, not a contradiction to the conjecture, but it disproves the proposed automatic step that one small reservoir can close all Lovász paths, and shows that simply recursing on all troublesome vertices need not reduce vertex count by a fixed fraction. In fact, the uniform robustness hypothesis in (B), with endpoint threshold `ceil(sqrt(N))`, fails for `Q_d` and any `U` with at least two outside vertices: for any outside `x`, take `W=N(x) intersect U`, whose size is at most `d <= 2ceil(sqrt(N))`.

The same family gives an exact sparse-cut accounting obstruction. Recursively split each subcube by the next coordinate. Every cut edge set is a matching, so if each separator is decomposed separately it costs exactly `N/2` singletons per level, for `N d/2 = Theta(N log N)` pieces. The cuts all fail the high-expansion hypothesis (C). Nevertheless `Q_d` is linearly decomposable. For every vertex subset `X`, cube induction gives `e(X) <= |X| log_2|X|/2 <= |X|^{3/2}`. Indeed, split `X` into the two lower-dimensional cubes with sizes `a <= b`; their crossing edges number at most `a`, and binary entropy satisfies `(a+b) H_2(a/(a+b)) >= 2a` by concavity. The inequality `log_2 x <= 2 sqrt(x)` holds for `x >= 1`. Thus the cube is `(epsilon,gamma)=(1/2,1)`-sparse and CFS `/corpus/src/1310.0632/1310.0632.tex:212-216,230-234` gives `tau(Q_d)=O(N)`. This refutes *separate per-cut accounting*, not a more sophisticated global construction or Erdős–Gallai.

One exact formulation of the remaining missing step is the following fixed-fraction clearing statement: there exist absolute `a,D` and `rho<1` such that every `h`-vertex graph has at most `a h` edge-disjoint cycles leaving at most `rho h` vertices of residual degree greater than `D`. It would give `tau(G) <= [a/(1-rho)+D]N` by making low-degree incident edges singletons and recursively processing the high-degree vertices. Conversely, an `O(N)` cycle/edge partition implies this statement by choosing `D` large compared with its constant and counting the degrees of the singleton-edge residue. Thus this needed uniform recursion lemma is itself equivalent in strength to the target; neither the audited bipartite theorem nor CFS's strong-expansion routing supplies it for arbitrary graphs.

## Integrity

Initial and verified final SHA-256 of `Submission/Spec.lean`: `c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
Initial and verified final SHA-256 of the audited note: `ce396a0a3f7ccdacedb565bbb0741a056af8237145a8e6793732fe10bf887e21`.
