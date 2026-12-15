# Global rounding of cycle covers: matching, voltage, and region switches

## Status and main findings

**The Erdős–Gallai linear cycle/edge partition conjecture is not proved here.** In particular, no argument below converts an arbitrary Pyber cover, or an arbitrary optimal fractional solution, into an `O(n)` edge-disjoint partition. The main positive results are *unconditional theorems for explicitly described classes*, not a conditional proof for all graphs. They include a whole-block matching switch, a sorted-gap amortization for cyclic covers, a potential-voltage switch, a list/region switch, and a paired-twin lift. The finite checker constructs actual edge partitions; it is not a proof of the infinite statements. None of the results is formalized in Lean. `Submission/Spec.lean` was not edited.

The main new structural point is that the matching switch also works after globally private subdivisions of cubic conflict blocks, including virtual parallel edges. This connects it to the classification of 3-cycle conflict supports. In the unsplit spanning case, the switch can be **optimal**, even for prescribed optimal basic half-integral covers at quadratic distance from every integer combination of their original cycles. A prime-voltage construction gives a dense, linearly vertex-connected, far-from-paired-twins family where this happens. A second construction shows that averaging over a *uniformly random* block matching can lose `Theta(n^2)` even when the best matching has zero excess. Thus the order in which blocks are paired is genuinely global.

These statements are derived below; no claim of literature novelty is made. Some ingredients, including the conflict graph, Paley character identities, cyclic orbit techniques, and Lovász and Pyber theorems, are known or occur in earlier workspace notes. The exact remaining gaps are collected in §10.

### Definitions and prior inputs

All input graphs are finite and simple; isolated vertices are allowed. A **piece** is a simple cycle or one singleton edge. Let `tau(G)` be the minimum number of pieces in an **edge-disjoint partition**, and let

\[
\phi(G)=\min\left\{\sum_C x_C+\sum_e s_e:\quad
 \sum_{C\ni e}x_C+s_e=1\ (e\in E(G)),\quad x_C,s_e\ge0\right\}.
\]

Cycles here have no repeated vertices; the input graph has no 2-cycles. Temporarily introduced terminal or branch multigraphs may have parallel labelled edges and digons. A digon is counted as a circuit in the auxiliary graph only; it must lift to a simple cycle of length at least 3 in `G`. Throughout `n=|V(G)|` and `c(G)` includes isolated vertices.

The previous notes requested by the user were reviewed:

* `RainbowRounding184Research.md` and its audit distinguish the fractional forest LP, actual rainbow lifting, and fixed-color barriers. Its audited universal bipartite estimate is `O(n + k polylog k)`, not a universal linear estimate.
* `GlobalFractionalSwitchResearch.md` gives the exact conflict-graph/max-cut calculation, an odd-bundle switch, examples needing quadratic transition changes, and an even graph whose optimal LP value cannot be attained by any half-integral solution.
* `MatroidCutSwitchResearch.md` gives a reduction to 4-connected topological minors and warns that local switches and non-graphic analogues need not behave like graphic ones.
* `LPGapResearch.md` proves the signed-dual `phi <= n-c(G)` bound and an even Petersen-ring family with `phi=2` and unbounded `tau`. Thus neither an unsigned-dual shortcut nor multiplicative LP rounding is valid.

We also use the following **proved external inputs**, not the conjecture: Pyber's theorem that a `v`-vertex graph with `v>=1` has a cycle/edge cover of size at most `v-1`, applied componentwise; and Lovász's theorem that a `v`-vertex graph has an edge partition into at most `floor(v/2)` nontrivial simple paths and simple cycles. Both are stated, with their different cover/partition meanings, in Conlon–Fox–Sudakov, *Cycle packing*, arXiv:1310.0632, source lines 10–22. `DecompositionLiteratureSearch.md` records the limits of the available literature search.

## 1. From an arbitrary cover to an exact fractional partition, but not yet an integral one

The componentwise Pyber theorem gives `phi(G) <= n-c(G)`. Besides the signed-dual proof in `LPGapResearch.md`, there is a constructive capacity argument from `DecompositionLiteratureSearch.md`, included because it makes clear exactly where overlapping covers are used.

Initially every edge has capacity 1. While some capacity is positive, take the graph of positive-capacity edges and cover it componentwise by at most `n-c(G)` cycles and edges. If edge `e` occurs `m_e>=1` times in this cover, put

\[
 \delta=\min_{e:\,r_e>0} r_e/m_e,
\]

add weight `delta` to every listed piece, and decrease each positive capacity by `delta m_e`. At least one edge saturates and no capacity becomes negative, so the process stops. An edge saturated in the last round was positive throughout every earlier round and lost at least `delta` each time. Hence the sum of all round values of `delta` is at most 1. The resulting weights satisfy equality on every edge and have total at most `n-c(G)`.

This procedure calls Pyber again on changing subgraphs. It does **not** round one prescribed cover to an integral partition, and the number of listed positive columns need not be linear. A basic LP solution can be chosen with at most `|E|` positive columns, but its coefficients need not be half-integral.

### A two-cover warning

For every `k>=2`, take `k` triangles in a chain, with consecutive triangles meeting only at a port `v_i`, and add a shortcut `v_0v_k`. There are `n=2k+1` vertices and `3k+1` edges. One cycle uses all `k` direct triangle edges and the shortcut; another uses the two-edge side of each triangle and the shortcut. They cover the graph and share **only the shortcut**, but

\[
 \tau(G)=k+1.\tag{1}
\]

Indeed, if the shortcut is a singleton, each triangle requires its own cycle or at least as many pieces. If the shortcut lies in a cycle, that cycle chooses one of the two routes in each triangle. Every remaining edge is in the chain without the shortcut and no remaining triangle is complete, so at least one singleton per triangle remains. The `k` triangles and the shortcut attain the bound. The checker verifies 39 such covers and independently solves the first five instances by exhaustive cycle/singleton subset DP. This is not a superlinear counterexample: `k+1=O(n)`. It shows only that `O(number of cover pieces + number of repeated edges)` without a vertex allowance is false.

### A direct conflict-transversal rounding criterion

For a labelled exact two-fold cycle/edge cover `P_1,...,P_q`, form the loopless conflict multigraph `J` whose vertices are labels and whose edge corresponding to `e in E(G)` joins the two labels containing `e`. Let `X` be labels such that `J-X` is bipartite, and let `B` be the union of the graph edges belonging to labels in `X`. Then

\[
 \tau(G)\le (q-|X|)/2+|B|.\tag{2}
\]

Select the smaller side of each bipartite component of `J-X`. The selected pieces are edge-disjoint; every graph edge whose two labels survive is covered exactly once, and every uncovered edge belongs to `B`. Make the latter singletons. In the Paley family in §5, every such `X` has `|B|=Omega(n^2)` even though `tau=phi=O(n)`. Thus this useful special criterion is not the missing general rounding theorem.

## 2. Cyclic conflict supports are linkages

The next elementary classification relates half-integral cycle supports to the cubic switching model in §3.

**Lemma 2.1.** Let distinct simple cycles `C_0,...,C_{d-1}`, `d>=3`, form an exact two-fold cover of their union. Suppose each graph edge belongs to two consecutive labels modulo `d`, and every edge class `E_i=E(C_i) intersect E(C_{i+1})` is nonempty. There is a nonempty even set `B` such that every `E_i` is a vertex-disjoint linkage pairing all vertices of `B`. If `M_i` is the associated perfect matching on `B`, then `M_{i-1} union M_i` is one Hamilton circuit on `B`, with a parallel-edge digon allowed when `|B|=2`. In particular, for `d=3` the entire support is a subdivision of a cubic labelled multigraph with a perfect 1-factorization: three perfect matchings, any two of which form one Hamilton circuit.

**Proof.** At any vertex put `a_i=deg_{E_i}(v)`. Since `C_i=E_{i-1} union E_i` is a simple cycle, `a_{i-1}+a_i` is either 0 or 2. If one `a_i=1`, the adjacent equations force every `a_i=1`. Otherwise every `a_i` is 0 or 2 and two adjacent classes cannot both have degree 2. Let `B` consist of the first type of vertex. Each `E_i` has degree 1 exactly on `B` and degree 0 or 2 elsewhere. It has no cycle component: such a component would already be the whole simple cycle `C_i`, contradicting `E_{i-1}!=empty`. Hence it is a linkage pairing `B`, which is nonempty and even. Contracting the linkage paths in `C_i` gives a connected alternating circuit through all of `B`.

For `d=3` every two distinct classes are adjacent, so their path interiors are pairwise disjoint; the contracted multigraph is cubic with the stated three perfect matchings. For larger `d`, nonconsecutive classes can meet at internal vertices, so the analogous global-private-subdivision conclusion does not follow. Likewise, interiors belonging to *different conflict components* need not be private. ∎

**Support-only corollary.** Put `L_i=|E_i|`. The minimum partition cost using only the `C_i` and singleton edges is

\[
 \begin{cases}d/2,&d\text{ even},\\
 (d-1)/2+\min_i L_i,&d\text{ odd}.\end{cases}
\]

For odd `d`, the minimum signed-integer `l_1` discrepancy, signed Hamming discrepancy, and binary XOR discrepancy of the prescribed cycle vectors are all `min_i L_i`; for even `d` they are zero. Indeed, selected cycles are an independent set in the cyclic conflict graph. If it has size `s`, exactly `d-2s` entire edge classes are uncovered. Every `L_i>=1`. In the odd case their total is at least `min_i L_i+(d-2s-1)`, so the cost is at least `(d-1)/2+min_i L_i`; an alternating choice leaving the cheapest class uncovered attains it. For the discrepancy, the equations `z_i+z_{i+1}=1` are inconsistent around an odd cycle over either the integers or `F_2`; the same alternating choice is optimal. The even case uses alternating labels. These are restrictions to the specified support, not lower bounds for arbitrary new cycles.

For example, the four edge-disjoint paths

```text
E0: 0 2 1          E1: 0 5 1
E2: 0 3 2 4 1      E3: 0 6 5 7 1
```

have common terminals `B={0,1}`. Consecutive paths are internally disjoint, so `C_i=E_{i-1} union E_i` gives four simple cycles in an exact two-fold cover. However, `E0,E2` meet internally at 2 and `E1,E3` meet internally at 5. Thus nonconsecutive interiors really can intersect for `d=4`. The checker also exhausts all 2,135 triangle-conflict supports on at most the six labelled vertices of `K_6`, and checks this classification on 20 constructed systems with 3–7 labels and 2, 4, or 6 branch vertices.

An arbitrary half-integral support need not have a cyclic conflict graph, as §7 shows. An arbitrary optimal support need not be half-integral at all.

## 3. Whole-block global matching theorem

The following theorem converts a genuine `3h`-cycle two-fold cover into an actual partition. Its bound is in terms of an **optimized global matching**, not the sum of independent local repairs.

### The model

Let `U` be a common branch set of even size `r>=2`, and let `h>=1`. For each block `i=1,...,h`, take a loopless labelled cubic multigraph on `U` whose edges are partitioned into three perfect matchings `M_{i,0},M_{i,1},M_{i,2}`; assume the union of any two is one Hamilton circuit on `U`, allowing a digon for `r=2`. Different virtual edges, including edges from different blocks, are labelled separately.

Replace every virtual edge by a simple path between its branch endpoints. All these paths must be pairwise edge-disjoint, and their internal vertices must be globally private: they are disjoint from `U` and from the interiors of every other virtual edge path. Assume the resulting union `G` is simple; further isolated vertices may be added. Let `G_i` be the union of block `i`'s paths. At every branch vertex, `G_i` has degree 3, so `G` has degree `3h` there and `3h<=n-1`.

The three circuits `M_{i,0} union M_{i,1}`, `M_{i,1} union M_{i,2}`, and `M_{i,2} union M_{i,0}` lift to simple cycles. Each graph edge lies in exactly two of these `3h` lifted cycles. In a virtual digon, the two paths cannot both be one edge because `G` is simple, so the lift has length at least 3. The cover therefore has size at most `n-1` and gives `phi(G)<=3h/2`.

For `i<j`, define

\[
 w_{ij}=\min_{a,b\in\{0,1,2\}}
    \#\operatorname{circuits}(M_{i,a}\cup M_{j,b}),\qquad
 W=\sum_{i<j}(w_{ij}-1).\tag{3}
\]

The union here is a labelled 2-regular multigraph on `U`; parallel pairs are allowed. Thus `1<=w_ij<=r/2`.

**Theorem 3.1 (whole-block matching).** If `h` is even, every perfect matching `P` of the block labels gives

\[
 \tau(G)\le {3h\over2}+\sum_{ij\in P}(w_{ij}-1)
 \quad\text{and hence}\quad
 \tau(G)\le {3h\over2}+{W\over h-1}.\tag{4}
\]

If `h` is odd, then

\[
 \tau(G)\le {3h-1\over2}+{n\over2}+{W\over h}.\tag{5}
\]

For `h=1` the final term is zero. In particular, if `h` is even and the graph on block labels with `w_ij<=K` has a perfect matching, then `tau(G)<=h+Kh/2`. Minimum degree at least `h/2` in this compatibility graph is a sufficient, not necessary, condition.

**Proof.** For matched blocks `i,j`, choose `a,b` realizing `w_ij`. Keep the lifted complementary Hamilton circuit in each block, and decompose `M_{i,a} union M_{j,b}` into its `w_ij` circuits, lifting each through its private paths. This uses every path edge in the two blocks exactly once and gives `2+w_ij` actual simple cycles. Summing gives the first bound. A uniform perfect matching of `h` labels includes a fixed pair with probability `1/(h-1)`, giving the second.

For odd `h`, use a uniform near-perfect matching and leave one block. In that block take one lifted support cycle and singletonize all edges of the remaining matching class, chosen to have the fewest path edges. If the block has `b_i` private internal vertices, its three matching classes contain `3r/2+b_i` graph edges in total, so the shortest contains at most `r/2+b_i/3<=n/2`. A fixed pair occurs in a uniform near-perfect matching with probability `1/h`, yielding (5).

For the stated minimum-degree criterion, let a maximum matching leave two vertices `x,y` unmatched. On every matched edge there are at most two incidences from `{x,y}` to its endpoints, otherwise an augmenting 3-edge path exists. Thus `deg(x)+deg(y)<=h-2`, contradicting minimum degree `h/2`. ∎

The random upper bound is a useful certificate, not the theorem's essential step: §6 gives a family where this certificate is quadratic and an optimized matching is perfect.

### Optimality, prescribed-support discrepancy, and actual transitions

The `3h` cover columns form a basic feasible support of the equality-partition LP: one edge from each of a block's three matching classes gives a `3 x 3` incidence minor of determinant `±2`, and different blocks have disjoint edge sets. It need not be an *optimal* LP support after arbitrary subdivision.

Let `L_{i,a}` be the number of graph edges in the paths of matching class `M_{i,a}`. For the prescribed cycles, all three of the following minimum discrepancies are exactly

\[
 D=\sum_i\min_a L_{i,a}:\tag{6}
\]

(1) signed-integer `l_1` error in the edge incidence vector; (2) the number of edges at which a signed-integer combination is not exactly 1; and (3) the Hamming error of a binary XOR combination. On the three matching classes the equations for coefficients are `z_0+z_1=z_1+z_2=z_2+z_0=1`, impossible over the integers or `F_2`. One class must be wrong in its entirety; selecting a single support cycle leaves exactly the cheapest class wrong. The best partition restricted to the original cycles and singletons has exactly `h+D` pieces, since two support cycles in a block overlap.

Now consider **any** actual partition, not necessarily based on these support cycles. Let `b` count cycle transitions at vertices where the two incident cycle edges belong to different blocks, and let `s` count singleton edges. Every pair `(u,i)` with `u in U` has odd block degree 3. A same-block transition accounts for two of its incidences, while mixed transitions and singleton incidences must account for an odd positive number. Summing the `rh` constraints counts each mixed transition twice and each singleton at most twice. Consequently

\[
 b+s\ge rh/2.\tag{7}
\]

For even `h`, the construction in Theorem 3.1 has no singletons and has exactly `rh/2` mixed transitions: each mixed factor alternates blocks at every branch vertex. Thus the bound is attained. When `r,h=Theta(n)`, an `O(n)`-piece answer may need to change `Omega(n^2)` transitions *simultaneously*; paying a constant per changed transition cannot prove it.

In the important special case with no subdivisions, the `G_i` are edge-disjoint spanning cubic simple graphs on `n=r` vertices. Then `G` is `3h`-regular, each support cycle is Hamilton, and

\[
 \phi(G)=3h/2,\qquad D=nh/2.
\]

The equality for `phi` follows from `|E|/n=3h/2`, since every piece has at most `n` edges. The best partition even allowing **arbitrary new cycles confined to individual blocks** costs `h(n/2+1)`: in a cubic block each vertex needs an odd singleton incidence, hence at least `n/2` singletons, and one cycle is also needed unless all `3n/2` edges are singletons. One support Hamilton cycle plus the remaining perfect matching attains this. If a block matching with all `w_ij=1` exists, Theorem 3.1 instead gives `tau=phi=3h/2`, using Hamilton cycles that mix blocks.

## 4. Two global amortizations: offsets and potential-voltage lifts

### 4.1 Cyclic offsets: pay for all split factors with disjoint gaps

Let the vertex set be `A_x,B_x`, `x in Z_m`, and let

\[
 M(a)=\{A_xB_{x+a}:x\in\mathbb Z_m\}.
\]

Choose `h` triples of offsets, all `3h` offsets distinct, such that any two offsets within one triple differ by a unit modulo `m`. Each triple gives a spanning cubic block and three half-weight Hamilton cycles. Thus the graph has a `3h`-cycle two-fold cover and `phi=3h/2`.

**Theorem 4.1.** The graph admits an actual partition satisfying

\[
 \tau(G)\le \begin{cases}
 h+m-1,&h\text{ even},\\
 h+2m-1,&h\text{ odd}.
 \end{cases}\tag{8}
\]

Since `3h<=m` and `n=2m`, the respective bounds are below `2n/3` and `7n/6`.

**Proof.** Choose one representative offset from every triple, write their integer representatives in increasing order, and pair consecutive ones. The union of offsets `a<b` has `gcd(m,b-a)` cycles, at most the gap `b-a`. The selected gaps are disjoint intervals of `[0,m-1]`, so their sum is at most `m-1`. Keep the complementary Hamilton cycle from each paired block and use all the mixed cycles. If `h` is odd, leave the last block, keep one of its Hamilton cycles, and use its remaining `m` matching edges as singletons. This proves (8). ∎

This is a global amortization: a particular pair can split into many cycles, but all splits are charged to one common cyclic gap budget. The hypotheses are not known to follow from an arbitrary cover.

### 4.2 Potential-voltage switching

Let `Q` be a fixed simple cubic graph on `r` vertices whose edges are partitioned into three perfect matchings `M_0,M_1,M_2`, each pair forming a Hamilton cycle. Orient each base edge `e=u->v`. Choose integer vertex potentials `a_v` and put `beta_e=a_v-a_u`. For modulus `m>=2`, assume each `beta_e` is a unit modulo `m`. Choose integer voltages `gamma_e` such that the signed `gamma`-sum around each of the three base Hamilton cycles is a unit modulo `m`.

For each label `t in Z_m`, define a spanning cubic lift `H_t` on `V(Q) x Z_m`: every oriented base edge `e=u->v` gives the edges

\[
 (u,x)(v,x+\beta_e t+\gamma_e),\qquad x\in\mathbb Z_m.\tag{9}
\]

For distinct labels the corresponding edge sets are disjoint because each `beta_e` is a unit. The potential terms telescope around any base cycle, so each pair of lifted matchings in a fixed `H_t` is one Hamilton cycle. For a label set `T`, `|T|=h`, the union has an exact two-fold cover by `3h<=n-1` Hamilton cycles, `n=rm`, with `phi=3h/2`.

Orient the base `M_0 union M_1` Hamilton cycle and put

\[
 \delta=\text{signed gamma-sum around it},\qquad
 \alpha=\text{signed beta-sum on its }M_0\text{ edges}.\tag{10}
\]

**Theorem 4.2 (prime exact switch).** If `m=p` is an odd prime and `h` is even, then

\[
 \boxed{\tau(G)=\phi(G)=3h/2.}\tag{11}
\]

Every one of the output pieces can be chosen Hamiltonian, and exactly `h/2` of them alternate between two blocks at every vertex. If `h` is odd, the same pairing leaves one block and gives `tau(G)<=(3h-1)/2+n/2`.

**Proof.** The mixed factor `M_0(t) union M_1(s)` has monodromy `delta+alpha(t-s)`: the `beta`-sum on the type-1 edges is `-alpha`. A cycle of the base lift with monodromy `z` has exactly `gcd(m,z)` components, each a simple cycle. Swapping the two labels gives `delta-alpha(t-s)`. Since `delta` is nonzero modulo the odd prime, these two expressions cannot both vanish modulo `p`. Pair the labels arbitrarily and choose the orientation with nonzero monodromy for each pair. The mixed factor and the two complementary retained factors are Hamilton cycles. The lower bound `phi>=|E|/n=3h/2` proves equality. The odd case uses one retained Hamilton cycle and the remaining `n/2` matching edges as singletons. ∎

**Composite-modulus companion.** With the same hypotheses for arbitrary `m>=2`, sort the labels and pair consecutive labels, leaving the last if necessary. For even `h`,

\[
 \tau(G)\le h+\frac h2|\delta|+|\alpha|(m-1).\tag{12}
\]

For odd `h`,

\[
 \tau(G)\le h+\frac{h-1}{2}|\delta|+|\alpha|(m-1)+\frac n2.\tag{13}
\]

Indeed, `delta!=0` as an integer, so at least one of `delta ± alpha(t-s)` is nonzero as an integer. Its gcd with `m` is at most its absolute value, at most `|delta|+|alpha||t-s|`. The selected integer gaps sum to at most `m-1`. For a fixed base and uniformly bounded integer `alpha,delta`, this is `O(n)`; no such bounded-voltage representation is known for arbitrary inputs.

For every fixed cubic perfect-1-factorized base and prime `p>=r`, `p>3`, examples exist: assign the vertices distinct potentials modulo `p`; then each `beta_e` is nonzero, and each forbidden zero-flux condition for `gamma` is one proper hyperplane. Three hyperplanes cannot cover the `p`-ary voltage space. The checker also tests concrete `K_4`, `K_{3,3}`, and triangular-prism bases, including orientations for which only the reversed cross pair is Hamiltonian and composite moduli for which mixed factors really split.

For reproducibility, orient base edges from the smaller label to the larger and take `a_v=v`. For `K_4`, let

```
M0 = {01,23},  M1 = {02,13},  M2 = {03,12};
gamma = 1 on 01,02,13 and 0 elsewhere.
```

The three signed cycle sums are `1,2,1`, and for the `M0/M1` cycle `0 1 3 2`, `(delta,alpha)=(1,0)`. For `K_{3,3}`, take `M_j={u,3+(u+j mod 3):u=0,1,2}` and `gamma=1` on `15,23,25`; the signed sums are `1,2,-1` and `(delta,alpha)=(1,-9)` with the checker's orientation. For the triangular prism use

```
M0 = {01,25,34},  M1 = {02,35,14},  M2 = {03,12,45};
gamma = 1 on 34,45 and 0 elsewhere.
```

The signed sums are `-1,1,-2` and `(delta,alpha)=(-1,-3)`. These are examples, not a representation theorem for all covers.

## 5. A dense optimal basic cover with quadratic compulsory switching

Choose a prime `p≡1 (mod 4)`, `p>=5`, and let `S` be the nonzero quadratic residues modulo `p`. Put `k=|S|=(p-1)/2`, which is even. Use the explicit `K_4` lift in §4.2 for labels `t in S`. The resulting simple graph has

\[
 n=4p,\quad \deg(G)=3k,\quad q=3k\le n-1,\quad
 \tau(G)=\phi(G)=3k/2.\tag{14}
\]

Its listed `q` Hamilton cycles form an optimal basic exact two-fold cover. For every `t,s in S`, the type-0 matching of `H_t` together with the type-1 matching of `H_s` is Hamiltonian because here `alpha=0`, `delta=1`. Pairing labels therefore attains (14).

The prescribed-support discrepancy and support-only partition cost are exactly

\[
 D=nk/2=2pk=p(p-1),\qquad
 \tau_{\rm support}=k(2p+1).\tag{15}
\]

Every actual partition obeys `b+s>=2pk`, and the optimal global switch has `b=2pk`, `s=0`. Each triangle component of its conflict graph requires deleting at least one label to become bipartite. Since the deleted Hamilton cycles from distinct blocks are edge-disjoint, every transversal `X` in (2) has `|B|>=nk=Theta(n^2)`. Independent repair, a support-only correction, or a charge per mixed transition is therefore quadratically wasteful on this family.

### It is also highly connected and far from paired twins

For `a!=0`, standard quadratic-character calculation gives

\[
 |S\cap(S+a)|=\begin{cases}(p-5)/4,&a\in S,\\(p-1)/4,&a\notin S,\end{cases}
 \quad
 |S\triangle(S+a)|=\begin{cases}(p+3)/2,&a\in S,\\(p-1)/2,&a\notin S.\end{cases}\tag{16}
\]

For completeness, `sum_x chi(x)chi(x+a)=-1`, since `x/(x+a)` bijects `F_p\{-a}` with `F_p\{1}`; expanding the indicator of nonzero quadratic residues proves (16). The equality `-S=S` uses `p≡1 mod 4`.

For any different graph vertices `x,y`,

\[
 |N(x)\triangle N(y)|\ge p-1.\tag{17}
\]

In the same base layer, shifted copies of `S` differ on each neighboring layer by at least `(p-1)/2`. In different base layers, the two layers containing `x` and `y` themselves contribute `k+k=p-1` distinct neighbors to the symmetric difference.

A pairing of the `4p` vertices therefore has total neighborhood discrepancy at least `2p(p-1)`. In a graph whose paired vertices are true or false twins outside each pair, the same total is at most `4p`. Toggling one edge changes it by at most 2. Thus, for **every** pairing, at least

\[
 p(p-3)\tag{18}
\]

edge additions/deletions are needed to obtain paired true/false twins. In particular, this is not a near-twin shortcut.

Each of the six bipartite graphs between base layers has at least `(p-5)/4` common neighbors for any two vertices on the same side, by (16). After fewer vertex deletions each such layer graph remains connected: same-side vertices still have a common neighbor, and every surviving opposite-side vertex retains a neighbor. All four layers survive and the six layer graphs overlap, so

\[
 \kappa(G)\ge (p-5)/4.\tag{19}
\]

The Hamilton partition also implies edge connectivity exactly `3k`: every nontrivial cut meets each of the `3k/2` Hamilton cycles at least twice, while the degree gives the reverse inequality. Primes `p≡1 mod 4` are infinite, so the family is asymptotically linearly vertex-connected and has the claimed quadratic discrepancies. It remains a positive example, not a counterexample to Erdős–Gallai.

## 6. Uniform random pairing may lose a quadratic factor

The averaging bound in (4) does not by itself prove even the spanning-block case. Here is an explicit family with `W/(h-1)=Theta(n^2)` but an all-`w=1` perfect matching.

Let `p` be an odd prime and `k` a positive even integer with `p>=48k`; put `L=3k` and

\[
 D=\{-(L-1),\ldots,L-1\}\pmod p,\qquad |D|=2L-1.
\]

Choose a set `T` of size `2|D|+1=12k-1` containing all `x` with `2x in D`. There is a permutation `f` of `Z_p`, equal to the identity outside `T`, such that `x+f(x) notin D` for every `x`. Indeed, inside `T` allow `x->y` when `x+y notin D`. Every vertex in both sides of this bipartite assignment graph has more than half of `|T|` neighbors, so Hall's theorem gives a perfect matching. Outside `T`, `2x notin D` by construction.

On `A_x,B_x`, `x in Z_p`, let

\[
 P_a=\{A_xB_{x+a}\},\qquad
 Q_b=\{A_xB_{b-f(x)}\},\qquad 0\le a,b<L.\tag{20}
\]

All `6k` perfect matchings are edge-disjoint: a `P_a` edge could equal a `Q_b` edge only if `x+f(x)=b-a in D`. Group the `P` shifts and `Q` shifts separately into `k` triples of consecutive shifts. The union of any two different `P` matchings is Hamiltonian. The same is true of two different `Q` matchings, since their relative permutation is conjugate by `f` to a nonzero translation. Thus we have `h=2k` spanning cubic blocks with a `3h`-cycle two-fold cover.

For a `P_a/Q_b` pair, the relative permutation is `x->b-a-f(x)`. It differs in at most `|T|` places from the reflection `x->b-a-x`, which has `(p+1)/2` cycles. Permutations differing on `t` inputs differ in cycle count by at most `t` (compose with a permutation supported on at most `t` elements and use transpositions). Hence every cross-type factor has at least `p/4` cycle components. Since there are `k^2` cross-type block pairs,

\[
 W\ge k^2(p/4-1),\qquad W/(h-1)=\Omega(kp).\tag{21}
\]

On the other hand, `k` is even, so pair blocks *within* each type. Each such pair has `w=1` and yields three Hamilton cycles. Consequently

\[
 \tau(G)=\phi(G)=3h/2=3k,\qquad
 \min_P\sum_{ij\in P}(w_{ij}-1)=0.\tag{22}
\]

Taking, for instance, `k=2 floor(p/192)` along sufficiently large odd primes gives `k=Theta(p)`, `n=2p`, and a quadratic random-pairing certificate, although the optimized certificate is zero. The compatibility graph with threshold 1 contains two disjoint `K_k`'s, so its minimum degree is only `k-1<h/2`, yet it has a perfect matching.

This is not just a low-connectivity defect. The rotation part contains offsets `0,...,L-1`. After deleting at most `L-2` vertices, consecutive surviving `A` vertices around the circle are separated by at most `r_A+1` positions, where `r_A` is the number of deleted `A` vertices. They have at least `L-r_A-1>r_B` common `B` neighbors, where `r_B` is the number of deleted `B` vertices. Every surviving `B` vertex also has a surviving `A` neighbor. Thus `kappa(G)>=L-1=Theta(n)` for the asymptotic choice. The Hamilton partition gives edge connectivity equal to degree `6k`. This example disproves neither a bound on the *minimum* matching excess nor the conjecture.

## 7. `K_4` conflict supports and the known Petersen barrier

The cubic-block switch does not encompass every optimal basic two-fold cover. We exhibit an independent explicit family with `K_4` rather than triangle conflict components. Its six-vertex base and voltage pattern were already present in `GlobalExchange184Research.md`; the Paley restriction below also makes the large twin and connectivity parameters transparent.

Let the base be the octahedral graph `O=K_{2,2,2}` with parts `{0,1}`, `{2,3}`, `{4,5}`. The following are cyclic vertex orders:

```
C1: 0 2 1 4 3 5       C2: 0 2 5 1 3 4
C3: 0 3 1 4 2 5       C4: 0 3 5 1 2 4
D : 0 4 2 5 1 3
```

Each base edge belongs to exactly two `C_i`; each of the six label pairs occurs on two base edges; and `C1,D` partition the base edges. On each oriented edge `u<v`, set `beta_uv=-1`, except `beta_34=beta_35=1`; set `gamma_02=gamma_03=1` and all other `gamma` values to zero. The signed `beta`-sums around all five displayed cycles are zero, and their signed `gamma`-sums are `1,1,1,1,-1`.

For prime `p≡1 mod 4` and each `t in S` as in §5, lift every base edge with shift `beta_uv t+gamma_uv` modulo `p`. All five cycles lift to Hamilton cycles; the four `C_i` give a two-fold cover and `C1,D` give an exact two-cycle partition of that block. Different `t`-blocks are edge-disjoint. Thus, with `k=(p-1)/2` and `n=6p`,

\[
 \deg(G)=4k,\quad q=4k\le n-1,\quad \phi(G)=\tau(G)=2k.\tag{23}
\]

The half-support is optimal by `|E|/n=2k`, and basic because the `K_4` unsigned incidence matrix contains a `4 x 4` determinant-`±2` minor. Each conflict label pair represents `2p` edges. Every integer or binary assignment violates at least two of the six pair equations, while a balanced `2+2` assignment violates exactly two. Therefore the exact signed `l_1`, signed Hamming, and binary discrepancy is `4pk`. At most one of the four original support cycles can be chosen per block, so the support-only partition cost is `k(6p+1)`. Yet the two newly exchanged Hamilton cycles per block attain (23).

This family is again not explained by paired twins. Every vertex in layers 0 or 1 differs in at least `p-1` neighbors from **any** other vertex: for layers 0 and 1, the shifts in target layers 2,3 differ by 1 while those in layers 4,5 differ by 0, so at least two target layers give a nonzero residue-set translate; for a vertex in another octahedral part, the two own layers contribute `2k=p-1`. For any pairing at least `p` pairs meet layers 0 or 1. The edge-edit argument from §5 therefore gives a lower bound `p(p-7)/2` on editing the graph into paired true/false twins. Also, any two vertices have at least `(p-5)/2` common neighbors: two common base-neighbor layers each contribute at least `(p-5)/4` by (16), while the same-part case has four such layers. Hence `kappa(G)>=(p-5)/2` by the common-neighbor argument. These bounds are meaningful asymptotically; no claim is made that they are sharp.

A complementary *integrality-gap* obstruction comes from the previously proved Petersen rings. Here `phi_odd` denotes the same equality LP with the valid constraints `sum_{e in delta(U)} s_e>=1` whenever the cut `delta_G(U)` has odd cardinality. (An even graph has no such odd cut.) `LPGapResearch.md` constructs a connected 4-regular graph `R_k`, for `k>=3`, on `14k` vertices with

\[
 \phi(R_k)=\phi_{\rm odd}(R_k)=2,\qquad \tau(R_k)=k+2.\tag{24}
\]

`GlobalExchange184Research.md` gives an exact two-fold cover by only four Hamilton cycles whose conflict graph is `K_4`. The lower bound in (24) uses a Petersen line-graph port-pairing lemma; the upper bound is an explicit `k+2`-cycle partition. The present checker independently verifies the listed double covers and partitions for five ring sizes and reruns the prior exhaustive finite port certificates. The infinite lower-bound proof is the one in the cited note, not an inference from those five checks. This example rules out universal multiplicative LP rounding, but `k+2=O(|V(R_k)|)` and so it is not a counterexample to the desired additive-linear bound.

## 8. Global odd-bundle rounding using region lists

The next switch uses a different type of global structure. It strengthens the direct odd-bundle application by providing a concrete list/region condition that guarantees the auxiliary circuits lift to **simple** cycles. It does not handle every branch-intersection pattern.

Suppose the edges of `G` are partitioned into bundles. Bundle `i` consists of `d_i>=2` simple paths with the same distinct endpoints, pairwise internally vertex-disjoint within that bundle. Different bundles have disjoint edge sets, though they may share vertices. Put

\[
 F_0=\frac12\sum_i d_i.\tag{25}
\]

The consecutive-branch cycles form an exact two-fold cover of cost `F_0` after assigning each listed cycle weight `1/2`; for `d_i=2` the same cycle is listed twice.

Take only the odd bundles. Let `M` be their loopless terminal multigraph, with one labelled edge per odd bundle, and let `T` be its set of terminal vertices, `t=|T|`. Let `R_c`, for colors `c`, be pairwise vertex-disjoint subsets of `V(G)\T`. An eligible branch avoids `T` internally and has all internal vertices in its assigned region `R_c`. Assume every odd bundle has eligible branches in at least `t` distinct regions. Empty-interior branches may be assigned any region, if present. Let `lambda_i` be the length of the shortest eligible branch of odd bundle `i`.

**Theorem 8.1 (region-list switch).** For every set `S` of terminal-multigraph edges such that `M-S` is even,

\[
 \boxed{\tau(G)\le F_0+\sum_{i\in S}(\lambda_i-1/2).}\tag{26}
\]

In particular, if `M` is even then `tau(G)<=F_0`. More generally, the `t`-regions assumption can be replaced by the following Hall condition for some decomposition of `M-S` into simple multigraph circuits: on each circuit, the union of available region lists for every subcollection of its edges has size at least the size of that subcollection. Eligible branches must also exist for the edges in `S`.

**Proof.** Pair all branches of every even bundle. In every odd bundle select one eligible branch and pair its other branches. These pairs give `F_0-k/2` cycles, where `k=|E(M)|`. Decompose the even multigraph `M-S` into simple circuits, allowing digons. A circuit has at most `t` edges, and the stated list-size condition gives an injective choice of colors on the circuit by Hall's theorem. Choose a branch of the assigned color for each of its edges. These selected paths have pairwise disjoint interiors, avoid all terminals internally, and follow a circuit with no repeated terminal, so their union is one actual simple cycle. For a digon, the two edge-disjoint paths cannot both be the same singleton edge in a simple graph, so its lift has length at least 3.

For `i in S`, select a shortest eligible branch and output each of its `lambda_i` edges separately. The number of auxiliary circuits is at most `(k-|S|)/2`, since `M` has no loops. Thus the total is at most

\[
 F_0-k/2+(k-|S|)/2+\sum_{i\in S}\lambda_i,
\]

which is (26). All branches and their edges are used once. ∎

A spanning-forest parity correction gives a convenient corollary. Let `r(M)=t-c(M)`. There is a set `S` of at most `r(M)` terminal edges with `M-S` even: in a spanning forest, choose the unique subset with odd-degree set equal to that of `M`. If every `lambda_i<=L`, then

\[
 \tau(G)\le F_0+(L-1/2)r(M).\tag{27}
\]

The inequalities are for the **specified witness**, and `F_0` need not equal `phi(G)`.

### What the region hypothesis excludes

The following earlier two-theta example has terminals `9,10` and six edge-disjoint branches, with rows denoting different 3-branch bundles:

```
9 0 2 1 10     9 4 3 5 10     9 8 7 6 10
9 6 3 0 10     9 1 7 4 10     9 5 2 8 10
```

Every branch in the first row meets every branch in the second internally. Thus the two-edge terminal digon cannot be lifted by selecting one entire branch from each bundle with disjoint interiors; no choice of disjoint-region lists can satisfy the condition for this witness. Nevertheless the following three actual cycles partition all 24 edges:

```
4 10 0 2 1 9 8 7
0 3 6 10 8 2 5 9
3 4 9 6 7 1 10 5
```

The degree-6 terminal proves this is optimal. It requires rerouting inside branches. This example and larger nullity obstructions are discussed in `GlobalFractionalSwitchResearch.md`.

It would be circular to assume that every even graph has an `F_0=O(n)` witness satisfying Theorem 8.1 with even `M`: this existence assertion is equivalent in strength to the target for even graphs. One direction follows from (26); for the other, split each cycle of an assumed `O(n)` cycle partition into a two-branch bundle, so there are no odd bundles and `F_0` is exactly the number of cycles. Even graphs suffice for the original conjecture after deleting a spanning-forest parity `T`-join of at most `n-c(G)` edges, but that deletion does not preserve a given cover or witness.

## 9. A paired-twin lift, including arbitrary even class sizes

**Theorem 9.1.** Suppose the `n` vertices of a simple graph can be paired so that the two vertices of each pair are true or false twins outside their pair. Let `t` be the number of pairs that are adjacent internally. Then

\[
 \tau(G)\le n/2+t.\tag{28}
\]

In particular, if every pair is false twins, there is a cycle-only partition with at most `n/2` cycles. Thus arbitrary nonuniform even independent-twin classes may be split into pairs, with **no** bound on the number of class sizes or their ratios.

**Proof.** Between any two pairs, the twin property forces all four possible edges to be present or all four absent. Delete the `t` internal pair edges as singletons. The remainder is the two-clone independent blowup of a simple base on `n/2` vertices. Lovász partitions the base edges into at most `floor(n/4)` paths and cycles. Every base path or cycle lifts to at most two simple cycles, so the lift uses at most `2 floor(n/4)<=n/2` cycles.

For a base path `0,1,...,L` with `L>=2`, one lift cycle is

\[
 0_0,1_0,2_0,\ldots,L_0,(L-1)_1,\ldots,1_1,0_0.
\]

The remaining edges form one cycle: the two internal clone strands alternate clone bits and are joined through `0_1` and `L_1`. For `L=1` the lift is one `K_{2,2}` cycle. For a base cycle `0,1,...,L-1`, `L>=3`, one Hamilton lift is

\[
 0_0,1_0,0_1,(L-1)_0,(L-2)_0,\ldots,2_0,
 1_1,2_1,\ldots,(L-1)_1,0_0.
\]

The complement is a second Hamilton cycle: between the clone pair at 2 and the pair at `L-1` it consists of two alternating strands, joined at one end through `1_0` and at the other through `0_0,1_1,0_1`. Edge sets of distinct lifted base pieces are disjoint. ∎

This is a restricted graph class, not a monotonicity statement for arbitrary subgraphs of a twin blowup. Section 5 shows that some inputs with optimal basic half-covers are quadratically far from this class.

## 10. Gaps, scope, and reproducible verification

### Explicit unresolved steps

1. **No arbitrary-cover conversion.** Pyber supplies an overlapping `O(n)` cover, and §1 supplies an exact fractional partition. Neither gives the common branch set, cubic perfect 1-factorizations, private subdivision paths, cyclic coordinates, or region lists needed above. We do not know how to extract such a structure from a general cover while keeping a linear budget.
2. **No general fractional normalization.** `GlobalFractionalSwitchResearch.md` gives an even graph for which no half-integral solution attains `phi`. Even when a half-integral optimum exists, §7 and the Petersen rings have `K_4` conflict components, not the cyclic conflict pattern of §2. Picking a convenient alternative solution is part of the unsolved problem.
3. **No general optimized matching bound.** It remains unproved here that `min_P sum_{ij in P}(w_ij-1)=O(n)` for all cubic-block covers, let alone for arbitrary covers. The family in §6 makes the random-averaging bound quadratic but has optimized excess zero; it is not a counterexample to such an optimized bound. Minimum compatibility degree `h/2` is sufficient but fails in that example.
4. **No universal region witness or branch rerouting theorem.** The theta example shows that whole-branch disjointness can fail even when the exact optimum is linear. An `O(n)` even-region witness for every even graph is equivalent to the target, not a free reduction.
5. **No per-coordinate or per-transition charging.** The Paley examples show that a prescribed optimal basic support can need `Omega(n^2)` coordinate corrections. Every `O(n)`-piece output for that family has `Omega(n^2)` mixed transitions: in general the proved inequality is `b+s=Omega(n^2)`, and the piece bound makes `s=O(n)`. This does not rule out a more powerful simultaneous global exchange. The Petersen rings rule out `tau<=A phi` even with all odd-cut constraints, but not an additive `B n` term.
6. **Restricted results are not a universal proof or disproof.** Theorems 3.1, 4.1, 4.2, 8.1 and 9.1 are unconditional for their stated graph classes. Their hypotheses have not been established for all simple graphs. No `sorry` has been filled, no Lean proof is claimed, and no global claim about the present-day literature beyond the cited local search is made.

### Checker and exact finite evidence

Run:

```sh
python3 /workspace/leanproject/Submission/CoverGlobal184ResearchVerify.py
```

It uses the Python standard library and imports the existing local `GlobalExchange184Verify.py` and `Amplification184Verify.py` for the Petersen certificates. It checks actual edge multiplicities, simplicity of every output cycle, and equality of the partition union with the ground edge set. Its fixed-seed run checks:

* 204 region-list instances, including even and odd terminal multigraphs, parallel terminal edges, shared region hubs, and forest parity corrections; plus 123 heterogeneous-list instances mixing odd and even bundles, ineligible branches, and varying eligible path lengths;
* 15 even and 15 odd cubic-base/prime voltage cases, including 122 bad cross orientations repaired by reversing the labels; 12 even and 24 odd composite-voltage cases with 16 genuinely split mixed factors in the even cases; and 81 cyclic-offset cases with 41 split factors;
* 7 Paley `K_4`-lift primes, including the half-cover determinant, exact Hamilton partitions, support-only transversal barrier, mixed-transition counts and pairwise neighborhood gaps;
* 3 rotation/reflection examples, with all nine cross matching choices checked for each block pair, and 6 octahedral `K_4`-conflict primes;
* all 1,024 simple base graphs on 5 vertices and 96 additional nonuniform even-twin-class graphs, with actual lifted cycle partitions;
* 16 private-subdivision examples, including 511 tested mixed virtual digons, odd and even numbers of blocks, and the random-matching bounds;
* all 2,135 triangle-conflict supports on labelled `K_6`, plus 20 constructed cyclic-conflict linkages on 2, 4, or 6 branch vertices, including nonadjacent interior intersections;
* 39 two-cycle/one-overlap chains, including exhaustive exact partition DP for the first 5; five Petersen-ring sizes and the displayed two-theta instance.

The checker is **finite evidence**, not a substitute for the infinite proofs or for the unresolved general step. `Spec.lean` had SHA-256

```text
c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d
```

before and after this work.
