# Dense cores, Pósa neighborhoods, and Erdős 184

## Status and main results

For a finite simple graph, let `tau(G)` be the minimum number of **edge-disjoint simple cycles and singleton edges** whose edge sets partition `E(G)`. The universal Erdős–Gallai assertion `tau(G)=O(|V(G)|)` is **not proved or disproved here**. No modification has been made to `Submission/Spec.lean`.

The specific vertex-cover subquestion has the following affirmative answer.

**Theorem A — linear-degree vertex cover.** For every fixed `alpha>0` there is `C_alpha<infinity` such that, if `H` has `n` vertices and a vertex cover `A` satisfying

\[
 d_H(a)\ge\alpha n\qquad(a\in A),
\]

then `tau(H) <= C_alpha n`. There is **no degree assumption on `V(H)\A`**, and `A` may be much smaller than `n`. The proof below uses proved results of Conlon–Fox–Sudakov (CFS), including their routing lemma; it does not use the universal conjecture. I do not claim priority for the theorem or its intermediate lemmas.

More structurally, the proof gives an edge partition of such an `H` into `O_alpha(n)` single edges and graphs `F_i` with

\[
 \sum_i |V(F_i)|=O_\alpha(n),
\]

where each actual `F_i` has an induced core `W_i` of size at least `kappa_alpha |V(F_i)|`, with `delta(F_i[W_i]) >= nu_alpha |W_i|`, and with `V(F_i)\W_i` independent. Both `kappa_alpha,nu_alpha>0` depend only on `alpha`. The core pieces need **not** have linear minimum degree on their entire vertex sets. This is a bounded-support structural theorem for the stated cover class, not an assertion that all graphs have such a decomposition.

Other results below:

* An adaptive potential proves that, even interspersed with arbitrary edge and vertex deletions, at most `(n-1)/lambda` cycles can be removed when each has length at least `lambda` times the **current global** vertex count. This is an actual amortization of nested vertex sets.
* Combining that potential, Theorem A, CFS local sparsity, and Pósa sets gives a concrete adaptive sufficient criterion, with a linear bound. It does not assert that the criterion holds for all graphs. It includes the high-cover and CFS locally sparse classes, but is not a necessary condition for linear decomposability.
* The tempting universal **static** partition into high-cover or fixed-parameter locally sparse pieces of `O(n)` total support is false, even if `O(n)` exceptional singleton edges are allowed. A Hamming graph proves this while itself having fewer than `n/2` cycles in a partition. A 2-connected two-hub overlap of such graphs also defeats the stated adaptive local alternative.
* Hypercubes, complete bipartite graphs, and a dyadic hierarchy inside a clique exhibit three different accounting failures. In particular, a budget based on the **current component size**, instead of the current global size, can cost `Theta(n log n)` even on `K_n`.

The proof of Theorem A is a conventional mathematical proof depending on the stated CFS results; it has **not** been formalized in Lean. The independent file `DenseCore184ResearchPotential.lean` kernel-checks only the elementary potential and finite telescoping inequalities. `DenseCore184ResearchVerify.py` checks finite instances and actual edge ownership; it is not a substitute for the infinite proofs or the CFS theorems.

## 1. Established inputs and conventions

The non-elementary inputs are all in CFS, *Cycle packing*, `/corpus/src/1310.0632/1310.0632.tex`:

1. Lovász's theorem: a graph on `h` vertices partitions into at most `h/2` paths and cycles, lines 10–14. CFS's bipartite endpoint refinement, lines 442–453, says that for an integer `s>=1` a bipartite `h`-vertex graph with specified side `X` partitions into at most `h/2` paths and cycles and at most `2sh` singleton edges, with both ends of every remaining path in `X` and endpoint load at most `ceil(h/s)`. The ceiling makes explicit the rounding omitted in the source.
2. A graph `K` is `d`-cut-dense if `e_K(X,K\X) >= d |X||K\X|` for every `X`. For fixed `d>0`, CFS proves `tau(K)=O_d(|K|)`, lines 275–286 and 386–390. If `delta(K)>=nu |K|`, their partition lemma, lines 422–445, partitions `V(K)` into at most `2/nu` parts, each of order greater than `nu |K|/2` and inducing a `d`-cut-dense graph, where `d=nu^3/80` may be used.
3. CFS's bounded-congestion path lemma is at lines 291–299, and its short-path supply lemma at lines 341–355. The exact instances needed are spelled out in the next section. Paths are edge-disjoint, not assumed vertex-disjoint.
4. For fixed `0<epsilon<1` and `gamma>=1`, a graph is `(epsilon,gamma)`-sparse if each induced `t`-vertex subgraph has at most `gamma t^(2-epsilon)` edges. Such graphs and all their subgraphs have `tau <= B_{epsilon,gamma} |V|` for a fixed constant `B_{epsilon,gamma}`; see lines 212–234.
5. The Pósa statement at lines 53–59 gives, if a graph with a cycle has circumference at most `3t`, a **nonempty** set `S` with `|S|<=t` and `|N(S)|<=2|S|`. The circumference decomposition at lines 62–78 has piece order at most `t+2` and total order at most `3n-6`.

All orders below include explicitly retained isolated vertices when convenient. This only weakens the estimates. Edge partitions are always literal; neither a cycle cover nor an Eulerian closed walk is counted as a simple cycle without further decomposition.

## 2. A dense induced core with arbitrary independent periphery

**Lemma 2.1 — anchored core.** For fixed `nu,kappa>0`, there is `C(nu,kappa)` with the following property. Suppose `F` has `N` vertices, `W subset V(F)`, `|W|>=kappa N`, `F-W` is independent, and the **actual induced graph** `K=F[W]` has `delta(K)>=nu |W|`. Then

\[
 \tau(F)\le C(\nu,\kappa)N. \tag{2.1}
\]

The potentially very low-degree vertices outside `W` are not discarded or assumed to satisfy the CFS minimum-degree theorem.

**Proof.** Put `m=|W|` and `d=nu^3/80`. Apply the CFS partition lemma to `K`, obtaining `W_1,...,W_j`, `j<=2/nu`, with each `K_i=K[W_i]` `d`-cut-dense and

\[
 m_i:=|W_i|>(\nu/2)m\ge cN,\qquad c:=\nu\kappa/2. \tag{2.2}
\]

Order the parts. Let `D_i` consist of **all** edges from `W_i` to `(W_{i+1} union ... union W_j) union (V(F)\W)`. Thus `D_i` is bipartite with specified side `W_i`. The `D_i` and the `K_i` edge-partition `F`: an outside–outside edge cannot occur, every edge crossing core parts is assigned to its earlier part, and every edge inside a part is in the actual induced core `K_i`.

Take a sufficiently large fixed integer `s=s(nu,kappa)`. Apply the CFS bipartite endpoint lemma to `D_i`, allowing all `N` vertices. The result has at most `N/2` cycles and paths, at most `2sN` singles, and `t<=N/2` paths with ends in `W_i` and endpoint load

\[
 r\le\lceil N/s\rceil. \tag{2.3}
\]

We close all these paths using **only unused edges of** `K_i`. The details are important because merely knowing `tau(K_i)=O(m_i)` would not justify using its edges for routing.

Put `rho=d/8` and `ell=2 ceil(2/d)`. For any distinct `u,v in W_i`, cut-density gives each of them at least `d(m_i-1)` neighbors. For sufficiently large `m_i`, choose disjoint sets of at least `rho m_i` vertices in `N_{K_i}(u)` and `N_{K_i}(v)`, excluding `u,v`. Since `K_i` is trivially `(1,rho)`-thin, CFS's short-path lemma with `q=1` gives at least `d^2 m_i^2/(32 ell)` edge-disjoint paths of length at most `ell` between these sets. At most `2m_i` of these paths meet `u` or `v`, since they are edge-disjoint; discard them. For sufficiently large `m_i`, at least

\[
 \lambda_0 m_i^2,\qquad \lambda_0:=\frac{d^2}{64\ell}, \tag{2.4}
\]

paths remain between the two neighborhoods. CFS's bounded-congestion lemma applies to the `t` endpoint pairs provided the supply in (2.4) is at least

\[
 12\max\{\sqrt{t\ell},r\}\Delta(K_i)+3t\ell. \tag{2.5}
\]

Here `Delta(K_i)<=m_i`, `t<=N/2`, and `m_i>=cN`. First choose `s` so large that `12/(cs)<lambda_0/8` and `1/(cs)<d/8`, then take `N` sufficiently large depending only on `nu,kappa`. The `r` term in (2.5) is then a sufficiently small multiple of `m_i^2`; the other terms are `O(m_i^(3/2))` and `O(m_i)`. Thus (2.5) holds. The lemma produces pairwise edge-disjoint closing paths of length at most `ell+2`, with each vertex internal on at most

\[
 B=\left\lceil\tfrac12\sqrt{t\ell}\right\rceil
\]

of them. Enlarge the fixed lower threshold on `N` if necessary, so every vertex loses at most

\[
 r+2B\le d m_i/4                                                   \tag{2.6}
\]

core edges to closing paths.

After these deletions, `K_i` is still `(d/2)`-cut-dense: for `|X|<=m_i/2`, at most `|X|d m_i/4 <= (d/2)|X|(m_i-|X|)` crossing edges were removed. The actual residual core therefore costs `O_d(m_i)` by CFS.

If an original path `P` and its closing path `Q` meet internally, do **not** call their union a simple cycle. They are edge-disjoint simple paths with the same distinct ends, so `P union Q` is an even graph and partitions into simple cycles. Each of these cycles uses an edge of `Q`, since `P` alone is acyclic; hence there are at most `|E(Q)|<=ell+2` such cycles. Different `P`'s and `Q`'s use disjoint edges, and all `Q`'s lie in their own `K_i`.

Consequently part `i` costs `O_{nu,kappa}(N)+O_d(m_i)` pieces. There are `O_nu(1)` parts, giving (2.1). For the finitely many smaller `N`, singletonize every edge and absorb the resulting bounded factor into `C(nu,kappa)`. ∎

## 3. One-sided extraction and balanced reservoir packages

### 3.1 Boundedly many large, two-sided reservoirs

**Lemma 3.1 — extraction.** Let `0<theta<=1`, let `G` be bipartite with sides `A,B` and at most `n` ambient vertices, and suppose

\[
 d_G(a)\ge\theta n\quad(a\in A).                                  \tag{3.1}
\]

Then `A` partitions into at most `T=ceil(2/theta)+1` nonempty groups `A_i`, and there are pairwise disjoint sets `U_i subset B`, such that, with

\[
 \eta=\frac{\theta}{4T},\qquad \zeta=\frac{\theta}{16},           \tag{3.2}
\]

we have

\[
 |U_i|\ge\theta n/2,\quad d(a,U_i)\ge\eta n\ (a\in A_i),\quad
 d(u,A_i)\ge\zeta |A_i|\ (u\in U_i).                              \tag{3.3}
\]

Thus a fixed positive fraction of the **global** vertex set is available for each group, even when the group itself is tiny.

**Proof.** Maintain unassigned rows `A*` and available columns `B*`, originally `A,B`. After `j` iterations, each unassigned row has fewer than `eta n` neighbors in every previously selected `U_i`; hence

\[
 d(a,B^*)\ge\theta n-j\eta n\ge3\theta n/4                      \tag{3.4}
\]

as long as `j<T`.

Suppose `A*` is nonempty and write `k=|A*|`. Temporarily prune the bipartite graph on `A*,B*`, one vertex at a time, until neither rule applies:

* delete a `B`-vertex of current degree `< zeta k`;
* delete an `A`-vertex of current degree `< theta n/2`.

Every deleted row initially had at least `3 theta n/4` neighbors in `B*`, and at its deletion had fewer than `theta n/2` live neighbors. It therefore had more than `theta n/4` neighbors among columns deleted **before that row**. Charge each such incidence to its column at the moment that column was deleted. Each column is charged fewer than `zeta k` times, so at most `zeta k n` incidences are charged. The number of deleted rows is strictly less than

\[
 \frac{\zeta k n}{\theta n/4}=k/4.                                \tag{3.5}
\]

Thus at least one row survives. Let `A_good` and `U` be the surviving rows and columns. Every surviving row has at least `theta n/2` neighbors in `U`, and every `u in U` has at least `zeta k` neighbors in `A_good`; in particular `|U|>=theta n/2`.

Define the next group to be **all** rows `a in A*` having at least `eta n` neighbors in `U`. It includes `A_good`; every column in `U` has at least `zeta k >= zeta |A_i|` neighbors in this enlarged group. Remove this group from `A*` and `U` from `B*`. Each row still unassigned has fewer than `eta n` neighbors in `U`, maintaining (3.4).

Every chosen `U` has at least `theta n/2` vertices and the `U`'s are disjoint. There cannot be `T>2/theta` iterations. If an unassigned row remained before that point, (3.4) would allow another iteration. Thus all rows are assigned and (3.3) holds. No density condition is imposed on the discarded columns. ∎

A single all-pairs codegree reservoir would be a false substitute. In two disjoint copies of `K_{s,s}`, take `A` to be one side in each copy; every row has degree `n/4`, but rows in different copies have no common neighbor. One may connect the copies by one edge between the two row sides without changing this obstruction. Lemma 3.1 permits different reservoirs and does not assert pairwise common neighborhoods.

### 3.2 Unbalanced reservoirs can carry arbitrary data edges

**Lemma 3.2 — packaging.** Fix `p,q,c>0`. Let `F` be a graph on `n` vertices with a vertex cover `A`, and let `U subset V(F)\A`, `|U|>=cn`. Suppose

\[
 d(a,U)\ge p|U|\ (a\in A),\qquad d(u,A)\ge q|A|\ (u\in U).      \tag{3.6}
\]

Then `tau(F)=O_{p,q,c}(n)`. In addition, `E(F)` has a partition into `O_{p,q,c}(n)` singleton edges and anchored-core pieces of total vertex order `O_{p,q,c}(n)`, with fixed positive core parameters depending only on `p,q,c`.

**Proof.** Write `k=|A|`, `b=|U|`, and `R=V(F)\(A union U)`. If `k=0`, there are no edges. If `k>b`, use one package. Its actual induced core on `A union U` has minimum degree at least `min(p b,q k) >= c min(p,q)n`, and has order at least `cn`. The complement is independent, so Lemma 2.1 applies.

Now suppose `1<=k<=b`. Put `J=floor(b/k)` and randomly partition `U` into `J` prescribed-size blocks `U_j` of size between `k` and `2k-1`. Independently of the random choice, distribute `R` into `J` sets `R_j` of size at most `ceil(|R|/J)`. Since `J>=b/(2k)` and `b>=cn`, every resulting package

\[
 V_j=A\cup U_j\cup R_j
\]

has at most `D k` vertices, with `D=4+2/c`. Assign to package `j` all edges between `A` and `U_j union R_j`; assign every edge inside `A` to package 1. These assignments partition `E(F)` exactly because `A` is a vertex cover. Moreover

\[
 \sum_j |V_j|=Jk+b+|R|\le2n.                                   \tag{3.7}
\]

Call block `j` good if every `a in A` has at least `(p/2)|U_j|` neighbors in `U_j`. A hypergeometric Chernoff bound and a union bound over `A` give

\[
 \Pr(j\text{ bad})\le k e^{-pk/8}.                              \tag{3.8}
\]

In a good package, the **actual induced** core on `A union U_j`, including the internal `A`-edges if `j=1`, has minimum degree at least `min(p/2,q)k`; its order is at most `3k` and at least `2k`. It has at least a fixed fraction of the package vertices, and the rest of the package is independent. Lemma 2.1 thus costs `O_{p,q,c}(|V_j|)` there.

In a bad package, use every edge as a singleton, at cost at most `D^2 k^2/2`. By (3.8), the expected bad cost is at most

\[
 \frac{D^2}{2}J k^3e^{-pk/8}
 \le \frac{D^2}{2}b k^2e^{-pk/8}=O_{p,c}(n),                    \tag{3.9}
\]

uniformly in `k`, since `sup_{k>=1} k^2 e^{-pk/8}<infinity`. The estimates do not require independence between blocks. Some partition therefore has linear total cost, and (3.7) also proves the asserted total support of good anchored-core pieces. ∎

The linear-size requirement `|U|>=cn` is essential to this argument. A small common helper set does **not** give the above conclusion for free: arbitrary edges on a large `A` could remain hidden in the data.

### 3.3 One-sided cover theorem

Suppose now that `F` has vertex cover `A` and every `a in A` has at least `theta n` neighbors in `B=V(F)\A`. Apply Lemma 3.1 to `F[A,B]`, obtaining groups `A_i` and reservoirs `U_i`. Assign each edge of `F` to the earliest group containing one of its endpoints in `A`. In the resulting graph `F_i`, `A_i` is a vertex cover, and **all** edges from `A_i` to `U_i` remain present, because `U_i` is outside the original `A`. Thus (3.6) holds for `F_i` with

\[
 p=\eta,\quad q=\zeta,\quad c=\theta/2.
\]

Lemma 3.2 applies to each `F_i`. There are at most `T=O_theta(1)` groups and their edge sets are disjoint, giving

\[
 \tau(F)=O_\theta(n).                                             \tag{3.10}
\]

The same proof yields the anchored-core/linear-total-support structural statement. Importantly, the remaining edges may include arbitrary edges **inside** `A`, not just the original bipartite graph; those edges are owned once and placed in a package core or in its independent periphery.

## 4. Proof of Theorem A and a universal clearing corollary

It remains to remove the assumption that a cover vertex has many neighbors **outside** the cover. Let `H,A,alpha` be as in Theorem A. If `n=0`, or if `alpha>=1`, the graph has no edges (in the latter case a simple graph has no vertex of degree `alpha n`), so assume `0<alpha<1`. Color each vertex of `A` independently with colors 0 and 1, giving `A_0,A_1`. Assign:

* an `A_i`–`(V\A)` edge to `H_i`;
* an edge inside `A_i` to `H_i`;
* an edge between `A_0` and `A_1` independently to one of `H_0,H_1`, each with probability `1/2`.

The two graphs edge-partition `H`, and `A_i` is a vertex cover of `H_i`. Conditional on the color of a fixed `a in A`, every neighbor of `a` in `V\A` contributes an outside-cover edge to `H_i`; every neighbor in `A` independently contributes one with probability `1/4`. Therefore the mean outside-cover degree of `a` in `H_i` is at least `d_H(a)/4`. Chernoff gives

\[
 \Pr\bigl(d_{H_i}(a,V\setminus A_i)<\alpha n/8\bigr)
 \le e^{-\alpha n/32}.                                            \tag{4.1}
\]

For sufficiently large `n`, a union bound over at most `n` vertices is less than 1. Fix a coloring and assignments for which every cover vertex has at least `alpha n/8` outside-cover neighbors in its assigned graph. Apply (3.10) with `theta=alpha/8` to `H_0` and `H_1`. Their edge-disjoint decompositions combine to prove Theorem A. For bounded `n`, singletonize all edges and enlarge `C_alpha`. The structural version follows from the package construction. ∎

**Clearing corollary.** For any graph `G` and any set `A` whose vertices have `d_G(a)>=alpha n`, the graph consisting of **all edges incident with `A`** has vertex cover `A` and retains all those degrees. Thus

\[
 \boxed{\tau(G)\le C_\alpha n+\tau(G-A).}                       \tag{4.2}
\]

This is subadditivity over two *edge-disjoint* graphs, not a false claim that `tau` is monotone under arbitrary edge deletion. In particular, if `A={v:d_G(v)>=alpha n}` and `G-A` is `(epsilon,gamma)`-sparse, then `tau(G)=O_{alpha,epsilon,gamma}(n)`, even with arbitrary edges between the dense and sparse parts.

**Deletion robustness.** If `H,A` satisfy Theorem A and `F subset E(H)` has `f` edges, then

\[
 \boxed{\tau(H-F)\le C'_\alpha(n+f).}                             \tag{4.3}
\]

To prove this without assuming monotonicity of `tau`, assume `n>=1` and let `Z` be the cover vertices incident to more than `alpha n/4` edges of `F`. Since `sum_{a in A} d_F(a)<=2f`, we have `|Z|<=8f/(alpha n)`. If `|Z|>alpha n/4`, then `f>alpha^2 n^2/32`, and making all edges of `H-F` singletons costs at most `n^2/2<16f/alpha^2`. Otherwise, make all remaining edges incident to `Z` singletons, at cost at most `n|Z|<=8f/alpha`. Each `a in A\Z` loses at most `alpha n/4` edges to `F` and at most `|Z|<=alpha n/4` further edges to `Z`; the remaining actual graph has cover `A\Z` and each of its cover vertices has degree at least `alpha n/2`. Theorem A with `alpha/2` proves (4.3). In particular, every `O(n)`-edge deletion from a high-cover graph remains linearly decomposable, with constants depending only on `alpha` and the deletion bound. Also, deleting any vertex set `Z` of size at most `alpha n/2` leaves a graph to which Theorem A applies directly with cover `A\Z` and parameter `alpha/2`.

**A non-equivalent dense-or-sparse class.** Fix `alpha,beta>0`, `beta<=1`, `0<epsilon<1`, and `gamma>=1`. Starting from `G`, repeatedly set `A={v:d_R(v)>=alpha |V(R)|}` and pass to `R-A`. Suppose every residual encountered is either `(epsilon,gamma)`-sparse or has `|A|>=beta |V(R)|`. Then

\[
 \tau(G)\le\left(C_\alpha/\beta+B_{\epsilon,\gamma}\right)n.    \tag{4.4}
\]

Indeed, clear the incident-edge graph at cost `C_alpha |V(R)|` and delete `A`; its support sizes form a geometric series of sum at most `n/beta`. Stop at the sparse residual and apply CFS. This gives an explicit `O(n)`-total-support high-cover/sparse decomposition for this structural class, not for every graph. The Hamming graphs of Section 6 are linearly decomposable but eventually fail this condition at the first step.

There is no universal conclusion from (4.2) alone: `A` can be empty or very small, and `G-A` can be neither locally sparse nor small. In particular, **positive global density alone** cannot be substituted for the minimum-degree input: adjoining a disjoint sufficiently large clique to an arbitrary graph shows that a uniform linear theorem for all graphs of any fixed positive global density below `1/2` would already imply the full conjecture.

## 5. Adaptive long-cycle and Pósa-core amortization

### 5.1 A potential that survives shrinking global vertex sets

For a graph with `v>=1` vertices and `e` edges define

\[
 \Phi(v,e)=\frac{v-1}{2}+\frac ev,\qquad \Phi(0,0)=0.          \tag{5.1}
\]

It is nonnegative and initially at most `n-1`. Edge deletion never increases it. If a vertex of degree `d` is removed from a `v>=2` vertex graph, then, using `e<=v(v-1)/2`,

\[
 \Phi(v-1,e-d)-\Phi(v,e)
 =-\frac12+\frac{e-vd}{v(v-1)}\le0.                              \tag{5.2}
\]

The `v=1` case is immediate. Removing a cycle of length `L` at fixed `v` reduces `Phi` by `L/v`. Consequently:

**Adaptive long-cycle lemma.** Starting from `n>=1` vertices, in any sequence of arbitrary edge deletions and vertex deletions, the number of designated cycle deletions with `L>=lambda v` at their respective times is at most `(n-1)/lambda`. Here `v` is the **entire current vertex count**, not merely the order of the cycle's connected component. ∎

The inequalities (5.2), initial bound, fixed-`v` cycle decrease, nonnegativity, and the abstract finite telescoping budget are kernel-checked in `DenseCore184ResearchPotential.lean`.

### 5.2 A mixed local certificate

Fix `alpha>0`, `q>=2`, `0<epsilon<1`, `gamma>=1`, and define the following local test in an actual residual graph `R`. For a nonempty set `S`, put

\[
 U=S\cup N_R(S),\qquad
 A_S=\{s\in S:d_R(s)\ge\alpha |U|\},
\]

and let `J` contain exactly the edges of `R` incident to `S`. Write `J_low` for `J` after deleting **all** edges incident with `A_S`. Call `S` **admissible** if

\[
 |N_R(S)|\le q|S|\quad\text{and}\quad J_{\rm low}
 \text{ is }(\epsilon,\gamma)\text{-sparse}.                     \tag{5.3}
\]

The high part `J-J_low` has vertex cover `A_S`, and each `a in A_S` retains its entire `R`-degree, since `a in S`. Thus Theorem A applies on `U`; CFS applies to the low part. The edges incident to `S` can be partitioned for at most

\[
 (C_\alpha+B_{\epsilon,\gamma})|U|
 \le(1+q)(C_\alpha+B_{\epsilon,\gamma})|S|.                    \tag{5.4}
\]

This works even if neither the whole graph `J` is locally sparse nor every vertex of `S` has high degree.

**Adaptive sufficient criterion.** Fix additionally `lambda>0` and an integer `D>=0`. If an execution can reduce `G` to an edgeless graph by repeatedly doing one of

1. delete a vertex of current degree at most `D`, making its incident edges singletons;
2. delete a cycle of length at least `lambda` times the current **global** number of vertices;
3. choose an admissible `S`, partition all edges incident to `S` as in (5.4), and delete `S`,

then

\[
 \tau(G)\le\bigl[D+\lambda^{-1}+(1+q)(C_\alpha+B_{\epsilon,\gamma})\bigr]n. \tag{5.5}
\]

Indeed, type-1 costs at most `Dn`; type-2 costs at most `(n-1)/lambda` by (5.1); and the type-3 sets are disjoint when deleted, so `sum |U| <= (1+q) sum |S| <= (1+q)n` **regardless of boundary overlap**. Type-3 edge removals and the individual vertex removals used to delete `S` do not increase `Phi`. All produced pieces use distinct edges.

One sufficient hereditary hypothesis is that every nonempty actual subgraph of `G` with edges has at least one of these three choices. It is not being asserted for all graphs. Equally, one can exhibit a single successful execution; no hereditary hypothesis is then needed. This criterion is strictly more than a restatement of the desired partition: it requires specified local sparse/high-cover structure, low-degree vertices, or genuinely long cycles, and the explicit graphs in Section 7.4 are linearly decomposable but fail all three choices at the initial graph.

The criterion immediately includes the high-cover class (take `S=V` and the low part is empty) and the CFS locally sparse class (take `S=V` and the low part remains locally sparse). It also includes mixed local neighborhoods, with their support amortized by `S` rather than by repeatedly charged boundaries.

### 5.3 A concrete Pósa sufficient step

Suppose the current graph has a cycle, minimum degree `delta>=1`, circumference `c`, and `c<=K delta`. Pósa with `t=ceil(c/3)` gives nonempty `S` with `|N(S)|<=2|S|` and

\[
 |U|\le3\lceil c/3\rceil\le c+2\le(K+2)\delta.
\]

For `alpha<=1/(K+2)`, **every** vertex of `S` belongs to `A_S`, so `J_low` is empty and `S` is admissible. Thus the new cover theorem makes such a Pósa neighborhood cheap without requiring `R[U]` itself to have linear minimum degree. If `R` is a nonempty forest, it has a vertex of degree at most 1 instead.

As a concrete structural class, fix `K,lambda,epsilon,gamma`. If **every actual subgraph** `R` with edges has at least one of: a vertex of degree at most 1; an `(epsilon,gamma)`-sparse graph; circumference at least `lambda |V(R)|`; or `circumference(R)<=K delta(R)`, then `tau(G)=O_{K,lambda,epsilon,gamma}(n)`. Apply the preceding alternatives with `D=1`, `q=2`, and `alpha=1/(K+2)`. This condition involves no unknown partition number; the graph in Section 7.4 eventually fails all four alternatives but has a linear cycle partition.

The Pósa implication itself is only a **one-step** implication. CFS's bounded-circumference partition has total support at most `3n`, but it does not follow that the pieces retain the required minimum degree or satisfy (5.3) after previous edge deletions. No such inheritance is assumed here.

## 6. Why static `O(n)`-support dense/sparse extraction is false

Let `k` tend to infinity through odd integers, set `r=k-1`, and put

\[
 X_k=K_k^{\square r},\qquad n=k^r,\qquad \Delta=(k-1)^2.
\]

Every edge lies in one coordinate `K_k` line, and

\[
 e(X_k)=\tfrac12 n r(k-1).                                        \tag{6.1}
\]

For every nonempty vertex set `U`, `t=|U|`,

\[
 e_{X_k}(U)\le\tfrac12(k-1)t\log_k t.                            \tag{6.2}
\]

For completeness, let a uniformly random `X` range over `U`. A fiber in coordinate `i` has size `s<=k` and gives degree `s-1 <= (k-1) log_k s`. Conditional entropy of that coordinate is `log_k s`. Summing and using the chain rule and monotonicity of conditional entropy gives

\[
 \frac{2e(U)}t\le(k-1)\sum_i H_k(X_i\mid X_{-i})
 \le(k-1)H_k(X)=(k-1)\log_k t.
\]

Fix positive `alpha,epsilon,gamma,K`, with `0<epsilon<1`. Consider **any** edge-disjoint high-cover pieces `F_i` of `X_k`, each having a cover whose vertices have degree at least `alpha |V(F_i)|`, and any `(epsilon,gamma)`-sparse pieces `P_j`, with total support

\[
 \sum_i|V(F_i)|+\sum_j|V(P_j)|\le Kn.                             \tag{6.3}
\]

For a nonempty `F_i`, a cover vertex has degree at most `Delta`, so `t_i=|V(F_i)|<=Delta/alpha`. For large `k`, `log_k t_i<=3`, and (6.2) gives

\[
 e(F_i)\le\tfrac32(k-1)t_i.                                      \tag{6.4}
\]

For a sparse piece `P_j`, let `t_L=|V(P_j) intersect L|` for each coordinate line. Since `t_L<=k`,

\[
 e(P_j\cap L)\le\gamma t_L^{2-\epsilon}
 \le\gamma k^{1-\epsilon}t_L.
\]

Each vertex lies in exactly `r` coordinate lines and each edge lies in exactly one; hence

\[
 e(P_j)\le\gamma r k^{1-\epsilon}|V(P_j)|.                       \tag{6.5}
\]

By (6.3)–(6.5), the total number of edges in all pieces is at most

\[
 Kn\left[\tfrac32(k-1)+\gamma r k^{1-\epsilon}\right]
 =o\bigl(nr(k-1)\bigr),
\]

contradicting (6.1). Adding `O(n)` exceptional singleton edges does not change the contradiction. This refutes even a partition into **arbitrarily many** fixed-parameter high-cover and locally sparse pieces with linear total support. It also refutes the weaker proposal with one locally sparse remainder: that remainder is just one of the `P_j`.

### The counterexample itself has a linear cycle partition

For odd `k`, decompose `K_k` into `(k-1)/2` Hamilton cycles. Pair the `r=k-1` coordinate directions. For each pair and each setting of the other coordinates, the graph is a copy of `K_k square K_k`. Pair matching Hamilton factors of its two coordinates. Each product `C_k square C_k` decomposes into two Hamilton cycles: start with all horizontal and all vertical coordinate cycles, and for `i=0,...,k-2` exchange the horizontal and vertical edge pairs of the square with lower-left corner `(i,i)`. These squares share no edges; each switch joins two current horizontal cycles and two current vertical cycles. Both resulting 2-regular graphs are connected.

Hence every `K_k square K_k` fiber uses `k-1` cycles of length `k^2`. Over all fibers and paired directions this is exactly

\[
 \frac r2\,k^{r-2}(k-1)
 =\frac{(k-1)^2}{2k^2}n<n/2                                   \tag{6.6}
\]

simple cycles. The obstruction is to the proposed **support accounting**, not to Erdős–Gallai.

Also, `X_k` itself has a Hamilton cycle. Induct on the number of coordinates. Start with a Hamilton cycle in each of the `k` slices indexed by the first coordinate, all using the same cycle in the other coordinates. Splice consecutive slices by 4-cycle switches, alternating two distinct edges of that cycle; the edge needed in a middle slice was not removed by the previous switch. Each switch joins the already spliced cycle to the next slice. Thus the circumference of `X_k` is `n`.

## 7. Further barriers and a strict counterexample to the local alternative

### 7.1 Hypercubes require a sparse option

In `Q_d`, distinct vertices have at most two common neighbors. For any `t`-vertex set with `m` induced edges,

\[
 \sum_v \binom{d(v)}2\le2\binom t2,\quad
 \sum_v d(v)^2\le3t(t-1),\quad 4m^2\le3t^3.
\]

Thus `Q_d` is `(1/2,1)`-sparse, while it has `n d/2 = Theta(n log n)` edges. Making all its edges singletons loses a logarithm. Conversely, (6.2)'s analogue above implies a fixed-density induced or non-induced subgraph has bounded order, so bounded-support dense pieces alone cannot cover all but `O(n)` cube edges. CFS handles the cube through local sparsity; no counterexample to the conjecture is claimed.

### 7.2 Pósa small vertex boundary is not small edge boundary

For even `s`, take `K_{s,2s}` and `S` its side of size `s`. Then `|N(S)|=2|S|`, but the boundary has `2s^2` edges. Nevertheless it is the edge-disjoint union of two `K_{s,s}` graphs, each partitionable into `s/2` Hamilton cycles by pairing consecutive cyclic perfect matchings. Thus exactly `s` cycles suffice. Charging every boundary edge as a singleton is invalid, while Theorem A correctly applies with cover `S` and `alpha=2/3`.

### 7.3 Hierarchical clique overlaps defeat component-local charging

Let `n=2^h`, with the vertices ordered in a dyadic binary tree. For every dyadic interval `I` of order `s`, assign to it the complete bipartite graph between its two children. Every edge of `K_n` belongs to exactly one such graph, while the sum of their supports is `nh`.

For `s>=4`, that bipartite graph is `K_{s/2,s/2}` and needs exactly `s/4` pieces: the edge-count lower bound is attained by `s/4` Hamilton cycles. At `s=2` it is one singleton. Decomposing every layer separately therefore costs exactly

\[
 \frac{n(h-1)}4+\frac n2=\frac{n(h+1)}4=\Theta(n\log n).      \tag{7.1}
\]

The entire `K_n`, by the standard Hamilton decomposition with one matching, costs `n-1` pieces. Each layer has minimum degree `s/2` on its own support, and the dyadic clique supports are nested. Thus summing local linear bounds loses a logarithm even for actual, disjoint, very dense edge pieces.

This also refutes a tempting strengthening of the adaptive long-cycle lemma. Process each dyadic node by removing the Hamilton cycles of its cross-biclique and then recurse into the two remaining cliques. Until the last cross cycle is removed, the current component is still `K_s` with some cross edges removed and is connected; every removed cycle has length `s`, its current component order. The process nevertheless removes `Theta(n log n)` component-spanning cycles. The valid potential in Section 5 uses the current **global** vertex count and does not make this replacement.

### 7.4 A 2-connected graph that fails the mixed local alternative

The fixed-parameter alternative in Section 5.2 is not universal, even for an easy 2-connected graph. Take `k` copies of `X_k`, identify in every copy the same two vertices `x,y` that have Hamming distance 2, and make no other identifications. The two hubs are nonadjacent, so the block edge sets remain disjoint. Let

\[
 n_0=k^{k-1},\quad d=(k-1)^2,\quad n=2+k(n_0-2).
\]

Nonhubs have degree `d`, and each hub has degree `kd`. Each `X_k` remains connected after deletion of any one vertex (induct on the number of coordinates using connected coordinate slices); hence their two-hub union is 2-connected. Any simple cycle meets at most two copies, since moving between copies requires one of the two hubs and a simple cycle visits each hub at most once. Its circumference is between `n_0` (each copy is Hamiltonian) and `2n_0=o(n)`. Its minimum degree is `d`, so the circumference is also much larger than `K delta` for every fixed `K`; the minimum degree tends to infinity. Yet decomposing the copies by (6.6) costs fewer than `k n_0/2=O(n)` cycles.

Fix arbitrary `alpha,q,epsilon,gamma,lambda,D` as in Section 5. For sufficiently large odd `k`, the graph has no vertex of degree at most `D` and no cycle of length `lambda n`. It remains to rule out every admissible set.

Let `S` be nonempty with `|N(S)|<=q|S|`, put `t=|S|`, and let `U=S union N(S)`. Since every vertex has degree at least `d`, `|U|>=d+1` and `t>=(d+1)/(q+1)`.

Put `beta=1/[2(q+1)]`. We claim that some coordinate line in some copy contains more than `beta(k-1)` vertices of `S`. Otherwise, every vertex has at most a `beta` fraction of its incident edges going to `S`, because its incident edges are partitioned into coordinate lines in its copy or copies. Thus

\[
 e(S,N(S))\ge(1-\beta)d t.
\]

On the other hand, the two possible outside hubs contribute at most `2kd` edges and each other outside vertex at most `beta d`; using `|N(S)|<=qt`,

\[
 e(S,N(S))\le2kd+\beta q d t.
\]

Since `1-beta(1+q)=1/2`, these imply `t<=4k`, contradicting `t>=(d+1)/(q+1)` for large `k`. Let `L` be a line with `s>beta(k-1)` selected vertices. Varying any of the other `r-1=k-2` coordinates from each of these `s` vertices gives distinct neighbors in `U`, so

\[
 |U|\ge s(r-1)(k-1)> \beta d(k-2).                              \tag{7.2}
\]

For fixed `alpha,q` and large `k`, `alpha |U|>d`. Thus `A_S` contains **no nonhub** and at most the two hubs. At least `s-2` vertices of `S intersect L` remain low. The entire line lies in `U`, and every edge from such a vertex to a non-high vertex of `L` lies in `J_low`, giving

\[
 e_{J_{\rm low}}(L)\ge\frac{(s-2)(k-3)}2\ge \frac{\beta d}{8}
\]

for large `k`. This exceeds `gamma k^(2-epsilon)` for large `k`, so `J_low` is not locally sparse. Hence there is no admissible `S`, despite the explicit `O(n)` cycle partition. This rules out asserting the local alternative universally, and shows that replacing it by an equivalent formulation of the conjecture would lose substantive structure.

## 8. Verification and remaining gap

Run:

```text
lake env lean Submission/DenseCore184ResearchPotential.lean
python3 Submission/DenseCore184ResearchVerify.py
```

The Lean file contains no `sorry` or custom axioms. Its printed dependencies for the checked potential/telescoping theorems are `propext`, `Classical.choice`, and `Quot.sound`; it does **not** prove Theorem A or `Erdos184.erdos_184`.

The Python checker, using NetworkX and a fixed random seed, verifies:

* the pruning/extraction invariants for all 54,000 `3 x 4` and `4 x 4` nonempty-row bipartite matrices, and a planted instance requiring two extraction rounds;
* actual edge ownership after cover coloring and balanced packages, including an explicitly bad random block and the `|A|>|U|` case, plus both branches of the deletion-robustness argument;
* 19,494 numerical vertex-deletion inequalities and 324 adaptive graph histories, plus a closing path that intersects its demand path and splits into three actual cycles;
* the exact biclique and dyadic-hierarchy constructions; all 65,535 nonempty subsets of `Q_4` and 4,000 samples in `Q_5`; exact Hamming partitions at `k=3,5`; and a 23-vertex 2-connected two-hub overlap with six edge-disjoint cycles.

Finite checks do not establish the asymptotic theorems; their proofs are above, with the CFS results explicitly identified as inputs.

**Remaining universal gap.** The high-degree-cover theorem can clear all edges incident to the current linear-degree vertices, but a residual graph need not have such vertices, satisfy local sparsity, or admit an admissible Pósa set. Already `X_k` has `Delta=(k-1)^2=o(n)` but contains `K_k` lines, so for fixed parameters it has no linear-degree vertices and is not locally sparse, although (6.6) easily decomposes it. The Hamming arguments disprove the straightforward fixed-parameter, bounded-total-support dense/sparse decomposition, and the two-hub example disproves the displayed local alternative even for an easy graph. More flexible mixing of cycles across scales or a different amortized structural step is still needed. The universal Erdős–Gallai theorem in `Spec.lean` remains unsolved here.
