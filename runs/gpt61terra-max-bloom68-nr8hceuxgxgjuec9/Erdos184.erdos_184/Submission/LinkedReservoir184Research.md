# Erdős 184: integral linked batches through a sampled reservoir

## Status and main result

This note gives a **new high-expansion class theorem**, not a solution or a counterexample to Erdős 184. All graph arguments are paper proofs; they are not Lean formalizations. `Submission/Spec.lean` is not edited. The cycle/edge partition estimates below use the audited unbalanced bipartite theorem from `RainbowRounding184Research.md` and `RainbowRounding184Audit.md`, together with Lovász and CFS, exactly as in `EndpointRebalancing184Research.md`. The new routing input is the standard Bollobás–Thomason linkedness theorem, stated precisely below.

For a finite simple graph `G`, let `tau(G)` be the least number of **simple cycles and single edges in an edge partition**. For `n=|V(G)|>=2`, let

\[
 h(G)=\min_{1\le |A|\le n/2}\frac{e_G(A,V(G)\setminus A)}{|A|}.
\]

Write

\[
 F(t)=[\log_2(2t)]^5[\ln(2\log_2(2t))]^6\quad(t\ge2),\qquad F(0)=F(1)=1,
\]
\[
 L(t)=1+\log_2\log_2(2t+2).
\]

There is an absolute `C` such that

\[
 \boxed{h(G)\ge 40\,n^{3/4}F(n)^{1/2}\quad\Longrightarrow\quad
        \tau(G)\le Cn.}                                      \tag{1}
\]

This is asymptotically strictly stronger than the `128 n^(7/9) F(n)^(4/9)` condition of `HierarchyRouter184Research.md`: the ratio of the scales, up to constants, is `(F(n)^2/n)^(1/36) -> 0`. At the parametric level, the sufficient sampling rate improves from order `n^(7/4)/h^(9/4)` to order `n^(3/2)/h^2`, a factor `(h/n)^(1/4)` smaller. The constants are deliberately not optimized; because `F` is polylogarithmic, (1) is nonvacuous asymptotically.

More generally, interpreting division by zero as infinity,

\[
 \boxed{\tau(G)\le Cn\left(1+\min\left\{L(n),\,
             \frac{F(n)n^{3/2}}{h(G)^2}\right\}\right).}       \tag{2}
\]

The actual closure uses **globally edge-disjoint integral paths**, not a fractional multicommodity flow and not paths with edge congestion two. Within each batch the core paths are vertex-disjoint; across batches vertices may be reused, but core edges are never reused. Each reservoir vertex lies on at most `ceil(p/k)` core connectors. The retained outside paths are entirely in `G[V\U]`, which is essential to make each individual closure one simple cycle.

The exponent improvement comes from linked batching, not from pretending that log-log endpoint load controls interior congestion. Indeed, at this exponent the older `O(sqrt(n))` endpoint-trimming theorem would also supply enough attachment capacity. The new endpoint theorem is nevertheless used here in its intended form: it applies to **any** Lovász-sized prescribed path family, makes its retained endpoint load `O(log log n)`, and globally repacks all erased edges for linear cost. No assumption is made that every original path survives.

## 1. Inputs and an integral batch-routing lemma

We use these exact inputs.

* Lovász: an `N`-vertex simple graph has an edge partition into at most `N/2` nontrivial paths and simple cycles.
* The endpoint theorem, `EndpointRebalancing184Research.md`, equations (5)–(9): for `p_0` edge-disjoint paths and any integer `r>=L(2p_0)`, retain at most one contiguous nontrivial subpath of each, with endpoint load at most `r`, while the erased edges have an actual cycle/singleton partition of size `O(p_0)`.
* The audited unbalanced bipartite estimate implies that, for any `N`-vertex graph `H` with vertex cover `U`,
  \[
      \tau(H)\le C_0\{N+|U|F(|U|)\}.                         \tag{3}
  \]
  This remains valid after arbitrary edge deletions because the same `U` is still a vertex cover. It is not an assertion that `tau` is edge-deletion monotone.
* Bollobás–Thomason: every `22k`-vertex-connected finite simple graph is `k`-linked: for any `2k` **distinct** terminals paired arbitrarily, there are `k` mutually vertex-disjoint paths joining the prescribed pairs. See, for the explicit `22k` statement and the distinct-terminal convention, `/corpus/src/1401.7928/1401.7928.tex:16-18`. This nontrivial external theorem is used for integral paths, not merely for a flow relaxation. A `k`-linked graph is also `j`-linked for `j<=k`, by padding with unused terminals.

Here vertex connectivity `kappa(R)>=a` means that deleting any at most `a-1` vertices leaves a connected graph, with the usual size convention.

**Integral linked-batch lemma.** Let `U subset V(G)`, `R=G[U]`, and let `P_1,...,P_p` be edge-disjoint nontrivial simple paths **in `G[V\U]`**, with maximum endpoint load `d`. Let `k>=1`, `T=ceil(p/k)`, and suppose:

1. every endpoint `x` has at least `d+2k-1` neighbors in `U`;
2. for every `F_fault subset E(R)` with `Delta(F_fault)<=2(T-1)`, one has `kappa(R-F_fault)>=22k`.

Then every `P_i` can be closed separately into a simple cycle, using distinct attachment and core edges. The new cycles are globally edge-disjoint, and each vertex of `U` occurs on at most `T` core connector paths. The original paths can intersect one another in vertices; only their edge-disjointness is required. The case `p=0` is vacuous.

**Proof.** Split the paths arbitrarily into `T` batches of size at most `k`. At the start of a batch, assign a neighbor in `U` to each of its endpoint occurrences, requiring all at most `2k` selected reservoir vertices to be distinct **within this batch** and never reusing an attachment edge. For a current occurrence at `x`, at most `d-1` neighbors have already been used on an `x`-to-`U` attachment, and at most `2k-1` vertices have already been selected in this batch. Their union has size at most `d+2k-2`, so condition 1 supplies a choice. Assignments from earlier batches need not be distinct as vertices.

Let `F_fault` be the set of previously used core edges. The core paths of any single earlier batch are mutually vertex-disjoint, so that batch used at most two core edges at each reservoir vertex. Thus `Delta(F_fault)<=2(T-1)`. By condition 2 and Bollobás–Thomason, the distinct assigned terminals in the present batch admit the prescribed vertex-disjoint linkage in `R-F_fault`. Add these paths to `F_fault` and continue. No core edge is repeated; no attachment edge is repeated; a reservoir vertex appears on at most one core path per batch.

For each original path, its two outside endpoints are distinct, its two assigned core terminals are distinct, and the core connector lies wholly in `U`. Consequently the path, its two attachments, and its core connector form **one simple cycle**. Cycles from different paths are edge-disjoint even though their vertices may overlap. ∎

An ordinary edge-expansion certificate for a particular induced core also works. If `h(R)>=a` and `Delta(F_fault)<=a/2`, then `h(R-F_fault)>=a/2` since at most `Delta(F_fault)|S|` edges of any cut side `S` are removed. Moreover **edge expansion `b` implies vertex connectivity at least `b`**: for a vertex separator `W`, take a component `S` of `R-W` of order at most `|R|/2`; all its crossing edges go to `W`, giving `b|S|<=|W||S|`. The trivial one-vertex-remnant case is immediate. Thus, for example, `h(R)>=20 sqrt(n)`, `k=floor(h(R)/44)`, and the attachment condition in item 1 suffice for the batch lemma when `p<=n/2`. The numerical constants are loose. This corollary does **not** assert that a random induced reservoir always preserves edge expansion at that scale.

## 2. Sampling a core robust to local edge faults

The next lemma proves precisely the reservoir property actually needed for (1), without invoking a conjectural expansion-preservation or flow-rounding theorem. The elementary growth device is a simplified, length-free version of the layers in `HierarchyRouter184Research.md`.

**Sampled local-resilience lemma.** Let `G` have `n>=2`, `h(G)>=s>0`, and let `0<q<=1`. Put

\[
 b=\frac{q s^2}{8n}.
\]

If `b>=16 ln(2n)`, an independent `q`-vertex sample `U subset V(G)` has probability at least `1-1/(4n^2)` of satisfying all the following:

\[
 |U|\le2qn,\qquad d_G(v,U)\ge qs/2\quad(v\in V(G)),        \tag{4}
\]

and, simultaneously for **every** edge set `F_fault subset E(G[U])` of maximum degree at most `b/8`,

\[
 \boxed{\kappa(G[U]-F_{\rm fault})\ge\lfloor b/4\rfloor+1.}  \tag{5}
\]

In particular the induced reservoir is at least that edge-connected, since vertex connectivity is at most edge connectivity. It also has the following quantitative cut guarantee: if `u=|U|`, then for every `A subset U` with `1<=|A|<=u/2`,

\[
 e_{G[U]}(A,U\setminus A)\ge\frac b{64}\min\{|A|,b\},\qquad
 h(G[U])\ge \frac{b^2}{32u}.                                \tag{5a}
\]

Equation (5) is a local-fault statement, not merely an ordinary min-cut statement. Neither (5) nor (5a) claims `h(G[U])=Omega(qs)`.

**Proof.** For each root `x`, define `N_1(x)={x} union N_G(x)`. While `|N_i(x)|<3n/4`, put

\[
 M_i(x)=\{z\notin N_i(x):d_G(z,N_i(x))\ge s|N_i(x)|/(4n)\},
 \qquad N_{i+1}(x)=N_i(x)\cup M_i(x).
\]

Writing `a=|N_i|`, `c=n-a`, the cut contains at least `s min(a,c)` edges. If `M_i` were empty it would contain fewer than `sac/(4n)<=s min(a,c)/4` edges, a contradiction. Therefore the process reaches a terminal set `N^*(x)` of order at least `3n/4`. Because `delta(G)>=s`, `|N_i(x)|>=s`. Thus every `z` entering a layer has at least `s^2/(4n)` neighbors in its preceding set. Each vertex enters at most once per root, giving at most `n^2` root/layer-vertex requirements. Also `|N^*(x) intersect N^*(y)|>=n/2` for every two roots.

Sample every vertex independently with probability `q`. Standard Chernoff bounds and the union bound show that all the following hold together with positive probability:

* `|U|<=2qn` and `d_G(v,U)>=qs/2` for all `v`;
* for every root and every `z in M_i(x)`, `d_G(z,N_i(x) intersect U)>=b`;
* `|N^*(x) intersect N^*(y) intersect U|>=qn/4` for every distinct `x,y`.

Indeed the total failure probability is at most

\[
 e^{-qn/3}+n e^{-qs/8}+n^2e^{-b/4}+n^2e^{-qn/16}.
\]

Here `s<=n`, so `qs>=8b` and `qn>=8b`. With `b>=16 ln(2n)`, the failure bound is at most `4n^2 exp(-b/4)<=1/(4n^2)<1`. Fix such a sample. In particular `|U|>=qs/2>=4b`.

Fix any `F_fault` with maximum degree `f<=b/8`, any `W subset U` with `|W|<=b/4`, and any distinct `x,y in U\W`. Set

\[
 T_0=W\cup N_{F_{\rm fault}}(x)\cup N_{F_{\rm fault}}(y)\cup\{x,y\}.
\]

Then `|T_0|<=b/4+2f+2`. Since `qn/4>=2b`, choose `z` in the sampled terminal-set intersection outside `T_0`. Starting from `z`, descend the layers of root `x`: if the current vertex lies in `M_i(x)`, choose a neighbor in `N_i(x) intersect U` which is outside `T_0` and not joined to it by a fault edge. Fewer than

\[
 |T_0|+f\le b/4+3b/8+2 < b
\]

candidates are forbidden. At `N_1(x)` the current vertex is a neighbor of `x`, is not `x`, and is not a fault-neighbor of `x`, so the last edge to `x` is available. Do the same from `z` to `y`. The two walks avoid `W` and all fault edges. Their concatenation can be loop-erased to an actual simple `x`–`y` path in `G[U]-F_fault-W`. Since `|U|>=4b>b/4+1`, this proves (5), including the vertex-connectivity size convention. No union bound over the adversarial choices of `F_fault` or `W` is needed.

For (5a), set `R=G[U]`; its minimum degree is at least `4b` by (4). If `|A|<=2b`, every vertex of `A` has at least `2b` neighbors outside `A`. Otherwise suppose a cut has fewer than `b^2/64` edges. Fewer than `b/4` vertices have cut-degree greater than `b/8`, since the sum of cut-degrees is twice the cut size. Delete these vertices, and put all remaining cut edges in `F_fault`; now `Delta(F_fault)<=b/8`. Both sides survive because the smaller has order greater than `2b`, contradicting (5). Thus large cuts have at least `b^2/64` edges. These two cases give (5a), using `u>=4b` and `|A|<=u/2`. ∎

In particular, with `q=1/(4F(n))`, already

\[
 h(G)\ge \sqrt{512\,nF(n)\ln(2n)}
\]

forces a cheap sampled reservoir `|U|F(|U|)<=n/2` obeying the local-resilience conclusion (5), with `b=h(G)^2/(32nF(n))`. This is a structural conclusion at a roughly `sqrt(n)`-times-polylog scale; it does **not** by itself route `Theta(n)` prescribed pairs, because then `b` need not be as large as `sqrt(n)`.

### Stronger ordinary connectivity at much smaller expansion

There is a useful complementary established theorem, not needed to prove (1). Censor-Hillel, Ghaffari and Kuhn, *A New Perspective on Vertex Connectivity*, `/corpus/src/1304.4553/main_arxiv.tex:233-255,725-741`, prove that independent `q`-vertex sampling of a `kappa`-connected `n`-vertex graph preserves induced vertex connectivity at least `c kappa q^2/(log n)^3` with high probability, in the nontrivial parameter regime. Since `kappa(G)>=h(G)`, if, for a sufficiently large absolute constant, `q^2 s >= C (log n)^6`, their theorem and Chernoff bounds give one sample satisfying (4) and

\[
 \kappa(G[U])\ge c\,s q^2/(\log n)^3.                       \tag{6}
\]

In particular `q=1/(4F(n))` gives a cheap reservoir of size at most `n/(2F(n))` with large ordinary vertex and edge connectivity whenever `s` dominates `F(n)^2 (log n)^6`. This is far below the exponent in (1). But (6) alone says nothing about resilience to bounded-*degree* edge faults, nor does it imply integral routing of an arbitrary Lovász-sized paired demand set. Section 5 gives an explicit high-connectivity counterexample to that inference.

## 3. Proof of the `3/4` class theorem

First suppose `0<q<=1` and

\[
 q s^2\ge320 n^{3/2},\qquad s\le h(G).                      \tag{7}
\]

Set `b=qs^2/(8n)>=40 sqrt(n)` and select `U` by the preceding lemma; its `b>=16 ln(2n)` hypothesis follows from `ln(2n)<=2 sqrt(n)`. Let

\[
 k=\lfloor b/100\rfloor,\qquad r=\lceil L(n)\rceil.
\]

We record the needed integer inequalities rather than hiding them in an `O`-term. Since `b<=n/8`, the hypothesis implies `n>=102400` and `b>=200`. Hence `k>=b/200`. Also `r<=4 sqrt(n)<=b/10`, and (4) gives `d_G(v,U)>=qs/2>=4b>=r+2k` for every `v`. Finally,

\[
 22k\le 0.22b < b/4 < \lfloor b/4\rfloor+1.                 \tag{8}
\]

Apply Lovász to `G[V\U]`. If `c` cycles and `p_0` paths result, then `c+p_0<=(n-|U|)/2`. Leave the cycles unchanged. Apply the endpoint theorem with capacity `r`; it retains `p<=p_0` paths of endpoint load at most `r`, and partitions all erased edges into `O(n)` cycles and singleton edges. If `p=0`, skip the routing. Otherwise let `T=ceil(p/k)`. Since `2p<=n`,

\[
 2(T-1)<2p/k\le n/k\le200n/b\le b/8.                        \tag{9}
\]

Equations (5), (8), and (9) verify the batch lemma, and the attachment inequality follows from (4). The `p` retained paths therefore become `p` edge-disjoint simple cycles. Their core connectors have edge congestion at most 1 and vertex congestion at most `T<=100n/b+1<=2.5 sqrt(n)+1`. The old cycles, erased-edge pieces, and new cycles partition every outside edge and the used reservoir edges. Every remaining edge touches `U`, so (3) applies to the **actual residue after routing**. Thus

\[
 \tau(G)\le C_1\{n+|U|F(|U|)\}
           \le C_1 n\{1+2qF(n)\}.                            \tag{10}
\]

For (1), take `q=1/(4F(n))` and `s=h(G)`. The displayed expansion hypothesis gives `qs^2>=400 n^(3/2)`, stronger than (7); also `|U|F(|U|)<=n/2`. This proves (1).

For (2), when `h(G)>0` choose `q=320 n^(3/2)/h(G)^2` if this is at most 1 and apply (10). Otherwise use the CFS bound `tau(G)<=C n L(n)`; that bound is also available in the first case. Since `F(n)>=L(n)` for `n>=2`, taking the better estimate and absorbing the numerical constant proves (2). For `h(G)=0`, use CFS directly. ∎

### A precise remaining structural issue

A proof that a cheap random induced `U` had `h(G[U])` of order `q h(G)` up to polylogarithms would, by the ordinary-expansion corollary in Section 1, yield a substantially lower threshold (roughly `sqrt(n)` times polylogs), provided the attachment inequality were also met. Such an expansion-preservation claim is **not proved here**. The ordinary-connectivity theorem (6) does not provide it, and the counterexample below shows why substituting connectivity for expansion is invalid.

Fix any `beta>0`. Adding condition (1) to the proved good classes in the separator recursion of `HierarchyRouter184Research.md` strengthens its conditional alternative: if Erdős 184 is false, then either there are bipartite witnesses with unbounded normalized `tau` (and their smaller sides lie outside the audited `tF(t)=O(n)` range), or there are increasingly connected superlinear cores in which every induced set `A` of order at least `beta|V(H)|` has

\[
 h(H[A])<40\,|A|^{3/4}F(|A|)^{1/2}.
\]

This is the same conditional recursion, with one more actually proved good class. It is **not** a universal sparse/expander dichotomy settling the conjecture. In particular, there is still no linear-cost rule for globally recombining all sparse-cut boundaries.

## 4. Why ordinary connectivity and fractional flow do not suffice

### A high-connectivity integral obstruction

For odd `k>=1`, let

\[
 R=C_4\mathbin{\square}K_k,
\]

with clique clusters `A,B,C,D` in cyclic order and a perfect matching of `k` edges between consecutive clusters. There are `4k` vertices. Pair `A_i` with `C_i` and `B_i` with `D_i`, for every `i=1,...,k`. Every terminal occurs once.

The graph has `kappa(R)=k+1`: deleting at most `k` vertices either deletes one whole cluster, in which case the other three form a connected chain, or leaves all clusters nonempty. In the latter case at most one interface matching can be completely destroyed: destroying two adjacent matchings with only `k` deletions would delete their common cluster, and destroying opposite matchings needs `2k` deletions. Thus the remaining cluster-cycle is connected. The upper bound is the degree `k+1`.

A **fractional unit flow for every demand exists**: independently for each index `i`, send half of `A_i`–`C_i` along `A_i B_i C_i` and half along `A_i D_i C_i`, and similarly split `B_i`–`D_i` through `A_i` and `C_i`. Every inter-cluster edge has total load exactly 1; all clique edges are unused.

Nevertheless no integral edge-disjoint linkage exists. The cuts `A union B` versus `C union D`, and `B union C` versus `D union A`, each have `2k` supply edges and are crossed by all `2k` demands. Hence every desired path crosses each cut exactly once and all its edges are saturated. An `A`–`C` path must therefore use exactly one of the two cluster routes through `B` or `D`; a `B`–`D` path similarly uses `A` or `C`. If `x` is the number of `A`–`C` paths through `B`, and `y` the number of `B`–`D` paths through `C`, saturation of interfaces `AB` and `BC` forces

\[
 x+(k-y)=k,\quad x+y=k,\quad\text{so }x=y=k/2,
\]

impossible for odd `k`. This works despite `kappa(R)=Theta(|V(R)|)`, distinct terminals and full fractional feasibility. Here `h(R)<=1`, and deleting the two matching interfaces of the first cut disconnects `R` with maximum fault degree 1. Thus the example refutes the **connectivity-only / fractional-to-integral shortcut**, not the stronger local-resilience hypothesis (5) and not the conjecture.

### The quadratic budget in the batch lemma cannot be removed from its hypotheses alone

Let `b>=4`, take two `m`-cliques `A,B` with `m=b^2+1`, and add precisely the complete bipartite graph between `b` designated vertices of `A` and `b` of `B`. After any `W` of at most `b/4` vertices and any edge faults of maximum degree at most `b/4`, each remaining clique is connected and some designated cross edge remains. Thus the graph has `Omega(b)` vertex connectivity even after every such local fault. Yet `m=b^2+1` distinct `A`–`B` demands cannot be routed: the cut has only `b^2` edges. This remains true with terminal load one. Moreover the minimum degree is at least `4b`, so the `Omega(b^2)` large-cut conclusion deduced from (5) is sharp up to its constant under those abstract hypotheses. The graph itself is linearly decomposable by the two clique partitions and a complete-bipartite partition; it is not an Erdős-184 counterexample. It shows that arbitrary demand sets of size much larger than `b^2` cannot be handled from the abstract local-resilience property alone; an improvement beyond (1) needs additional structure from the original expansion or from the path family.

## 5. Examples and checks on the scope

### A very small clique reservoir can fail even inside a linearly expanding graph

Let even `t>=2`, `p=t^3`. Walecki's decomposition of `K_(2p+1)`, with one common vertex deleted, gives `p` edge-disjoint Hamilton paths on `2p` vertices whose `2p` endpoints are all distinct. Orient them as `P_i:x_i to y_i`; let `X={x_i}`, `Y={y_i}`. Let `U=A union B` be a `t`-clique with `|A|=|B|=t/2`, and add all edges `A-X` and `B-Y`, but no `A-Y` or `B-X` edges. The outside graph is the full `K_(2p)`.

Each outside endpoint has `t/2` reservoir neighbors; endpoint load is 1; `G[U]` is a clique; and `tF(t)=o(n)` for `n=2t^3+t`. Every prescribed closure with its connector interior in `U` consumes an `A`–`B` edge, but there are `t^2/4<p` such edges. Hence even a fractional unit flow for all these prescribed pairs is impossible **when connectors are restricted to the attachment edges and `G[U]`**; outside clique edges are not available for connectors. This is an arbitrary-*reservoir* obstruction, not a statement that no other cheap reservoir exists.

The entire graph even has `h(G)>=p/4=Theta(n)`. For a cut side `S` of size at most `p+t/2`, put `a=|S intersect U|`, `b=|S outside U|`. If `b<=p/2`, the outside clique contributes at least `pb` cut edges and the `a` selected reservoir vertices contribute at least `(p/2)a` edges to their designated outside sides. If `b>p/2`, then `b<=p+t/2`, the outside clique contributes at least `(p/2)b`, and `a<=t<=p/2<b`. Both cases give at least `(p/4)|S|`. On the other hand the graph has an actual `O(n)` partition: partition the outside and reservoir cliques, and partition the two complete bipartite edge sets separately. The upper bound is `(5/2)n-2`. The larger, specially sampled reservoir furnished by (1) is not the tiny `U` in this example.

### Small hub separator: sampling too sparsely can disconnect

Let `G` be the join of a `t`-vertex clique `H` with two disjoint `m`-cliques `A,B`, where `m=t^2`; no `A`–`B` edges are present. Its minimum degree is `m+t-1`, so every side `S` of size at most `(2m+t)/2` has at least `(t/2)|S|` cut edges. Taking `S=A` gives `h(G)<=t`. Thus `h(G)=Theta(t)` and tends to infinity.

Sample each vertex with probability `1/t`. With probability

\[
 (1-1/t)^t\,[1-(1-1/t)^{t^2}]^2\longrightarrow e^{-1},
\]

no hub but at least one vertex from each clique is sampled; the induced core is disconnected. The sampled size is `Theta(t)` with high probability and is cheap: `|U|F(|U|)=o(n)` for `n=2t^2+t`. Both sampled clique pieces typically have large internal degree. Thus high original expansion, cheapness and high sampled minimum degree do not rescue an undersampled hub separator. This does not contradict (4)–(5): the sampling rate here is far below their hypothesis. The original graph is linearly decomposable as two cliques, a hub clique, and a complete bipartite graph.

### Hypercubes and Hamming graphs

For the Hamming graph `H(d,k)=K_k^{\square d}`, `n=k^d` and the smallest positive Laplacian eigenvalue is `k`. For every `S` of order at most `n/2`, the indicator-vector Poincaré inequality gives

\[
 e(S,V\setminus S)\ge k|S|(1-|S|/n)\ge (k/2)|S|.
\]

A half-coordinate cut gives `h<=ceil(k/2)`, so `k/2<=h<=ceil(k/2)`, with equality `h=k/2` for even `k`. In particular `Q_d=H(d,2)` has `h=1`; no high-expansion threshold above applies to it. Full Hamming products nevertheless have linear cycle/edge partitions, as proved in `HierarchyRouter184Research.md`, Section 3 (using the stated product-of-cycles Hamilton decomposition). For fixed `d>=2` and `k -> infinity`, `h=Theta(n^(1/d))` is below (1); the separate sampling theorem (6) can still give a highly connected cheap induced core, but that fact alone does not prove integral global routing.

For odd `d`, every cheap reservoir `U` with `uF(u)<=n=2^d` leaves `n-o(n)` vertices outside both `U` and its neighborhood. If `u<=sqrt(n)`, this follows from `(d+1)u=o(n)`; otherwise `F(u)>=(d/2)^5` and `(d+1)u<=32(d+1)n/d^5=o(n)`. Every such vertex has odd degree `d` in `Q_d[V\U]`, so parity forces it to be an endpoint in any outside path/cycle partition without singleton exceptions; it cannot be closed through `U`. If outside singleton pieces are allowed, at least `(n-o(n))/2` paths/singletons must instead meet those vertices. This is only a **linear** obstruction and does not defeat global endpoint reselection. Odd cubes themselves have a linear partition: write `Q_d` as two copies of `Q_(d-1)` plus a perfect matching, and use the Hamilton decomposition of the even cube, a product of `C_4` factors.

Bisection of `Q_d` into coordinate subcubes charges exactly `n/2` matching edges at each of `d` levels. Paying those cuts as separate singletons costs `nd/2`, even though the whole cube is linearly decomposable. Thus this is a real obstruction to **separate per-level edge accounting**, not to every possible sparse/expander dichotomy.

### Path interiors really must avoid the reservoir

Suppose an outside-endpoint path is `x-a-y` with `a in U`, and a putative connector is `x-b-a-c-y`, with `a,b,c in U` distinct. All six edges can be distinct, but their union visits `a` twice: it is a figure eight, not a simple cycle. It splits into two triangles instead of the single cycle promised by the router. The batch proof avoids this issue by applying Lovász and endpoint reselection **after** deleting `U`, so all original path vertices avoid `U`. No assumption is made that different original paths have disjoint interiors from one another.

## 6. Reproducibility and limitations

Run `python3 Submission/LinkedReservoir184Verify.py`. The checks include 800 explicit layer-descending routes under simultaneous degree-three edge faults and four vertex faults; all 13,327 matching faults in `K_(6,6)`; 43,904 edge-plus-vertex faults in proper sampled subgraphs of `K_(8,8)`; and a four-batch actual edge partition in which a core vertex is reused in every batch and six connectors avoid previously used direct edges. They also check the exact cut and fractional construction for `C_4 square K_k`, with independent integer-flow MILPs for `k=1,...,5`; 141,074 symmetry-reduced cuts in the quadratic bottleneck; exact cut optimization and full partitions for three tiny-clique obstructions; the hub-sampling probability; and four actual Hamming-product partitions and odd-cube parity neighborhoods. The script uses NetworkX, NumPy, and SciPy/HiGHS.

These finite tests do not prove the all-orders arguments or the cited external theorems. In particular, no computational test validates a fractional-to-integral inference, and none is used in the proof. The initial and final SHA-256 of `Submission/Spec.lean` is `c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

The unresolved issue is a genuinely global linear-cost treatment of graphs outside the high-expansion class, or a stronger integral router using additional expansion structure. Neither a universal sparse/expander clearing lemma nor Erdős 184 is proved or disproved here.
