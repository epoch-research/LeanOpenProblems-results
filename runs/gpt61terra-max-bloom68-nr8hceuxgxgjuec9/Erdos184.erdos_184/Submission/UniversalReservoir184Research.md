# Erdős 184: laminar endpoint quotas and fault-tolerant tree reservoirs

## Status and conclusions

This note does **not** prove or disprove the Erdős–Gallai cycle/edge partition conjecture. No superlinear lower bound on the unrestricted partition number is obtained. The results below are paper proofs, not Lean formalizations, and `Submission/Spec.lean` was not edited.

The following inputs extend the existing local reservoir notes. No claim of literature-wide priority is made.

1. **Universal laminar quota reselection.** Any ordered edge-disjoint path family can be trimmed so that *all* capacities in a prescribed laminar family of vertex sets are respected. An entire saturated set, not just a saturated vertex, can become unavailable after a single charge. An irreversible dummy charge handles this correctly. Erased edges are confined to one saturated core plus at most two crossing edges per original path; disjoint maximal saturated sets give a charge independent of the number of hierarchy levels.
2. **Paired-demand-preserving reselection.** Path-specific eligible sets can simultaneously prevent increases across **any prescribed family of cuts**, even overlapping ones, while endpoint load remains logarithmic. The only additional partition cost is the **actual erased excursion subgraph**; if it has `O(p)` edges, it is automatically cheap. This bypasses the aggregate-quota obstruction in some cases, without assuming it always does.
3. **A tree-of-crossbars routing and residual theorem.** A path-footprint test avoids needless subtree quotas, while local nearly complete bipartite switch fabrics, joined by actual disjoint interface edge sets, route every surviving prescribed pair by globally edge-disjoint paths. The paths being closed avoid the reservoir, so each closure is **one simple cycle**. The switch fabric also keeps bounded *edge degree* at its hubs, ensuring that the unused dense blocks still have fixed positive relative minimum degree. Those blocks can be decomposed at a cost proportional to their supports, without paying once for every edge used by a connector. The theorem gives an explicit bound for any graph possessing the stated certificate; it does **not** assert that every graph possesses one.

As a consequence, for **every** sufficiently large `N` and **every** `N`-vertex graph `H`, there is an explicitly specified extension on

\[
 N+\Theta(N/\log N)
\]

vertices whose restriction to the original vertices is exactly `H` and which has an `O(N)` cycle/edge partition. This holds even after a constant local fraction of edges is adversarially deleted in each dense helper block, provided the two thin top interfaces retain their specified capacities. It uses Lovász and the established Conlon–Fox–Sudakov (CFS) linear-minimum-degree theorem, but **not** the audited unbalanced bipartite theorem or a conjectural universal decomposition. The helper tree can have `Theta(log N)` levels. For a cube outside graph its extension can have `h(G)<=3`, and the generic `|U|F(|U|)=O(N)` cheap-vertex-cover criterion from earlier notes fails for this particular helper set. Thus neither high global expansion nor singleton accounting of the many dense helper edges is being assumed. This is **not** an improvement in the number of helpers: `EndpointRebalancing184Research.md`, Section 6, already gives an `O(log log N)` universal-helper augmentation. The present point is a deep, weakly expanding, locally fault-tolerant network without global common-neighbor supply, plus the accompanying certificate.

The structural gap is explicit: an arbitrary graph need not contain a usable tree of nearly complete crossbars, and a low-capacity subtree quota can saturate an arbitrary large induced core. In fact, an unconditional linear erasure bound for this quota algorithm with arbitrary positive laminar quotas is **equivalent** to the original conjecture. There is no claim that deleting the added helpers preserves the linear bound.

## 1. Conventions and standard inputs

All graphs are finite and simple. A path is simple and nontrivial; a cycle is simple. Different pieces may share vertices but must have disjoint edge sets. Let `tau(G)` denote the least number of cycles and singleton edges in an edge partition of `G`; for an edge set `J` we write `tau(J)` for its graph's partition number. Let

\[
 T(k)=\max\{\tau(H): |V(H)|\le k\},\qquad T(0)=0.
\]

We use the following established inputs.

* **Lovász:** an `N`-vertex graph has an edge partition into at most `N/2` nontrivial paths and cycles. See CFS, `/corpus/src/1310.0632/1310.0632.tex:10-16`.
* **CFS minimum degree:** for every fixed `alpha>0`, graphs of minimum degree at least `alpha` times their order have `O_alpha(N)` cycle/edge partitions; see the same source at `:41-45`. This is a theorem for the actual graph, not for graphs of merely positive global density.
* The elementary greedy bound is
  \[
  T(k)\le k\bigl(1+\lceil\log_2 k\rceil\bigr)\quad(k\ge1). \tag{1}
  \]
  For completeness, while a `k`-vertex residual has `m>k` edges, deleting vertices of degree `<m/k` leaves a nonempty graph of minimum degree at least `m/k`. A longest path there supplies a cycle of length `>m/k`. If `t>0` cycles are deleted, all except the last take `m` to at most `(1-1/k)m` while leaving more than `k` edges. Since initially `m<=k(k-1)/2`, for `k>=4` we have `t-1<k ln((k-1)/2)`, and hence `t<k ln k<=k ceil(log_2 k)`. At most `k` remaining edges are singletons. The `k<=3` cases are immediate. A slightly looser version is Lean-proved in `GreedyUpper184.lean`.

No monotonicity of `tau` under edge deletion is assumed. Whenever an edge-deleted reservoir is decomposed below, its actual residual degrees are checked first.

## 2. A universal laminar quota theorem

Let `P_1,...,P_p` be ordered, pairwise edge-disjoint simple paths in a graph `G`. Let `L` be a finite laminar family of nonempty vertex sets, with nonnegative **integer** quotas `b(C)`. Include all singleton sets if individual endpoint limits are wanted. A token placed at a vertex increments the count of every set of `L` containing that vertex. Call a vertex **available** if every set containing it is still strictly below its quota.

Process each path in its given orientation as follows.

* Find its first available vertex `x`. If there is none, erase the path.
* Otherwise place a token at `x` immediately. Find the last available vertex `y` strictly after `x`, using the **updated** counts. If none exists, erase the path but retain the token at `x` as a dummy charge.
* If `y` exists, place a token at `y` and retain the subpath from `x` to `y`; erase the prefix and suffix.

Let `D` be the graph of erased edges, let `S` be the union of all finally saturated sets, and let `q<=p` paths survive. Then:

\[
 \begin{aligned}
 &\text{each quota is respected by all tokens and hence by retained endpoints},\\
 &|\delta_D(S)|\le 2p,\qquad E(D)\subseteq E(G[S])\cup\delta_D(S),\\
 &\sum_{C\in\mathcal M} b(C)\le 2p,                         \tag{2}
 \end{aligned}
\]

where `M` is the family of inclusion-maximal saturated sets. These sets are pairwise disjoint and their union is `S`. In particular, if every quota satisfies `b(C)>=R|C|` for an integer `R>=1`, then

\[
 R|S|\le2p,\qquad
 \tau(D)\le 2p+T\!\left(\left\lfloor {2p\over R}\right\rfloor\right). \tag{3}
\]

If `R>=1+ceil(log_2(2p))` and `p>0`, equations (1) and (3) give `tau(D)<=4p`.

Optionally, using the **general** CFS bound `T(k)<=C_CFS k L(k)`, where `L(k)=1+log_2 log_2(2k+2)`, the same argument gives `tau(D)<=2(1+C_CFS)p` whenever `R>=ceil(L(2p))`. Thus laminar quotas of density `O(log log p)` also have linear erasure cost. This extends the earlier singleton-quota log-log observation; the augmentation in Section 5 uses only the elementary logarithmic capacity, Lovász and CFS minimum degree.

**Proof.** Counts never decrease. Before `x` was selected, every earlier path vertex was unavailable, so it belongs to the final `S`. If `y` is selected, every vertex after `y` was unavailable after charging `x` and hence also belongs to `S`. Thus only the edges incident to the two selected boundary vertices can cross `S`. If no second vertex exists, every path vertex except possibly `x` is in `S`, giving at most two crossing edges. If no first vertex exists, the whole path lies in `S`. This proves the edge statements, including the case of zero quotas.

The maximal saturated sets are disjoint by laminarity. Each contains exactly its quota of tokens, including dummy tokens, so their quota sum is at most the total number of tokens, at most `2p`. The same statement bounds retained endpoint occurrences because these are a subset of the tokens. The density and partition bounds follow. All erased edges internal to `S` may be repacked **globally**, possibly mixing different input paths. ∎

The second charge really must be checked after the first. For the one-edge path `xy`, if `{x,y}` has quota 1, both vertices are individually available before the first charge, but selecting both simultaneously violates the shared quota. The sequential algorithm charges one, rejects the path, and leaves a valid saturated core.

### Path-specific eligibility and an exact excursion term

The quota theorem has a demand-sensitive extension. For each original path `P_i`, prescribe an arbitrary eligible vertex set `A_i`, and run the same sequential selector, declaring a vertex available for `P_i` only if it is both in `A_i` and below every quota containing it. Retained endpoints therefore lie in their own `A_i`; eligibility can differ from one path to another. Let

\[
 Z_i=\{uv\in E(P_i):u\notin A_i\ \text{or}\ v\notin A_i\},\quad
 Z=\bigcup_i Z_i,\quad D_Z=(V(G),E(D)\cap Z).
\]

For laminar quotas of density at least `R>=1`, the same saturated core `S` obeys

\[
 \boxed{R|S|\le 2p,\quad
 \tau(D)\le 2p+T\!\left(\left\lfloor\frac{2p}{R}\right\rfloor\right)
                  +\tau(D_Z).}                              \tag{3a}
\]

In particular, for `p>0` and `R>=1+ceil(log_2(2p))`,
`tau(D)<=4p+tau(D_Z)<=4p+|Z|`. More generally the log-log CFS capacity gives the corresponding `O(p)+tau(D_Z)` estimate. `D_Z` is the **actual erased** excursion graph; it is not replaced by `tau(Z)`, since edge deletion need not decrease `tau`.

**Proof.** An eligible vertex skipped before the first chosen endpoint, or after the last, was unavailable due to a saturated quota and hence lies in `S`. Ineligible vertices do not have this property, but every original path edge incident with one is in `Z_i`. Thus every erased edge outside `Z` has an endpoint in `S`, and at most two per original path cross from `S` to its complement. The same holds for a wholly erased path with a dummy first charge. The maximal saturated sets are disjoint and contribute at most `2p` tokens as before. Partition the crossing edges as singles, the `S`-internal part using `T(|S|)`, and the edge-disjoint actual graph `D_Z` optimally. ∎

### Universal monotonicity for an arbitrary family of paired cuts

The preceding lemma yields a completely general balancing reduction. Let `mathcal C` be **any** family of vertex subsets, not necessarily laminar, and let `x_i,y_i` be the original endpoints of `P_i`. Define the eligible set

\[
 A_i=\left\{v:\ \forall C\in\mathcal C,\quad
   \mathbf1_C(x_i)=\mathbf1_C(y_i)\Longrightarrow
   \mathbf1_C(v)=\mathbf1_C(x_i)\right\}.                    \tag{3b}
\]

Both original endpoints belong to `A_i`. For `p>0`, use singleton quotas `r>=1+ceil(log_2(2p))`; any additional laminar quotas must also have density at least `r`. Run the path-specific selector. For every `C in mathcal C`, each retained pair separated by `C` came from an original pair separated by `C`: when `x_i,y_i` lie on the same side, all of `A_i` is on that side too. Hence **all** paired cut demands are simultaneously nonincreasing, the endpoint load is at most `r`, and (3a) gives

\[
 \boxed{\tau(D)\le4p+\tau(D_Z)\le4p+|Z|.}                 \tag{3c}
\]

This has no overlap or hierarchy-depth factor: the cut family is used to define eligibility, not as a collection of aggregate token quotas. The CFS general bound likewise permits `r=ceil(L(2p))=O(log log p)` and `tau(D)=O(p)+tau(D_Z)`. Neither version has an unconditional linear-erasure conclusion, because the actual excursion graph `D_Z` may be hard. Taking no cuts gives `Z=empty` and recovers ordinary endpoint balancing; taking all singleton cuts forces `A_i={x_i,y_i}` and permits no genuine shortening. The tree construction below is a geometrically useful intermediate choice.

### Why laminarity avoids a level loss

For a general, not necessarily laminar family, let `D_ov` be the largest number of sets containing a single vertex. The same algorithm still has the edge statement, and

\[
 \sum_{C\text{ saturated}}b(C)\le 2pD_{\rm ov},\qquad
 R|S|\le2pD_{\rm ov}                                    \tag{4}
\]

when all quotas are at least `R|C|`. The overlap factor cannot be removed for this **particular saturated-core certificate**, even with `p<=n/2` and no erased edges. Let `Q` have `k=K+2` vertices, let `L_1,...,L_D` be disjoint sets of `Kk` vertices, and set `C_i=Q union L_i`. Give each `C_i` quota `(K+1)k=|C_i|`, each singleton in `Q` quota `K+1`, and every other singleton quota 1. List every edge of `K_Q` as a one-edge path. Every one is retained; every `Q` vertex receives `K+1` tokens; on the last token all `C_i` saturate. Consequently

\[
 |S|=(1+DK)k,\qquad 2p=(K+1)k,\qquad
 {|S|\over2p}={1+DK\over K+1}\longrightarrow D.
\]

The maximum set overlap is `D+1`. Here `D` is a parameter of the example, not the erased graph. This is **not** a lower bound on `tau`: in this example the erased graph is empty.

## 3. Two routing ingredients

### 3.1. An edge-safe, locally fault-tolerant crossbar

Let `A,B` be disjoint, `a=|A|>=8`, and suppose a bipartite graph `K` between them has degree at least `7|B|/8` at every `A` vertex and at least `7a/8` at every `B` vertex. Let a loopless demand **multigraph** on `A` have maximum degree at most `d`, and assume `|B|>=8d` when `d>0`. Demands with identical endpoints may be omitted as zero-edge connections.

Then all demand pairs can be joined in `K` by pairwise edge-disjoint two-edge paths `x-z-y`, with `z in B`, in such a way that every `z` is used by at most `floor(a/2)` selected edges. After these paths are deleted, the actual residual bipartite graph has minimum degrees at least

\[
 3|B|/4\quad\text{on }A,\qquad 3a/8\quad\text{on }B.       \tag{5}
\]

**Proof.** Route pairs greedily and write `T=floor(a/2)`. A hub is full if it has already been used by at least `T-1` selected edges; choose a nonfull hub so its degree after the two new edges is at most `T`. Total previously used crossbar edges are at most `ad`, because their `A` ends are charged to distinct demand occurrences. Since `T-1>=a/4`, at most `4d` hubs are full. At a current pair `x!=y`, at most `d-1` already used edges are incident to each of `x,y`. Their original common-neighbor set has size at least `3|B|/4>=6d`. At most `4d+2(d-1)` of those hubs are forbidden, so a hub remains. Its use cannot repeat a crossbar edge. The displayed residual degrees follow from deleting at most `d<=|B|/8` edges at each port and at most `a/2` at each hub. ∎

A hub or port **can occur on many different routes**. This is allowed because the proof controls the actual edges, not an asserted vertex-disjointness. Hub-load control is additionally needed for (5); endpoint load alone does not imply it.

### 3.2. Linear partitions of unbalanced dense bipartite blocks

For fixed `alpha,beta>0`, a simple bipartite graph with sides `A,B` and degrees at least `alpha|B|` on `A` and `beta|A|` on `B` has

\[
 \tau(K)\le C_{\alpha,\beta}(|A|+|B|).                     \tag{6}
\]

This standard CFS consequence is also proved in `BipartitePairingResearch.md`, Section 3. Briefly, take the smaller side of size `s` and randomly partition the larger side into blocks of size between `s` and `2s-1`. A given block fails to give every small-side vertex at least half its expected neighbors with probability at most `s exp(-alpha s/8)`. A good block has fixed positive minimum degree relative to its at-most-`3s` vertices, so CFS costs `O(s)` pieces. A bad block costs at most `2s^2` singletons; its expected contribution over all blocks is `O(|B|)`. Thus some partition of the larger side gives (6). This argument uses only the actual minimum-degree hypotheses.

We will also use the following elementary way of selecting sparse, degree-controlled interface supplies. In a bipartite graph of minimum relative degree at least `7/8` on both sides, with side sizes `a,b>=8`, any integer `q<=ab/32` permits a set of `q` edges whose degree is at most `floor(b/4)` at every first-side vertex and at most `floor(a/4)` at every second-side vertex. Greedily add an edge between two vertices below their caps. Before `q` selections, fewer than `a/4` first-side vertices and fewer than `b/4` second-side vertices can be full, since `floor(b/4)>=b/8` and similarly for `a`. An unfilled first-side vertex has at least `7b/8` neighbors, fewer than `b/4` of its incident edges already selected, and fewer than `b/4` second-side vertices full, leaving a choice. This is a selection of **real distinct edges**, not a fractional capacity.

## 4. A universal tree-of-reservoirs certificate

The next statement applies to any finite simple graph and any data satisfying its explicit hypotheses. It is an upper-bound/certificate theorem, **not** a claim that the data always exist.

Let `V(G)=W dot-union U`, let `T` be a rooted tree, and let the outside vertices be assigned to nodes: `W=dot-union_t W_t`. For each node choose disjoint port and hub sets `A_t,B_t` partitioning `U`; sets at different nodes are disjoint. Write `a_t=|A_t|`, `h_t=|B_t|`. Choose disjoint edge blocks:

* an attachment block `L_t` between `W_t,A_t`, with both relative minimum degrees at least `7/8` when `W_t` is nonempty;
* a crossbar block `K_t` between `A_t,B_t`, with both relative minimum degrees at least `7/8`;
* for each child `t` with parent `s`, an interface block `I_t` between `A_t,A_s` and a designated supply `F_t subset I_t`.

Each interface is designated either **dense**, meaning `I_t` has both relative minimum degrees at least `7/8` and `F_t` has degree at most one quarter of the opposite port-set size at either end, or **thin**, meaning it is arbitrary and its residual will be charged by singleton edges. Let `J` contain every edge not in `G[W]` or in these displayed blocks. `J` is not used by the router.

Partition `G[W]` into `c` cycles and `p_0` paths `P_i`. Give every `x in W` a singleton quota `r_x>=1`, and choose any laminar family containing these singletons. For a child `t` let `C_t` be the union of the `W_v` over its rooted subtree. Define its **path footprint**

\[
 \lambda_t=\bigl|\{i:V(P_i)\cap C_t\ne\varnothing,\quad
                   V(P_i)\setminus C_t\ne\varnothing\}\bigr|
 \le \min\{p_0,|\delta_{\cup_i P_i}(C_t)|\}.
\]

Whenever `lambda_t>|F_t|`, require a quota set `C_t` with

\[
 b(C_t)\le |F_t|.                                          \tag{7}
\]

If several tree edges give the same vertex set, one quota no larger than each relevant capacity suffices. If `lambda_t<=|F_t|`, **no** subtree quota is required, even when `|F_t|<p_0`: a retained subpath crossing the cut must come from one of these `lambda_t` original paths. This safely handles paths that live completely inside a poorly supplied subtree. The still smaller *actual* crossing-demand count can also be checked after the selector runs; (7) is a convenient a priori sufficient test, not a necessary condition.

For `p_0>0`, put

\[
 M_t=\min\left(2p_0,\sum_{x\in W_t} r_x\right),\qquad
 D_t=\max_{a\in A_t}\deg_{\cup_e F_e}(a).
\]

For each nonempty `W_t`, choose an integer `ell_t>=1`; for an empty group take `ell_t=0`. Require

\[
 \begin{gathered}
 r_x\le a_t/8,\qquad \ell_t\le |W_t|/4,\\
 \deg_{L_t}(x)\ge r_x+\left\lfloor{M_t-1\over\ell_t}\right\rfloor
       \quad(x\in W_t),                                    \tag{8}\\
 a_t\ge8,\qquad h_t\ge\max\{1,8(\ell_t+D_t)\}.
 \end{gathered}
\]

Apply the quota selector to the input paths. Let `p'` be the number retained, `S` its saturated core, and `D[S]` the **actual erased subgraph** induced by `S`. There is an absolute constant `C_*` such that

\[
 \boxed{\begin{aligned}
 \tau(G)\le{}&c+p'+2p_0+\tau(D[S])+\tau(J)\\
 &+C_*\left[N+\sum_t\bigl(h_t+(1+\deg_T t)a_t\bigr)
                 +\sum_{t\,\text{thin}} |I_t|\right],
 \qquad N=|W|.
 \end{aligned}}                                             \tag{9}
\]

For `p_0=0`, take `S` and the path family empty and skip (7)–(8)'s endpoint assignment; the residual-block part of the same argument applies whenever its local hypotheses hold.

If in addition every quota has density at least `R`, with

\[
 b(C)\ge R|C|,\qquad R\ge1+\lceil\log_2(2p_0)\rceil,
\]

then `tau(D[S])<=2p_0` by (1)–(3). In particular, for a Lovász input `c+p_0<=N/2`, the first line of (9) is at most `(5/2)N+tau(J)`. Alternatively, the general CFS bound permits `R=ceil(L(2p_0))=O(log log(p_0+2))` and gives the same linear conclusion with a larger absolute constant.

### Proof of the certificate

The quota theorem gives the retained paths and the erased-core estimate. Denote the home node of `x in W_t` by `t`. Every retained path whose endpoints lie on opposite sides of `C_t` is a subpath of a distinct original path that meets both sides. Consequently its interface traffic is at most `lambda_t`. If `lambda_t>|F_t|`, (7) also bounds the traffic by the number of retained endpoint occurrences inside `C_t`, at most `b(C_t)<=|F_t|`. Thus every interface has enough supply. Assign a **different physical edge of `F_t`** to each crossing pair. A connector's sequence of home nodes is the unique simple tree path; the interface sets of distinct tree edges are disjoint.

Next assign an attachment port to every retained endpoint, one occurrence at a time. At `x`, at most `r_x-1` incident attachment edges were used earlier. At most `floor((M_t-1)/ell_t)` ports have already received `ell_t` attachments. Inequality (8) therefore gives an unused attachment edge and a nonfull port. Every port receives at most `ell_t` such edges.

At a tree node, every path passing through it has two port occurrences: attachments at its ends, or its allocated interface edges. Pair these occurrences according to the original paths. Identical ports need no internal edge. Every port occurs at most `d_t=ell_t+D_t` times, because all interface edges are actual distinct edges from the designated supplies. Apply the crossbar lemma of Section 3.1 independently at every node. The selected two-edge links are globally edge-disjoint, even though hubs and ports may be shared as vertices.

Concatenate the two attachments, the allocated interface edges, and the local links. Each connector is a simple path: it visits each tree node at most once and the node vertex sets are disjoint. Its internal vertices all lie in `U`. Every retained outside path lies in `W`, so its union with its connector is **one simple cycle**. The cycles are pairwise edge-disjoint, including at shared hubs.

Now inspect the unused blocks, rather than charging every routing deletion separately. At every `W_t` vertex at most `r_x<=a_t/8` attachment edges were used, and at every port at most `ell_t<=|W_t|/4`; a `7/8`-dense attachment block therefore retains relative degrees at least `3/4` and `5/8`. The crossbar lemma gives (5). At a dense interface, all used edges came from `F_t`, whose degree is at most one quarter of the opposite side; its residual relative minimum degrees are at least `5/8`. Apply (6) to each such **actual residual block**. Thin interface residue is made singleton. Summing block support costs charges each port set at most once per incident tree edge and each hub set once, giving the second line of (9). The old cycles, new cycles, erased core, crossing singletons, `J`, and all residual blocks have disjoint edge sets and exhaust `E(G)`. ∎

### A paired-demand-preserving reservoir certificate

There is a second use of the same physical tree reservoir that does **not** impose aggregate subtree quotas. Retain the block and endpoint-attachment hypotheses of Section 4, with every singleton quota equal to `r>=1+ceil(log_2(2p_0))` and `p_0>0`. Fix a set `E_*` of tree edges that contains every interface with `|F_t|<p_0`. For each tree edge `e`, let `q_e^0` be the number of **original endpoint pairs** separated by it, and assume

\[
 q_e^0\le |F_e|\qquad(e\in E_*).                            \tag{9a}
\]

For each input path `P_i` with original endpoint home nodes `s_i,t_i`, define `K_i` as the intersection of the components of `T-e` containing **both** `s_i,t_i`, over those `e in E_*` for which the two nodes are on the same side. If there is no such `e`, take `K_i=V(T)`. Each `K_i` is a nonempty connected subtree containing the entire `s_i`–`t_i` tree path. Set `A_i=union_{v in K_i} W_v` and apply the path-specific eligibility selector above. These sets are precisely (3b) for the cuts induced by `E_*`.

For every `e in E_*`, a retained pair can cross `e` only if its original pair did: if the original pair was on one side, all of `K_i` was restricted to that side. For `e` outside `E_*`, at most `p_0<=|F_e|` pairs cross. Hence each interface can again be assigned distinct physical supply edges and the proof of (9) applies, with no aggregate subtree quotas. If `Z` and the actual erased `D_Z` are defined from these `A_i`, it gives

\[
 \boxed{\begin{aligned}
 \tau(G)\le{}&c+p'+4p_0+\tau(D_Z)+\tau(J)\\
 &+C_*\left[N+\sum_t\bigl(h_t+(1+\deg_Tt)a_t\bigr)
                 +\sum_{t\,\mathrm{thin}} |I_t|\right].
 \end{aligned}}                                           \tag{9b}
\]

An a priori sufficient replacement is `tau(D_Z)<=|Z|`. In particular, if `|Z|=O(p_0)`, the displayed support sum and `tau(J)` are `O(N)`, and `c+p_0<=N/2`, then `tau(G)=O(N)`. We may choose `E_*=E(T)` to make **every** tree-cut demand nonincreasing; then `Z=empty` whenever each original path stays within the union of the home groups on the tree path between its endpoint groups. Alternatively, omitting well-supplied interfaces enlarges the eligible sets and can reduce the excursion cost. This is an explicit structural certificate, not a theorem that arbitrary graphs possess one.

The pendant obstruction below illustrates the difference between this criterion and aggregate quotas. There every original pair lies inside `C`, each path makes just one two-edge visit to a private vertex outside `C`, and the interface has capacity one. Aggregate quota one forces almost everything to be erased, even with an optimal selector. With eligibility `A_i=C`, paired demand stays zero and `|Z|=2p`, so (3a) gives `O(p)` erasure cost with logarithmic singleton load. This is a real repair of that example, not a resolution of general excursions.

### A sparse-edge alternative when path interiors meet the reservoir

The preceding one-cycle conclusion uses `P_i subset W`. If instead the original paths and a reserve graph `R` are only **edge-disjoint**, and there are pairwise edge-disjoint simple reserve connectors `Q_i` joining their endpoints, their vertices may intersect. Each even graph `P_i union Q_i` has a simple-cycle partition with at most `|E(Q_i)|` cycles: every cycle must use a `Q_i` edge, since `P_i` alone is a path. The remaining reserve edges are singletons. Thus all `P_i` plus `R` cost at most `|E(R)|` pieces. This is useful for a genuinely `O(N)`-edge reserve, but does not give one cycle per path, and is too expensive for the dense helper construction below.

## 5. A robust extension of an arbitrary graph with a deep, weakly expanding reservoir

### Theorem

There is an absolute `C` such that the following holds for every sufficiently large `N` and every simple `N`-vertex graph `H`. One can add a set `U` of `Theta(N/log N)` vertices and specified edges touching `U`, without changing any edge of `H`, so that the resulting graph and every graph obtained by the blockwise faults described below satisfy

\[
 \boxed{\tau(G)\le C N.}                                    \tag{10}
\]

The construction is uniform in `H`. All its constants are deliberately loose.

### Construction

Put

\[
 r=1+\lceil\log_2 N\rceil,
 \quad m=2^{\lceil\log_2(r^3)\rceil},
 \quad L=2^{\lfloor\log_2(N/m)\rfloor}.
\]

For large `N`, `m>=8`, `L>=2`, and `r^3<=m<2r^3`. Partition the `N` outside vertices into `L` groups of sizes `floor(N/L)` and `ceil(N/L)`, hence between `m` and `2m`. Arrange them at the leaves of a complete binary tree so that the outside sizes of the two root subtrees differ by at most one. For each node `t`, write `s_t` for the number of outside vertices in its subtree, and add disjoint sets

\[
 |A_t|=a_t=\left\lceil32\sqrt{r s_t}\right\rceil,
 \qquad |B_t|=12a_t+1.                                     \tag{11}
\]

Include every attachment edge `W_t x A_t` at a leaf and every crossbar edge `A_t x B_t`. For every non-top tree interface, include all edges between the two port sets. At each of the two root interfaces include instead a **thin** set of `2 floor(N/2)` edges, with maximum degree at most one quarter of the opposite port-set size. Such a set exists by the selection lemma in Section 3.2: the smaller of the two port sets has square at least `1024 r s_t`, and `s_t>=floor(N/2)`. No other helper edges are added.

The allowed faults can arbitrarily change the outside graph `H`. On each originally complete attachment, crossbar, or non-top interface block, edges may be deleted provided each vertex loses at most one eighth of the opposite side. On each thin top interface, up to `floor(N/2)` edges in total may be deleted. There are no other helper edges. These conditions are per block, even at a vertex incident to several blocks.

### Proof

Let `H'` be the actual outside graph after faults and apply Lovász to `H'`, obtaining `c+p_0<=N/2`. Use singleton quota `r`. For each non-root node `t`, define the desired interface capacity

\[
 q_t=\min\{r s_t,\lfloor N/2\rfloor\}.                   \tag{12}
\]

At a non-top interface, its faulted block has relative minimum degrees at least `7/8`, and `q_t<=a_t a_parent/1024`; Section 3.2 supplies `q_t` real edges with quarter-degree bounds. At a top interface, the original `2 floor(N/2)` thin edges have lost at most `floor(N/2)`, leaving at least `q_t` edges with the same degree bounds. Designate these remaining edges as its supply.

For every `t` with `lambda_t>|F_t|`, impose the quota `r s_t` on its outside subtree. Indeed, since `lambda_t<=p_0`, its supply size is `<p_0` and (12) must equal `r s_t`; these quotas, together with the singleton quotas, are laminar and have density at least `r`. All other interfaces are safe by the path-footprint test. The universal selector therefore erases edges at a cost of at most `4p_0` pieces.

For a leaf with `w=|W_t|`, set

\[
 \ell_t=\left\lceil{2rw\over a_t}\right\rceil;
 \qquad \ell_t=0\text{ at internal nodes}.                 \tag{13}
\]

Since `w>=m>=r`, `a_t>=32r`; since `w>=8`, (13) gives `ell_t<=w/4`. Also `ell_t>=2rw/a_t`, so the right side of (8) is at most `r+a_t/2<7a_t/8`, as required even after the allowed attachment faults. Furthermore `a_t^2>=1024rw`, hence `ell_t<=a_t/512+1<=a_t/2`.

At a fixed level, sibling subtree sizes differ by at most a factor two. Thus a parent's port size is at most twice a child's, while a child's port size is no larger than its parent's. The total maximum supply degree at a port is therefore

\[
 D_t\le{a_{parent}+a_{child1}+a_{child2}\over4}\le a_t,
\]

with absent terms omitted. Consequently `ell_t+D_t<=3a_t/2`, and `|B_t|=12a_t+1>=8(ell_t+D_t)`. All hypotheses of Section 4 hold, including for the actual faulted blocks. The binary tree has maximum degree three, the two thin interface blocks have at most `2N` edges in total, and `J` is empty. Equation (9) gives `tau(G)=O(N+|U|)`.

It remains to bound `U`. At level `j` above the leaves there are `L/2^j` nodes, each has `s_t<=2m 2^j`, and `a_t<=32 sqrt(2rm) 2^{j/2}+1`. Hence

\[
 |U|=\sum_t(13a_t+1)
 \le2200 N\sqrt{r/m}=O(N/r).                              \tag{14}
\]

Conversely the leaves alone give `|U|=Omega(N sqrt(r/m))`, and `m<2r^3`, so `|U|=Theta(N/r)=o(N)`. This proves (10). ∎

### Depth–helper tradeoff and its model-specific lower bound

The same proof works for **any** power of two `m` with `max{8,r}<=m<=N/2`; the `r^3` choice above is only one useful point. In general its exact support estimate is `|U|=Theta(N sqrt(r/m))`, and the tree height is `floor(log_2(N/m))`. For each fixed `0<alpha<1/2`, choosing `m` as the least power of two at least `r N^(2 alpha)` gives

\[
 |U|=\Theta(N^{1-\alpha}),\qquad
 \operatorname{height}(T)=(1-2\alpha)\log_2 N-O(\log\log N).
\]

Choosing a power of two in `(N/4,N/2]` instead gives a one-level tree and `|U|=Theta(sqrt(N log N))`. These variants retain the same blockwise-fault conclusion. For polynomially smaller helper sets the earlier generic cheap-vertex-cover estimate may also become applicable; the `m=Theta(r^3)` point was chosen to demonstrate why the present residual-block accounting can matter.

There is a square-root bottleneck **only for this particular interface model**: if an interface between two disjoint port sets must physically carry `p=Theta(N)` pairs via distinct direct edges, then `|A_s||A_t|>=p` and `|U|>=|A_s|+|A_t|>=2 sqrt(p)`. This is not a lower bound for arbitrary augmentations or the original conjecture; the earlier `O(log log N)` universal-helper construction uses a different topology.

The proof allows `Theta(N(log N)^2)` helper-edge deletions: for example, delete a balanced constant fraction, say approximately `1/16`, of each complete crossbar while obeying the one-eighth per-vertex fault bound. The original crossbars alone have `Theta(rN)` edges **at each tree level**, and there are `Theta(log N)` levels. The route uses at most `O(N log N)` helper edges, so making the remaining helper edges singletons would cost `Theta(N(log N)^2)`. The proof instead maintains relative minimum degree and charges the **node and interface supports**, whose total is `O(N+|U|)`.

### Scope and comparison

* For `H=Q_d`, `N=2^d`, take the leaf groups to be coordinate subcubes. The top outside cut contains `N/2` cube edges, and one top thin interface contributes at most `N`; choosing the smaller full child subtree gives `h(G)<=3`. The augmented graphs are connected but are far outside the high-expansion hypothesis of `LinkedReservoir184Research.md`.
* The earlier generic hereditary vertex-cover estimate uses
  `F(u)=[log_2(2u)]^5[ln(2log_2(2u))]^6`. For this construction `u=Theta(N/r)` and `r=Theta(log N)`, so `uF(u)=Theta(N r^4 (ln r)^6)`, not `O(N)`. The new argument uses the special robust block structure instead of asserting that an arbitrary residue touching `U` is cheap.
* In the cube example, two outside vertices in different leaf groups at cube distance at least 3 have no common neighbor at all: their helper neighborhoods are in disjoint port sets and their cube neighborhoods are disjoint. Thus a global common-neighbor router cannot simply be substituted. The cube itself is already known to have a linear partition; it is a test of the accounting, not a new hard instance.
* Deleting the helpers does not give a partition of `H`: cycles through `U` become paths. For example, deleting the common vertex from Walecki's `p` Hamilton cycles of `K_(2p+1)` leaves `p` Hamilton paths partitioning `K_(2p)`; listing those path edges separately costs `p(2p-1)` pieces. The remaining clique does have a different linear partition, so this is a failure of naive restriction, not a counterexample.

## 6. Explicit barriers to a universal conclusion

### Aggregate subtree tokens can be much larger than actual cut demand

For any child subtree `C_t`, the router only needs the number `q_t` of endpoint **pairs separated** by its cut. Quotas bound the stronger quantity, the total number of endpoint occurrences in `C_t`. This can be very wasteful: if every path is entirely inside `C_t`, then `q_t=0` even if there are many endpoint occurrences.

The possible erasure is not merely a bookkeeping concern. Let `H` be any `m`-vertex graph. Lovász and splitting each cycle into a path plus one edge give an edge partition of `H` into `p<=m` paths. Add isolated outside vertices until `p<=n/2`; `n<=2m`. Take the one nonsingleton quota set `C=V(H)` with quota 1, and give every singleton quota 1. After the first token `C` is saturated, so the first path and every subsequent path are entirely erased. Thus `D=H` **exactly**, while every original path has both endpoints in `C` and has zero separated demand across its cut. A uniform linear erasure bound for arbitrary positive laminar quotas is consequently equivalent to Erdős 184. Here the improved footprint test sees `lambda=0` and correctly omits this unnecessary quota.

The footprint shortcut, however, does not by itself remove the obstacle. Assume `p>=2`, orient each `P_i` from an endpoint `v_i`, and introduce private vertices `a_i,z_i`. Let

\[
 C=V(H)\cup\{a_i:1\le i\le p\},\qquad
 P'_i=(a_i,z_i,v_i,\ldots)
\]

where the tail after `v_i` is `P_i`. These are still simple edge-disjoint paths on `n=m+2p<=3m` vertices and `p<=n/2`. Each original pair has **both endpoints in `C`**, so its true cut demand is zero, but every path visits its private `z_i` outside `C`. Hence `lambda=p>1`: for an interface of capacity `|F|=1`, the footprint criterion (7) really does impose the quota `b(C)=1`. Give every singleton quota 1 as well.

The displayed greedy selector retains only the first edge `a_1 z_1` and erases all other augmented paths. Thus `D` is exactly `H` plus `2p-1` pendant edges, all bridges, and `tau(D)=tau(H)+2p-1`. More strongly, **any** choice of retained subpaths respecting the aggregate quota retains at most one path: each nontrivial subpath has at least one endpoint in `C`, since its original path contains only one outside vertex. The edges of `H` not in `D` are therefore contained in one simple original path and number at most `m-1`. The added pendant edges cannot lie on any cycle, so restricting a partition of `D` to its `H` edges is legitimate and

\[
 \tau(H)\le\tau(D)+m-1.                                 \tag{15}
\]

Consequently, even the assertion that **some** quota-respecting trimming has `tau(D)=O(n)` for these restricted inputs is equivalent to Erdős 184. The forward implication uses (15), `n<=3m`, and the fact that the omitted case `p<=1` is already trivial; the reverse applies the conjecture to the actual erased graph. This is not a lower bound on `tau(H)` or an impossibility result for a method that uses *paired* cut demand instead of the aggregate endpoint quota. It shows precisely why the present certificate does not yet become universal.

### Quadratic excursions need not be expensive after repacking

A linear bound on `|Z|`, or even on `|E(D_Z)|`, is **not** automatic for paired-demand-preserving reselection. Let `p` be large, let `B` have `2p` vertices, and partition `K_B` into `p` edge-disjoint Hamilton paths `H_i` by deleting a vertex from Walecki's Hamilton decomposition of `K_{2p+1}`. Their `2p` endpoints are all distinct. Add one common vertex `v` and private vertices `u_1,...,u_p`; join `v` to the first end of each `H_i` and the last end of `H_i` to `u_i`. The resulting `p` paths

\[
 P_i=v\,H_i\,u_i
\]

are simple and edge-disjoint on `n=3p+1` vertices, with `p<=n/2`. Put `C={v,u_1,...,u_p}`, set every eligible set `A_i=C`, and use singleton capacity `r=1+ceil(log_2(2p))`. Every original pair is internal to `C`, but all internal vertices are in `B`. In the stated order the first `r` paths survive and saturate `v`; every later path is wholly erased because `u_i` is then its only available eligible vertex. Every edge of every `P_i` lies in `Z`, and

\[
 |E(D_Z)|=(p-r)(2p+1)=\Theta(n^2).
\]

Nevertheless `tau(D_Z)=O(n)`: its subgraph on `B` is `K_{2p}` minus `r` Hamilton paths, and has minimum degree at least `2p-1-2r`, so the CFS minimum-degree theorem applies for large `p`. The `2(p-r)` remaining attachment edges can be singleton pieces. This shows both why paying each excursion edge loses and why using `tau(Z)` without checking the actual erased subgraph would be unjustified. It is not a counterexample to Erdős 184. A universal proof would need a way to certify or globally repack `D_Z` for arbitrary paths and hierarchies.

The crude bound `|Z|=O(p)` also fails badly for natural long paths even when no edge is ultimately erased. For example, use the `p=N/2` Walecki Hamilton paths of `K_N` and partition `W` into at least four leaf groups of maximum size `o(N)`. With `E_*=E(T)`, the eligible nodes lie on the endpoint-to-endpoint tree path, so at most two leaf groups are eligible. Each Hamilton path has `N-o(N)` vertices outside them, giving `|Z|=Omega(N^2)`. All endpoints of these particular paths are distinct, however, so the selector may retain them in full and `D_Z` is empty. The example shows an a priori accounting failure, not a decomposition lower bound.

### Independent cut capacities can reuse the same physical edge

Consider the reservoir tree with physical edges `ac, ab, bb1, bb2`. Its four distinct terminals are paired as `a--b1` and `c--b2`. Use a laminar three-part hierarchy with root part `{b,b1,b2}` and leaf parts `{a}` and `{c}`. The two leaf cuts have supply sizes 2 and 1, respectively, and each separates exactly one demand. Nevertheless both unique terminal paths use the edge `ab`; they cannot be routed edge-disjointly. The edge `ac` is counted in **both** leaf cuts, and the omitted root-part cut has capacity 1 for two demands. Section 4 avoids this error by requiring distinct actual interface sets `F_t` between adjacent port groups and assigning each edge at most once. Endpoint load 1 or a set of separate cut inequalities is not an edge-disjoint linkage theorem.

Even *all* cut inequalities do not by themselves give integral edge-disjoint routing. On `C_4=0-1-2-3-0`, demand the opposite pairs `0--2` and `1--3`. Sending half of each demand along each of its two arcs uses every edge with total fractional load one, so every cut has capacity at least its separated demand. Nevertheless any two integral paths share an edge. This is the `k=1` case of the high-connectivity blowup in `LinkedReservoir184Research.md`, Section 4. Thus the arbitrary-cut monotonicity theorem above does not turn fractional feasibility, or endpoint load one, into integral linkage; the tree certificate supplies actual disjoint interface edges and switch routings.

### Cubes and Hamming products obstruct universal crossbars

In `Q_d` two distinct vertices have at most two common neighbors. An active `7/8`-dense crossbar in Section 4 has at least two ports and at least eight hubs, so two ports would have at least six common hubs. Therefore an unaugmented hypercube cannot contain such an active crossbar. This is not a counterexample to Erdős 184; it shows that the certificate cannot be asserted for every graph.

More generally, in `H(d,k)=K_k^{square d}`, two vertices at Hamming distance 1, 2, or at least 3 have respectively `k-2`, 2, or 0 common neighbors. If a `7/8`-dense crossbar has at least eight ports and at least four hubs, every pair of ports has at least three common neighbors. The ports are pairwise adjacent, hence lie on one coordinate line; every hub, adjacent to more than one port, lies on that same line. Thus its total number of vertices is at most `k`. Even when `k` is large, local crossbars alone do not supply a universal tree or bound the erased core.

Finally, path interiors cannot be silently allowed inside the dense reservoir in the one-cycle proof. For `P=x-a-y` and `Q=x-b-a-c-y`, with all six edges distinct, their union is two triangles sharing `a`, not one simple cycle. Section 4 avoids this by taking `P subset W`; the sparse-edge alternative in Section 4 explicitly pays for intersections.

## 7. Reproducibility and integrity

Run

```text
python3 Submission/UniversalReservoir184Verify.py
```

The script uses NetworkX and the existing local Walecki/cube constructors. Its present checks include:

* 4,671 exhaustive small laminar-selector instances, 7,000 random instances, and 6,000 additional random path-specific-eligibility instances; the latter include 5,936 cases with erased excursion edges;
* 5,000 randomized tests with genuinely overlapping, nonlaminar cut families, plus all 64 choices of critical tree cuts for each of clique, 5-cube, Hamming, hierarchical, and star path families, checking that no selected pair creates demand across any specified cut;
* 12 overlapping-quota constructions, five pendant-path quota obstructions and their paired-demand repairs, the shared-bridge, all-cuts-feasible `C_4`, and path-intersection obstructions, exact Hamming codegrees for 38,557 vertex pairs, and `Q_2,...,Q_8` codegrees;
* the quadratic erased-excursion construction for `p=16,32,64,128`: at `p=128`, the actual erased graph has 30,583 edges and the verifier constructs a partition into 888 pieces;
* 40 locally faulted multigraph-demand crossbars (all reuse a hub), 81 independent greedy interface-selection instances, exact integer helper-size checks up to dimension 4,096, and 25 uneven-leaf variable-`m` checks;
* ten actual simple-cycle/singleton **edge partitions** using the tree router, including a complete graph whose every demand crosses both top interfaces, a narrow-interface footprint instance, a paired-demand-preserving instance with real interface crossings and erased excursions, a 5-cube, a Hamming graph, a hierarchical clique/cube product, a low-quota case, and a star with rejected paths/dummy charges. One cube run deletes 3,353 helper edges within the stipulated local fault limits. The checker verifies all edge sets, endpoint and hub caps, and the minimum degrees of every residual dense block.

The finite block partitions in this script use a DFS-based cycle extractor, not the CFS theorem. They check the constructed output exactly, but neither they nor the finite examples prove any all-orders assertion. In particular, no optimizer failure or sampled example is used as a superlinear lower bound.

Initial and final SHA-256 of `Submission/Spec.lean`:
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
