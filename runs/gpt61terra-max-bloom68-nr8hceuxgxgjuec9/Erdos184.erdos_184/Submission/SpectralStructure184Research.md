# Spectral communities, rank-paid templates, and Hamming bridge certificates

## Status

**The universal Erdős–Gallai cycle/edge partition conjecture is not proved or
disproved here.** In particular, there is no proof of either assertion in
`Submission/Spec.lean`, which is unchanged. All graphs are finite and simple;
`tau(G)` denotes the minimum number of **edge-disjoint simple cycles and
singleton edges** partitioning `E(G)`.

The following are non-circular mathematical results, but the main spectral,
probabilistic, and graph arguments are paper proofs, not Lean proofs.

1. A **multi-community bridge lemma** gives an actual partition bound in terms
   of the number of source paths and their *clipped incidences* with their
   assigned communities. It does not charge the sum of the community
   supports. A single global hereditary sparse reservoir pays for the unused
   edges. Community vertex sets may overlap arbitrarily; the routing layers
   must be edge-disjoint. A Cauchy–Schwarz corollary pays for the incidences
   using the original inverse-strength/rank budget.
2. For any fixed `A>2`, a correlated template sampling with edge marginal
   `q=Delta^(-delta)`, for a suitable fixed `delta>0`, supplies such a
   certificate for `K_t` Cartesian-power `k` when `t>=k^A` and `k` is
   sufficiently large; bounded `k` is handled directly. The proof uses a
   **small-time heat-kernel profile**, not a strong global spectral gap. In
   particular it applies to the `t=k^16` Hamming obstruction to static
   linear-support decompositions. The linear decomposability of all
   Hamming graphs was already known by product-factor constructions; the
   new point is the sparse-reservoir/bridge certificate in this range.
   The sampling here is *not independent across the edges of the product*:
   the same independently sampled alphabet template is copied to its
   coordinate lines. It has the specified marginal on each product edge.
3. Any matching lift of a locally sparse graph is locally sparse with the
   **same parameters**, regardless of the number of sheets. This supplies
   a hereditary sparse template reservoir for arbitrary graph covers. Lifted
   paths need not close individually: a base cycle can lift to one cycle
   that threads many lifted source paths.
4. A **rank-paid template clearing theorem** lifts specified long-cycle
   partitions of explicit base graphs through arbitrary covers, even when
   the actual template supports overlap superlinearly. A mixed corollary
   pays template cycles and spectral-bridge incidences from the *same*
   original-strength budget. It gives an actual non-circular certificate
   for the `t` comparable to `k` Hamming obstruction, including the
   even-alphabet case with one globally sparse hypercube remainder.
5. Dyadic clique overlays, Hamming products, two-hub systems, and the
   projective-plane covers of `OverlapDense184Research.md` satisfy the
   appropriate exact rank identities, but they expose different missing
   conditions. In particular, inverse-strength mass is **not** itself a
   clearing algorithm: fixed-original-weight heavy cycles can leave a dense
   residual with no further heavy cycle. Even a good heat tail plus strong
   global eigenvalue bounds does not force enough edge-disjoint routing
   capacity.

The remaining universal issue is to **construct**, from an arbitrary input
and without presupposing a cheap cycle partition, either the displayed mixed
certificate or another equally strong one: a cheap raw reservoir, compatible
rank-paid template pieces and/or edge-disjoint local mixing layers, and a
balanced source-path assignment satisfying the heat and congestion budgets.
No such universal structural theorem is claimed. Some prescribed load-one
demand families cannot be routed even if the entire graph is available;
several natural static, per-level, or all-heavy replacements are actually
false.

`SpectralStructure184Research.lean` kernel-checks finite matching-lift and
rank-amortization arithmetic, not the bridge, cover, or product graph proofs.
`SpectralStructure184ResearchVerify.py` supplies independent finite and
log-domain checks, not proofs of the asymptotic statements.

## 1. Inputs and original-strength accounting

We use these established inputs, none of which is the conjecture.

* Lovász's theorem partitions an `n`-vertex graph into at most `n/2` paths
  and cycles; see CFS, *Cycle packing*, arXiv:1310.0632, lines 10–16.
* For fixed `0<epsilon<1`, `gamma>=1`, a graph with
  `e(U)<=gamma |U|^(2-epsilon)` for every vertex set `U` has a cycle/edge
  partition of at most `B_(epsilon,gamma)|V|` pieces. This also holds for
  each of its edge subgraphs, because the **density hypothesis**, not `tau`
  itself, is hereditary; CFS, lines 212–234.
* CFS gives `O(n log log(n+3))` pieces for arbitrary simple graphs. The
  one-pass saturated-core argument in `EndpointRebalancing184Research.md`,
  Sections 2–3, uses this bound to reselect at most one subpath of each of
  `p` edge-disjoint source paths, with maximum endpoint load
  `O(log log(p+3))`, at an additional `O(p)` **cycle/singleton** cost. Paths
  may disappear and erased edges of different paths may be repacked together.
* The `q=d^(-delta)` sampling/alteration theorem, with its connected-subset
  union bound and simultaneous probability, is in
  `DegreeSample184Research.md`, Section 1. Its precise use is restated in
  Section 4 below.
* The independent simple-path-union splitting lemma used below is proved in
  `SpectralBridge184Research.md`, Section 2.4. Its actual simple-cycle
  partition is also kernel-checked in `SpectralBridge184Research.lean`.

For an original edge `e`, let `kappa_G(e)` be its original **strength**:
its largest witnessing edge-connectivity among subgraphs containing it. Set

\[
 \Phi_G(F)=\sum_{e\in E(F)}\frac1{\kappa_G(e)},\qquad
 \Phi(G)=\Phi_G(G).                                             \tag{1.1}
\]

Strengths are always those in the **original** `G`, even after any proposed
edge deletions. If `c(G)` includes isolated vertices, then

\[
 \Phi(G)\le n-c(G).                                             \tag{1.2}
\]

For completeness, recursively split each current connected induced graph
along a minimum cut. If the cut has size `lambda`, the current graph itself
witnesses strength at least `lambda` for every cut edge, so the cut has
inverse-strength mass at most one. Every edge is charged once, and there
are at most `n-c(G)` nonempty splits. This also proves the stronger dyadic
strong-component rank budget in `StrengthEntropySwitchResearch.md`; see
`StrengthGlobal184Research.md` for its sharp local degree and forest
refinements.

If the edges are assigned once to arbitrary, possibly highly overlapping
communities `F_a`, define the **actual original-strength incidence**

\[
 w_a(v)=\frac12\sum_{\substack{e\in E(F_a)\\v\in e}}
                  \frac1{\kappa_G(e)}.
\]

Then the exact identity is

\[
 \sum_a\sum_{v\in V(F_a)}w_a(v)=\Phi(G)\le n-c(G).              \tag{1.3}
\]

If all edges of a `d_a`-regular `F_a` have original strength `K_a`, its
contribution is `|V(F_a)| d_a/(2K_a)`. Thus `(1.3)` can be linear even when
`sum_a |V(F_a)|` is superlinear. However, **there is no assertion that
`tau(F_a)` is bounded by its own mass**. For example, assign each edge of
`K_n` to the star centered at its larger endpoint. Each star is a forest
and therefore locally sparse, and the total mass is `n/2`; independently
partitioning the stars still costs `binom(n,2)` singletons. Even the union
of individually locally sparse pieces need not be locally sparse. The
required cycles must be allowed to mix edge owners.

## 2. A multi-community heat-kernel closing theorem

### 2.1. Precise structural certificate

Let `R subset G` be a raw reservoir, and suppose for some **fixed**
`epsilon,gamma,B_0` there is `D subset E(R)` with `|D|<=B_0 n` such that
`R-D` is `(epsilon,gamma)`-locally sparse. Hence, for every actual
`J subset R`, CFS gives

\[
 \tau(J)\le B_R n,\qquad B_R=B_{\epsilon,\gamma}+B_0.            \tag{2.1}
\]

The raw `R`, including `D`, remains available for routing. Equation (2.1)
is obtained by partitioning `J-D` and making only `J intersect D` singletons;
it is **not** an application of monotonicity of `tau`.

Suppose the actual source graph `G-R` is already edge-partitioned into
`c_0` cycles/singletons and a family of nontrivial simple paths. Assign each
path to one index `a`. For each nonempty group `a`, let

* `V_a` be its community, of size `v_a>=2`, containing both endpoints of
  every assigned path;
* `p_a` be its initial number of paths, and `r_a>=1` bound the number of
  assigned path endpoints at every vertex;
* `T_a>=ceil(log_2(p_a+1))` be the number of its layers;
* `R_(a,j) subset R`, `0<=j<T_a`, be graphs on `V_a`, with **all** layers
  for different `(a,j)` pairwise edge-disjoint;
* `P_(a,j)` be symmetric stochastic matrices on `V_a`, with off-diagonal
  transitions only along edges of `R_(a,j)`. Holding probabilities are
  allowed. For a positive `K_a`, every off-diagonal entry is at most
  `1/K_a`.

The paths may leave their assigned community internally, and distinct
communities may overlap in vertices. Suppose that for an integer `L_a>=1`
and nonnegative, layer-uniform envelopes `h_(a,s)`, `0<=s<=L_a`,

\[
 \frac{3}{4v_a}\le P_{a,j}^{L_a}(x,y)\le\frac{5}{4v_a},\quad
 P_{a,j}^s(x,y)\le h_{a,s},\quad K_a\ge640r_aL_a^2,              \tag{2.2}
\]

for all appropriate `j,x,y,s`. Symmetry makes the uniform distribution
stationary. The first inequality consequently holds at **every** time
at least `L_a`.

Write

\[
 \begin{aligned}
 M_a&=\sum_{P_i\text{ assigned to }a}|V(P_i)\cap V_a|,\\
 Z_a&=\sum_{s=s_a}^{L_a}\sqrt{h_{a,s}},\qquad
 0\le s_a\le L_a+1,\\
 p&=\sum_a p_a,\qquad C_{\rm dyad}=2+\sqrt2.
 \end{aligned}                                                   \tag{2.3}
\]

An empty sum is zero. `M_a` is a path/community **incidence**; the same
source path is assigned only once, so overlapping communities do not
multiply its cost.

**Theorem 2.1 — weighted community bridges.** Under these hypotheses,

\[
 \boxed{\displaystyle
 \tau(G)\le B_Rn+c_0+\frac{40}{3}
 \left[2\sum_a s_a p_a+
 C_{\rm dyad}\sum_a\sqrt{p_aM_a}\,Z_a\right].}                 \tag{2.4}
\]

All pieces in (2.4) are actual edge-disjoint simple cycles or singletons.
The matrices, communities, and source partition may be selected after `R`
is exposed; the theorem requires no probabilistic independence between
source paths and reservoir layers. It is a **sufficient certificate**, not
an assertion that arbitrary graphs have one.

### 2.2. Proof of the bridge and collision estimates

Process the groups in any order. In one group, with `p_j` unresolved paths,
use its previously untouched layer `j`. For a path with endpoints `x,y`,
independently choose a `2L_a`-step `P_(a,j)` walk **conditioned to end at
`y`**. Its denominator is positive by (2.2). Let `N_i(e)` count every
traversal of the unoriented reservoir edge `e`, including repeated
traversals by the same walk. Self-loops do not count as edges.

For `t<L_a`, the conditional probability that one bridge traverses
`e={u,v}` at time `t` is at most

\[
 \frac{5}{3K_a}\bigl(P^t(x,u)+P^t(x,v)\bigr).                  \tag{2.5}
\]

The suffix has at least `L_a` steps, so the numerator's suffix and the
conditioning denominator are in the ratio at most `5/3`. The reversed
bridge supplies the analogous estimate from `y` in the second half. Since
`P` is doubly stochastic and each vertex is used as a start, or as a finish,
at most `r_a` times, summing (2.5) over paths and times gives

\[
 \sum_i {\mathbb E}N_i(e)\le \frac{20r_a L_a}{3K_a}.             \tag{2.6}
\]

Mark a bridge bad if it shares an actual edge with any other proposed
bridge. Independence of the proposed bridges, a union bound over edges, and
`sum_e N_i(e)<=2L_a` give

\[
 \Pr(i\hbox{ bad})\le\frac{40r_a L_a^2}{3K_a}\le\frac1{48}.
                                                                    \tag{2.7}
\]

In particular the expected number `B_j` of bad paths is at most `p_j/8`.
The slack matters: it leaves room for a simultaneous visit estimate.

For a time `t<=L_a`, the exact bridge marginal is at most
`(5/3)P^t(x,z)`; for `t>=L_a` use the reversed bridge and
`P^(2L_a-t)(y,z)`. If `a_i=|V(P_i) intersect V_a|`, the expected number of
visits of all the proposed walks to their own source paths is at most

\[
 C_j=\frac{10}{3}\sum_{s=0}^{L_a}\sum_{i=1}^{p_j}
               \min(1,a_i h_{a,s}).                              \tag{2.8}
\]

Visits include endpoints, holds, and repetitions. Markov's inequality gives
`Pr(B_j>p_j/2)<=1/4` and `Pr(I_j>4C_j)<=1/4`, so one outcome has both
`B_j<=p_j/2` and `I_j<=4C_j`. Fix it, reject bad bridges, and continue with
the next edge-disjoint layer. Thus `p_j<=p_a/2^j` and every path is accepted
within `T_a` rounds. Other communities cannot consume a later layer's
edges, because layer edge sets are disjoint **globally**, not just within a
community.

Loop-erase each accepted walk. Its connector `Q_i` is a simple path, uses
only its layer, and is edge-disjoint from `P_i` and from all other accepted
connectors. If the two paths have `s` common vertices, their union is
connected and even, with cycle-space dimension `s-1`; an actual partition
into simple cycles has at most `s-1` members. This is at most the number of
walk visits to the source. It is generally **false** that `P_i union Q_i`
is itself one simple cycle.

Finally, for `p,b>=0`,

\[
 F(p,b):=\sum_{j\ge0}\min(p/2^j,b)
 \le (2+\sqrt2)\sqrt{pb},\qquad
 \sum_{j\ge0}p/2^j=2p.                                          \tag{2.9}
\]

The first inequality follows termwise from `min(x,y)<=sqrt(xy)`. In each
round `sum_i a_i<=M_a`, so `sum_i min(1,a_i h)<=min(p_j,h M_a)`.
For `s<s_a` sum the geometric `p_j`; for `s>=s_a` use (2.9). Summing
`4C_j` over rounds and communities yields (2.4). Partition the **actual
unused** subgraph of `R` by (2.1). Source pieces, closed unions, and unused
reservoir pieces have disjoint edge sets. This proves the theorem. ∎

### 2.3. The rank-weighted corollary

Suppose in addition that some fixed `A_0>=0` satisfies, for every source
path assigned to `a` and **every original edge `e` on that path**,

\[
 Z_a^2\le A_0\left(\frac1{v_a}+\frac1{\kappa_G(e)}\right).       \tag{2.10}
\]

Then

\[
 \boxed{\displaystyle
 \sum_a M_a Z_a^2\le A_0\bigl(p+2\Phi(G)\bigr).}               \tag{2.11}
\]

Indeed, `M_a/v_a<=p_a`. Assign each path vertex that lies in `V_a` to an
incident edge of that path, with each edge assigned at most twice. Apply
(2.10) to these edges. The paths are edge-disjoint and each is assigned to
only one community, so the inverse-strength charges sum to at most
`2 Phi(G)`. Consequently, Cauchy–Schwarz and (1.2) give

\[
 \sum_a\sqrt{p_aM_a}\,Z_a
 \le\sqrt{p\sum_a M_aZ_a^2}
 \le\sqrt{A_0p\bigl(p+2(n-c(G))\bigr)}.                           \tag{2.12}
\]

Thus if `p,c_0,sum_a s_a p_a=O(n)` and the displayed constants are fixed,
(2.4) is `O(n)`, **without** a bound on `sum_a v_a`. This is the promised
weighted-incidence amortization. Its hypotheses involve actual paths,
actual layers and graph strengths; no unknown value `tau(G)` occurs in
(2.10)–(2.12).

The `1/v_a` term is useful, not cosmetic. For example, if a symmetric
layer has `h_s<=1/v_a+C v_a^(-eta s)` and `L_a=O(1)`, a fixed early cutoff
`s_a` gives `Z_a^2=O(1/v_a)`. Its clipped incidences can then be paid by
`p_a` even if the original strength is much larger than the local degree.
For the high-alphabet Hamming construction below, the stronger
`Z_a^2=O(1/kappa_G(e))` holds for the one global community.

`SpectralStructure184Research.lean` checks the general finite
Cauchy–Schwarz implication corresponding to (2.11)–(2.12), conditional on
its numerical hypotheses. It does not prove those graph hypotheses or the
random bridge construction.

## 3. Sparse matching lifts and why lifted paths need not close

**Lemma 3.1 — sparse matching lift.** Let the vertices of a simple graph
`F` be partitioned into independent fibers `W_x`, indexed by the vertices
of a simple base graph `B`. For each `xy in E(B)`, suppose the edges
between `W_x,W_y` form a matching, and suppose there are no other edges.
The matchings may be incomplete and the fiber sizes may differ. If

\[
 e_B(S)\le\gamma |S|^p\quad\text{for all }S\subseteq V(B),
 \qquad p\ge1,                                                  \tag{3.1}
\]

then `e_F(U)<=gamma |U|^p` for every `U subset V(F)`.

**Proof.** Put `a_x=|U intersect W_x|` and `S_h={x:a_x>=h}`. Each base
edge `xy` contributes at most `min(a_x,a_y)` actual lift edges to `F[U]`.
By the layer-cake identity,

\[
 e_F(U)\le\sum_{xy\in E(B)}\min(a_x,a_y)
       =\sum_{h\ge1}e_B(S_h)
       \le\gamma\sum_{h\ge1}|S_h|^p
       \le\gamma|U|^p.                                          \tag{3.2}
\]

The last inequality uses `sum_h |S_h|=|U|` and `p>=1`. ∎

In particular, a matching lift of a fixed-parameter CFS-sparse graph is
itself CFS-sparse with the same parameters, **independently of sheet count**.
This applies to an arbitrary edge or vertex subgraph of the lift as well.
The finite identity and first inequality in (3.2), with abstract fiber counts
and owner edges, are kernel-checked by `matching_layer_cake`; the real-power
and graph interpretations are paper arguments.

If `F -> B` is an `s`-sheet graph cover, any literal base cycle lifts to a
disjoint union of at most `s` simple cycles, each of length a positive
multiple of the base length; a base singleton edge lifts to `s` singleton
edges. Therefore

\[
 \tau(F)\le s\,\tau(B).                                         \tag{3.3}
\]

This standard lifting observation is also stated in
`OverlapDense184Research.md`, Section 8.2. It does not require the cover to
be connected. A sampled sparse base reservoir lifts to a sparse reservoir by
Lemma 3.1, but its lifted mixing layers can be disconnected or mix very
slowly; (3.2) does not assert a spectral gap upstairs.

There is an important endpoint subtlety. Take a base triangle `0-1-2-0`
and `s>1` sheets. Let the `0-1` and `1-2` matchings be identity, and let
`2_i` be joined to `0_(i+1 mod s)`. The `s` lifted source paths
`0_i-1_i-2_i` have distinct endpoints, but **none** is individually closed
by the lifted last base edge. Their union with that matching is nevertheless
one simple cycle of length `3s`. A base closing argument may therefore lift
only after **mixing several source paths**, not by asserting that every
lifted path has a corresponding individually closed connector.

### 3.2. Rank-paid clearing of overlapping template covers

The next criterion gives a constructive way to turn original-strength mass
into actual cycles, without a support-size bound. The base cycle partitions
are part of the **specified data**, not an assumed consequence of Erdős–Gallai.

**Theorem 3.2 — rank-paid template clearing.** Let

\[
 E(G)=E(R)\mathbin{\dot\cup}\bigsqcup_{i\in I}E(F_i),              \tag{3.4}
\]

where the actual `F_i` may overlap arbitrarily in vertices. Suppose:

* `R-D` is `(epsilon,gamma)`-locally sparse for fixed parameters and
  `|D|<=B_0 n`, as in (2.1);
* each `F_i` is an `s_i`-sheet cover, possibly disconnected, of a specified
  finite simple base `Q_i` whose **explicit** edge partition consists of
  simple cycles of lengths at least `ell_i>=3`;
* `K_i>0` is any upper bound for `kappa_G(e)` on the actual edges of `F_i`,
  using strengths in the **original** `G`.

Then the base partitions lift to an actual cycle/singleton partition with

\[
 \boxed{\displaystyle
 \tau(G)\le B_Rn+\sum_i\frac{K_i}{\ell_i}\Phi_G(F_i).}          \tag{3.5}
\]

In particular, `K_i<=C_T ell_i` for all `i` gives
`tau(G)<=B_R n+C_T(n-c(G))`. More generally it suffices to verify the
weighted sum in (3.5) is `O(n)`. No bound on `sum_i |V(F_i)|` is used.
The hypotheses, including the base cycle edge lists and cover matchings, are
finite certificates; one elementary upper bound is
`K_i=max_{uv in E(F_i)} min(deg_G(u),deg_G(v))`.

**Proof.** The lift of a base simple cycle is a disjoint union of actual
simple cycles, each with length a positive multiple of the base length:
follow the unique lifted edge at each step until the sheet returns. These
lifted cycles partition each `F_i`. For any such lifted cycle `C`,

\[
 \Phi_G(C)=\sum_{e\in C}\frac1{\kappa_G(e)}
 \ge\frac{|C|}{K_i}\ge\frac{\ell_i}{K_i}.
\]

Since they are edge-disjoint, their number is at most
`(K_i/ell_i) Phi_G(F_i)`. Sum over `i`, and apply (2.1) to the **actual**
remainder `R`. Equation (1.2) gives the uniform-ratio consequence. ∎

The finite disjoint-edge-set counting step is kernel-checked as
`rank_paid_disjoint_sets` in `SpectralStructure184Research.lean`; the graph
cover lifting and the original-strength rank theorem are not formalized there.

Useful named base certificates with `ell_i=|V(Q_i)|` include odd complete
graphs (Walecki); `K_(m,m)` for even `m` (pair consecutive cyclic perfect
matchings); Cartesian products of individual cycles (Alspach–Godsil); and
`K_t square K_t` for odd `t`, by Walecki and the two-torus switch. For even
`t>=4`, the same switch gives Hamilton factors of
`(K_t-M) square (K_t-M)`, where `M` is the Walecki leftover matching. A
general product of arbitrary Hamilton-decomposable graphs is **not** assumed
Hamilton-decomposable. If the base has singleton or other leftover edges,
their actual lifts must be included in the one globally certified remainder
`R`; a union of separately sparse remainders need not be sparse.

### 3.3. One rank ledger for templates and spectral communities

The two mechanisms can be used simultaneously, rather than each paying a
separate support budget.

**Corollary 3.3 — mixed template/bridge certificate.** Partition the actual
edges as `E(G)=E(R) dot-union E(H) dot-union_i E(F_i)`. Assume `R` and the
`F_i` satisfy the respective sparsity and cover hypotheses of Theorem 3.2.
On the graph `R union H`, assume the source partition of `H` and its
community layers satisfy Theorem 2.1. Impose (2.10) with the original
strengths `kappa_G`, and write

\[
 \alpha_i=\frac{K_i}{\ell_i},\qquad
 C_S=\frac{40}{3}(2+\sqrt2)\sqrt{A_0}.
\]

Without any uniform bound on the `alpha_i`,

\[
 \boxed{\displaystyle
 \tau(G)\le B_Rn+c_0+\frac{80}{3}\sum_a s_ap_a+C_Sp
       +C_S\Phi_G(H)+\sum_i\alpha_i\Phi_G(F_i).}                \tag{3.6a}
\]

In particular, if `alpha_i<=C_T` for all `i`, the shared original-rank
budget sharpens this to

\[
 \boxed{\displaystyle
 \tau(G)\le B_Rn+c_0+\frac{80}{3}\sum_a s_ap_a+C_Sp
       +\max(C_S,C_T)\Phi(G).}                                  \tag{3.6}
\]

Alternatively, the last two terms of (3.6a) are at most

\[
 C_S\Phi(G)+\sum_i(\alpha_i-C_S)_+\Phi_G(F_i),                  \tag{3.6b}
\]

so even unbounded template ratios are allowed when their **actual weighted
excess** is `O(n)`. Under either such budget, if
`p,c_0,sum_a s_a p_a=O(n)` with fixed constants, the total is `O(n)` even
for superlinear total template and community support. No graph is assumed
to have such a certificate.

**Proof.** Apply Theorem 2.1 to `R union H`, counting isolated vertices in
the ambient `n`. Its clipped-incidence proof (2.11), applied to the original
weights `1/kappa_G`, sharpens to

\[
 \sum_a M_aZ_a^2\le A_0\bigl(p+2\Phi_G(H)\bigr).
\]

Cauchy and `sqrt(p(p+2x))<=p+x` for `p,x>=0` bound the spectral contribution
by `C_S(p+Phi_G(H))`; the template contribution is
`sum_i alpha_i Phi_G(F_i)`. This proves (3.6a). Since `H`, the `F_i`, and
`R` are edge-disjoint, `Phi_G(H)+sum_i Phi_G(F_i)<=Phi(G)`. Applying this
inequality either with `alpha_i<=C_T`, or after writing
`alpha_i<=C_S+(alpha_i-C_S)_+`, proves (3.6) and (3.6b), respectively.
The paths may be obtained, for example, from Lovász plus the cited endpoint
reselection, but the necessary local assignment, edge-disjoint layers, and
bounds still need to be produced. This is a sufficient certificate, not a
circular claim that the source is already cheaply cycle-partitioned. ∎

`shared_rank_budget` and `shared_rank_budget_excess` in the Lean file check
the finite arithmetic combining disjoint original-mass expenditures in (3.6)
and (3.6b). They do not establish the existence of either graph structure.

**A simultaneous finite example.** Let `n=4096`, `G=K_n`, let `F` be the
spanning cycle `0,1,...,n-1,0`, let `H` be the single edge `0-2`, and let
`R=G-(F union H)`. Here the template and the spectral community both use
**all** vertices, but their edges are disjoint. The base `F=C_n` has one
Hamilton cycle and `K_F/ell=(n-1)/n<1`. Since `R subset K_n`, every
`u<=n` satisfies `e_R(U)<=binom(u,2)<=32u^(3/2)`.

The maximum degree in `R` is `K=n-3=4093`; use its uniformized symmetric
kernel. With `A_F,A_H` the adjacency matrices and `D_hold` the diagonal
indicator of the two endpoints of `H`,

\[
 P=\frac{J-I-A_F-A_H+D_{\rm hold}}{n-3},\qquad
 \|P-J/n\|\le\frac5{n-3}.
\]

The bound uses the triangle inequality and the norms `1,2,1,1` on the
constant-orthogonal subspace. Therefore `L=2` meets the relative mixing
hypothesis, because `25/(n-3)^2<=1/(4n)`, and the capacity inequality is
`4093>=640*1*2^2`. With `s_0=2`, the envelope
`h_2=1/n+25/(n-3)^2` satisfies (2.10) with `A_0=1` and original strength
`n-1`. The actual connector `0-4-2` lies in `R` and closes `H` as a
triangle, disjoint in edges from the spanning template cycle. The original
charges are `Phi_G(H)=1/(n-1)` and `Phi_G(F)=n/(n-1)`, so they share the
same `Phi(G)=n/2` ledger. This is a genuine full finite instance of the
mixed hypotheses, **not** an asymptotic sampled family: the fixed
`(1/2,32)` sparsity bound used here would not hold for growing complete graphs.

## 4. High-alphabet Hamming graphs: a genuinely local heat certificate

### 4.1. Statement and sparse correlated reservoir

Let

\[
 X=K_t^{\square k},\qquad n=t^k,\qquad d=k(t-1).
\]

**Theorem 4.1.** Fix `A>2` and choose

\[
 0<\delta<\frac{A-2}{A+1}
 \quad\Longleftrightarrow\quad A(1-\delta)>2+\delta.             \tag{4.1}
\]

There is `C_(A,delta)` such that `tau(X)<=C_(A,delta)n` whenever
`t>=k^A`. More specifically, except when `k` is bounded by a constant
depending only on `A,delta` (including all sufficiently small `t`), `X` has a
raw CFS-sparse reservoir and one family of disjoint product layers
satisfying Theorem 2.1 and the original-strength condition (2.10). It comes
from a correlated sampling process with marginal `q=d^(-delta)` per product
edge **before** the favorable outcome is selected.

This is a bridge proof for a restricted Hamming range, not a claim that the
linear Hamming bound itself was previously unknown. For `A=16`,
`delta=1/2` is allowed. The original `t`-versus-`k` Hamming obstruction with
`t` comparable to `k` is **not** covered by this certificate; it is dealt
with by the separate exact product decomposition in Section 5.2.

**Construction.** Put `T=ceil(log_2 n)`, `q=d^(-delta)`. Independently
for each edge of one alphabet `K_t`, give it no label with probability
`1-q` and one of labels `1,...,T` with probability `q/T` each. Let `B_j`
be the graph of label `j`, and `B_0=union_j B_j`. In every coordinate
line of `X`, include the same alphabet edges with the same labels. Let
`R_j` be the product graph generated by `B_j` in all coordinates, and
`R_0=union_j R_j`. The `R_j` are edge-disjoint because every product edge
has a unique changed coordinate. Each product edge has marginal `q`, but
many such events are correlated by the common template.

The sample `B_0` is coupled below a sample of `K_t` at probability
`q_*=(t-1)^(-delta)`. The degree-sampling theorem in Section 1, applied on
`t` vertices with degree `t-1`, says that with probability at least
`1-2(t-1)^(-12)` its locally sparse alteration deletes at most
`t/(t-1)^2<1` edges. The number of deleted edges is an integer, so **no**
edge is deleted on that event. Consequently, for every alphabet set `S`,

\[
 e_{B_0}(S)\le\frac{16}{\delta}|S|^{2-\delta/2}.               \tag{4.2}
\]

On the product, coordinate lines form a partial linear space. For any
`U` of `u` product vertices, with `a_L=|U intersect L|`, its overlap profile
obeys

\[
 I(U):=\sum_L(a_L-1)_+
       \le\tfrac12u\log_2u\le u^{3/2}.                          \tag{4.3}
\]

For the first inequality, take a uniform random word in `U`. In its
`i`-line of size `s_i`, the line contribution per point is
`1-1/s_i<=log_2(s_i)/2`. Summing the conditional entropies
`H(X_i | X_{-i})` is at most `H(X)=log_2 u`.

Applying (4.2) on every line and Hölder gives the **global**, not per-line,
sparse bound

\[
 e_{R_0}(U)\le\frac{32}{\delta}u^{2-\delta/4}.                  \tag{4.4}
\]

Indeed, linearity gives `sum a_L^2<=2u^2` over lines with `a_L>=2`, while
(4.3) gives `sum a_L<=2u^(3/2)`. Thus (4.4) follows from
`sum a_L^(2-epsilon) <= (sum a_L^2)^(1-epsilon)(sum a_L)^epsilon`,
with `epsilon=delta/2`. CFS now gives one ambient-`n` hereditary bound for
**every** subgraph of the raw product reservoir. There is no sum of `kn`
line supports and no alteration of a routing layer.

### 4.2. Simultaneous base concentration and product mixing

For each label, `B_j` is an independent-across-alphabet-edges sample at
`beta=q/T`; different labels are disjoint, not independent. Set

\[
 \mu=\beta(t-1),\quad M_0=2tT,\quad
 a=10\sqrt{\mu\ln M_0},\quad \varepsilon_0=a/\mu.              \tag{4.5}
\]

For sufficiently large `t` uniformly under `t>=k^A`, `varepsilon_0<=1/2`.
Matrix Bernstein and scalar Bernstein, followed by a union bound over all
layers and vertices, give probability at least `1-2M_0^(-10)` that
simultaneously

\[
 \|A(B_j)-\beta(J-I)\|\le a,\qquad
 |d_{B_j}(x)-\mu|\le a.                                         \tag{4.6}
\]

For example, the variance parameter is at most `mu`; since `a<=mu/2`, the
Bernstein exponent is at least `(300/7)ln M_0`. Intersect this event with
(4.2) by a union bound. Their failure probabilities sum to less than one
for large `t`, so a single favorable labeled template exists.

Let `m_j=Delta(B_j)>0`, and set

\[
 Q_j=I-\frac{D(B_j)-A(B_j)}{m_j}.
\]

This symmetric stochastic matrix has off-diagonal transition `1/m_j` on
base edges and nonnegative holding probabilities. On the subspace orthogonal
to constants, (4.6) implies

\[
 \|Q_j-J/t\|\le\theta:=6\varepsilon_0+\frac2{t-1}.              \tag{4.7}
\]

Indeed the base Laplacian is within `2a` in norm of `beta(tI-J)`, and
`m_j in [mu-a,mu+a]`.

Put

\[
 b=\frac{1-\delta-\delta/A}{4}>\frac1{2A}.                     \tag{4.8}
\]

The strict inequality is exactly (4.1). Since `k<=t^(1/A)`,

\[
 \varepsilon_0=O_{A,\delta}\!\left(
  k^{(1+\delta)/2}(\ln t)t^{-(1-\delta)/2}\right)
  \le O_{A,\delta}(\ln t)\,
       t^{-[(1-\delta)/2-(1+\delta)/(2A)]}.
\]

The exponent in brackets is strictly greater than `b`, so, for sufficiently
large `t`, simultaneously

\[
 \theta\le t^{-b}\le k^{-1/2},\qquad \theta\le1/2.              \tag{4.9}
\]

For layer `j`, use the product transition

\[
 P_j=\frac1k\sum_{i=1}^k Q_j^{(i)},                              \tag{4.10}
\]

where `Q_j^(i)` updates coordinate `i`. It is symmetric and stochastic;
every off-diagonal transition along an `R_j` edge equals `1/(k m_j)`.
It has the uniform stationary law, even though `B_j` need not be regular.

The absolute second eigenvalue of the **original** Hamming graph is close
to one when `k` grows, so the single-eigenvalue argument in the preceding
spectral note would lose a factor. Instead, the product structure gives
uniform relative mixing at

\[
 L=\left\lceil2k\ln(16kt)\right\rceil.                         \tag{4.11}
\]

To prove this, choose the updated coordinate uniformly at each step and
let `m_i` be its update count. For every `m>=0`,
`|Q_j^m(x,y)-1/t|<=theta^m`. Expanding the product, taking expectations, and
using `1-x<=exp(-x)` gives

\[
 \begin{aligned}
 \left|P_j^s(x,y)-\frac1n\right|
 &\le\frac1n\sum_{u=1}^k\binom{k}{u}t^u
          \left(1-\frac{(1-\theta)u}{k}\right)^s\\
 &\le\frac1n\left[(1+t e^{-(1-\theta)s/k})^k-1\right].
 \end{aligned}                                                   \tag{4.12}
\]

At `s=L`, the bracket is at most `exp(1/16)-1<1/4`, proving the first
part of (2.2). This is stronger here than waiting for the operator-norm
bound `(1-Theta(1/k))^s` to reach `1/n`.

Apply Lovász to `X-R_0`, then the CFS saturated-core reselection from
Section 1. It gives `p<=n/2` remaining paths, `O(n)` already completed
pieces, and endpoint load `r=O(log log(n+3))=O_A(ln t)` because
`t>=k^A`. Also `L=O_A(k ln t)` and `k min_j m_j` is at least a constant
multiple of `t^(1-delta) k^(-delta)/ln t`. Therefore

\[
 \frac{k\min_jm_j}{rL^2}
 \ge c_{A,\delta}\frac{t^{1-\delta}}
 {k^{2+\delta}(\ln t)^4}\longrightarrow\infty                 \tag{4.13}
\]

uniformly under `t>=k^A`: its right side is at least a positive constant
times `t^[1-delta-(2+delta)/A]/(ln t)^4`. Hence the capacity inequality
in (2.2) holds for all sufficiently large `t`. The `T` labels suffice
because `p+1<=n`.

### 4.3. Heat-tail incidence bound

The sharper small-time estimate needed for (2.10) is as follows. Define

\[
 \lambda_\ell=\theta+(1-\theta)\ell/k,\qquad
 H_s=\sum_{\ell=0}^{k-1}\binom{k}{\ell}t^{-\ell}\lambda_\ell^s.
                                                                    \tag{4.14}
\]

For **all** layer vertices `x,y` and `s>=0`,

\[
 P_j^s(x,y)\le h_s:=\frac1n+H_s.                                 \tag{4.15}
\]

Indeed, for a coordinate updated `m` times,
`Q_j^m(x_i,y_i)<=1/t+theta^m`. Expand the product over the `ell` coordinates
for which the first term was chosen. The expectation of `theta` to the
number of updates in the other coordinates is exactly
`lambda_ell^s`. The `ell=k` term is `1/n`.

Set `S=ceil(4/b)`. For `k>=64`, the following uniform estimate holds:

\[
 d\sum_{s\ge S}(s-S+1)^2 H_s=O_{A,\delta}(1).                    \tag{4.16}
\]

Here is the calculation. For `0<=lambda<1`,
`sum_{r>=0}(r+1)^2 lambda^r=(1+lambda)/(1-lambda)^3`. Split (4.14) into
`ell=0`, `1<=ell<=sqrt(k)`, and `sqrt(k)<ell<k`.

* The first range contributes at most `16 d theta^S`, bounded because
  `theta^S<=t^(-4)` and `d<=kt<=t^(1+1/A)`.
* In the second range, (4.9) gives
  `lambda_ell<=2/sqrt(k)<=1/4`; the sum of the binomial weights is at most
  `2k/t`. The contribution after multiplying by `d` is at most a constant
  times `k^2(2/sqrt(k))^S`, which is bounded since `S>=16`.
* In the last range, `1-lambda_ell >=1/(2k)`, and the sum of the weights
  is at most `2(k/t)^8` because `k>=64`. Its contribution is at most a
  constant times `k^12/t^7`, bounded since `t>=k^A` and `A>2`.

Cauchy–Schwarz with `sum_(r>=0)(r+1)^(-2)<2` yields

\[
 \sum_{s\ge S}\sqrt{H_s}=O_{A,\delta}(d^{-1/2}).                \tag{4.17}
\]

Take `s_0=min(S,L+1)` in Theorem 2.1. By (4.15) and (4.17),

\[
 Z\le L/\sqrt n+O_{A,\delta}(d^{-1/2}),\qquad
 Z^2=O_{A,\delta}(1/d),                                         \tag{4.18}
\]

because `d L^2/n=O_A(1)`. To see the latter directly, for `k>=64`,
`d L^2=O_A(k^3 t(ln t)^2)<=O_A(k^3 t^2)` and
`k^3<=t^(3/A)`, whereas `n=t^k`.

Every original edge of `X` has strength exactly `d`. For an edge `uv` in
one coordinate, the direct edge and the `t-2` two-edge routes within that
line give `t-1` edge-disjoint `u-v` routes. For every other coordinate and
alternative value, a three-edge route changes that coordinate, traverses
the corresponding copy of `uv`, and changes back. These give another
`(k-1)(t-1)` edge-disjoint routes, all mutually disjoint as edges. Hence
every cut containing an edge has at least `d` edges; the singleton cut has
size `d`. Thus `kappa_X(e)=d` and (4.18) verifies (2.10).

We have `p<=n/2`, `s_0 p<=Sn/2`, `c_0=O(n)`, and the one raw reservoir
has the hereditary CFS bound (4.4). Theorem 2.1 and (2.12) now give
`tau(X)=O_(A,delta)(n)`. If `k<64`, or if `t` is below the fixed threshold
used in the concentration proof, then `k` is bounded under `t>=k^A`;
partitioning the coordinate `K_t` lines separately costs at most `kn`,
which is linear with a fixed constant. This completes the proof. ∎

### 4.4. A deterministic limit of this product-layer construction

The proof above does **not** extend automatically to `t` comparable to `k`.
For `t=k`, `T=ceil(log_2 n)` is larger than `t/2` for large `t`. Every
connected product layer of the prescribed template form needs a connected
spanning alphabet graph, hence at least `t-1` alphabet edges. Since the
alphabet layers are disjoint and `K_t` has only `t(t-1)/2` edges, there
cannot be more than `t/2` such layers, even before sampling or congestion
is considered. Fewer layers, a different source partition, path mixing, or
an adaptive non-product certificate might still work. The exact Hamming
partition below does work; this is a limitation of the construction, not a
counterexample to the graph conjecture.

## 5. Stress tests and exact owner accounting

### 5.1. Dyadic clique overlays

Let `n=2^h`. Assign every edge of `K_n` to the complete bipartite graph
between the children of its unique smallest dyadic interval `I`, of order
`s`. Its local degree is `s/2`, its edge count is `s^2/4`, and all original
edge strengths are `n-1`. Summing over all levels gives

\[
 \sum_I |I|=nh,\qquad
 \sum_I\frac{|I|(s/2)}{n-1}=n,\qquad
 \sum_I\Phi_{K_n}(F_I)=n/2.                                    \tag{5.1}
\]

For `s>=4`, separately clearing `F_I=K_(s/2,s/2)` uses exactly `s/4`
Hamilton cycles; for `s=2` it is one singleton. The total is
`n(h+1)/4=Theta(n log n)`. The template theorem does not conceal this loss:
for `s>=4`, `K_I=n-1`, `ell_I=s`, and the term in (3.5) is exactly

\[
 \frac{n-1}{s}\,\frac{s^2}{4(n-1)}=\frac{s}{4}.
\]

The `n/2` edges with `s=2` can be put in `D`; all higher-level terms sum to
`n(h-1)/4`. Thus the rank ledger sees the right linear *mass*, but these
particular owners have an unbounded `K_I/ell_I` and cannot be cleared
independently in `O(n)` by this theorem. The whole even `K_n` can instead be
merged into the one explicit template `K_n-M`, with its Walecki Hamilton
cycles and `|M|=n/2` singleton edges. This uses exactly `n-1` pieces and
`K/ell=(n-1)/n<1`. The example does not prove that such a merger exists for
an arbitrary overlay.

### 5.2. Hamming fibers, including the `t=k` obstruction

The `k n/t` coordinate lines have total support `kn`; each is a `K_t`
of local degree `t-1`. Since `kappa_X(e)=d=k(t-1)`, their weighted support
and original mass are exactly

\[
 \sum_{\rm lines}\frac{t(t-1)}{d}=n,\qquad \Phi(X)=n/2.         \tag{5.2}
\]

For odd `t`, clearing each line alone uses
`kn(t-1)/(2t)=Theta(kn)` cycles. There is, however, a genuine **local
rank-paid** certificate for every fixed `C` when `2<=k<=Ct`, for both
parities of `t`:

* Partition the coordinate directions into pairs, except that the last
  three form one triple if `k` is odd. Fix all coordinates outside each
  group; these actual fibers own disjoint edge sets and their total support
  is `floor(k/2)n`.
* For odd `t`, take each fiber as `K_t^{square h}`, with `h=2` or `3`.
  For even `t>=4`, put `A_t=K_t-M` for the Walecki leftover perfect
  matching `M`, and take `A_t^{square h}` inside each fiber. Pair equal
  Walecki factor indices across the `h` coordinates. Each resulting
  `C_t^{square h}` has a Hamilton decomposition, by the two-torus switch
  for `h=2` and Alspach–Godsil for `h=3`; see
  `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
  Hence each named base fiber has a specified Hamilton-cycle partition of
  length `ell=t^h>=t^2`. It is a one-sheet cover in Theorem 3.2.
* In the even case, **all** omitted matching edges together form a disjoint
  union of `(t/2)^k` hypercubes `Q_k`. Any two points in this entire union
  have at most two common neighbors; counting common-neighbor pairs and
  applying Cauchy gives `e_R(U)<=|U|^(3/2)` for every `U`. Thus this one
  remainder is globally `(1/2,1)`-sparse, not just sparse fiber by fiber.

Every template edge has original strength `d=k(t-1)`, by Section 4.3, so
`K_i/ell_i<=d/t^2<=C`. Theorem 3.2 pays **all** fiber cycles by the single
original rank ledger, even though their total support is superlinear. For
`t=2` the entire graph is a sparse hypercube, while `k=1` is a complete
graph and is handled directly by Walecki and at most `n/2` matching edges.

For the original `DenseCore184Research.md` example, take odd `t` and
`k=t-1`. All groups are pairs, there is no remainder, and each fiber uses
`t-1` Hamilton cycles. The exact count and its rank charge are

\[
 \frac{k}{2}\frac{n}{t^2}(t-1)
 =\frac{nd}{2t^2}
 =\frac{d}{t^2}\Phi(X)<\frac n2,\qquad
 \sum_i|V(F_i)|=\frac{k n}{2}.                                \tag{5.2a}
\]

For even `t=k`, the fiber cycles likewise cost
`nk(t-2)/(2t^2)<n/2`, and the one hypercube remainder is CFS-sparse. These
are rank-paid mixed-coordinate constructions, **not** instances of the
high-alphabet bridge certificate.

For comparison, all Hamming graphs are already linearly decomposable even
outside `k=O(t)`: pairing equal Walecki factor indices across **all**
coordinates gives `d/2<=n/2` Hamilton cycles when `t` is odd. When `t` is
even, the analogous factors and the hypercube remainder give a linear
partition; the explicit bound `tau(X)<=5n/4` is detailed in
`SpectralBridge184Research.md`, Section 7. Thus the new point here is the
rank-paid *overlapping-fiber certificate*, not linear decomposability itself.

The global normalized second eigenvalue is
`1-t/[k(t-1)] -> 1` as `k->infinity`. Thus the high-alphabet theorem
is a small-time heat-profile extension of the fixed-power spectral class,
while the exact factorization mixes directions by a different mechanism.

### 5.3. Two-hub cells and the regular repaired example

First take `r` copies of one Hamming graph `X` of order `s` and degree `d`,
identify the same two **nonadjacent** vertices as hubs, and make no other
identifications. Its edge sets remain disjoint and

\[
 n=2+r(s-2),\qquad \sum_{\rm cells}|V|=rs=n+2(r-1)=O(n).      \tag{5.3}
\]

Each cell is `d`-edge-connected; every nonhub has degree `d`, and every
edge has a nonhub endpoint. A strength witness above `d` would have to
contain a nonhub, impossible. Thus every original edge has strength `d`
and `Phi(G)=rs/2`. Clearing each cell by the Hamming factorization is safe
because the **actual cell support** sum is linear.

There is also a stricter test of (3.5) with superlinear fine support. When
`t` is odd, `k` is even and `k<=Ct`, use the paired-coordinate template
fibers of Section 5.2 in every cell. They remain actual edge-disjoint
one-sheet templates after the two hub identifications, with base order `t^2`
and original strength `d`. Their total support is `(k/2)rs=Theta(kn)`, but
all their cycles cost exactly

\[
 \frac{d}{t^2}\Phi(G)=\frac{d}{t^2}\frac{rs}{2}=O_C(n).
\]

Here the hubs do not alter the original edge strengths, because no edge has
both hubs as endpoints. This directly tests the rank-paid theorem on an
actual slow-mixing two-hub graph, not on an independently routed terminal
family.

On the other hand, one private cell interior has boundary `2d` and volume
`d(s-2)`. Its normalized cut conductance is `2/(s-2)`, so a Rayleigh
quotient gives `lambda_2 >= 1-4/(s-2)` for `r>=2`. A global strong-mixer
hypothesis fails even though the cell decomposition is cheap. If `r` is
even, pair the private vertices between pairs of cells. This gives
`r(s-2)/2` load-one demands, but at most `rd` can be routed edge-disjointly:
each route uses at least two of the `2rd` hub-incident edges. The ratio is
at most `2d/(s-2)`. Such a prescribed matching is not automatically the
endpoint family of a source partition.

The more delicate **regular and 2-connected** construction in
`OverlapDense184Research.md`, Sections 7.2–7.4, repairs Hamming cells so
that every point, including each hub, has degree `d=(k-1)^2`. It has
`N=rm+2`, a matching of `(N-2)/2` distinct-terminal cross-cell demands,
and at most `d` can be edge-disjointly routed even using the whole graph:
each route consumes at least two of the `2d` hub-incident edges. Its actual
cell-by-cell partition has fewer than `N` cycles. This is a failure of
arbitrary global demands and of the previous local alternative, not a
failure of the conjecture. We do **not** assert that its repaired cells
satisfy the spectral layer hypotheses of Section 2.

### 5.4. Projective-plane covers: good expansion but not arbitrary routing

Use the family in `OverlapDense184Research.md`, Section 8.3. Take
`q=2^j`, `k=q+1`, `v=k^2-k+1`, and a sufficiently large connected
bipartite Ramanujan 2-lift of the projective-plane incidence graph. Its
shadow is an `s`-sheet cover of `K_v`, on `n=sv` points, and a linear
`k`-uniform, `k`-regular clique system. Its degree and nontrivial spectral
bound are

\[
 d=k(k-1)=v-1,\qquad
 \max_{\lambda\in\operatorname{spec}(A_G)\setminus\{d\}}|\lambda|
 \le3k-4.                                                       \tag{5.4}
\]

For `k>=4`, it is in fact `d`-edge-connected. If a cut side has
`a<=d` vertices, simplicity gives at least `a(d-a+1)>=d` cut edges. If
`d<=a<=n/2`, the spectral Rayleigh bound gives at least
`(d-(3k-4))a/2=(k-2)^2a/2>=d`. The singleton cut has size `d`.
Consequently every original strength is `d`, there are exactly `n` clique
blocks, and

\[
 \sum_{\rm blocks}|B|=nk,\qquad
 \Phi_G(K_k)=\frac{\binom{k}{2}}{d}=\frac12,\qquad
 \Phi(G)=n/2.                                                    \tag{5.5}
\]

Separately decomposing the `n` odd cliques costs `n(k-1)/2` cycles. Since
`v` is odd, Walecki on the **base** `K_v` and (3.3) instead partition the
cover into at most `s(v-1)/2<n/2` cycles. Every lifted cycle has length at
least `v=d+1`, so Theorem 3.2 gives the same rank-paid upper bound

\[
 \frac{d}{v}\Phi(G)=\frac{d}{d+1}\frac n2<\frac n2.
\]

By contrast, using the small `K_k` blocks themselves as Hamilton templates
has ratio `d/k` and costs `n(k-1)/2`. The base-cover certificate explicitly
mixes across those locally dense owners; it needs no static `O(n)`-support
decomposition, and the cover need not lift each path individually.

Nevertheless choose the number of sheets so that `n>4d^(d^2)` and `n` is
even. Every radius-`d^2` ball has fewer than `n/2` points. The graph of
pairs at distance greater than `d^2` has minimum degree at least `n/2`,
hence a perfect matching. Every path for one of these load-one demands has
more than `d^2` edges; even the entire graph contains only `nd/2` edges, so
at most `n/(2d)=o(n)` pairs can be linked edge-disjointly. These are
**prescribed terminal pairs**, not claimed here to form a compatible
source-path partition in `G-R`.

This also separates the heat budget from congestion. For the full graph
transition `P=A_G/d`, let `rho=(3k-4)/d=O(1/k)` and
`L=ceil(log(4n)/log(1/rho))`. The envelope
`h_s=1/n+rho^s` has, with a fixed cutoff such as `s_0=8`,
`d( sum_(s=s_0)^L sqrt(h_s) )^2=o(1)` as `k,n` grow in this family. Yet
`d << L^2` for the prescribed huge sheet count, and the arbitrary-demand
capacity obstruction above holds even before sampling. This full-graph
calculation is **not** a claim that the whole graph is a locally sparse
reservoir. Strong eigenvalues and a good weighted visit tail do not by
themselves supply condition `K>=640rL^2` or a valid endpoint assignment.

For a stronger obstruction involving an actual complement-source path
family, `DegreeSample184Research.md`, Section 5, constructs Hamming graphs
with `(1-o(1))n/2` edge-disjoint load-one source paths outside a sampled
reservoir, but only `o(n)` can be closed through it. The
`SpectralBridge184Research.md`, Section 6, high-girth expander example even
has a complete Lovász-sized source partition with linearly many hard paths.
Both graphs are cheaply decomposable by other means. Neither obstruction
rules out a better choice or joint repacking of the source.

### 5.5. Fixed original-weight heavy clearing can leave a dense residual

The following strengthens the fixed-cutoff warning in
`StrengthGlobal184Research.md`, Section 2, and also tests why the
**nonuniform** bound (3.6a) is useful. Let `t>=3` be odd, `n=t^2`, and
`G=K_n`. Split its vertices into `t` groups of size `t`. Walecki partitions
the base `K_t` of groups into `(t-1)/2` Hamilton cycles. For each base cycle
`g_0,...,g_(t-1)` and each `j in Z/tZ`, use matchings of shift `j` on its
first `t-1` group-pairs and shift `j+1` on the last group-pair. A lap shifts
the sheet by `t j+1=1 mod t`; hence it gives **one** Hamilton cycle of
length `n`. As `j` varies, the matchings exhaust each `K_(t,t)`, so these
`(n-t)/2` cycles partition all cross-group edges.

Every removed cycle has original mass `n/(n-1)>1`. The actual remainder
`F` is the disjoint union of `t` copies of `K_t`. Its cycles have original
mass at most `t/(n-1)->0`, while

\[
 |E(F)|=\frac{n(t-1)}2=\Theta(n^{3/2}).                        \tag{5.6}
\]

For any fixed `0<c<=1`, sufficiently large `t` therefore gives a legal
sequence of original-mass-`>=c` cycle removals after which **no** remaining
cycle has mass `>=c`, but the remainder is neither globally fixed-parameter
CFS-sparse (it contains `K_t`) nor `O(n)`-edge. Thus it is false that
**every** maximal sequence of fixed-original-strength heavy-cycle removals
ends with a sparse or `O(n)`-edge remainder, even on a complete graph. This
does not rule out a better guided choice of cycles.

Nevertheless this remainder is explicitly cheap: its `t` odd cliques each
have `(t-1)/2` Walecki cycles. Their original-strength template ratios
`alpha_i=(n-1)/t` diverge, but the actual nonuniform charge is

\[
 \sum_i\alpha_i\Phi_G(F_i)
 =\frac{n-1}{t}\frac{n(t-1)}{2(n-1)}
 =\frac{n-t}{2}<\frac n2.                                      \tag{5.7}
\]

Together with the specified removed cycles this gives `n-t<n` pieces. This
shows that a uniform ratio bound is stronger than the weighted criterion.
Recomputing strengths in `F` would replace its original mass
`n(t-1)/(2(n-1))=Theta(t)` by the new mass `n/2`; this new potential is not
part of the old ledger. Repeated resets can in fact lose a logarithm, as in
the cited note. The example obstructs a greedy guarantee, not the optimum or
a better reorganization.

## 6. What is still missing, and what is not being claimed

One possible universal proof would need a non-circular way to obtain, for an
arbitrary actual input, all the ingredients of the mixed certificate **at
once** (or a different demonstrated substitute):

1. a raw reservoir whose every unused subgraph has a linear partition,
   certified for example by one global sparse alteration, a matching lift,
   or a proved overlap-profile theorem;
2. actual edge-disjoint template covers with explicit long base cycles and
   a rank-weighted ratio sum as in (3.5), where they are available;
3. globally edge-disjoint local layers with enough mixing and actual edge
   capacity on the remaining source, despite sparse cuts, large diameter, and
   changing degrees;
4. a Lovász/reselected source family whose endpoints can be assigned to
   suitable communities, with `O(n)` preprocessing and bounded early-time
   and weighted heat-incidence budgets such as (2.10)–(2.12); and
5. a way to **mix or repack several source paths** when individual bridges
   are impossible, as the cover monodromy example already requires.

Theorems 2.1, 3.2, 4.1, and Corollary 3.3 establish these items only under
their stated hypotheses. In particular, asking for a source partition that already
contains `O(n)` completed cycles with no remaining paths can silently
restate the desired theorem; we do not assert such a universal source
construction. Reselecting an original path may move its endpoints outside a
previously assigned local community, and the erased graph cannot simply
be charged edge by edge. Fixed-parameter static support decompositions are
false by `DenseCore184Research.md` and `SpectralBridge184Research.md`;
local sparse pieces do not automatically tensorize over arbitrary overlaps;
recomputed strengths do not preserve the original rank budget; and the
`StrengthGlobal184Research.md` one-level Eulerian example has no partition
solely into sharp-heavy cycles. These are obstructions to **particular proof
architectures**, not superlinear lower bounds for `tau`.

The concrete missing structural/algorithmic lemma is therefore not merely
“sum the strong-component ranks” or “partition into spectral blocks.” It
must produce a compatible **edge-disjoint** source/layer organization and/or
explicit long-cycle template covers, or supply another mixing operation whose
cost is paid by the original rank ledger and which retains a hereditary
sparse remainder. No such universal construction is proved here. The
unrestricted problem remains open in this work.

## 7. Verification

Run from `/workspace/leanproject`:

```text
lake env lean Submission/SpectralStructure184Research.lean
python3 Submission/SpectralStructure184ResearchVerify.py
```

* Lean checks `min_eq_common_layers`, `matching_layer_cake`,
  `weighted_incidence_cauchy`, `rank_paid_disjoint_sets`,
  `shared_rank_budget`, and `shared_rank_budget_excess`. Their printed axiom
  lists contain only `propext`,
  `Classical.choice`, and `Quot.sound`, not `sorryAx`. They formalize finite
  arithmetic conditional on their hypotheses, not graph covers, CFS, spectra,
  probabilistic routing, or the Hamming theorems.
* The Python audit computes exact original strengths for all 1,024 graphs on
  five vertices and checks the community and clipped-path rank ledgers. It
  checks six literal dyadic biclique partitions and their global Walecki
  mergers; five multipartite heavy-cycle peelings and their dense residuals;
  explicit local connectivity witnesses for every edge of eleven Hamming
  products; and 4,200,328 product-template/subset checks of the
  overlap profile and sparse tensorization. Six paired Hamming products
  have 308 actual rank-paid fiber Hamilton cycles, and four odd-dimensional
  pair/triple products have 263 such cycles; the latter use explicit small
  `C_3^3,C_4^3` Hamilton-decomposition fixtures. For even alphabets the
  script checks the one remainder's hypercube components and global codegree
  bound.
* It computes exact rational bridge marginals and edge loads on two
  overlapping communities, verifies three actual simple cycles, and checks
  three full product transition matrices through twice the proposed mixing
  time, including the heat envelope and weighted-tail identity. The small
  two-community fixture **does not meet** the large numerical capacity
  hypothesis. Exact formulas instead certify the capacity and mixing
  hypotheses for two finite `K_4096` examples, including the fully
  overlapping mixed template/bridge certificate in Section 3.3. Neither is
  an asymptotic sampled family. The product log-domain calculations include
  one parameter set meeting its displayed proxy capacity but do not
  construct its enormous graph.
* It checks all 729 two-sheet matching lifts over four base vertices and
  185,895 nonempty lift subsets; 32 arbitrary matching covers of the
  9-vertex torus with 100 actual lifted cycles; and 48 Fano incidence lifts,
  with original strengths recomputed exactly by recursive minimum cuts and
  rank-paid cycle bounds checked. Four monodromy examples, a 30-vertex
  two-hub partition, and a 239-vertex two-hub system with 486 total fine
  support and 108 literal rank-paid cycles are also checked. These tests do
  not replace the infinite proofs or the cited Marcus–Spielman–Srivastava
  theorem used by the projective family.
* The existing `DegreeSample184ResearchVerify.py`,
  `SpectralBridge184ResearchVerify.py`, `OverlapDense184ResearchVerify.py`,
  and `StrengthGlobal184Verify.py` were also rerun successfully. These
  corroborate the cited inputs and model examples, not the new asymptotic
  proof or the universal conjecture.

`Submission/Spec.lean` retained SHA-256
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
