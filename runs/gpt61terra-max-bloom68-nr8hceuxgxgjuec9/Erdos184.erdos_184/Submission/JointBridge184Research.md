# Joint sparse reservoirs, weighted bridge contraction, and the remaining 184 gap

## Status and results

**The Erdős–Gallai cycle/edge partition conjecture is not proved here.** Nor
is an unconditional linear theorem established for *all* strong spectral
expanders with no relation between order and degree. The theorems below are
paper proofs, conditional on the established inputs listed in §1; the
probabilistic, spectral, and graph arguments are **not Lean formalized**.
There is no literature-wide priority claim. All constants in a class theorem
are independent of the particular graph, its order, and its degree.
`Submission/Spec.lean` is unchanged.

The work targets the joint-choice gap in four ways.

1. **Weighted contraction and a better degree range.** Control the
   probability that *each individual* proposed bridge collides, and use the
   same estimate for source-edge weights as for path counts. This permits
   `ceil(log_2 d)` layers instead of `ceil(log_2 n)`: after these layers,
   the remaining source edges, not merely the remaining paths, total at most
   `n/2`. A saturated-core endpoint reselector has load `O(log log d)`,
   rather than `O(log log n)`, because the erased core has maximum degree
   at most `d`. Combining these observations with the existing sampling and
   bridge estimates gives the following non-circular **restricted theorem**:

   > For every fixed `eta>0`, `kappa>=1`, and `xi>0`, every simple graph
   > `G` on `n` vertices of maximum degree `d`, minimum degree at least
   > `d/kappa`, and absolute normalized nontrivial spectral radius at most
   > `d^(-eta)` satisfies `tau(G)=O_{eta,kappa,xi}(n)` whenever
   > `d >= (ln n)^(2+xi)`.

   More precisely, for fixed `0<delta<1`, the proof permits
   `ln n <= d^((1-delta)/2)`. This improves the exponent `3+xi` obtained
   in `SampleRegularize184Research.md`, without claiming optimality.

2. **A no-global-`n/d` conditional certificate.** A mixed hard/easy edge
   partition, a hereditary cheap reservoir, globally edge-disjoint local
   mixing layers, bounded local endpoint load, and an explicitly displayed
   clipped-incidence heat sum imply `tau(G)=O(n)`, independent of `n/d`.
   The hard graph may consist of a locally sparse part and actual dense
   minimum-degree pieces with total support `O(n)`. The missing part is
   **extracting** this certificate from an arbitrary strong expander.

3. **An adaptive obstruction, not merely prescribed paths.** For a graph
   whose fibers have at most one edge per pair and whose quotient has girth
   `g`, every source path/cycle partition has at least half as many
   inter-fiber paths as odd source cuts; edge-disjoint *individual* closings
   have capacity at most `m_cross/g`. There are even-regular, non-locally-
   sparse strong spectral examples and genuinely locally sparse reservoirs
   with polynomially many fast-mixing spanning layers for which the former
   number exceeds the latter, **for every adaptive source partition**. This
   does not prove a decomposition lower bound: some paths might be paid as
   singletons, repacked, or closed in groups.

   On the same examples there is also a concrete load-two family of `Omega(n)`
   long paths of which only `o(n)` can be linked through the sample. Their
   union is not fixed-parameter locally sparse, but it *is* cheaply
   decomposable by an actual sparse-cross/dense-fiber edge split. This family
   can be completed to an `O(n)`-piece source partition, but the proof does
   **not** claim an exact `n/2`-piece completion or bounded load for the
   added paths.

4. **Two genuine, limited ways out.** A matching-transversal local lemma
   produces a different jointly chosen reservoir and a Lovász-sized,
   load-one, individually closeable source partition on the same structured
   spectral examples, with no `n/d` condition. Separately, arbitrary internal
   fiber graphs can be absorbed at linear cost when complete bipartite
   links follow a fixed-parameter locally sparse base. These are special
   structural theorems, not a universal sparse/dense decomposition theorem.

The exact residual danger is also quantified: for near-regular strong
spectral graphs, a uniform theorem about **every** residual after deleting
very few very long cycles would imply the full Erdős–Gallai conjecture.
That obstruction is to a particular proof shortcut, not to a clever choice
of cycles; in fact the constructed hosts have a separate linear-cost dense
anchor decomposition. At no point is `tau` assumed monotone under edge
removal.

## 1. Conventions and established inputs

All graphs are finite, undirected and simple. A path is simple and nontrivial;
its length is its number of edges. A cycle is simple. `tau(H)` is the least
number of simple cycles and singleton edges in an **edge partition** of `H`.
Pieces may share vertices, but not edges. If `H` has positive degrees, let
`rho(H)` be the largest absolute eigenvalue of its symmetric normalized
adjacency matrix after deleting only one eigenvalue `+1`. Thus extra `+1`
eigenvalues and `-1` are included.

We use the following established results, none of which is the conjecture.

* Lovász: every `n`-vertex graph has an edge partition into at most `n/2`
  simple paths and simple cycles (CFS, *Cycle packing*, arXiv:1310.0632,
  lines 10–16 of `/corpus/src/1310.0632/1310.0632.tex`).
* Conlon–Fox–Sudakov (CFS): for a graph on `v` vertices with maximum degree
  at most `d`,
  \[
     \tau(H)\le C_0 v f(d),\qquad
     f(d)=1+\log_2\log_2(2d+2),                                  \tag{1.1}
  \]
  after adjusting the absolute constant for small degrees. Their stated
  theorem is in terms of average degree, which is at most `d`. For fixed
  `epsilon,gamma`, `(epsilon,gamma)`-local sparsity,
  `e_H(U)<=gamma |U|^(2-epsilon)` for every `U`, implies a linear partition;
  and for fixed `alpha>0`, minimum degree at least `alpha v` also implies
  a linear partition. See CFS lines 25–40 and 212–234. Density is hereditary;
  the partition number is not.
* For fixed `0<delta<1`, sampling each edge of a maximum-degree-`d` graph
  with `q=d^(-delta)` gives a raw reservoir `R`. With probability at least
  `1-2d^(-12)`, there is `D subset R`, `|D|<=n/d^2`, such that `R-D` is
  `(delta/2,16/delta)`-locally sparse. On this *same* event, every actual
  `J subset R` has
  \[
      \tau(J)\le B_\delta n.                                     \tag{1.2}
  \]
  To see (1.2), partition `J-D` using hereditary density and make the
  edges of `J intersect D` singletons. We retain the **raw** `R` for
  routing; physically removing `D` could destroy mixing. The connected-set
  proof is in `DegreeSample184Research.md`, §§1–2.
* The endpoint reselector and conditioned bridge estimates are established
  in `EndpointRebalancing184Research.md` and
  `SpectralBridge184Research.md`, §§2–3. Their relevant ingredients are
  reproduced and sharpened below. The clipped community version builds on
  `SpectralStructure184Research.md`, §2.
* For the structured examples we also use the asymmetric Lovász local lemma,
  Friedman's random-regular eigenvalue theorem, the standard fixed-degree
  random-regular short-cycle Poisson limit (with a moment calculation
  recalled in §5), Walecki's odd-clique Hamilton decomposition, and the
  standard Hamilton-connectedness theorem for minimum degree at least
  `(v+1)/2`.

A warning throughout: `tau(C_3)=1`, whereas deleting one edge leaves a
2-edge path with `tau=2`. To pay a residual we exhibit its actual hereditary
density or an actual partition; a bound on a larger graph is insufficient.

## 2. Weighted halving and the `log d`-layer bridge theorem

### 2.1 Endpoint balancing controlled by maximum degree

Let `P_1,...,P_p` be edge-disjoint simple paths in a maximum-degree-`d`
graph, and set `r=ceil(f(d))` using (1.1). The one-pass saturated-core
algorithm of `EndpointRebalancing184Research.md`, §2, retains at most one
contiguous subpath of each `P_i`, with endpoint load at most `r`. If `S`
is the set of saturated vertices and `D` is the graph of erased edges, then
\[
  r|S|\le2p,\qquad E(D)=E(D[S])\,\dot\cup\,X,\quad |X|\le2p. \tag{2.1}
\]
There are no erased edges entirely outside `S`. The graph `D[S]` itself has
maximum degree at most `d`; by (1.1),
\[
  \tau(D)\le 2p+C_0|S|f(d)\le (2+2C_0)p.                    \tag{2.2}
\]
This uses the **actual** erased graph, not monotonicity of `tau`. The
retained edge sets are disjoint and the endpoint bound is
`r=O(1+log log(d+3))`.

### 2.2 Deterministic layered criterion

Let `G` have maximum degree `2<=d<=n-1`, and fix `kappa>=1`. Suppose
`R subset G` satisfies `tau(J)<=B_R n` for every `J subset R`, and contains
`T=ceil(log_2 d)` pairwise edge-disjoint spanning layers. Suppose each
layer has minimum degree at least `k/2`, degree ratio at most `3kappa`,
and absolute normalized nontrivial spectral radius at most `sigma`, where
`0<sigma<=1/2`. With `r=ceil(f(d))`, assume an integer `L>=1` satisfies
\[
 \sigma^L\le [12\kappa\sqrt{3\kappa}\,n]^{-1},\qquad
 k\ge5120\kappa rL^2.                                          \tag{2.3}
\]
Define `b_kappa=(5/3)sqrt(3kappa)`. Then, with the absolute `C_0` from
(1.1),
\[
\begin{aligned}
 \tau(G)\le{}& (B_R+2+C_0+24b_\kappa)n\\
 &+\frac{8b_\kappa n(\ln d+2\ln2)}{\ln(1/\sigma)}
   +80\kappa L(d+1).                                          \tag{2.4}
\end{aligned}
\]
In particular this is `O(n)` when `B_R,kappa` are fixed,
`ln(1/sigma)=Omega(ln d)`, and `L=O(ln n/ln d)`. All layers and source
paths may be chosen after `R` is exposed; independence between source and
reservoir is not assumed.

**Proof.** Apply Lovász to `G-R`, obtaining `c` cycles and `p` paths with
`c+p<=n/2`, and then §2.1. The old cycles and erasure pieces cost at most
\[
 c+(2+2C_0)p\le (1+C_0)n.                                     \tag{2.5}
\]
At round `j`, let `p_j` be the number of unresolved retained paths and
`W_j` the total number of their source edges. Initially
`p_0<=n/2`, `W_0<=nd/2`; paths are edge-disjoint and entirely outside `R`.

For every unresolved path independently sample, in the current unused
layer, a `2L`-step random walk conditioned on its two endpoints. Mark a
path bad if its proposed walk shares an edge with another proposed walk.
The pointwise mixing and endpoint-load calculation in
`SpectralBridge184Research.md`, (2.6)–(2.8), gives the **individual** bound
\[
 \Pr(i\hbox{ is bad})\le {80\kappa rL^2\over k}\le{1\over64}.  \tag{2.6}
\]
The estimate counts every unoriented traversal, including repeats. Thus for
*any* nonnegative weights `w_i`,
\[
 \mathbb E\!\sum_{i\ {\rm bad}}w_i
      \le {1\over64}\sum_iw_i.                                  \tag{2.7}
\]
Take `w_i=1` and `w_i=|E(P_i)|`. Markov gives failure probability at most
`1/32` for either proposed half-contraction. Let `I_j` count the proposed
walks' visits to their own source paths, including endpoints and repetitions.
If a source path has `a_i` vertices, the conditioned-bridge estimate is
\[
 \mathbb E I_i\le M_i:=6b_\kappa+
 {2b_\kappa\ln a_i\over\ln(1/\sigma)}+
 {20\kappa L a_i\over n}.                                      \tag{2.8}
\]
It uses the *reversed* bridge in the second half. A `sigma^t` bound right
up to the final time is false. Markov makes `I_j<=4 sum_i M_i` fail with
probability at most `1/4`. The union bound therefore gives a positive
probability that all three requirements hold. Fix such an outcome, reject
all bad walks, accept the rest, and use a fresh layer next. Conditionally
on any previous choices,
\[
 p_{j+1}\le p_j/2,\qquad W_{j+1}\le W_j/2.                    \tag{2.9}
\]
Zero families remain zero. After `T` rounds,
\[
 W_T\le {nd\over2\,2^T}\le {n\over2}.                        \tag{2.10}
\]
Pay these **actual unclosed edges** individually. We do not need all
paths to close.

Loop-erase each accepted walk to a simple connector. Accepted connectors
within a round share no edge, connectors from different rounds lie in
disjoint layers, and no connector edge is a source edge. If the connector
and its source path have `s` common vertices, their edge-disjoint union is
connected and even and partitions into at most `s-1` simple cycles; it is
not generally one simple cycle. The old `SpectralBridge184Research.lean`
kernel-checks this splitting statement. The number of these cycles is at
most `1+I_i`, a conservative bound valid even with repeated walk visits.
Different resulting cycles may share vertices but have disjoint edges.

For the cost, `sum_j p_j<=n` and Jensen gives
\[
 \sum_j\sum_{i\ {\rm unresolved}}\ln a_i
 \le \sum_j p_j\ln(nd/p_j)
 \le n(\ln d+2\ln2).                                           \tag{2.11}
\]
The middle expression is interpreted as zero for `p_j=0`; use
`sum_i a_i<=nd` and `p_j<=n/2^(j+1)`. Crucially, the *simultaneous edge
mass* contraction also gives
\[
 \sum_j\sum_i a_i=\sum_j(W_j+p_j)\le nd+n.                    \tag{2.12}
\]
Hence the accepted-cycle cost is at most `p_0+4 sum_j sum_i M_i` and the
visit terms are exactly those in (2.4). Add (2.5), the `W_T<=n/2`
singletons, and a partition of the **actual unused** subgraph of `R` using
`B_R n`. This proves (2.4).

For the asserted asymptotic bound, put `t=ln(n/d)>=0`. Since `n>=d+1`,
\[
 {d\over n}{\ln n\over\ln d}
 = e^{-t}\left(1+{t\over\ln d}\right)
 \le 1+{1\over e\ln2}.                                        \tag{2.13}
\]
Thus `L(d+1)=O(n)` on the stated scale, including when `n/d` is enormous. □

## 3. The `d >= (ln n)^(2+xi)` strong-spectral class

**Theorem 3.1.** Fix `eta>0`, `0<delta<1` and `kappa>=1`. If `G` is an
`n`-vertex simple graph of maximum degree `d>=2`, minimum degree at least
`d/kappa`, and `rho(G)<=d^(-eta)`, then
\[
 \ln n\le d^{(1-\delta)/2}
 \quad\Longrightarrow\quad
 \tau(G)\le C_{\eta,\delta,\kappa}\,n.                       \tag{3.1}
\]
Consequently, for any fixed `xi>0`, the same conclusion holds under
`d >= (ln n)^(2+xi)` with a constant depending on `eta,kappa,xi`.

**Proof.** Bounded `d` is handled by singleton edges. For large `d`, let
\[
 T=\lceil\log_2 d\rceil,\quad q=d^{-\delta},\quad
 \mu=qd/T,\quad M=2nT,\quad
 a=\min\{\eta/2,(1-\delta)/8\}.                               \tag{3.2}
\]
Independently assign each original edge label `0` with probability `1-q`
and label `j` with probability `q/T` for `1<=j<=T`. The nonzero union is
the independent `q`-sample `R`; the layers are edge-disjoint, though not
mutually independent.

The matrix and scalar Bernstein argument in
`SpectralBridge184Research.md`, §3, with this value of `T`, gives
simultaneously for all layers with failure probability at most `2M^(-10)`:
\[
 \|A_j-(q/T)A_G\|\le10\sqrt{\mu\ln M},\quad
 |\deg_j(v)-(q/T)\deg_G(v)|\le10\sqrt{\mu\ln M}.            \tag{3.3}
\]
Put `alpha=10kappa sqrt(ln M/mu)`. Since `T=O(ln d)` and
`ln M=O(ln n)`, hypothesis (3.1) implies
\[
 \alpha\le C\kappa d^{-(1-\delta)/4}\sqrt{\ln d}=o(d^{-a}).  \tag{3.4}
\]
Thus, for large `d`, all layers have minimum degree at least `mu/(2kappa)`,
degree ratio at most `3kappa`, and, by normalized-matrix perturbation and
Weyl,
\[
 \rho(R_j)\le d^{-\eta}+7\alpha\le d^{-a}=:\sigma.            \tag{3.5}
\]
The raw alteration event (1.2) fails with probability at most `2d^(-12)`.
Its intersection with (3.3) is nonempty by the **union bound**; no
intersection of two merely positive-probability events is assumed.

Fix such an outcome, put `k=mu/kappa`, `r=ceil(f(d))`, and take
\[
 L=\left\lceil {\ln(12\kappa\sqrt{3\kappa}\,n)
                    \over a\ln d}\right\rceil
   =O_{\eta,\delta,\kappa}(\ln n/\ln d).                       \tag{3.6}
\]
For a positive constant depending only on the fixed parameters,
\[
 {k\over \kappa rL^2}
 \ge c_{\eta,\delta,\kappa}
       {d^{1-\delta}\ln d\over r(\ln n)^2}
 \ge c_{\eta,\delta,\kappa}{\ln d\over r}\longrightarrow\infty.
                                                                    \tag{3.7}
\]
Hence (2.3) holds for all sufficiently large `d`. Apply (2.4), using
(3.5)–(3.6) and (2.13), to obtain (3.1). If
`d >= (ln n)^(2+xi)`, choose a fixed
`0<delta<xi/(2+xi)` so that `1/(2+xi)<(1-delta)/2`. □

The result is meaningful for both regular and fixed-degree-ratio graphs,
but it is not uniform over all orders for an arbitrarily large degree: the
lower bound in (3.7) need not hold when `ln n` is very large.

## 4. A conditional local sparse/dense routing certificate, without `n/d`

The following is a precise sufficient statement, not an extraction theorem.
Let `G` have maximum degree `d>=2` and `n` vertices. Let `R subset G` be a
reservoir such that every `J subset R` satisfies `tau(J)<=B_R n`. Suppose
`G-R` is edge-partitioned into:

* `c` designated simple cycles/singletons;
* an actual hard graph `D`; and
* edge-disjoint nontrivial simple paths, partitioned into groups indexed by
  `a`, with `sum_a p_a<=n/2`.

Assume `D=D_0 dotcup (dotcup_h D_h)` as actual edge sets, where `D_0` is
fixed-parameter CFS-locally sparse, each `D_h` has minimum degree at least
`alpha |V(D_h)|` for one fixed `alpha>0`, and
`sum_h |V(D_h)|<=C n`. CFS gives `tau(D)<=B_D n`, by decomposing the actual
edge-disjoint pieces. Their supports may overlap.

For each nonempty path group `a`, suppose both endpoints of every path lie
in a community `V_a` of size `v_a`, and its endpoint load in that community
is at most `r_a`. The paths may leave `V_a` internally, and communities may
overlap. Put `T=ceil(log_2 d)`. For each `(a,j)`, `0<=j<T`, suppose there
is a graph `R_(a,j) subset R` on `V_a` and a symmetric stochastic matrix
`P_(a,j)` whose off-diagonal positive entries follow these edges. Holding
is allowed. **All** `R_(a,j)` must be pairwise edge-disjoint globally,
including across different communities. For integers `L_a>=1`, assume
layer-uniform numbers `K_a>0`, `h_(a,s)>=0`, `0<=s<=L_a`, satisfy
\[
 \begin{gathered}
 P_{a,j}(x,y)\le 1/K_a\quad(x\ne y),\qquad
 K_a\ge640r_aL_a^2,\\
 {3\over4v_a}\le P_{a,j}^{L_a}(x,y)\le{5\over4v_a},\qquad
 P_{a,j}^{s}(x,y)\le h_{a,s}.
 \end{gathered}                                                  \tag{4.1}
\]
The pointwise mixing bounds continue to hold at all later times, since the
matrices are doubly stochastic. Define the *initial clipped incidence*
\[
 M_a=\sum_{P_i\ {\rm assigned\ to}\ a}|V(P_i)\cap V_a|.          \tag{4.2}
\]
Then the following bound holds:
\[
 \boxed{\displaystyle
 \tau(G)\le (B_R+B_D)n+c+{n\over2}
 +{80\over3}\sum_a\sum_{s=0}^{L_a}\min(p_a,h_{a,s}M_a).}      \tag{4.3}
\]
In particular, if `c=O(n)` and the displayed heat sum is `O(n)`, the graph
has a linear cycle/edge partition with no global order/degree hypothesis.

**Proof.** In one group and one unused layer, independently propose a
conditioned `2L_a`-step walk per unresolved path. Symmetry, mixing and
endpoint load give, exactly as in `SpectralStructure184Research.md`,
(2.5)–(2.7),
\[
 \Pr(i\hbox{ bad})\le{40r_aL_a^2\over3K_a}\le{1\over48}.      \tag{4.4}
\]
For the unresolved family write `p_j`, source-edge mass `W_j`, and
clipped incidence `M_j`. Apply (2.7) to the three weights `1`,
`|E(P_i)|`, and `|V(P_i) intersect V_a|`. Each proposed half-contraction
fails with probability at most `1/24`. If `I_j` is the total number of
proposed own-source visits, the exact conditioned marginal and its reverse
show
\[
 \mathbb E I_j\le C_j:={10\over3}\sum_{s=0}^{L_a}
 \sum_{i\ {\rm unresolved}}
       \min(1,h_{a,s}|V(P_i)\cap V_a|).                         \tag{4.5}
\]
The event `I_j<=4C_j` has failure probability at most `1/4`. The sum
`3/24+1/4<1`, so a simultaneous outcome exists. Accept noncolliding walks
and continue in a globally unused layer; all three weights halve. The final
unclosed source-edge mass, summed over groups, is at most
`|E(G)|/2^T<=n/2`, and is paid in singletons.

For a fixed heat value `h`, both `p_j` and `M_j` halve. Therefore
\[
 \sum_j \min(p_j,hM_j)\le 2\min(p_a,hM_a).                    \tag{4.6}
\]
Also `sum_i min(1,h m_i)<=min(p_j,h M_j)`. Thus the chosen visit count
summed over all rounds is at most the heat term in (4.3). Loop-erasing a
connector and splitting its even union with the source gives at most the
number of its own-source walk visits in simple cycles: both endpoints are
counted and the actual intersection count is at most the visits. Globally
disjoint layer edges and source/reservoir edge disjointness ensure that
all these cycle edges are disjoint. Add the hard graph, designated pieces,
remaining source singletons, and the **actual unused** reservoir. □

The quantified missing statement is the construction, for an arbitrary
strong expander, of the joint `R`, `D`, paths and local layers satisfying
(4.1)–(4.2) and a linear heat sum. Neither spectral expansion nor a cheap
reservoir alone is proved to supply them. The examples below show why
requiring all prescribed paths to route, or declaring every hard union
locally sparse, is too strong.

## 5. Quotient parity defeats every individually routed source partition

### 5.1 A deterministic parity/capacity lemma

Partition the vertices of a graph `G` into fibers `V_1,...,V_N`. Assume
there is at most one original cross edge between each pair of fibers. Let
`F` be the simple quotient of the cross edges, assume its girth is at least
an integer `g>=3`, and let `m_cross` be the total number of original cross
edges. For any reservoir `R subset G`, put `H=G-R` and let `Z` be the
number of fibers whose `H`-cut has odd cardinality.

**Lemma 5.1.**

1. In *every* edge partition of `H` into simple cycles and nontrivial
   simple paths, at least `Z/2` paths have their two endpoints in different
   fibers. This holds regardless of how the partition is chosen, and counts
   a singleton edge as a length-one path.
2. Any subfamily of these inter-fiber paths admitting pairwise edge-disjoint
   individual links in `R` has size at most `m_cross/g`. Links may meet
   their own source paths internally and need not be shortest.

**Proof.** A cycle crosses each fiber cut an even number of times. The
parity of a path's number of cut edges is the parity of the number of its
endpoints in the fiber. An odd cut therefore has an odd endpoint count.
A path with both endpoints in the same fiber contributes either zero or two
endpoints there; an inter-fiber path contributes one to each of two fibers.
Hence the number of odd fibers is at most twice the number of inter-fiber
paths.

For the second statement take an inter-fiber source path `P` and a simple
reservoir link `Q` with the same endpoints; `P` and `Q` have disjoint edges.
Their union is connected and even. `P` uses a cross edge, and every edge of
an even graph lies on a simple cycle. Choose a simple cycle in `P union Q`
containing a cross edge. Its successive cross edges project to a nonempty
closed trail in `F` with **distinct quotient edges**, since each quotient
edge has only one original cross edge. Every nonempty closed trail contains
a simple cycle, so at least `g` distinct cross edges are used. For distinct
individually closed paths, the source paths and reservoir links form
edge-disjoint unions. The selected cycles consequently have disjoint
cross-edge footprints, giving the bound. □

If some singleton edges are already designated as paid pieces rather than
to-be-routed paths, the parity conclusion applies after counting them as
length-one paths. It only forces
`p_cross + paid_cross_singletons >= Z/2`; it does not force all `Z/2`
paths to be routed. Similarly, closing several source paths together in one
cycle is not prohibited by the lemma.

### 5.2 A strong expander with locally dense fibers and a high-girth quotient

Fix `0<eta<1/2` and `0<delta<1`. For arbitrarily large even `b`, choose an
odd `s~sqrt(b)` with `s-1<=sqrt(b)`, set `B=bs`, and choose an integer
`g>=B^2`. There are arbitrarily large `N` and a `b`-regular graph `L` on
`n=Ns` points partitioned into `N` fibers of size `s` with:

* no `L` edge internal to a fiber and exactly one cross edge per quotient
  edge; the quotient `F` is `B`-regular, simple, and has girth at least `g`;
* every nontrivial adjacency eigenvalue of `L` has absolute value at most
  `3sqrt(b)`.

The choice of `N` may be made so large that, for example,
`ln n >= b^b`.

**Existence.** With `b,s,g` fixed, pair uniformly all `nb` point stubs and
contract each specified group of `s` points. This gives the uniform
`B`-regular configuration on `N` quotient vertices. For fixed `B,g`, the
numbers of quotient loops, parallel-edge pairs, and simple cycles of each
length `3,...,g-1` converge jointly to independent Poisson variables with
means `(B-1)^j/(2j)`, `1<=j<g`, with `j=1,2` interpreted as loops and
parallel-edge pairs. In particular, the probability of no such object tends
to the positive constant
\[
 \exp\!\left[-\sum_{j=1}^{g-1}{(B-1)^j\over2j}\right]>0.   \tag{5.1}
\]
For completeness, this follows by joint factorial moments: vertex-disjoint
chosen `j`-cycles have expected count tending to `(B-1)^j/(2j)`, while an
overlap of distinct short cycles has at least one more edge than vertex and
contributes `O(1/N)` for fixed parameters. The `j=1,2` counts use,
respectively, a pair of stubs at one vertex and two paired stub pairs at
two vertices. Absence of these objects makes the quotient simple with
girth at least `g` and also makes the point graph simple.

Conditional on the point graph being simple, it is a uniform simple
`b`-regular graph. Friedman's theorem says that for fixed `b` all of its
nontrivial absolute eigenvalues are at most `2sqrt(b-1)+1<=3sqrt(b)` with
probability tending to one as `N->infinity`. Thus the probability of a
simple point graph failing this spectral bound is `o(1)`, whereas (5.1)
is a positive constant. Their intersection exists for every sufficiently
large admissible `N`. This argument takes `N->infinity` **after** fixing
`b,s,g`; it does not assert a uniform probability as `b` grows. □

Now add all edges of a clique `K_s` within each fiber, and call the result
`G`. It is simple and `d=b+s-1` regular, with `d` even. Both `L` and the
added clique graph preserve the all-ones orthogonal complement, so
\[
 \rho(G)\le {3\sqrt b+s-1\over b+s-1}
       \le {4\over\sqrt b}\le d^{-\eta}                       \tag{5.2}
\]
for all sufficiently large `b`. For every fixed `epsilon>0,gamma`, this
family eventually violates `(epsilon,gamma)`-local sparsity on an individual
fiber, because `e_G(V_i)=binom(s,2)` and `s->infinity`.

Nevertheless it is explicitly easy. `L` is even, and any simple cycle in
`L` projects to a closed quotient trail with distinct edges, so its length
is at least `g`. Partitioning `L` into simple cycles uses at most
\[
 |E(L)|/g={nb\over2g}={NB\over2g}<{N\over2}.                 \tag{5.3}
\]
Each odd `K_s` has `(s-1)/2` edge-disjoint Hamilton cycles. Hence
\[
 \tau(G)<{N\over2}+{N(s-1)\over2}={n\over2}.                 \tag{5.4}
\]
This is emphatically not a counterexample to Erdős–Gallai.

### 5.3 Odd cuts persist even for a favorable layered sample

Sample `R` with `q=d^(-delta)`. Each original fiber has even cross degree
`B`. Thus the parity of its source cut is the parity of the `B` sampled
cross edges. Let `Z` be the number of odd source cuts. Then
\[
 \mathbb E Z=N\theta,\qquad
 \theta={1-(1-2q)^B\over2}\longrightarrow{1\over2},            \tag{5.5}
\]
because `qB->infinity`. Changing one cross-edge indicator changes `Z` by
at most two; McDiarmid's inequality gives, for large `b`,
\[
 \Pr(Z<N/3)\le e^{-N/(144B)}.                                  \tag{5.6}
\]
Lemma 5.1 then forces at least `N/6` inter-fiber paths in *every* source
path/cycle partition, whereas the capacity of edge-disjoint individual
closings is at most
\[
 {m_{\rm cross}\over g}={NB\over2g}\le {N\over2B}=o(N).       \tag{5.7}
\]
The forced `N/6` is `n/(6s)`, not `Omega(n)` with an absolute constant as
`s->infinity`; nor is it a lower bound on `tau(G)`. Singleton and grouped
closing caveats from §5.1 apply.

The conclusion can be imposed simultaneously with much better reservoir
properties than those of a merely typical raw sample. Set
\[
 T=\bigl\lfloor d^{(1-\delta)/4}\bigr\rfloor,\quad
 a_0=\min\{\eta/2,(1-\delta)/8,1/4\},\quad
 \alpha_0=d^{-a_0}/100,\quad \mu=qd/T.                          \tag{5.8}
\]
For large `d`,
\[
 {\alpha_0^2\mu\over9}\ge10\ln d+\ln T,                     \tag{5.9}
\]
because `1-delta-2a_0-(1-delta)/4 >= (1-delta)/2>0`. Proposition B of
`SampleRegularize184Research.md`, §3, applied to `G`, gives a labeled
`q`-sample event of probability at least `exp(-8n/d^5)` on which:

* the entire raw union `R` is `(delta/2,16/delta)`-locally sparse;
* its `T` spanning layers are pairwise edge-disjoint, have every degree in
  `[(1-alpha_0)mu,(1+alpha_0)mu]`, and have absolute normalized radius at
  most `d^(-a_0/4)`.

The raw density supplies a linear partition for every actual subgraph of
`R`; it is not a claim of `tau`-monotonicity. In particular,
`|E(R)| <= (1+alpha_0)nqd/2 <= nqd` for large `d`.

We can also impose the following two facts, used in §6:
\[
 |E(R)\cap E(L)|<|E(L)|/5,\qquad
 \#\{i:\Delta(R[V_i])>s/4\}\le N/400.                          \tag{5.10}
\]
For small `q`, the first failure has probability at most `e^(-NB/10)` by
a binomial subset/Chernoff bound. A fixed fiber violates the second
condition with probability at most `s(4eq)^(s/4)=o(1)`; the events use
disjoint sets of internal edge variables, so its failure probability is at
most `e^(-N/400)` for large `b`.

It is important to justify the intersection with the *rare* good-layer
event. The sum of the three bad probabilities is at most
\[
 e^{-N/(144B)}+e^{-NB/10}+e^{-N/400}.                          \tag{5.11}
\]
Since `d^5 >> Bs` and `d^5 >> s`, all three exponential rates in (5.11)
eventually exceed `8s/d^5`. Taking `N` still larger makes the sum in
(5.11) strictly less than `exp(-8Ns/d^5)`. Hence a single outcome satisfies
(5.6)'s complementary event, (5.10), global sparse density, and all the
spectral layer conditions. It has the adaptive parity obstruction (5.7).
This is an **existence** intersection; the zero-deletion layer event is not
asserted to hold with high probability when `n` is enormous.

## 6. Many genuinely long demands: dense hard union, but cheap repacking

Continue with an outcome from §5.3. Set `ell=floor(b/5)` and
`p=floor(n/100)`. The following is a construction of **a particular** hard
family; it does not say every possible source partition contains this
family.

### 6.1 Edge-disjoint long paths with globally distinct endpoints

There are `p` edge-disjoint simple paths of length `ell` in `L-R` whose
`2p` endpoints are all distinct. Indeed, (5.10) gives
`|E(L-R)|>(2/5)nb`. Before constructing the next path, delete all previous
path edges and all edges incident with previous endpoints. At most
\[
 p\ell+2pb\le nb/500+nb/50
\]
edges are removed, leaving at least `0.378nb` edges. If repeated deletion
of vertices of current degree `<ell` removed the entire remaining graph,
there would have been fewer than `n ell <= nb/5` edges, a contradiction.
The nonempty remainder has minimum degree at least `ell` and thus contains
a simple path of length `ell`. Its endpoints avoid all earlier endpoints.

Each such path projects to a trail of length `ell` in `F` with no repeated
edge. Since `ell<g`, it cannot repeat a quotient vertex: a repeated vertex
would give a nonempty closed trail of fewer than `g` edges. In fact its
endpoint fibers have quotient distance exactly `ell`: a shorter alternative
path together with the displayed quotient path would contain a cycle of
length `<2ell<g`. In particular, the original path meets its anchor fiber
only at the anchor point.

Orient each path and call one of its endpoints its anchor. All anchors are
distinct. At least `N/200` fibers contain at least `s/400` anchors:
otherwise the number of anchors would be less than
`Ns/200+Ns/400 < floor(Ns/100)` for sufficiently large `n`. At most
`N/400` fibers are bad in (5.10); hence at least `N/400` fibers are both
anchor-rich and internally good.

### 6.2 Extend into the dense fibers without losing simplicity

In every rich good fiber choose
`t=floor(s/400)` distinct anchors and `t` distinct new endpoints outside
the chosen anchors. The unsampled clique has minimum degree at least
`3s/4-1`. Sequentially find `t` edge-disjoint Hamilton paths with these
specified anchor/new-end pairs. Before the last choice its minimum degree
is still at least `3s/4-1-2(t-1) >= (s+1)/2` for sufficiently large `s`;
the standard dense-minimum-degree Hamilton-connectedness theorem applies.
Append each such Hamilton path to its cross path at the anchor. The result
is simple because the cross path had no other vertex in the anchor fiber.
Local Hamilton paths are edge-disjoint within each fiber; cross paths were
edge-disjoint; the two edge types are disjoint.

The resulting family has at least
\[
 {N\over400}\left\lfloor{s\over400}\right\rfloor
 \ge {n\over320000}                                             \tag{6.1}
\]
paths for large `s`. Its endpoint load is at most two: all far cross-path
endpoints are globally distinct, all newly chosen endpoints are globally
distinct, and a vertex can be one of each. Each path's endpoint fibers are
still at distance `ell`, and every reservoir link between its ends must use
at least `ell` reservoir edges. Consequently, pairwise edge-disjoint links
can close at most
\[
 {|E(R)|\over\ell}\le {nqd\over\lfloor b/5\rfloor}
 \le 12qn=o(n)                                                  \tag{6.2}
\]
paths for sufficiently large `b`. Thus `Omega(n)` load-two paths of length
at least `ell` cannot all be individually closed, even though `R` has the
hereditary sparse and fast-mixer properties from §5.3.

### 6.3 Their actual edge union has a linear partition

Inside each selected fiber, the hard-family union is exactly the union of
`t` edge-disjoint Hamilton paths. The `2t` endpoints in that fiber are
pairwise distinct. Its edge count is `t(s-1)=Theta(s^2)`, so the hard union
is not `(epsilon,gamma)`-locally sparse for any fixed parameters as
`s->infinity`. However, every fiber vertex has degree at least
`2t-1>=s/400` for large `s`. The **actual** local union is therefore a
linear-minimum-degree graph, costing `O(s)` pieces by CFS; total fiber support
is at most `n`.

The cross part of the hard union is an actual subgraph of high-girth `L`.
In any graph, a spanning forest contains a `T`-join for its odd-degree
vertices: process each rooted tree from its leaves, selecting the edge to
its parent when the current vertex has odd residual parity. This uses at
most `n` singleton edges and leaves an even graph. Partition the latter
into simple cycles; each has length at least `g`, so there are at most
`nb/(2g)` of them. Therefore the **actual union of the hard paths**, local
and cross parts together, has an `O(n)` simple-cycle/singleton partition.
No inference from `tau(K_s)` to a subgraph has been used.

This is a concrete rigorous instance of a useful alternative: hard
individual routing need not imply a sparse hard union, while dense overlap
can be paid by a genuine dense-fiber decomposition and the remaining cross
part can be paid sparsely. It is not a proof that arbitrary hard paths have
such a split. The hard family has at most the original `p<=n/100` paths.
Applying Lovász to the rest of `G-R` completes it to at most
`n/2+n/100` source pieces, **not shown to be at most `n/2`**. Only the
specified hard subfamily has the stated endpoint-load-two guarantee; the
completion need not have that load.

## 7. A different, jointly chosen reservoir closes the same examples

The following transversal lemma gives an actual joint choice; it is not an
assumption that an arbitrary path family is routable.

**Lemma 7.1 — matching transversal of long edge-disjoint cycles.** Let
`C_1,...,C_m` be pairwise edge-disjoint simple cycles in a graph of maximum
degree `Delta`, with every length `ell_i>=g` for an integer
`g>=max(3,32Delta)`. There is a matching containing one edge from each cycle.

**Proof.** The case `m=0` is trivial; otherwise `Delta>=2`. Independently
choose a uniform edge from every cycle. For every pair of edges
`e in C_i`, `f in C_j`, `i!=j`, that share a vertex, define
a bad event that both were selected. It has probability
`1/(ell_i ell_j)`; assign it local-lemma weight `x=2/(ell_i ell_j)`.
For one cycle index `i`, the total weight of events involving `i` is at
most `4(Delta-1)/g`: each of its `ell_i` edges meets at most
`2(Delta-1)` other edges, and every other cycle has length at least `g`.
An event involving `i,j` depends only on events involving either index, so
the sum of its dependent weights is at most
`8(Delta-1)/g<=1/4`. All weights are at most `1/2`, whence the product of
`1-x` over dependencies is at least `exp(-1/2)>1/2`. Thus the asymmetric
Lovász local lemma condition `Pr(A)<=x(A) product(1-x(B))` holds. Avoiding
all events selects pairwise vertex-disjoint edges, i.e. a matching. □

Apply the lemma to the simple-cycle partition of `L` from (5.3). Here
`g>=B^2>=32b` for large `b`. Let `R_joint` be the selected matching, one
edge per `L` cycle. In `G-R_joint` take each `L` cycle minus its selected
edge as a single simple source path, and retain all clique Hamilton cycles.
The number of source pieces is
\[
 {NB\over2g}+{N(s-1)\over2}<{n\over2}.                         \tag{7.1}
\]
The paths have endpoint load one because `R_joint` is a matching. Each
closes with its own one-edge reservoir link, recreating **one simple
original cycle**; links are disjoint. The reservoir is a matching, hence it
and every subgraph have fixed-parameter local sparsity. This provides a
joint source/reservoir construction with no `n/d` condition, for the same
non-locally-sparse strong spectral family for which the particular sampled
reservoir in §5 cannot close every source partition individually.

A slightly more general deterministic version is immediate. If
`G=D dotcup L`, where the *actual* graph `D` has a known `B_D n` partition
and `L` has maximum degree `Delta` and girth at least an integer
`g>=32 max(Delta,1)`, first remove a forest `T`-join from `L` as at most
`n` singletons. Partition the even remainder into at most
`|E(L)|/g<=n/64` simple cycles, choose one matching
edge from each by Lemma 7.1, and use the rest as load-one source paths.
All of these paths close individually. Hence
`tau(G)<=(B_D+1+1/64)n`. The structural condition on `D` from §4 is one
non-circular way to obtain `B_D`; the theorem does not say an arbitrary
strong expander admits this split.

The matching construction uses an already exhibited cheap partition of this
particular high-girth `L` and of the cliques; it does not manufacture a
cheap partition of an arbitrary graph. Also, cutting a known simple cycle
partition at all `q`-sampled edges and then grouping the segments back into
the original cycles is a valid grouped closure on this example, but the
expected number of source runs is `q(1-q)|E(G)|=Theta(nqd)`, which can be
superlinear. Such a grouping need not be a Lovász-sized individual-closure
certificate.

## 8. Dense-anchor absorption and an exact residual-hardness barrier

### 8.1 Sparse-base complete-link absorption

**Theorem 8.1.** Fix `epsilon in (0,1)` and `gamma>=1`. Let `F` be a
simple `(epsilon,gamma)`-locally sparse graph with no isolated vertices,
on `N` vertices. Replace each base vertex `v` by a fiber `V_v` of the
same size `s>=1` of either parity, put an arbitrary simple graph `H_v`
inside it, and replace every base edge by the complete bipartite graph
between its two fibers. There are no other edges. The resulting graph `G`
has `n=Ns` vertices and `tau(G)<=C_(epsilon,gamma)n`, regardless of the
internal `H_v` and of `N/s`.

**Proof.** Select an edge cover `C` of `F` of size at most `N` by choosing
one incident edge per vertex, and assign each `H_v` to one selected
incident edge. For each `uv in C`, form an actual piece consisting of the
entire `K_(s,s)` link between `V_u,V_v`, plus the internal graph of each
of `u,v` owned by this edge. Every such piece has `2s` vertices and
minimum degree at least `s`; CFS's fixed-linear-minimum-degree theorem
partitions it into `O(s)` cycles/singletons. Each cross edge is in exactly
one anchor piece, each internal edge has exactly one owner, and the total
anchor support mass is at most `2Ns=2n`, even if supports overlap.

The remaining cross links correspond exactly to the actual base subgraph
`F-C`. It is still `(epsilon,gamma)`-locally sparse, so CFS partitions it
into at most `B_(epsilon,gamma) N` simple base cycles and singletons. We
lift each such piece using at most `3s` actual pieces.

First let `s` be odd. For a base simple cycle `v_0,...,v_(ell-1)` and
labels in `Z_s`, use one cycle indexed by each `r in Z_s`. Assign a shift
`a_j(r)` to base edge `v_j v_(j+1)` (indices modulo `ell`):
\[
 \begin{array}{ll}
 \ell\ \text{even}:&(r,1-r)\ \text{followed by pairs }(r,-r),\\
 \ell\ \text{odd}: &(r,r,1-2r)\ \text{followed by pairs }(r,-r).
 \end{array}                                                    \tag{8.1}
\]
In both cases the shifts sum to `1` modulo `s`; for odd `s`, every map
`r -> a_j(r)` is a permutation. For fixed `r`, follow the shifts repeatedly
around the base cycle. One round advances the starting fiber label by one,
so after `s` rounds it is one simple cycle of length `ell*s`, containing
each vertex in those `ell` fibers exactly once. For each base edge, all
`s` shifts occur once as `r` varies, so these `s` lifted cycles partition
all `ell` complete bipartite links.

For even `s`, separate each fiber into `s-1` ordinary labels and one
special point. Apply the odd construction to all ordinary–ordinary links,
using `s-1` simple cycles. The special–special links form one copy of the
base cycle. For each ordinary label separately, the ordinary–special and
special–ordinary links are the bipartite double cover of the base cycle:
one simple cycle of length `2ell` if `ell` is odd, and two simple cycles
of length `ell` if `ell` is even. Distinct ordinary labels have disjoint
mixed edges. Consequently all `ell` complete links are partitioned into at
most `(s-1)+1+2(s-1)=3s-2` simple cycles, each of length at least `ell`.
The case `s=2` includes the odd construction with one ordinary label.

For a singleton base edge, partition its `K_(s,s)` into the `s` shift
matchings. Pair consecutive shifts `(0,1),(2,3),...`; each pair is one
Hamilton cycle because the shift difference is `1`. If `s` is odd, the
one unpaired matching contributes `s` singleton edges, giving `(3s-1)/2`
pieces; if `s` is even, all shifts are paired and there are `s/2` cycles.
Since base pieces have disjoint edges, their lifted pieces do too. Summing
anchor and lifted costs is `O_(epsilon,gamma)(Ns)`. □

The class includes `C_4`-free bases: counting common neighbors gives
`e_F(U)=O(|U|^(3/2))` uniformly for every `U`. The theorem handles
**arbitrary** local graphs by incorporating them into actual dense pieces;
it does not first partition them, and does not delete edges from a known
partition of a supergraph.

### 8.2 Residuals after few very long cycles can encode any graph

Fix `0<eta<1/2`, `epsilon>0`, and `L_0>0`. Consider the following
hypothetical uniform residual property:

> There is `C` such that, whenever an `n`-vertex simple graph `G` has
> maximum degree `d`, minimum degree at least `d/2`, and
> `rho(G)<=d^(-eta)`, **every** residual obtained by deleting at most
> `epsilon n` edge-disjoint simple cycles, each of length at least
> `L_0 d`, has a cycle/edge partition of at most `Cn` pieces.

This property is **equivalent to the full Erdős–Gallai `O(n)` assertion**.
The direction from the full conjecture to the residual property is
immediate because the residual is itself an `n`-vertex graph. For the other
direction, let `H` be an arbitrary `s`-vertex graph with `s>=1`, of either
parity.

Choose a sufficiently large even `b` depending on `s,eta`, then choose
`g` as large as needed. By the random-regular argument in §5.2 with
single-point fibers, there is an arbitrarily large even `b`-regular graph
`F` of girth at least `g` and absolute nontrivial adjacency eigenvalues at
most `3sqrt(b)`. Form the blow-up `G=F[H]`, with an exact copy of `H` in
each fiber and all `K_(s,s)` links for base edges. It has
\[
 bs\le\delta(G)\le d=\Delta(G)\le bs+s-1<2bs.                \tag{8.2}
\]
Let `G_0=F[empty K_s]`. Its normalized adjacency has nontrivial absolute
radius at most `3/sqrt(b)`. Normalizing `G` instead changes the cross-link
matrix in operator norm by at most `1/b`, since each diagonal factor is
within `1/(2b)` of one; the internal adjacency contributes at most `1/b`.
Weyl's inequality gives
\[
 \rho(G)\le {3\over\sqrt b}+{2\over b}\le d^{-\eta}            \tag{8.3}
\]
for sufficiently large `b`, since `d<=s(b+1)` and `eta<1/2`.

The even graph `F` has a simple-cycle partition with at most `Nb/(2g)`
cycles. Lift each base cycle by the all-parity construction in §8.1. This
gives at most
\[
 3s\,{Nb\over2g}={3nb\over2g}\le\epsilon n                     \tag{8.4}
\]
edge-disjoint simple cycles, each of length at least `g>=L_0 d`, provided
`g>=max(3b/(2epsilon),L_0 s(b+1))`. Their union is **exactly every cross
edge**, so deleting them leaves exactly `N` disjoint copies of `H`. Since a
simple cycle or singleton is contained in one component, the residual has
partition number exactly `N tau(H)`. The hypothetical residual property
implies
\[
 N\tau(H)\le C Ns,\qquad \tau(H)\le C s,                        \tag{8.5}
\]
the full conjecture.

This equivalence concerns the **near-regular** strong-spectral class in the
stated property; it is not a proof that the regular-only class is equivalent
to the conjecture. It also does not show that every *choice* of deleted
cycles is bad. For `g>=5`, `F` is `C_4`-free, and Theorem 8.1 gives a
linear partition of the original blow-up `G` for arbitrary `H`. Thus the
obstruction is exactly the unjustified step "any long-cycle clearing leaves
a cheaply decomposable residual"; the original host can be easy even when
that particular residual represents an arbitrary graph.

## 9. What is established and what remains

The weighted layer theorem and the spectral exponent-`2+xi` theorem prove a
new restricted range **without** prescribing arbitrary demands in advance:
the Lovász source partition is chosen after the raw reservoir, bad bridges
are rejected, and residual source edges are actually paid. The conditional
certificate (4.3) allows dense and sparse hard pieces and local routers,
with all numerical budgets stated.

The unresolved universal step is still to prove, from an arbitrary strong
spectral expander (or from an arbitrary graph), an edge-disjoint joint
selection satisfying one of the following without already assuming the
answer:

* a cheap hard graph with a certified actual sparse/dense decomposition,
  plus balanced remaining paths and globally edge-disjoint local layers
  obeying (4.1) and the linear heat sum in (4.3); or
* another grouping/repacking construction giving an actual `O(n)`
  simple-cycle/singleton edge partition.

The examples separate several tempting but false shortcuts:

* A good hereditary reservoir and many spanning polynomial-spectrum layers
  do not imply that **every adaptive source partition** is individually
  closeable through it (§5).
* An `Omega(n)` balanced long-demand family can be ill-routable even when
  its union has substantial dense local overlap; the union need not be
  globally CFS-sparse (§6). Here the overlap is nevertheless paid by actual
  dense pieces, not by short links to the original far endpoints.
* A different joint reservoir can work, and grouping can work, but neither
  is provided for arbitrary inputs by the preceding statements (§7).
* A theorem for every residual of a favorable long-cycle clearing is as
  hard as the full conjecture (§8). `tau` is not deletion-monotone.

For additional context, `SpectralStructure184Research.md` gives overlapping
rank-paid/template certificates and examples beyond static linear-support
sparse/dense block partitions. The present §4 is a sufficient bridge
certificate, not a claim that a universal static split exists.

## 10. Verification and formalization boundaries

`Submission/JointBridge184Research.lean` kernel-checks deterministic
weighted-sum/halving and leftover-edge inequalities; the cut-parity identity
for generic vertex sequences and families of paths and closed trails; and
the combined odd-cut/disjoint-footprint obstruction under explicit abstract
counting hypotheses. Its printed axiom lists contain no `sorryAx`. It does
**not** formalize the identification of those abstract crossing counts
with an arbitrary graph edge partition, the quotient-girth implication, the
CFS or random-regular inputs, the bridge probability estimates, or the class
theorems in this note.
`SpectralBridge184Research.lean` separately checks the actual simple-cycle
partition of two edge-disjoint simple paths by their number of
common vertices.

`Submission/JointBridge184ResearchVerify.py` uses fixed-seed finite graph
and exact-probability tests, including:

* 30,999 weighted/edge-budget arithmetic cases and 324 actual conditioned
  two-step bridge pairs;
* 6,000 saturated-core path families and exact local-lemma bad-event checks;
* 500 source partitions in a `K_7` quotient fixture, with actual links,
  internally intersecting path/link unions, simple-cycle splitting, and
  quotient-crossing budgets; all `2^21` cross samples are also exhausted
  for parity in a toy fixture;
* an explicit long-quotient example with one bad reservoir and a different
  successful matching reservoir;
* odd-fiber Hamilton lifts, 70 all-parity complete-link cycle lifts, four
  exact even-fiber residual deletions on toy bases, anchor edge ownership,
  dense Hamilton-path unions, and a nonmonotone-`tau` example; and
* eleven explicit full partitions of sparse-base complete-link hosts, with
  fiber sizes 1 through 11 and arbitrary local graphs, checking anchor,
  lifted-cycle, and lifted-singleton edge ownership and cycle simplicity.
  The particular finite greedy anchor partitions are not a proof of the
  uniform CFS bound.

The finite fixtures do **not** instantiate the asymptotic high-girth
spectral theorem; log-domain checks are arithmetic, not graph constructions.
The tests do not prove the probabilistic, CFS, LLL or graph theorems. To
reproduce the checks:

```sh
cd /workspace/leanproject
lake build Submission.SpectralBridge184Research
lake env lean Submission/JointBridge184Research.lean
python3 Submission/JointBridge184ResearchVerify.py
sha256sum Submission/Spec.lean
```

The expected unchanged `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
