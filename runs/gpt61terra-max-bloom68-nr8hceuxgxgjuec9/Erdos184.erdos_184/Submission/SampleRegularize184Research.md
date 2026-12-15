# Degree-sampled spectral cores and the remaining bridge-routing obstruction

## Status and answer

There is a **positive induced-core theorem**, with no restriction comparing
`n` to `d`. Its proof below uses connected-set concentration, a deletion
cascade, and the Bilu--Linial inverse-mixing lemma. It does **not** substitute
sampled expected degree for an inapplicable parameter in
Le--Levina--Vershynin. Moreover, a related Lovasz-local-lemma argument gives
a *spanning*, locally sparse, fast-mixing sample with positive probability,
and even supplies a controlled number of edge-disjoint spanning mixers.

These facts do **not** by themselves prove a linear cycle decomposition for
every strong spectral expander. In the enormous-order/low-degree range, a
linear family of distant demands can require more edges than the entire
reservoir has. This persists for a particular full Lovasz-sized source
partition on high-girth Ramanujan graphs. It is an obstruction to that routing
strategy, not a counterexample to the cycle decomposition conjecture or to
an intelligently chosen source partition. There is also a rigorous restricted
linear decomposition theorem in Section 6.

All asymptotic constants below may depend on the indicated **fixed** spectral
and sampling exponents, but not on `n`, `d`, or the graph. Theorems A and C
and Proposition B are paper proofs, not Lean formalizations; some cited
path-splitting lemmas have separate formalizations. No efficient algorithm or
priority claim is made. Beyond standard concentration and linear algebra,
the core and restricted-decomposition proofs use the stated inverse-mixing
lemma, the local lemma, Lovasz's path/cycle theorem, and the established
Conlon--Fox--Sudakov (CFS) results; none is the general Erdős–Gallai
conjecture. The bottleneck example additionally uses LPS and Hajnal--Szemeredi.

## 1. Notation and the main result

All graphs are finite, simple, and undirected. For a graph `H` without
isolates, put

\[
 N_H=D_H^{-1/2}A_HD_H^{-1/2},\qquad
 \rho(H)=\max_{i\ge2}|\lambda_i(N_H)|,
\]

where the eigenvalues are in decreasing order, and **only one** eigenvalue
`+1` is omitted. Thus another `+1` or a `-1` is counted. Write `tau(H)` for
the least number of simple cycles and single edges in an **edge partition**.
Thus “cycle decomposition” below allows single-edge pieces. For odd `d`,
a cycles-only partition is impossible and parity forces at least `n/2`
singletons. If `d` is even, the singleton edges of any such partition form
an even graph and can be repartitioned into simple cycles without increasing
the number of pieces.
Set `e_H(S)` for internal edges and `partial_H S` for its cut edges.

**Theorem A -- a high-probability induced core.** Fix `eta>0` and
`0<delta<1`. There is `d0=d0(eta,delta)` such that the following holds for
every `d>=d0` and every `d`-regular `n`-vertex graph `G` with

\[
 \bigl\|A_G-(d/n)J\bigr\|\le d^{1-\eta}.
\]

Retain each edge independently with probability `q=d^(-delta)`, obtaining
`R`, and set `k=qd=d^(1-delta)`. Let

\[
 a=\min\{\eta/2,(1-\delta)/8,1/4\},\quad
 \varepsilon=a/4,\quad \alpha=d^{-a},\quad \alpha_0=\alpha/100.
\]

With probability at least `1-d^(-10)` there is `W subset V(G)` such that,
for the **unmodified induced sample** `H=R[W]`,

1. `|V(G)\W| <= n/d`, hence at most `n` original edges of `G` have an
   endpoint outside `W`;
2. every degree of `H` lies in
   `[(1-alpha-alpha_0)k, (1+alpha_0)k]`, in particular is `Theta(k)`;
3. `rho(H) <= d^(-epsilon)`; in particular `H` is connected and
   non-bipartite for large `d`;
4. for **every** `U subset W`,
   \[
      e_H(U)\le (16/\delta)|U|^{2-\delta/2}.                 \tag{1.1}
   \]
   Consequently, for a constant `B_delta`, every edge/vertex subgraph
   `J subset H` has `tau(J)<=B_delta |V(J)|`.

This is uniform in `n`, including `log n` arbitrarily larger than any fixed
power of `d`. “High probability” means the displayed bound, tending to one
as `d->infinity` **uniformly** over all admissible `n` and `G`; it is not a
claim of `1-o_n(1)` for every fixed `d`. The proof actually gives
`|V\W|<n/(40d)` for sufficiently large `d`. The large threshold `d0` is not
optimized. For bounded `d`, the cycle-decomposition question itself is
trivial at cost at most `dn/2` singleton edges, but Theorem A is an
asymptotic statement about a nonempty, near-spanning mixer.

Property 4 is stronger than just saying that the one reservoir `H` has a
short partition. It is a hereditary *density* statement, so it applies to
the actual unused reservoir after routing. In fact, on the same event every
subgraph `J subset R` of the **raw** sample satisfies
`tau(J)<=(B_delta+1)n`: partition `J[W]` by CFS and pay its at most `n`
other edges individually. This is an ambient-`n` bound, not a stronger
support-size bound for the raw sample. No monotonicity of `tau` under edge
deletion is being assumed.

## 2. Proof of Theorem A: local exceptional sets and a stable core

### 2.1 Two types of local defects

For every `s>=1`, the number of `G`-connected `s`-vertex sets containing a
fixed vertex is at most `(ed)^(s-1)`. One proof uses canonical rooted
spanning trees encoded in the `d` neighbor slots; the number of rooted
`d`-slot trees is `(1/s) binom(ds,s-1) <= (ed)^(s-1)`.

Write `rho=rho(G)<=d^(-eta)`. For `|S|=s<=n/2`, the spectral assumption
implies

\[
 d s(1/2-\rho)\le |\partial_G S|\le ds.                     \tag{2.1}
\]

Indeed, `2e_G(S)<=d s^2/n+rho*d*s`. For sufficiently large `d`, the left
side of (2.1) is at least `ds/3`.

Call a `G`-connected set `S`, `1<=|S|<=n/2`, **cut-bad** if

\[
 \bigl||\partial_R S|-q|\partial_G S|\bigr|
       >\alpha_0 q|\partial_G S|.
\]

Let `Z_c` be the union of all such sets. Put

\[
 A=\alpha_0^2 k/9=d^{1-\delta-2a}/90000.
\]

For a fixed `S`, two-sided Chernoff and (2.1) give probability at most
`2 exp(-A s)`. Since `1-delta-2a>0`, for all sufficiently large `d`,
`A>=30 ln d`. The connected-set count gives, for every vertex `v`,

\[
 \Pr(v\in Z_c)
 \le 2\sum_{s\ge1}(ed)^{s-1}e^{-As}
 \le 4e^{-A}.                                                 \tag{2.2}
\]

Next let `Z_s` be the union of all `G`-connected `S` with

\[
 e_R(S)>K|S|^{2-\delta/2},\qquad K=16/\delta.
\]

The separate degree-sampling calculation in
`Submission/DegreeSample184Research.md`, Section 1, gives

\[
 \Pr(v\in Z_s)<4d^{-15}.                                     \tag{2.3}
\]

For clarity, its key estimate is as follows. With `s=|S|`,
`m=e_G(S)<=s min(s,d)/2`, and `t=floor(Ks^(2-delta/2))+1`, a binomial
subset bound gives, if `t<=m`,

\[
 \Pr(e_R(S)\ge t)
 \le\left[(e/(2K))d^{-\delta/2}\right]^t\le d^{-8s}.
\]

Use `min(s,d)/s^(1-delta/2)<=d^(delta/2)`, `K delta/2=8`, and `t>=Ks`;
if `t>m` the event is impossible. Sum over connected sets of sizes `s>=2`
to get (2.3). This argument does not use any relation between `n` and `d`.

Set `Z=Z_c union Z_s`. From (2.2)--(2.3) and Markov, except with probability
at most

\[
 400d^{1+\delta+a}(e^{-A}+d^{-15})\le d^{-10},                \tag{2.4}
\]

we have

\[
 |Z|\le {\alpha q n\over100d}.                                \tag{2.5}
\]

Here `1+delta+a<2`; increase `d0` if necessary. This bounds vertices, not
only sampled edges. No independence between the two kinds of defect is
needed.

We need two deterministic consequences for **all** `S subset V\Z`:

* If `|S|<=n/2`, then
  \[
   \bigl||\partial_R S|-q|\partial_G S|\bigr|
       \le\alpha_0 q|\partial_G S|\le\alpha_0 k|S|.          \tag{2.6}
  \]
  To see this for disconnected `G[S]`, sum over its components. Their
  `G`-cut edge sets are disjoint and sum to `partial_G S`; the same is
  true in `R`. None of these connected components is cut-bad.
* `e_R(S)<=K|S|^(2-delta/2)` for *every* `S subset V\Z`. Sum the nonbad
  density bounds over the components of `G[S]`, using the superadditivity
  of `x^(2-delta/2)`.

In particular, all vertices outside `Z` have raw sampled degrees in
`[(1-alpha_0)k,(1+alpha_0)k]` by the singleton case of (2.6). Combining
these degree bounds with (2.6) and the spectral internal-edge estimate gives

\[
 e_R(S)\le {k\over2}\left({|S|^2\over n}+\rho|S|\right)
              +\alpha_0 k|S|,\quad
 S\subset V\setminus Z,\ |S|\le n/2.                          \tag{2.7}
\]

This is an inequality about the *raw* sample. It is the key extra input that
prevents an uncontrolled cascade of vertex deletions.

### 2.2 Prune without losing too many vertices

Start with `Z` deleted. Sequentially delete any remaining vertex with at
least `alpha*k` sampled neighbors already deleted. Let `T` denote any
prefix of vertices deleted after `Z`. Charging each deletion to the edges
from that vertex to earlier deletions gives

\[
 \alpha k|T|\le e_R(T,Z)+e_R(T)\le d|Z|+e_R(T).              \tag{2.8}
\]

The last bound uses the **original** degree `d`, not a false independence
assumption about the sampled degree of `Z`.

For large `d`, `rho<=alpha/8`. Whenever `|T|<=alpha*n/4`, (2.7) gives
`e_R(T)<=alpha*k*|T|/4`. Thus (2.8) implies

\[
 |T|\le {4|Z|\over3\alpha q}\le {n\over75d}.               \tag{2.9}
\]

This estimate applies throughout the process. Otherwise take the first
prefix with `|T|>=alpha*n/8`; it still has size at most `alpha*n/4` for
large `d`, because `n>=d+1` and `alpha*n>=8`. Equation (2.9) then
contradicts `|T|>=alpha*n/8`. Set `F=Z union T` at termination and
`W=V\F`. We obtain

\[
 |F|\le (1/100+1/75)n/d< n/(40d).                            \tag{2.10}
\]

At termination each retained vertex has lost fewer than `alpha*k` sampled
neighbors, proving the asserted induced degrees. Because `W` is disjoint
from `Z_s`, (1.1) also holds on `W` without deleting any edge inside `W`.
Every original edge paid for after deleting `F` is incident to a vertex of
`F`, so there are at most `d|F|<=n` of them.

### 2.3 From near-complete cut profile to absolute normalized spectrum

Let `m=|W|`; by (2.10), `m>=d`. Write `H=R[W]` and

\[
 \beta=\rho+\alpha_0+\alpha+1/d\le2\alpha
\]

for large `d`. For every `S subset W`, comparing the raw cut with the cut
after deleting `F`, then using the spectral estimate in `G`, yields

\[
 \left||\partial_H S|-k|S|\left(1-{|S|\over m}\right)\right|
 \le\beta k\min(|S|,m-|S|).                                  \tag{2.11}
\]

The `1/d` term pays the change from the complete-graph benchmark with
`n` vertices to that with `m` vertices. For the smaller side, at most
`alpha*k` cut edges per retained vertex were lost in the pruning. The
complement gives the same bound for the larger side.

Set `B=A_H-(k/m)J`. The degrees and (2.11) imply, for every `S subset W`,

\[
 |{\bf1}_S^t B{\bf1}_S|\le2\beta k|S|.                     \tag{2.12}
\]

For disjoint `X,Y`, polarization gives
`|1_X^t B 1_Y|<=2 beta*k*(|X|+|Y|)`. The absolute row sum of `B` is at most
`3k`; combining the two estimates and taking the geometric mean gives

\[
 |{\bf1}_X^t B{\bf1}_Y|
     \le \sqrt{12\beta}\,k\sqrt{|X||Y|}.                    \tag{2.13}
\]

We use the following **Bilu--Linial inverse-mixing lemma**: if a symmetric
zero-diagonal matrix has absolute row sums at most `M` and disjoint
indicator discrepancy at most `b sqrt(|X||Y|)`, then its operator norm is
`O(b(1+log(M/b)))`. See the statement in
`/corpus/src/math_0312022/lifts.tex:363-375` or
`/corpus/src/1407.2285/simplicial.tex:182-194`. Apply it to
`B+(k/m)I`, whose diagonal is zero. Since `m>=d` and `1/d<=beta`, its
added diagonal has norm at most `beta*k`. Thus

\[
 \|A_H-(k/m)J\|\le Ck\sqrt\beta\log(e/\beta).               \tag{2.14}
\]

This bound controls **both signs**, not just the edge Cheeger constant. It
compares to a rank-one complete-graph benchmark; it is not a claim that the
induced core is a Loewner spectral sparsifier of `G`, nor that its edges
remain independent after the adaptive vertex deletions.
Let `D=D_H`. Then

\[
 N_H=vv^t+D^{-1/2}BD^{-1/2},\qquad
 v=\sqrt{k/m}\,D^{-1/2}{\bf1}.
\]

The first term is positive semidefinite of rank one. Since `D>=(1-alpha-
alpha_0)k I`, Weyl's inequalities give

\[
 \rho(H)\le C'\sqrt\alpha\log(e/\alpha)\le d^{-a/4}
\]

for large `d`. This completes the proof of Theorem A. CFS's hereditary
partition conclusion is `/corpus/src/1310.0632/1310.0632.tex:212-234`.  □

## 3. A favorable spanning sample and many spanning layers

The preceding high-probability theorem is not merely an existence result.
Conversely, allowing an event whose probability can be tiny in `n` gives an
even stronger **zero-deletion** existence statement.

**Proposition B -- simultaneous layers.** Under Theorem A's assumptions,
let `T>=1` be an integer. Independently label each original edge `0` with
probability `1-q`, and label it `j` with probability `q/T` for each
`1<=j<=T`. Let `R` be the union of all nonzero labels, and `R_j` the `j`th
layer. Put `mu=k/T`. If

\[
 {\alpha_0^2\mu\over9}\ge10\ln d+\ln T,                       \tag{3.1}
\]

then, with probability at least `exp(-8n/d^5)`, simultaneously:

* `R` obeys (1.1) on **all** vertices;
* the `T` spanning layers are pairwise edge-disjoint;
* each `R_j` has every degree in `[(1-alpha_0)mu,(1+alpha_0)mu]` and has
  `rho(R_j)<=d^(-a/4)`.

For `T=1`, (3.1) holds for sufficiently large `d`: a spanning, locally
sparse, polynomially mixing reservoir therefore **exists** even when
`n` is enormous. This is not a uniform high-probability no-deletion claim.
The successful event has positive but possibly exponentially small
probability in `n`. The selected layers are outcomes of independent edge
labels; the layer graphs are not claimed to be mutually independent.

**Proof.** For each connected density-bad set as in Section 2 assign local
lemma weight `x_S=d^(-5s)`. For each connected `S`, `s<=n/2`, each layer,
and each of its two cut-deviation tails, assign
`x_(S,j,sign)=d^(-5s)T^(-s)`. The density event has probability at most
`d^(-8s)`; by (2.1) and (3.1), each layer cut event has probability at
most `2 exp(-alpha_0^2 mu s/9)<=d^(-8s)T^(-s)`.

All events depend only on the independent **edge labels** incident to their
centers. Centers at distance at least two use disjoint variables. At any
fixed vertex the total weight of all event centers containing it is at most

\[
 {d^{-5}\over1-ed^{-4}}+
 {2d^{-5}\over1-ed^{-4}/T}<4d^{-5}.
\]

Thus the dependent-event weight sum for an `s`-vertex center is at most
`4(d+1)sd^(-5)<=3s/8`. Since every weight is at most `1/32`, the product of
`(1-x)` over dependencies is at least `exp(-3s/4)`. Each bad-event
probability is at most its `x` times `d^(-3s)<=exp(-3s/4)`.
The asymmetric Lovasz local lemma applies; its lower bound is at least
`exp(-8n/d^5)` because the sum of all weights is at most `4n/d^5`.

For an outcome avoiding all events, the component argument extends the
cut inequalities and the density inequality to arbitrary sets. Apply the
same cut-to-spectrum proof as Section 2.3 with `W=V`, `alpha=0`, `mu` in
place of `k`, and `beta=alpha_0+rho`; for large `d`, `beta>=1/n` and the
result is at most `d^(-a/4)`.  □

In particular, (3.1) is a precise restriction: if `T` is of order `log n`
while `k/T` is tiny, it is not satisfied. Also, the simultaneous favorable
outcome in Proposition B is *not* automatically the high-probability
sample/core from Theorem A.

## 4. Why the LLV core theorem is not directly applicable

Le--Levina--Vershynin, *Concentration and regularization of random graphs*,
formal theorem `/corpus/src/1506.00669/llv-concentration.tex:444-457`,
uses the parameter

\[
 D_{\rm LLV}=\max_{i,j}n p_{ij},
\]

allows reweighting edges incident to at most `10n/D_LLV` vertices, and
bounds the adjacency error by
`C r^(3/2)(sqrt(D_LLV)+sqrt(d'))`, where `d'` is the resulting maximum
degree. For a `q`-sample of an arbitrary `d`-regular support,
`p_ij=q` on support edges and zero otherwise. Consequently

\[
 D_{\rm LLV}=nq,\qquad k=qd,\qquad D_{\rm LLV}/k=n/d.
\]

When `n/d` is huge, the claimed `O(sqrt(k))` deviation does **not** follow
from that theorem: its `sqrt(nq)` term can exceed `k` by an arbitrarily
large factor. Its allowed exceptional count and high-degree cutoff also
scale with `nq`, not with `k`. Replacing `D_LLV` by `k` silently changes
the hypotheses. The earlier LLV adjacency-core expansion likewise uses
`max n p_ij<=D`, not just a maximum or average expected degree; see
`/corpus/src/1502.03049/Expansion.tex:7-13,312-321`. Its initial 90%-core
argument under average expected degree is not the same as its final
`n/D`-exception theorem.

LLV's Laplacian regularization adds a dense positive matrix to the adjacency
matrix; those added pairs need not be edges of `G` and cannot be used as
reservoir links. A principal submatrix of a normalized Laplacian is also
not, in general, the normalized Laplacian of the induced graph after
renormalizing its degrees. The pruning, induced degrees, and bottleneck
control in Theorem A are therefore genuine additional steps. In the dense
support regime `n=O(d)`, the LLV parameter is `Theta(k)` and its conclusions
may be useful, but low-degree cleanup and actual induced normalization
still have to be checked.

## 5. Rare bottlenecks really exist

### 5.1 No raw high-probability or degree-only shortcut

For any `d`-regular host with `d>=2`, a set of at least `n/(d+1)` pairwise nonadjacent
vertices gives independent raw-isolation events, each of probability
`(1-q)^d>0`. For fixed `d` and arbitrarily large `n`, raw isolated vertices
occur with probability tending to one. The density is tiny when `d` is
large, so deleting `O(n/d)` vertices can still be enough.

More importantly, high minimum and maximum sampled degrees alone do not
rule out a tiny bottleneck. Here is a family **inside** the two-sided strong
spectral class. Fix `0<delta<1` and `0<eta<min(delta,1/2)`. Let `F` be a
`d0`-regular non-bipartite LPS Ramanujan graph of arbitrarily large order,
with `d0->infinity` along the LPS degrees. Choose an integer
`s~d0^(1-delta)`, and choose its order `N0` divisible by `s` and so large
that `N0/s>=d0+1`. This is possible, for example, by taking the second LPS
prime `ell` congruent to `1` modulo `4ps`, where `d0=p+1`, and using
Dirichlet's theorem. LPS properties are stated at
`/corpus/src/2009.00554/dihedralv2.tex:585-589`.

Hajnal--Szemeredi equitable coloring partitions `F` into `N0/s` independent
classes of size `s`; see `/corpus/src/1307.4803/dhsz_tm_2013_06_23.tex:28-33,51-54`.
Add a clique inside each class. The resulting simple graph `G` has degree
`D=d0+s-1` and, on the orthogonal complement of the all-ones vector,

\[
 \rho(G)\le {2\sqrt{d0-1}+s-1\over D}
             =O(D^{-1/2}+D^{-\delta})\le D^{-\eta}           \tag{5.1}
\]

for large `D`. Here the added clique graph has operator norm `s-1` and
preserves the all-ones complement. Let `q=D^(-delta)` and
`k=D^(1-delta)~s`.

For a clique class `C`, consider the event that all `binom(s,2)` clique
edges are sampled and exactly one of its `s*d0` outside edges is sampled.
It has fixed positive probability

\[
 q^{\binom{s}{2}}(s d0)q(1-q)^{s d0-1}.                       \tag{5.2}
\]

The conflict graph of classes, where two are adjacent if `F` has an edge
between them, has maximum degree at most `s*d0`; it has an independent set
of at least `(N0/s)/(sd0+1)` classes. The events (5.2) for these classes
use disjoint edge indicators. Taking `N0` sufficiently large at each `d0`,
with probability tending to one at least two occur.

All vertices of such a class have sampled degree `s-1` or `s`, hence lie
in `[k/2,2k]` for large `D`. Under **any** sequential procedure which only
deletes vertices whose current sampled degree is outside this interval,
the whole clique survives: outside deletions cannot remove its internal
clique edges or increase its degree. Its eventual cut has at most one edge.
With two surviving classes, the normalized cut Rayleigh quotient gives

\[
 \lambda_2\ge1-{2\over s(s-1)},                               \tag{5.3}
\]

including the possibility of disconnectedness. Thus the resulting graph
can have every remaining degree `Theta(k)` and still have an absolute
nontrivial eigenvalue tending to one. The sample event is rare, but `n` is
arbitrarily large relative to `D`; Theorem A removes the rare bad classes
within its vertex budget. Formula (5.1) covers the displayed range of
`eta,delta`; no claim is made that this particular example covers all
exponents.

The verifier has a finite analog: a 19-regular host with `rho=9/19`, a
4/5-degree sample, and a one-edge clique cut. It is only an illustration,
not the asymptotic proof.

### 5.2 Two-sided spectrum is essential

A one-sided bound on `lambda_2` alone is insufficient. `K_(d,d)` has
`lambda_2=0`, but every positive-degree induced subgraph is bipartite and
has normalized eigenvalue `-1`. Thus no such core can have absolute
nontrivial radius `d^(-epsilon)<1`. The theorem explicitly assumes the
absolute nontrivial spectrum of the original regular graph.

## 6. What random bridge routing does prove in a restricted range

Here is a non-circular class theorem obtained by combining Proposition B
with the existing layered bridge argument, and using CFS only for established
partition bounds and endpoint balancing.

**Theorem C -- a restricted linear decomposition.** Fix `eta>0`,
`0<delta<1`, and `0<b<(1-delta)/3`. There is a constant
`C=C(eta,delta,b)` such that every `d`-regular `n`-vertex graph satisfying
`rho(G)<=d^(-eta)` and

\[
 \ln n\le d^b                                                 \tag{6.1}
\]

has `tau(G)<=Cn`. For bounded `d`, take all edges as singletons. In
particular, for every fixed `eta,xi>0`, selecting a sufficiently small
fixed `delta` gives a constant `C_(eta,xi)` for the condition
`d >= (ln n)^(3+xi)`. This is not asserted to be best possible or new to
the literature; optimizing a matrix-Bernstein proof may also cover part of
this range.

**Proof and costs.** Let `T=ceil(log_2 n)` and `mu=k/T`. Under (6.1),
`T=O(d^b)` and `log T=O(log d)`. With `a` as in Theorem A,
`1-delta-2a-b>0`, so (3.1) holds for large `d`. Proposition B gives one
outcome with locally sparse raw union `R` and `T` edge-disjoint spanning
layers, each of degree `(1+o(1))mu` and absolute normalized radius at most
`sigma=d^(-a/4)`. Fix that outcome. The source graph `G-R` may now be
chosen or partitioned *adaptively*; no independence from the fixed layers
is needed.

Lovasz partitions `G-R` into at most `n/2` paths and cycles. Reselect at
most one subpath from each path so its endpoint load is at most

\[
 r=O(1+\ln\ln(n+3)),                                         \tag{6.2}
\]

at a total cost `O(n)` cycles/singletons. The one-pass proof is in
`Submission/EndpointRebalancing184Research.md:97-195`: the saturated set
has size at most `2p/r`, all but `2p` erased edges lie inside it, and the
**proved** CFS general `O(u log log(u+3))` bound pays for that inside
subgraph. The reselected paths remain edge-disjoint and outside `R`.

Choose

\[
 L=\left\lceil {\ln(C_1n)\over\ln(1/\sigma)}\right\rceil
       =O_{\eta,\delta}(\ln n/\ln d),                         \tag{6.3}
\]

with `C_1` large enough for pointwise mixing. The degree ratio in each
layer is bounded, so its reversible transition matrix `P` has stationary
probabilities `Theta(1/n)` and
`|P^t(x,y)-pi(y)|<=C sigma^t`. In one fresh layer, independently sample
for every unresolved path a `2L`-step walk **conditioned** on its two
endpoints. The denominator is bounded below by a constant multiple of
`pi(y)`. Bounded endpoint load and reversibility give expected traversal
load `O(rL/mu)` on each edge, and the chance that one proposed bridge shares
an edge with another is `O(rL^2/mu)`. If

\[
 \mu\ge C_2 rL^2,                                             \tag{6.4}
\]

a simultaneous Markov argument chooses bridges that close at least half
the unresolved paths, while controlling their total visits to their own
source paths. Repeat in fresh, edge-disjoint layers; `T` rounds suffice.
The detailed nonregular bridge calculation is in
`Submission/SpectralBridge184Research.md:174-345`. The logarithmic-load
constant in that criterion can be replaced by the `r` in (6.2), since its
proof uses only the endpoint-load bound and the linear erasure cost.

The capacity condition is satisfied: from (6.1)--(6.3),

\[
 {rL^2\over\mu}
 \le C_{\eta,\delta}\,
 { (\ln n)^3\ln\ln(n+3)\over d^{1-\delta}(\ln d)^2}
 =o(1).                                                        \tag{6.5}
\]

The strict inequality `3b<1-delta` makes this uniform; `n>=d+1` and
`ln ln(n+3)=O(ln d)` under (6.1).

A bridge and its source need not form **one** simple cycle. Loop-erase the
bridge; if the resulting connector and source meet at `s` vertices, their
edge-disjoint union is even with cycle rank `s-1` and partitions into at
most `s-1` simple cycles. For a source path with `a_i` vertices, the
conditioned bridge's expected visits to that source are

\[
 O\!\left(1+{\ln a_i\over\ln(1/\sigma)}+{L a_i\over n}\right).\tag{6.6}
\]

Use the reverse bridge for the second half; a `sigma^t` bound all the way
to the final endpoint would be false. Across rounds the path counts halve,
and the edge-disjoint source paths satisfy `sum_i a_i<=nd`. Jensen and a
geometric sum yield total visit/cycle cost

\[
 O\!\left(n+{n\ln d\over\ln(1/\sigma)}+
          Ld(1+\ln(n/d))\right)=O_{\eta,\delta}(n).           \tag{6.7}
\]

For the last term write `x=ln(n/d)>=0` and use
`d/n=e^(-x)`, `L=O((ln d+x)/ln d)`; the resulting exponential times a
quadratic polynomial is uniformly bounded. Finally, the *actual unused*
subgraph of `R` satisfies (1.1), so CFS pays `B_delta n`, not one singleton
per unused reservoir edge. All pieces are edge-disjoint and exhaust `G`.
This proves Theorem C.  □

Theorem C is restricted: for fixed `delta` it needs
`d^(1-delta)` to dominate approximately `(ln n)^3` up to log factors. In
particular it does **not** handle `d` far below `ln n`. The `T`-layer
construction in Proposition B is an existence event, not a claim that a
single high-probability core from Theorem A has those layers. Intersecting
`T` independently produced `O(n/d)` exceptional sets would also cost
`O(Tn/d)` vertices and potentially `O(Tn)` original edges, not `O(n)`.

## 7. Why the unrestricted cycle theorem does not follow

### 7.1 An immediate edge-budget obstruction

Suppose any near-spanning core `W` has a reservoir of maximum degree at
most `2k`. For an integer `ell>=1`, every radius-`ell-1` ball in the host
has at most `2d^(ell-1)` vertices. Greedily pair vertices of `W` at host
distance at least `ell` until at most this many remain. If
`n>>d^ell`, this gives `Theta(n)` disjoint endpoint pairs. Every connector
for such a pair, even one of arbitrary length, uses at least `ell` distinct
reservoir edges. Since the entire reservoir has `O(nk)` edges, at most

\[
 O(nk/\ell)                                                   \tag{7.1}
\]

pairs have edge-disjoint connectors. Choose, for instance,
`ell=floor(sqrt(kd))`; then `ell/k=d^(delta/2)(1+o(1))`, and if
`n>>d^ell`, only `o(n)` of the `Theta(n)` load-one pairs can be linked.
Strong spectral graphs with arbitrarily large order for fixed degree exist,
so this is compatible with arbitrarily good original and core normalized
spectra. It is an arbitrary-demand obstruction; the pairs have not here
been shown to be endpoints of a Lovasz partition of the complement.

### 7.2 The obstruction can use actual complement source paths

The earlier independent argument in
`Submission/SpectralBridge184Research.md:568-698` proves the following
stronger assertion. For even `d->infinity`, girth `g>100d`, and an
independent `q=d^(-delta)` sample `R`, with probability `1-o(1)` the
complement `G-R` has an actual edge partition into fewer than `n/2` simple
paths and cycles, with endpoint load one, containing `c n` paths whose
endpoints are at host distance at least `d/2`, for an absolute `c>0`.
The same event has `|E(R)|<=qnd`. Consequently, at most `2qn=o(n)` of
those paths can be closed by pairwise edge-disjoint paths in `R`.

Briefly, randomly pair incident complement edges at each vertex, leaving
one unpaired exactly at odd-degree vertices. The parity is odd with
probability tending to `1/2`, and on a fresh incoming edge the stopping
hazard is between constants times `1/d`. High girth makes a constant
fraction of starts trace simple geodesic terminal paths of length between
`d/2` and `d`; a bounded-dependence variance estimate and the Moore bound
make their number linear. Loop-erasing the other transition trails produces
simple paths and cycles; at most `nd/(2g)<n/200` cycles are needed, and
the odd endpoints are fewer than `3n/4` with high probability. Hence the
whole partition fits below `n/2`. The endpoint reselector keeps this
particular load-one family unchanged. The distance and edge count give the
routing bound directly.

Non-bipartite LPS graphs have `d=p+1`, absolute nontrivial eigenvalues at
most `2sqrt(p)`, and arbitrarily large girth as the second prime grows;
see `/corpus/src/2009.00554/dihedralv2.tex:585-589`. They satisfy
`rho(G)<=d^(-eta)` for every fixed `eta<1/2` at large `d`. The high-girth
examples are themselves C4-free and are already linearly decomposable by
the CFS local-sparsity theorem. Thus this is **not** a counterexample to a
linear cycle partition. It rules out closing every path of this particular
valid source partition using the sampled reservoir. A different source
partition, global repacking of paths, or deletion of exceptional vertices
may avoid the obstruction; deleting `O(n/d)` vertices can affect many
length-`Theta(d)` paths, so the above fixed-partition conclusion must not
be transferred silently to the post-deletion instance.

Also, even abstractly, `T=Theta(log n)` edge-disjoint spanning layers each
of positive minimum degree require `T<=Delta(R)=O(k)`. When `log n>>k`,
this particular layer scheme is impossible. Reusing a single core after
arbitrarily deleting previously used routing edges does not automatically
preserve its spectral bound. Theorem A removes the spectral concentration
obstacle, **not** these capacity, source-selection, and residual-mixer
obstacles.

## 8. Verification and scope

From `/workspace/leanproject`, run

```text
python3 Submission/SampleRegularize184ResearchVerify.py
```

The verifier requires NumPy and NetworkX; the run here used versions 2.5.2
and 3.6.1 respectively. It exhausts all 1,536 samples of the triangular prism and `K5`
with two **toy** density thresholds, and runs 4,000 fixed-seed `K8` toy
samples. It checks 227,451 all-set cut/internal-edge implications, 300
cases involving disconnected host-induced sets, 280,436 core
sparsity/cut/quadratic identities, 98,564 disjoint discrepancy inequalities,
39 rank-one spectral checks, and nonempty exceptional sets and deletion
cascades. It separately checks the 50-vertex bottleneck fixture, the local
lemma weight arithmetic for `2<=d<=1000` and four layer counts, 60 exponent
cases, and a log-domain parameter illustration of Theorem C's degree scale
that fails the prior exponent-16 sufficient condition. The latter constructs
no graph and does not certify hidden constants. The toy parameters do **not**
satisfy the very large asymptotic `d0`. Finite and floating-point checks do
not prove the concentration, LLL, inverse-mixing, or graph theorems. The existing
`DegreeSample184ResearchVerify.py` and `SpectralBridge184ResearchVerify.py`
were also rerun successfully; they test the cited repair and bridge inputs,
not the new asymptotic conclusions.

The local corpus snapshot predates some later arXiv work; the literature
comparison is to the cited source statements, not a claim to have exhausted
all later results. The unconditional all-`n` linear cycle decomposition for
the strong-spectral class is **not established here**, and neither is the
general Erdős–Gallai conjecture. `Submission/Spec.lean` was not edited.
