# Joint parity repair and local-lemma routing for Erdős 184

## Status and exact scope

**This does not prove or disprove** the assertion in `Submission/Spec.lean`.
No unrestricted family with `tau(G)/|V(G)|` unbounded is obtained. The
graph and probability results below are mathematical proofs, not Lean
formalizations; only auxiliary arithmetic and boundary bookkeeping is
kernel-checked separately. No priority claim is made. In particular the
sparse-reservoir class theorems below are not assertions that an arbitrary
graph has the required routing reservoir.

The useful non-circular findings are:

1. Any already exposed reservoir can be made spanning-connected and can be
   made to leave an even source, by *adding* at most two forests. For even
   `G` both the new reservoir and source are even. Every sampled edge and
   every sampled mixing layer survive. The reservoir retains a hereditary
   local-sparsity certificate. This eliminates all odd-cut forcing of
   source paths, but does not by itself route the remaining paths.
2. A local-lemma rounding theorem turns independent random connectors with
   sufficiently small **individual expected collision count** into
   simultaneously edge-disjoint connectors. It also preserves, up to an
   absolute factor, the expected total number of connector/source vertex
   intersections. This permits one mixing layer, rather than geometric
   rejection into many layers, under an explicit capacity hypothesis.
3. As actual restricted linear partition theorems: all graphs with minimum
   pair codegree at least `n^alpha`, fixed `alpha>0`, have `tau=O_alpha(n)`;
   a one-side-near-regular bipartite version allows zero cross-part
   codegrees. More generally, a robust bounded-length **walk condition** in
   the graph of pairs of codegree at least `n^alpha` suffices, even when a
   positive fraction of pairs at every vertex have codegree zero. A concrete
   nonbipartite, triangle-free, sublinear-degree incidence family and all its
   supergraphs satisfy that new condition. Separately, there is an explicit
   **bipartite**, locally sparse reservoir of maximum degree `O(sqrt(n))`
   on every sufficiently large vertex set such that *every supergraph
   containing it* has `tau=O(n)`. These reservoirs need not occur in an
   arbitrary input, and deleting them from constructed cycles is not a valid
   way to solve the original problem.
4. A connected, even, one-cycle reservoir and an even source can still
   have a Lovasz-sized, endpoint-load-2 path partition with
   `Theta(n^2)` edges on paths of which at most two can be individually
   linked. Both the paths and the reservoir are actual edge-disjoint
   subgraphs. The very same graph has an explicit optimal `O(n)` cycle
   partition by regrouping the paths. This is an obstruction to a
   *prescribed* path selection, not a lower bound on unrestricted `tau`.

We use the known Lovasz path/cycle partition theorem, the asymmetric Lovasz
local lemma and its standard conditional-probability corollary, the
Conlon--Fox--Sudakov (CFS) local-sparsity theorem and general
`O(v log log d)` partition bound, and, in the spectral application only,
the conditioned-bridge and sampling estimates cited in Section 5. These are
not the conjecture. A locally sparse graph on `v` vertices, meaning
`e(S)<=K |S|^(2-epsilon)` for every `S` with fixed `epsilon>0,K`, and every
actual subgraph of it have `tau=O_{epsilon,K}(v)`. We never use false
monotonicity of `tau` under edge deletion.

All graphs are finite, undirected and simple. A path or cycle is simple and
nonempty. `tau(G)` is the minimum number of simple cycles and single edges
in an **edge partition**. Vertices may be shared between pieces.

## 1. Monotone, simultaneous parity and connectivity repair

For any graph `G`, any edge set `R_0 subset G`, and any spanning forest
`T` of `G`, put `H_0=G-(R_0 union T)`. In each component of `H_0` its odd
vertices form an even set. Take a spanning forest of `H_0` and the unique
subset `F` of its edges whose odd vertices are precisely those of `H_0`;
leaf elimination constructs it. Define

\[
 R=R_0\cup T\cup F,\qquad H=G-R=H_0-F.                         \tag{1.1}
\]

Then `H` is even, `R` contains all of `R_0`, and `R` is connected on each
component of `G`. If `G` is even then `R` is even too. The added edges are
contained in the union of two forests and

\[
 |R\setminus R_0|\le |T|+|F|\le2(n-c(G)).                       \tag{1.2}
\]

If `R_0` was already connected on each component of `G`, take `T` inside
`R_0` and add just the forest `F`. With `R_0=empty`, (1.1) gives, in every
connected even graph, a connected spanning even subgraph that is a union of
two forests and has at most `2n-2` edges.

More generally, suppose `D subset R_0` has at most `a n` edges and
`R_0-D` is `(epsilon,K)`-locally sparse. Since a forest has at most
`|S|-1` edges in any nonempty `S`, **every** subgraph of `R-D` is
`(epsilon,K+2)`-locally sparse. Consequently every actual `J subset R`
obeys

\[
 \tau(J)\le B_{epsilon,K+2}n+|J\cap D|
           \le(B_{epsilon,K+2}+a)n.                             \tag{1.3}
\]

The full raw `R_0`, including `D`, remains available for routing. In
particular, any previously constructed edge-disjoint spectral layers in
`R_0` remain unchanged as subgraphs. This is a genuine simultaneous repair:
there is no need to delete or re-sample the layers. For an even source,
every vertex set has an even source cut, so the odd-fiber forcing in
`JointBridge184Research.md`, Section 5, no longer applies. It does not
follow that every favorable source partition can be routed; Section 6 gives
an explicit counterexample.

## 2. Independent connectors, collisions, and retained intersection cost

Let `P_1,...,P_p` be edge-disjoint simple source paths, all outside a
reservoir `R`. Independently choose a random simple connector `Q_i subset R`
with the same two endpoints as `P_i`. The distributions may be arbitrary,
may vary with `i`, and are chosen **after** `R` and the source paths. Set

\[
 q_i(e)=\Pr(e\in Q_i),\qquad
 \lambda_i=\sum_{e\in E(R)}q_i(e)\sum_{j\ne i}q_j(e),\qquad
 \lambda=\max_i\lambda_i,                                      \tag{2.1}
\]

with `lambda=0` for the empty path family.

**Collision/visit lemma.** If `lambda<=1/16`, there is an outcome in which
all the connectors are pairwise edge-disjoint and

\[
 \sum_i |V(P_i)\cap V(Q_i)|
 \le e^{4\lambda}\sum_i
          \mathbb E|V(P_i)\cap V(Q_i)|.                         \tag{2.2}
\]

The left side can be replaced by any sum of nonnegative variables, where
the `i`th variable depends only on the independent random input used to
produce `Q_i`, with the corresponding unconditional expectations on the
right. In particular, the individual inputs may be random walks, the
connectors their loop erasures, and the original walk visits may be used as
an upper bound for the intersections.

**Proof.** For each `i<j` and reservoir edge `e`, let `A_ije` be the event
that both connectors use `e`, and omit zero-probability events. Its
probability is `q_i(e)q_j(e)`. The sum of probabilities of all bad events
involving index `i` is exactly `lambda_i`. Events with no shared connector
index are independent. Assign each bad event weight `x_A=2 Pr(A)`. For an
event involving `i,j`, the total weight of its neighbors is at most
`2(lambda_i+lambda_j)<=1/4`; also `x_A<=1/8`. Thus

\[
 x_A\prod_{B\sim A}(1-x_B)\ge 2\Pr(A)(1-1/4)>\Pr(A).
\]

The asymmetric local lemma gives positive probability of no bad events.
For any event `B` depending only on the random input for connector `i`, the
standard conditional local-lemma bound gives

\[
 \Pr(B\mid\text{no bad event})
 \le\Pr(B)\prod_{A\text{ involving }i}(1-x_A)^{-1}
 \le e^{4\lambda}\Pr(B),                                     \tag{2.3}
\]

because the incident weights sum to `2 lambda_i` and
`-log(1-x)<=2x` for `x<=1/2`. This conditional bound follows directly by
conditioning first on the events not involving `i`, which are jointly
independent of `B`, and then applying the usual local-lemma conditional
bound to each remaining event. Sum (2.3) over vertex-membership events, or
use tail sums for a general nonnegative individual cost. The conditional
expectation then yields an outcome satisfying (2.2). All variables and
events are finite. `Moser--Tardos` resampling is optional; no algorithmic
claim for the subsequent CFS partitions is needed.  □

If `Q_i` and `P_i` meet in `s_i` vertices, their connected union is even and
has cycle-space rank `s_i-1`. Its simple-cycle partition has at most
`s_i-1` pieces, because edge-disjoint cycle vectors are linearly independent.
Thus (2.2) controls actual simple-cycle pieces, not just closed walks.

A convenient sufficient condition is a fractional congestion budget. If
`|E(Q_i)|<=ell` always and

\[
 \max_e\sum_i q_i(e)\le {1\over16\ell},                       \tag{2.4}
\]

then `lambda_i<=ell/(16 ell)=1/16`. Alternatively, every simple cycle in
`P_i union Q_i` uses a connector edge, so the resulting cycle count is at
most `ell p`, regardless of intersections.

### A balanced path selection with load two

Every graph `H` on `n` vertices has an edge partition into at most `n`
simple paths with endpoint load at most 2. Attach a private leaf to each
even-degree vertex and apply Lovasz to the augmented all-odd graph. There
are exactly `(n+e)/2` paths, each augmented vertex an endpoint once and no
cycle pieces. Removing the leaf edges leaves at most that many nontrivial
paths. An originally odd vertex has load 1; an originally even vertex has
load 0 or 2. In particular, for even `H` the nonzero endpoint loads are
exactly 2 and the abstract endpoint multigraph is 2-regular, allowing
parallel 2-cycles. This is a path selection derived from Lovasz, **not** a
claim that it has at most `n/2` pieces.

## 3. In-place common-neighbor reservoirs and polynomial codegree

Suppose every pair of distinct vertices has at least `h` common neighbors
in a given reservoir `R`. For each demand path with endpoint load at most
`r`, independently choose one of `h` common neighbors uniformly and use the
two corresponding reservoir edges. For a reservoir edge `uv`, a connector
can use it only when `u` or `v` is a source endpoint; there are at most
`2r` such path-end occurrences, and each chooses the other end with
probability at most `1/h`. Hence (2.4) holds for `ell=2` if

\[
                              h\ge64r.                          \tag{3.1}
\]

The common neighbor may be a vertex of its own or another source path.
If it lies on its own path, the path plus the two new edges splits into at
most two simple cycles; it is not silently called one cycle. Used reservoir
edges remain pairwise disjoint by the local lemma.

Consequently, if every `J subset R` has `tau(J)<=B n` and every pair has
at least 128 common `R`-neighbors, then **every supergraph `G` of `R` on
the same vertices** has a cycle/edge partition of at most `(B+4)n` pieces.
Indeed, add a parity-correcting forest from `G-R`, take the load-two path
partition of the even source, apply (3.1), and partition the actual unused
part of `R`; the forest's unused edges cost at most `n` singletons. If `G`
is even the final singleton subgraph is even, and it can itself be split
into cycles without increasing the piece count. The actual global source
selection occurs after the reservoir and forest are fixed.

**Polynomial-codegree class.** Fix `0<alpha<1`. If an `n`-vertex graph has
at least `n^alpha` common neighbors for every distinct vertex pair, then

\[
                            \tau(G)\le C_\alpha n.               \tag{3.2}
\]

**Proof.** For large `n`, independently sample each edge with
`q=n^(-delta)`, where `delta=alpha/4`. Set
`epsilon=delta/2` and `K=8/delta`. For a fixed `s`-set `S`, a binomial
subset bound gives

\[
 \Pr(e_R(S)>K s^{2-epsilon})\le n^{-4s}.
\]

Indeed, if `t=floor(K s^(2-epsilon))+1` is feasible, then
`e (s^2/2) q/t <= n^(-delta/2)` and `t>=Ks`. A union bound over at most
`n^s` sets for each `s>=2` shows that the raw sample is locally sparse
with probability tending to 1. For each pair, sampled common-neighbor
indicators use disjoint edge pairs, so their mean is at least
`n^(alpha/2)` and Chernoff plus a union bound gives at least
`n^(alpha/2)/2>=128` common neighbors for every pair, with probability
tending to 1. One outcome has both properties. Apply the preceding theorem;
CFS supplies the hereditary cost for the *actual* unused sample. Bounded
`n` is absorbed into the constant. □

This can also be arranged starting with an original Lovasz-sized source:
apply Lovasz to the parity-repaired source, obtaining `c+p<=n/2`, and apply
the saturated-core reselector of `EndpointRebalancing184Research.md` with
load `r=ceil(1+log_2 log_2(2n+2))`. Its globally repacked erased graph costs
`O(n)` by CFS. Since the displayed sampled codegree eventually exceeds
`64r`, (3.1) closes every retained path. The original `c` cycles, erased
pieces, closed paths, and actual unused sample are disjoint. This is the
`n/2` Lovasz route; the preceding load-two proof avoids reselector costs by
allowing up to `n` selected paths. Neither route makes a claim for arbitrary
reservoirs. In particular, nonempty triangle-free graphs have adjacent
pairs with zero codegree, so (3.2)'s hypothesis is not universal.

## 4. A bipartite shared reservoir and an explicit square-root-degree absorber

Let `R` be bipartite with sides `A,B`, both of size at least 2. Suppose all
same-side pairs have at least `h` common neighbors, and degrees on the
`B` side lie in `[d, kappa d]`, where `kappa>=1`. Thus `d>=h`. Let source
paths have endpoint load at most `r`; source paths themselves need **not**
be bipartite.

For same-side endpoints use a uniform common-neighbor two-edge connector.
For opposite-side endpoints `x in A,y in B`, choose uniformly
`u in N_R(y)\{x}`, then uniformly
`w in N_R(x) intersect N_R(u)\{y}`, and use `x-w-u-y`. It is simple. Put
`D=max_{b in B} deg_R(b)<=kappa d`. For an edge `a b`, `a in A,b in B`,
the sum of its usage probabilities over all connectors is at most

\[
 {r\over h}+{r\over h}+{r\over h-1}+{r\over d-1}
 +{rD\over(d-1)(h-1)}
 \le { (4+2\kappa)r\over h-1}.                                 \tag{4.1}
\]

The first two terms are same-side demands. In the 3-edge case the next two
are first and last edges. For the middle edge, its `A` endpoint must be
`u=a` and its `B` endpoint `w=b`; the demand's `A` endpoint must neighbor
`b`. There are at most `r deg_R(b)<=rD` such demands, and each has
probability at most `1/((d-1)(h-1))`. Hence (2.4), with `ell=3`, holds if

\[
             h-1\ge48(4+2\kappa)r.                             \tag{4.2}
\]

All connectors then exist simultaneously and each source/connector union
splits into at most three simple cycles. Combined with the load-two path
selection and a hereditary-cheap reservoir, this gives an actual `O(n)`
partition of every supergraph of `R`. Parity repair adds one forest and
never removes the bipartite routing edges. Same-side codegree is the only
codegree requirement; opposite-side pairs have no common neighbors in `R`.

### Explicit construction, every sufficiently large `n`

Take `t=1154`, `a=floor(n/2)`, `b=ceil(n/2)`. For `n>=14t`, choose the
largest power of two `q>=2` such that
`t k<=a`, where `k=q^2+q+1`. Let the base be the point--line incidence
graph of the projective plane over `F_q`. It has `k` points and `k` lines;
every base vertex has degree `q+1`, two points lie on a unique line, and
two lines meet at a unique point.

By maximality of `q`, `a<4tk` and `b<=4tk`. Replace each point by between
`t` and `4t` clones totaling `a`, and each line by between `t` and `4t`
clones totaling `b`. Join every clone pair over an incident point--line
pair. Call the resulting bipartite graph `R_n`. Then

* every same-side pair has at least `t` common neighbors;
* every degree is in `[t(q+1),4t(q+1)]`, so `kappa=4` and (4.2) holds for
  `r=2`, since `t-1=1153>=48(4+8)2=1152`;
* `Delta(R_n)<=4t(q+1)<=4 sqrt(t n/2)+4t=O(sqrt n)`;
* `R_n` is `(1/2,(4t)^2)`-locally sparse.

For the last point the unblown incidence graph has codegree at most 1, so
any `s` base vertices induce at most `s^(3/2)` edges: count pairs of
neighbors and use Cauchy--Schwarz. Any vertex set in the blow-up meets at
most its own size in base fibers, and each base edge contributes at most
`(4t)^2` edges. Thus CFS applies hereditarily with a constant independent
of `n`. It follows that

\[
 \boxed{\text{for every }G\supseteq R_n,\quad \tau(G)\le Cn,}   \tag{4.3}
\]

where `C` is absolute. This is a concrete joint source/repair construction,
not an assumption of an existing cycle partition. The reservoir has
`Theta(n^(3/2))` edges, so "sparse" here means fixed-parameter **local
sparsity**, not `O(n)` edges. Its square-root maximum-degree order is best
possible for such a balanced all-same-side-codegree reservoir: for any
`x in A`, `h(|A|-1)<=sum_{z in N(x)}(deg(z)-1)<=Delta(Delta-1)`.

The class is not merely the all-pair-codegree or linear-minimum-degree
class. For example, add a complete bipartite graph on half of each side of
`R_n`. The resulting graph remains bipartite, so every cross-side pair has
zero codegree; it has a quadratic-size dense cell, and some vertices still
have degree `O(sqrt n)`. Nevertheless (4.3) applies. No conclusion follows
for an arbitrary graph not containing such an `R_n`.

A related random class follows by the same proof as (3.2): fix `alpha>0`
and `kappa`; if `G` contains a spanning bipartite subgraph with both sides
of size at least 2, same-side codegrees at least `n^alpha`, and degrees on
one side within a factor `kappa`, then `tau(G)=O_{alpha,kappa}(n)`. Sample
that bipartite subgraph with `q=n^(-alpha/4)`. With high probability its
raw sample is locally sparse, its same-side codegrees are at least
`n^(alpha/2)/2`, and its near-regular side retains degree ratio at most
`3kappa` by Chernoff. Apply (4.2) with `r=2`, then repair parity and select
source paths after the sample. This statement permits arbitrary additional
non-bipartite edges in `G`.

## 4.5. Robust walks in the codegree graph

This result allows many zero-codegree pairs and does not require a
bipartition. For a graph `X` and a real `h>0`, let `J_h(X)` be the simple
graph on `V(X)` in which distinct `x,y` are adjacent exactly when they have
at least `h` common neighbors in `X`. For `K>=1` and `0<c<=1`, say that a
spanning subgraph `J subset J_h(X)` has the **`(K,c)` robust-walk
property** if, for every ordered pair of distinct vertices `x,y`, there is
some `1<=k<=K` for which at least `c n^(k-1)` ordered `k`-edge walks of
`J` run from `x` to `y`. Walks may repeat vertices, but consecutive
vertices are distinct. The length `k` may depend on the ordered pair.

**Robust-codegree routing theorem.** Suppose a reservoir `R_0 subset G` on
`n` vertices is hereditarily cheap in the ambient sense: every actual
`J' subset R_0` has `tau(J')<=B n`. Suppose some spanning
`J subset J_h(R_0)` has the `(K,c)` robust-walk property and

\[
                    h\ge128K\left(2+{K-1\over c}\right).       \tag{4.4}
\]

Then `tau(G)<=(B+2K+1)n`. If `G` is even, the same upper bound holds for a
partition into cycles only.

**Proof.** The cases `n<=1` are immediate, so assume `n>=2`. As in
Section 1, add to `R_0` a forest `F subset G-R_0` whose odd-degree set is
that of `G-R_0`. The remaining source is even. Choose its
at-most-`n` paths with endpoint load at most `r=2` using the balanced path
lemma. There is no independence assumption between these paths and `R_0`.

For a source path with endpoints `x,y`, independently select a uniform
`k`-walk `x=v_0,v_1,...,v_k=y` among the at least `c n^(k-1)` available
ones, using the indicated `k=k(x,y)`. For each virtual edge `v_(j-1)v_j`,
choose uniformly from any fixed set of `ceil(h)` common `R_0`-neighbors,
independently given the virtual walk, and replace that virtual edge by the
resulting two-edge walk. Since the codegree is an integer at least `h`,
there are enough choices and the probability of any specified common
neighbor is at most `1/h`. Loop-erase the resulting at-most-`2K`-edge walk
to get a simple connector. Repeated pivots, repeated physical edges, and
intersections with source paths are allowed before loop erasure.

For each internal pivot `v_j` and each vertex `z`, at most `n^(k-2)` of the
chosen virtual walks have `v_j=z`; hence

\[
                   \Pr(v_j=z)\le {1\over cn}.                  \tag{4.5}
\]

Let `p<=n` be the number of paths. For any fixed physical reservoir edge
`ab`, the first physical edge can use it only if the start is `a` or `b`;
these starts contribute at most `2r/h` to the sum of probabilities. The
last physical edge contributes at most another `2r/h`. Every one of the
at most `2K-2` remaining positions is incident to an internal pivot, and
its contribution over all `p` walks is at most `2p/(cnh)`, by (4.5) and the
uniform common-neighbor choice. Counting traversals before loop erasure,
which only overestimates use by the simple connectors, therefore gives

\[
 \max_{e\in E(R_0)}\sum_i\Pr(e\in Q_i)
 \le {4r+4(K-1)p/(cn)\over h}
 \le {4(2+(K-1)/c)\over h}\le {1\over32K}.                  \tag{4.6}
\]

The collision/visit lemma with `ell=2K` produces pairwise edge-disjoint
connectors. Each union of a source path with its connector is even; every
cycle in its simple-cycle partition uses a connector edge, so this union
uses at most `2K` cycles. All unions are edge-disjoint. Partition the actual
unused part of `R_0` in at most `B n` pieces, and pay unused `F` edges as
singletons. This gives `(B+2K+1)n`. If `G` is even, the subgraph of all
singleton edges remaining after the cycles have been removed is even; split
it into cycles without increasing the piece count. □

**Polynomial robust-codegree class.** Fix `0<alpha<1`, integer `K>=1`, and `0<c<=1`.
If `J_(n^alpha)(G)` has the `(K,c)` robust-walk property, then

\[
                      \boxed{\tau(G)=O_{\alpha,K,c}(n).}        \tag{4.7}
\]

Indeed, sample each edge with probability `n^(-alpha/4)`. The simultaneous
Chernoff and local-sparsity argument in Section 3 ensures that, with
positive probability, the raw sample is fixed-parameter locally sparse and
every edge of the *original* good-pair graph has at least
`h=floor(n^(alpha/2)/2)` common sampled neighbors. Preserve the original
`J` as a subgraph of the sampled good-pair graph; it retains all its
witness walks. For sufficiently large `n`, (4.4) holds. CFS supplies the
hereditary cost, and the robust-codegree theorem applies. Finitely many
smaller orders are absorbed into the constant. The sample, parity repair,
and path selection are jointly compatible: the path selection occurs
**after** the reservoir and the forest are fixed.

There is also a route starting from the original `n/2` Lovasz partition,
with global endpoint switching rather than the load-two path lemma. Apply
Lovasz to the parity-repaired source, giving `c_0+p<=n/2`. Use the
saturated-core reselector with
`r=ceil(1+log_2 log_2(2n+2))`; its erased edges are **globally repacked**
at cost at most `(2+2C_0)p`, where `C_0` is the CFS constant in Section 5,
and the retained paths have load at most `r`. The first bound in (4.6)
holds with this `r` and `p<=n/2`, so

\[
             h\ge128K\left(r+{K-1\over c}\right)               \tag{4.8}
\]

is sufficient for simultaneous edge-disjoint connectors. The sampled
`h=floor(n^(alpha/2)/2)` eventually dominates `r=O(log log n)`. All old
cycles and globally repacked erasures cost at most `(1+C_0)n`; all new
connector/source cycles cost at most `K n`. The actual unused sample and
forest are handled exactly as before. This proves the same class theorem
starting from Lovasz's **original** piece budget. It still relies on the
restricted robust-walk hypothesis, not on arbitrary paths or reservoirs.

Two checkable sufficient hypotheses for the robust-walk property are:

* Fix `0<=theta<1/2`. If each vertex has at most `theta n` partners with
  codegree below `n^alpha`, then every pair has at least
  `n-2-2 theta n` common neighbors in the good-pair graph. Thus (4.7)
  applies with `K=2`, `c=(1-2theta)/2` for large `n`. This allows a linear
  number of bad pairs at every vertex, rather than requiring a sublinear
  exceptional maximum degree. A balanced blow-up of the 5-cycle has zero
  codegree at all its edges and has `2n/5` bad partners per vertex.
* Fix `0<beta<1` and `0<gamma<=2`, and suppose the good-pair graph `J` has
  minimum degree at least `beta n` and second-largest normalized adjacency eigenvalue
  `lambda_2(J)<=1-gamma`. Then (4.7) holds with constants depending on
  `alpha,beta,gamma`. This is a condition on the **derived** graph `J`, not
  on the spectrum of `G`. It does not require an absolute spectral gap:
  `J` may be bipartite.

For the second assertion, let `N` be `J`'s normalized symmetric adjacency,
`u_x=sqrt(deg(x)/sum_v deg(v))`, and `M=(I+N)/2`. Put

\[
 K=2+\left\lceil{2\over\gamma}\ln{2\over\beta^2}\right\rceil,
 \qquad c={\beta^{K+1}\over2}.
\]

Since `|| (N-uu^T)e_x ||^2 <= 1/(beta n)`, and every nontrivial eigenvalue
of `M` is in `[0,1-gamma/2]`, for all `x,y` we have

\[
 (N M^{K-2} N)_{xy}\ge u_xu_y-
 { (1-\gamma/2)^{K-2}\over\beta n}\ge{\beta\over2n}.
\]

The left side is a convex combination of `N^k` for `2<=k<=K`. Consequently
some such `k` has `(N^k)_{xy}>=beta/(2n)`. Every summand of `(N^k)_{xy}`
corresponding to a `k`-walk is at most `(beta n)^(-k)`, so there are at
least `(beta^(k+1)/2)n^(k-1)>=c n^(k-1)` such walks. The length may depend
on `x,y`, as allowed. This proves the robust-walk condition, including when
`-1` is an eigenvalue of `N`.

### A sparse-degree incidence-ring example beyond the two-step criterion

For powers of two `q`, let `P` be the `k=q^2+q+1` projective points of
`F_q^3`. The nondegenerate symmetric dot product defines a symmetric
relation `S(u,v)` by `u dot v=0`. Every `u` has `q+1` related points, and
any two distinct `u,v` have exactly one common related point. There is an
absolute point `u` with `S(u,u)`, for example `(1,1,0)` in characteristic
2.

Let `t=q`. Take seven vertex classes indexed by `Z_7`, each consisting of
`t` clones of each projective point. Between consecutive classes `i,i+1`,
join all clone pairs with related point labels; there are no other edges.
Call the graph `X_q`. Put `s=tk`, so `n=7s`. It is connected and
`2t(q+1)`-regular, hence even: any two vertices in a class share a
neighbor, and consecutive classes have edges between them. It is
triangle-free: a triangle would project to one in the 7-cycle. Choosing one
clone of the same absolute point in each class gives an actual 7-cycle, so
`X_q` is nonbipartite. Vertices in one class have at
least `2t` common neighbors; vertices in classes at distance 2 on the
7-cycle have at least `t`; and all other pairs in distinct classes have
zero common neighbors. Thus, for any fixed `0<alpha<1/3` and large `q`,
`J_(n^alpha)(X_q)` is exactly the union of seven class cliques and complete
links between classes at cyclic difference `+/-2`.

The quotient of this good-pair graph is another 7-cycle. It has diameter
3, and choosing intermediate pivots freely in the intervening classes
shows the `(K,c)=(3,1/49)` robust-walk property. Therefore **every**
supergraph of `X_q` on the same vertices has `tau=O(n)` by (4.7), uniformly
in `q`. This is a restricted family, not a universal construction. It is
not covered by the preceding `theta<1/2` corollary: every vertex has
`4n/7` zero-codegree partners. It is also not an all-pair-codegree graph,
its minimum degree is `o(n)`, and it fails every fixed-parameter local
sparsity bound because each related pair of clone fibers induces `K_(t,t)`
with `t->infinity`. Its normalized adjacency has a nontrivial eigenvalue
`cos(2pi/7)` from block-constant eigenvectors, so its spectral radius is
not `d^(-eta)` for any fixed `eta>0`.

Nor can `X_q` contain a spanning bipartite reservoir satisfying the
**two-sided** same-side-codegree hypothesis of Section 4: since `X_q` is
triangle-free, any `X_q` edge whose endpoints lie in one side would
contradict their having a common reservoir neighbor. Both sides would
therefore be independent in `X_q`, making it bipartite. This does not
exclude a different proof using other structural theorems. It demonstrates
that the robust-walk hypothesis is not merely a renaming of the earlier
all-pair or two-sided bipartite hypotheses.

## 5. One spectral layer, including intersection accounting

This section uses the established inputs and notation in
`JointBridge184Research.md`, Sections 1--3, and
`SpectralBridge184Research.md`, Sections 2--3. It is a restricted theorem,
not a solution for all spectral expanders.

Let `G` have `n` vertices and maximum degree `d>=2`. Suppose `R` is
hereditarily cheap in the ambient sense `tau(J)<=B_R n` for every
`J subset R`, and it contains one spanning layer of minimum degree at least
`k/2`, degree ratio at most `3kappa`, and absolute normalized nontrivial
spectral radius at most `sigma<=1/2`. Set

\[
 f(d)=1+\log_2\log_2(2d+2),\quad r=\lceil f(d)\rceil,\quad
 b_\kappa={5\over3}\sqrt{3\kappa}.
\]

If an integer `L>=1` satisfies

\[
 \sigma^L\le[12\kappa\sqrt{3\kappa}\,n]^{-1},\qquad
 k\ge1280\kappa r L^2,                                          \tag{5.1}
\]

then, with `C_0` the absolute constant in the CFS max-degree bound,

\[
\begin{aligned}
 \tau(G)\le{}&(B_R+1+C_0)n\\
 &+e^{1/4}\left[3b_\kappa n+
   {b_\kappa n\ln(d+1)\over\ln(1/\sigma)}+
   10\kappa L(d+1)\right].                                      \tag{5.2}
\end{aligned}
\]

**Proof.** Apply Lovasz to `G-R`; reselect its paths with the degree-`d`
saturated-core lemma. The old cycles and erased graph cost at most
`(1+C_0)n`, while at most `n/2` retained paths remain and their endpoint
load is at most `r`. For every path independently sample the conditioned
`2L`-step bridge in the single layer, then loop-erase it. For each layer
edge the sum of expected **traversals**, including repeats, is at most
`40 kappa r L/k`; see `SpectralBridge184Research.md`, (2.6)--(2.8).
Therefore the individual collision mass in (2.1) is at most
`(2L)(40 kappa r L/k)<=1/16`. This bound is on the sum of pair/edge
collision-event probabilities, not merely on the probability of their
union.

If `a_i` is the number of source vertices, the same bridge estimate bounds
its expected walk visits to the source path by

\[
 M_i=6b_\kappa+{2b_\kappa\ln a_i\over\ln(1/\sigma)}
       +{20\kappa L a_i\over n}.                                \tag{5.3}
\]

Apply (2.2), with walk visits as the individual cost. The loop-erased
connector is simple, its intersections are no more than the walk visits,
and each source/connector union costs at most its intersection count in
simple cycles. Since `sum a_i<=n(d+1)/2` and `p<=n/2`, Jensen gives
`sum ln a_i<=(n/2)ln(d+1)`. Insert these in `sum M_i`, then partition the
actual unused reservoir. This proves (5.2). □

For fixed `eta>0`, `0<delta<1`, `kappa>=1`, put

\[
 a=\min\{\eta/2,(1-\delta)/8\},\qquad c={a\over200\kappa}.
\]

If `G` additionally has minimum degree at least `d/kappa`, original
absolute normalized spectral radius at most `d^(-eta)`, and

\[
 \boxed{\ln n\le c\,{d^{(1-\delta)/2}\ln d\over\sqrt{\lceil f(d)\rceil}},}
                                                                    \tag{5.4}
\]

then `tau(G)=O_{eta,delta,kappa}(n)`. For large `d`, sample edges with
`q=d^(-delta)` and `mu=qd`. The same matrix/scalar Bernstein estimates as
in the cited bridge notes give degree ratio at most `3kappa`, minimum
degree at least `mu/(2kappa)`, and sampled radius at most `d^(-a)` with
failure probability at most `2(2n)^(-10)`. The universal degree-sampling
alteration has failure at most `2d^(-12)`; their intersection has positive
probability by a union bound. Monotone parity/connectedness repair adds two
forests but keeps the original sampled layer, and (1.3) keeps the reservoir
hereditarily cheap. Set

\[
 L=\left\lceil{\ln(12\kappa\sqrt{3\kappa}\,n)\over a\ln d}\right\rceil,
 \qquad k=\mu/\kappa.
\]

For large `d`, `L<=3 ln n/(a ln d)`, and (5.4) with the displayed `c`
forces (5.1). The normalization error is
`O_kappa(sqrt(ln(2n)/mu))=o(d^(-a))`. Finally
`ln(d+1)/ln(1/sigma)=O_a(1)` and `L(d+1)=O_a(n)`; for the latter put
`t=ln(n/d)>=0` and use
`(d/n)(ln n/ln d)=e^(-t)(1+t/ln d)=O(1)`. Bounded `d` costs `O(n)`
singletons. This gives the stated class, with one layer and with all
retained paths closed simultaneously. It adds a logarithmic margin over the
explicit `ln n<=d^((1-delta)/2)` range previously displayed, but it still
requires a degree/order relation. The high-girth capacity examples in the
prior notes show why one cannot discard (5.1) for arbitrary demands.

## 6. Even parity and a cycle reservoir do not make prescribed paths routable

Let `R` be a simple cycle and let an edge-disjoint source `H` be even. For
any partition of `H` into cycles and at least one path, the source endpoint
multigraph `D` has even degree at every vertex. If **all** source paths have
pairwise edge-disjoint connectors in `R`, the union of the connectors is an
even, nonempty subgraph of `R`, and hence is all of `R`. Therefore every
endpoint has load 0 or 2. The load-2 vertices occur around `R` in a cyclic
order, and `D` must be exactly the cycle formed by consecutive such
vertices, with two parallel edges when there are two. Conversely this
condition assigns the disjoint arcs of `R` to the paths. If there are no
source paths, the routing requirement is vacuous. This is an exact
fixed-reservoir criterion; it is not a characterization of a favorable
source selection.

For an explicit family, let `k>=4`, `m=2k+1`, and take the Walecki
Hamilton cycles `C_0,...,C_(k-1)` of `K_m` on
`{infinity} union Z_(2k)`, with

\[
 C_j=(\infty,j,j-1,j+1,j-2,j+2,\ldots,j-(k-1),j+(k-1),j-k).
\]

Put `r=floor(k/4)`,
`a_j=j+r`, `b_j=j+r+k` modulo `2k`. The `a_j` are distinct and occupy one
half of the finite vertices; the `b_j` occupy the other half. Splitting
`C_j` at `a_j,b_j` gives two simple paths, each of length at least `k-1`.
Thus the complete core `H=K_m` is partitioned into `p=2k` paths, with load
2 at every finite core vertex and load 0 at infinity.

Add a private helper `h_v` for each core vertex. In a cyclic order listing
all `a`-side core vertices together, followed by all `b`-side core
vertices, let `R` be the Hamilton cycle
`v_1,h_(v_1),v_2,h_(v_2),...,v_m,h_(v_m),v_1`. Place each helper on the
same side of the cut as its core vertex. Then `R` has exactly two crossing
edges, while every designated source path has endpoints on opposite sides.
Thus at most two paths can be linked through `R` by pairwise edge-disjoint
connectors, even with unrestricted internal intersections. At least
`(2k-2)(k-1)=Theta(n^2)` source edges lie on unlinked paths. Here
`n=2m=4k+2`, `p=2k<=n/2`, both `R` and `H` are even, and `R` is connected
and has only `n` edges.

Nevertheless `G=H union R` has the explicit cycle partition
`C_0,...,C_(k-1),R`. Every core vertex has degree `2k+2`, so the degree
bound proves

\[
                    \tau(G)=k+1=O(n).                            \tag{6.1}
\]

Indeed, for this same single-cycle reservoir, cutting each of the `k>=2`
source cycles at any two endpoints and trying to close all resulting paths
individually can never work: if cut endpoints overlap, some load is at least
4, and if not, `D` is a disjoint union of `k` parallel 2-cycles, whereas
the criterion requires one cycle. Choosing the source cycles themselves,
or switching/repacking across paths, escapes. This is a restriction on a
selection strategy, not a superlinear lower bound.

## 7. Remaining gap and verification boundary

The parity repair is universal, but the local-lemma rounding requires a
**non-circular supply of low-collision connector distributions for the
chosen paths**. Neither a connected two-forest reserve nor the universal
sample guarantees that supply. The explicit bipartite/projective reservoir
and the polynomial-codegree and spectral hypotheses are restricted classes.
The existence of a favorable source selection for an arbitrary `G`, with
sufficient total intersection and hereditary residual budgets, remains
unproved. Conversely, no argument here lower-bounds the unrestricted optimum
superlinearly.

The fixed polynomial threshold in Section 4.5 is not universal, even after
restricting to connected even graphs that are not locally sparse. Fix
`alpha>0`, choose an integer `M` with `alpha(M+1)>1`, and let odd `s` tend
to infinity. Take `m=s^M` disjoint `K_s` graphs, choose one anchor in each,
and connect the anchors in an `m`-cycle. The graph has `n=ms` vertices,
all degrees even, and maximum codegree at most `s+1<n^alpha` for large `s`;
thus its good-pair graph is empty. The growing cliques violate every fixed
local-sparsity condition. Nevertheless, using Walecki inside each clique
and the anchor cycle gives

\[
             \tau(G)=m(s-1)/2+1=O(n).
\]

This is exact: each simple cycle is contained in one clique or is the anchor
cycle, and a nonanchor vertex in each clique has degree `s-1`. It is a
counterexample to a **fixed-global-scale hypothesis**, not to the original
conjecture; it indicates why an actual universal proof must organize the
dense structures on different local scales.

Run `python3 Submission/JointParityLocalLemma184Verify.py` from the project
root. The standard-library verifier checks all 59,810 graph/sample pairs on
up to five vertices (including 4,062 even-host pairs), the exact conditional
collision example, all `2^14-1` vertex subsets of the seven-point/seven-line
incidence base, and actual link-selection fixtures. These include 84
load-two paths in an even 168-vertex host, maximum individual collision mass
`1/18`, three resamplings, and an explicit cycle partition of the unused even
reservoir. A 98-vertex incidence ring has 56 zero-codegree partners per
vertex and its seven virtual-walk types are checked; a bipartite virtual
`K_4,4` tests the lazy-spectrum parity issue. The small ring's actual
collision mass `0.07653` exceeds the lemma's sufficient `1/16` threshold;
the fixture directly finds disjoint connectors and is not claimed to meet
the theorem's coarse sufficient condition. Two connected even clique rings
check the fixed-scale obstruction and its exact optimal piece counts. The
verifier also checks the Walecki trap for `k=4,...,40`, including all edge
ownership and the exact degree lower bound. These finite checks do not prove
the infinite arguments, CFS, the local lemma, or the spectral estimates.

`lake build Submission.RobustWalkCapacity184Research` kernel-checks the
finite-sum collision inequality, the numerical robust-walk capacity bound,
generic parity-difference bookkeeping, and the two-set addition count.
Their printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
The probability theorem, parity-forest existence, and graph class theorems
are **not** formalized there.

`Submission/Spec.lean` was not edited. Its SHA-256 before and after this work
is `c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
