# Correlated markers in sparse reservoirs: a global sampling lemma, not a resolution

## Status

This does **not** prove or disprove `Submission/Spec.lean`, and it gives no
superlinear lower bound for the unrestricted cycle/edge partition number.
It establishes an unconditional, all-graphs sampling/rounding lemma in which
one can force chosen edge-disjoint cycles to meet the reservoir, while retaining
an adaptive hereditary sparsity certificate. A further calculation preserves
approximate cuts outside a small exceptional set under an explicit expansion
hypothesis. These are paper arguments, not Lean formalizations; no priority is
claimed. The final section gives a multiscale, weak-global-expansion example
showing why this does not supply the missing linear **source** selection.

All graphs are finite and simple. `tau(J)` denotes the least number of simple
cycles and singleton edges in an actual edge partition. A hereditary cheapness
bound on an ambient `n`-vertex reservoir means `tau(J)<=Bn` for every actual
edge subgraph `J` of that reservoir. This does not assume that `tau` is
monotone under edge deletion. The only non-elementary inputs are the CFS
locally-sparse partition theorem and the geometric-mean degree-sampling lemma,
with its proof, in `UniversalSampleGap184Research.md`, Section 1. We also use
Lovasz's path/cycle partition theorem and Walecki's odd-clique decomposition.

## 1. Upper-orthant domination permits dependent samples

Fix `0<delta<1`. On every original edge `e=uv` put

\[
 p_e=(d_G(u)d_G(v))^{-\delta/2}.
\]

The independence assumption in Theorem 1 of
`UniversalSampleGap184Research.md` can be weakened as follows. Suppose a
random edge set `R` obeys the **upper-orthant** inequalities

\[
 \Pr(A\subseteq R)\le \prod_{e\in A}p_e
 \quad\text{for every }A\subseteq E(G).                         \tag{1}
\]

For every integer `Q>=1` and `eta>0`, there are `epsilon=delta/16` and
`K=K(delta,Q,eta)` and a sample-dependent exceptional vertex set `Z` such
that

\[
 \Pr(v\in Z)\le\eta d_G(v)^{-Q}\quad(d_G(v)>0),\qquad
 \mathbb E|E_R(Z,V)|\le\eta\sum_{d_G(v)>0}d_G(v)^{1-Q},         \tag{2}
\]

and `R-Z` is `(epsilon,K)`-locally sparse. Isolates are not in `Z`. Thus, for
fixed `a,theta>0`, the raw `R` has, with probability at least `1-theta`, an
alteration of at most `a n` edges and hence is hereditarily cheap in the
ambient sense. In particular this conclusion holds **without independent
edge indicators**.

**Justification.** In the proof of the cited geometric-mean lemma, bad sets
are reduced to minimal bad sets; their sampled induced graph `F` is connected,
has the displayed large minimum degree, and has a bounded-degree spanning
tree. The only point where independence of sample edges is used is the upper
bound for the event `F subset R`, namely the product in its equation (6).
Inequality (1) supplies exactly the same bound for each fixed labeled `F` and
its fixed embedding. The subsequent sum over embeddings, bounded-degree trees,
edge sets and sizes uses only these upper bounds. Thus its same `Z`, constants,
and per-vertex estimate hold. Its deterministic local-sparsity argument,
expectation, and Markov step do not require independence. For example, with
`Q=2` choose `eta<=a theta`; then (2) bounds the expected number of altered
edges by `eta n`. Apply CFS separately to each actual `J-Z` and count its
remaining edges as singletons. No coupling or stochastic domination of the
entire sample by an independent graph is being asserted. For instance, choose
exactly one of two edges uniformly. It obeys (1) with `p_e=1/2`, but it
cannot be coupled as a subgraph of an independent half-sample: the latter
is empty with probability `1/4` while the former is never empty. □

## 2. Forcing all designated groups to be hit

Let `F_1,...,F_t` be arbitrary pairwise edge-disjoint nonempty edge sets of
`G`; write `ell_i=|F_i|`. Choose integers `0<=k_i<=ell_i` satisfying

\[
       k_i/\ell_i\le \min_{uv\in F_i}(d_G(u)d_G(v))^{-\delta/2}. \tag{3}
\]

Independently for each `i`, select exactly `k_i` uniformly random edges of
`F_i`. Sample every edge outside the groups independently with probability
at most its `p_e`, independently of the groups. Let `R` be their union. Then
(1) holds. In particular, if every `k_i>=1`, the very same cheap-reservoir
outcome hits **every** group.

Indeed, if `A` contains `a_i` edges of group `i`, its group inclusion
probability is `(k_i)_{a_i}/(ell_i)_{a_i}` (zero if `a_i>k_i`). This is at
most `(k_i/ell_i)^{a_i}`. Multiplying over independent groups and outside
edge trials proves (1). The sample is generally dependent inside each
`F_i`. For one selected edge per group, the sufficient condition is
`ell_i >= max_{uv in F_i}(d_G(u)d_G(v))^{delta/2}`.

If the groups are the edge sets of edge-disjoint simple cycles and `k_i=1`,
then **exactly one** edge of each cycle lies in the initial reservoir. The
complementary edges of each such cycle form a simple source path, and its
own marked edge closes it; these connectors are pairwise edge-disjoint and
have no interior vertices. The paths themselves may meet at vertices. No
condition on their endpoint load is needed for these particular closings.
If the groups do not cover the whole graph, Lovasz applies independently to
all remaining actual source edges. Importantly, the number `t` of designated
paths is not bounded by this argument. Applying the same marking to an already
chosen family of open paths does not solve the problem: reattaching the marked
edges restores those **open paths**, not cycles, and the remaining endpoints
still need compatible edge-disjoint connections.

### Optional monotone parity and connectivity repair

As in `JointParityLocalLemma184Research.md`, add a spanning forest `T` of `G`
and a parity-correcting forest `F` of `G-(R union T)`. The resulting `R*`
contains `R`, is connected within each original component, and leaves an
even source; if `G` is even then `R*` is also even. At most `2(n-c(G))`
edges are added. Every subgraph of `R*` is still hereditarily cheap: partition
its intersection with `R`, and use the added forest edges as singletons.

The repair can cut a designated source path. Nevertheless all markers
survive. If `k_i=1` initially and `b_i=|E(C_i) intersect R*|`, the source
part of `C_i` consists of at most `b_i` nonempty paths, and
`sum_i b_i <= t+2n`. Grouping those fragments with the removed edges of the
**same original cycle** reconstructs that cycle. This grouping is not a
claim that each fragment has an individual disjoint connector. Neither the
repair nor the grouping makes `t=O(n)`.

## 3. Concentration for quota samples, and a qualified cut guarantee

Let `d=Delta(G)>=2`, put `q=d^{-delta}`, and suppose every group has
`ell_i>=1/q`. Select exactly `k_i=floor(q ell_i)` edges per group and sample
outside edges independently at probability `q`. Then

\[
 1\le k_i,\qquad q/2\le k_i/ell_i\le q.                        \tag{4}
\]

The upper-orthant condition follows also from the bound `p_e>=q`, so the
adaptive reservoir conclusion of Section 1 applies. More explicitly, for
**every fixed** edge set `A`, let `X_A=|R intersect A|` and `mu_A=E X_A`.
Then `q|A|/2<=mu_A<=q|A|`, and for `0<xi<1`,

\[
 \Pr(|X_A-mu_A|>\xi mu_A)\le 2\exp(-\xi^2 mu_A/3).             \tag{5}
\]

In particular,

\[
 \Pr\!\left(X_A<{q|A|\over4}\right)\le e^{-q|A|/16},\qquad
 \Pr(X_A>2q|A|)\le e^{-q|A|/3}.                                \tag{6}
\]

For a proof of (5), a group's contribution is hypergeometric. If `a` of
its `ell` edges are in `A`, Maclaurin's inequality for nonnegative numbers
applied to `a` copies of `z>0` and `ell-a` copies of 1 gives

\[
 E[z^X]\le (1+(a/ell)(z-1))^k
          \le \exp((ka/ell)(z-1)).                              \tag{7}
\]

Multiply over groups and independent outside Bernoulli trials and take
`z=e^lambda`, for either sign of `lambda`; the standard exponential
optimization gives the two Chernoff tails. For the upper bound in (6), use
`mu_A<=q|A|` directly in the positive-`lambda` moment bound. These are
fixed-set inequalities; they do not automatically preserve all cuts.

There is a useful qualified simultaneous conclusion. Define edge expansion

\[
 h(G)=\min_{1\le |S|\le n/2}|\delta_G(S)|/|S|.
\]

For `Q>=1`, suppose

\[
              h(G)\ge16(Q+4)d^\delta\log d.                    \tag{8}
\]

Let `Z_cut` be the union of all `G`-connected sets `S` of order at most
`n/2` for which the sampled cut is outside the interval
`[q|delta_G(S)|/4, 2q|delta_G(S)|]`. The standard rooted connected-set count
at most `(ed)^{s-1}`, (6), and `ed<=d^3` imply

\[
 \Pr(v\in Z_{cut})\le4d^{-Q-4}.                                \tag{9}
\]

In particular `E|Z_cut|<=4n d^{-Q-4}`. For every `S subset V-Z_cut` of order
at most `n/2`, summing over its `G[S]` components gives

\[
 {q\over4}|\delta_G(S)|\le |\delta_R(S)|
                      \le 2q|\delta_G(S)|.                    \tag{10}
\]

The cut on the middle of (10) is a cut in the **raw spanning** `R`, including
edges to `Z_cut`: (10) does not assert the same expansion for `R-Z_cut`, nor
that there are no exceptional vertices. The local-sparsity alteration and
(10) may be required simultaneously by their probability bounds; no
independence of the two exceptional sets is needed. Adding parity/connectivity
forests retains the lower bound in (10), but can change the upper bound.

## 4. A multiscale, weak-expansion stress test

Let even `h` tend to infinity, put `L=floor(log_2(h/2))`, and use `h`
Cartesian factors. For each `j=0,...,L-1` use two factors
`K_{q_j}`, where `q_j=2h^4 2^j+1`; fill the remaining `h-2L` slots with
`K_{q_0}`. Each factor size is odd and occurs an even number of times. Let

\[
 G=\mathop{\square}_{i=1}^{h} K_{q_i},\quad
 n=\prod_i q_i,\quad d=\sum_i(q_i-1).                           \tag{11}
\]

Thus `d<=2h^6`, `min q_i=q_0=2h^4+1>=sqrt(d)`, and there are
`L=Theta(log h)` distinct clique scales with largest/smallest ratio tending
to infinity. Every coordinate fiber is an actual clique; since `q_0` grows,
these graphs violate every fixed local-sparsity condition. A set fixing one
`q_0` coordinate has cut size `(q_0-1)|S|`, so

\[
 h(G)\le q_0-1,\qquad h(G)/d\le1/(h-2L)\to0,
 \qquad h(G)=n^{o(1)}.                                         \tag{12}
\]

The last notation means the displayed **upper bound** is `n^{o(1)}`. On the
other hand the Cartesian-product Laplacian has least positive eigenvalue
`q_0`, so the Rayleigh quotient of a cut gives `h(G)>=q_0/2`. Thus for
`delta=1/2` and fixed `Q`, condition (8) holds for large `h`: the graph is
weakly expanding relative to its degree and its order, but not relative to
the sampled-degree threshold in (8).

Walecki partitions each axis fiber into `(q_i-1)/2` Hamilton cycles. Together
these are pairwise edge-disjoint and partition all of `G`. Their number is

\[
 t=\sum_i {n\over q_i}{q_i-1\over2}
  ={n\over2}\sum_i(1-q_i^{-1})=\Theta(nh).                    \tag{13}
\]

Every cycle has length at least `sqrt(d)`. With **one marker** per original
cycle, Section 2 produces a hereditarily cheap reservoir (after a linear-size
sparsity certificate) and `t` actual source paths, each closed by its own
distinct one-edge link. Yet `t/n -> infinity`; preserving and closing those
particular paths one at a time is not a linear partition. This family is
**not** Lovasz-sized and need not have bounded endpoint load; the example
does not assert that every selected `O(n)`-path family is hard. With the larger
quota sample from Section 3, the same reservoir can additionally be chosen
to satisfy (10) outside `o(n)` exceptional vertices and to hit every cycle,
but individual original cycles may be cut into multiple source fragments.
These are two different sampling choices; they are not silently identified.

The original graph is nevertheless easy by an explicit **global** repacking.
Pair axes of the same size `q`; this is possible by construction. Pair the
same-index Walecki Hamilton cycles of those two factors. On each fixed choice
of all other coordinates, their product is `C_q square C_q`, partitionable
into two Hamilton cycles. Summing over the `(q-1)/2` indices gives
`n(q-1)/q^2` cycles for that pair of axes. All pairs together therefore use
at most

\[
 {h n\over2q_0}<n                                                \tag{14}
\]

simple cycles, covering every edge exactly once. To see the torus switch
without an external product theorem, label its vertices `(x,y) in Z_q^2`.
One Hamilton cycle traverses row `y` in the order
`(1-y+k,y)`, `k=0,...,q-1`, then uses a vertical edge to the next row.
Its complement traverses column `x` in the order `(x,1-x+k)` and then uses
one horizontal edge to the next column. Both visit every vertex once, and
their horizontal and vertical edge sets complement each other exactly.
Finally choose one edge from each cycle in (14): this gives an explicit
**different joint source/reservoir** of fewer than `n` closeable paths and
fewer than `n` reservoir edges. This is a construction for this particular
family, not a universal selection theorem.

## 5. Verification and unresolved step

Run `python3 -B Submission/CorrelatedMarker184Verify.py`. It checks Walecki
and both torus cycles, exact original and globally repacked edge ownership,
actual marked source paths and one-edge links, and the multiscale count for
finite parameters. It checks 5,964 exact hypergeometric upper-orthant and
Maclaurin inequalities; all cuts of two small product graphs; the numerical
expansion threshold for large symbolic parameters; and quota, connectivity,
parity and fragment accounting on two product graphs. It also
checks finite Poisson-binomial tail inequalities. The tests do not prove the
infinite probability lemma, CFS, or Erdős 184.

The remaining universal step is to select or repack the source into `O(n)`
paths/cycles **compatible with a cheap reservoir**, including graphs that do
not satisfy (8), while controlling the actual leftover and the number of
source/connector intersections. Forced markers and cut concentration do not
prove this, and the multiscale example shows the danger of paying once for
every initially designated cycle. Conversely no unrestricted superlinear
lower bound was found. `Submission/Spec.lean` was not edited.
