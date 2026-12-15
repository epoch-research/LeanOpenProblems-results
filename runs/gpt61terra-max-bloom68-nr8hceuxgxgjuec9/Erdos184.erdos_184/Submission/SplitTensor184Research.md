# Tensor powers of the odd split seed: a uniform decomposition

## Status

This is a paper proof and a collection of independently checkable finite
certificates; it is not a Lean formalization. `Spec.lean` has **not** been
changed. The formerly surviving family in `Product184Research.md` is **not**
a counterexample to a uniform linear cycle/edge decomposition bound.

Let `p >= 3` be any odd integer, not necessarily prime, and `k >= 1`. Write

\[
 F_p=K_p\vee\overline K_{p^2},\qquad
 G_{p,k}=F_p^{\times k},\qquad
 g=p(p+1),\quad D=g-1,\quad n=g^k.
\]

The product is the direct (tensor) product. As in the specification,
`tau(G)` is the minimum number of pieces in an **edge partition** into
simple cycles and singleton edges; cycles may share vertices but not edges.
The construction below gives, simultaneously for all `p,k`,

\[
 \boxed{\tau(G_{p,k})\le {3n\over2}+
       \bigl({11\over2}+2\log_2 n\bigr)n^{1-\delta_*}
       \le {3n\over2}+\bigl({11\over2}+2\log_2 n\bigr)n^{237/238}
       <257n.}                                                     \tag{1}
\]

Here, with natural logarithms and binary entropy `H` in nats,

\[
 \theta_*={\ln3\over\ln3+\ln11},\quad
 H(x)=-x\ln x-(1-x)\ln(1-x),\quad
 \delta_*={\ln4-H(\theta_*)-(1-\theta_*)\ln3\over\ln12}
          >{1\over238}.                                           \tag{2}
\]

For orientation only, `theta_* = 0.314202749273...` and
`delta_* = 0.004204139867...`; the proof of `delta_*>1/238` below uses exact
integer inequalities, not these approximations. The leading constant is
asymptotically sharp **uniformly over the entire two-parameter family**:

\[
 \limsup_{\substack{p\ \mathrm{odd},\ k\ge1\\ [p(p+1)]^k\to\infty}}
 {\tau(G_{p,k})\over n}={3\over2}.                                \tag{3}
\]

The upper limit follows from (1); the seed `k=1`, `p -> infinity`, gives
`tau(F_p)/n -> 3/2`. This says neither that the original unrestricted
Erdos--Gallai problem is solved nor that `tau(G_{p,k})/n -> 1` for each
fixed `p`. The latter is still open here, although the lower bound below
tends to 1 for every fixed `p`.

The upper-bound proof actually works for **every integer `p>=3`**, even as
well as odd; oddness is needed for the parity lower bounds and exact seed
formula below. The proof uses only twin classes, complete-bipartite
decompositions, binomial bounds, and elementary cycle peeling. In particular
it does not rely on the
previous workspace's unbalanced-bipartite/path-reservoir theorem, a spectral
expander theorem, or an optimizer. Those other approaches and their scope
are discussed in Sections 6--8.

## 1. Two elementary partition lemmas

**Bicliques.** For positive integers `a,b`,

\[
 \tau(K_{a,b})\le {3\over2}\bigl(a+b-\gcd(a,b)\bigr).             \tag{4}
\]

To construct the partition, repeatedly let `s` be the smaller current side,
choose `s` vertices from the larger side, partition the resulting `K_{s,s}`,
and remove those `s` vertices from the larger side. For `s` even, the
square has `s/2` Hamilton cycles. For `s` odd, it has `(s-1)/2` Hamilton
cycles and one perfect matching, i.e. `s` singleton edges. Explicitly, if
its sides are indexed by `Z/sZ`, pair consecutive matching offsets `r,r+1`
to obtain the cycle

\[
 L_0,R_{r+1},L_1,R_{r+2},\ldots,L_{s-1},R_r,L_0.
\]

If `s` is odd, the unmatched offset is `s-1`. Each square therefore costs
at most `3s/2` pieces. The sums of the side lengths decrease by `s` per
square, and the final remaining side has `gcd(a,b)` vertices. This proves
(4), including `s=1`.

**Exceptional graphs.** Every simple graph on `h >= 1` vertices can be
partitioned into at most

\[
 2h\bigl(1+\lceil\log_2 h\rceil\bigr)                             \tag{5}
\]

cycles and singleton edges. At `h=0` the cost is 0. To prove (5), let `m`
be the number of remaining edges. When `m>2h`, repeatedly delete vertices
of current degree `<m/h`. Not all vertices can be deleted: each removed
edge would be counted once, for a total strictly less than `h(m/h)=m`.
Thus a nonempty subgraph has minimum degree at least `m/h`. An endpoint of
a maximal path in it has all its neighbors on that path, and its earliest
neighbor closes a simple cycle of length at least `m/h+1`. Remove that
cycle. In a dyadic phase in which `M/2 < m <= M`, at most `2h` such cycles
are removed. Since initially `m < h^2/2`, at most `ceil(log_2 h)` phases
are needed before `m<=2h`; take the latter edges as singletons. The proof
is constructive and does not invoke the Erdős--Gallai cycle theorem.

## 2. Proof of the uniform bound

Call the `K_p` vertices `A` and the `p^2` independent vertices `B`. If a
word has `m` coordinates in `A`, call it **good** when
`m <= theta_* k`, and **bad** otherwise; write `W` for the set of bad words.
For finite construction the good condition is completely integral:

\[
 m\le\theta_* k\quad\Longleftrightarrow\quad 3^{k-m}\ge 11^m.
\]

`theta_* < 1/3`, so every good word has more than half its coordinates in
`B`. Two good words have a common `B` coordinate, hence cannot be adjacent.

Fix a good `A`-coordinate set and its `m` actual `A` labels, and let `s=k-m`.
All choices of `B` labels form a false-twin class `T` of size and common
neighborhood size

\[
 M=p^{2s},\qquad d=p^sD^m.                                        \tag{6}
\]

Indeed a `B` coordinate has `p` possible neighboring `A` labels, while an
`A` coordinate has `D` neighbors. Every edge touching `T` belongs to the
complete biclique `K_{M,d}`, and every neighbor is bad. The bicliques of
all good twin classes are edge-disjoint, even though their bad sides can
intersect. Together with `G[W]` they partition **all** edges. In particular,
we never sum local lower bounds.

It remains to bound both `|W|` and the sum of the `d`'s by a common power
of `n` below 1. In a uniformly chosen vertex, the number of `A` coordinates
is `Bin(k,1/(p+1))`. Put `theta=theta_*` and

\[
 z_b={\theta p\over1-\theta}>1,\qquad
 q_b(p)={p\over(1-\theta)(p+1)}
        \left({1-\theta\over\theta p}\right)^\theta.              \tag{7}
\]

The exponential Markov bound gives `|W|/n <= q_b(p)^k`.
There are `binom(k,m)p^m` good twin classes with `m` `A` coordinates, so

\[
 {\sum_T d(T)\over n}
 ={1\over(p+1)^k}\sum_{m\le\theta k}\binom{k}{m}D^m
 \le q_d(p)^k,\quad
 q_d(p)={1\over(1-\theta)(p+1)}
        \left({(1-\theta)D\over\theta}\right)^\theta.             \tag{8}
\]

For (8), use `z_d=(1-theta)D/theta > 1` and bound the restricted sum by
`z_d^(theta k)(1+D/z_d)^k`.

We now show `q_b(p) g^delta_* <= 1` and `q_d(p) g^delta_* <= 1` for
**every real `p>=3`**, and hence for the allowed integers. First,
`3/10 < theta < 1/3` and `0 < delta_* < 1/100`. The upper bound on `theta`
is `3^2<11`; the lower is `3^7>11^3`. The positivity of `delta_*` is the
strict positivity of `D_KL(theta || 1/4)`. For the stated easy upper bound,
`q_b(3)` is strictly decreasing as a function of `theta` on `(1/4,1)`, and
at `theta=1/3` its cube is `243/256 > (49/50)^3`. Hence
`q_b(3)>49/50>12^(-1/100)`; the second inequality follows, for example, from
`12*49^100>50^100`. Since `q_b(3)=12^(-delta_*)`, the upper bound follows.

For `q_b(p)g^delta`, its logarithmic derivative, multiplied by `p(p+1)`, is

\[
 1-\theta+\delta+(-\theta+2\delta)p
 \le 1-4\theta+7\delta<0.
\]

Also `D/p^2 <= 11/9`, with equality at `p=3`. Substitute this into `q_d`;
the logarithmic derivative of the resulting upper bound times `g^delta`,
again multiplied by `p(p+1)`, is at most

\[
 2\theta+\delta+(-1+2\theta+2\delta)p
 \le 8\theta-3+7\delta<0.
\]

At `p=3` both bounds coincide: their ratio is
`3^(1-theta)/11^theta = 1` by the definition of `theta_*`. Their common
value is `12^(-delta_*)`, as follows by expanding its logarithm using
`H(theta)`. Consequently

\[
 |W|\le n^{1-\delta_*},\qquad
 \sum_T d(T)\le n^{1-\delta_*}.                                   \tag{9}
\]

Use (4) on all good twin bicliques, and (5) on `G[W]`. Since the good class
sizes sum to at most `n`,

\[
 \begin{aligned}
 \tau(G_{p,k})
 &\le {3\over2}\left(n+\sum_Td(T)\right)
       +2|W|\bigl(1+\lceil\log_2|W|\rceil\bigr)\\
 &\le {3n\over2}+\left({11\over2}+2\log_2n\right)n^{1-\delta_*}.
 \end{aligned}                                                    \tag{10}
\]

This is an actual partition, not a cover and not an existence argument
that presupposes a general graph-decomposition conjecture.

For a completely rational check that `delta_*>1/238`, let
`theta_0=104/331` and `r=98961/100000`. The following three finite integer
inequalities are checked in `SplitTensor184Verify.py`:

\[
 3^{227}>11^{104},\quad
 \left({993\over908}\right)^{331}\left({227\over312}\right)^{104}<r^{331},
 \quad
 \sum_{j=0}^{9}\binom{238}{j}\left({1039\over98961}\right)^j>12. \tag{11}
\]

The first means `theta_0<theta_*`; the second says
`q_b(3;theta_0)<r`; the last says `r*12^(1/238)<1`. Strict decrease of
`q_b(3;theta)` for `theta>1/4` proves `q_b(3;theta_*)<12^(-1/238)`.
Thus `delta_*>1/238`. For the explicit linear constant, write
`t=ln n`, `a=11/2`, and `b=2/ln2`. The maximum of
`(a+bt)exp(-t/238)` for `t>=0` is attained at
`t=238-11 ln(2)/4`, so (10) divided by `n` is at most

\[
 {3\over2}+{476\over e\ln2}\exp\left({11\ln2\over952}\right).
\]

The inequalities `e>163/60`, `842/1215<ln2<7/10`, and
`exp(x)<=1/(1-x)` for `0<=x<1` give the exact rational bound

\[
 {3\over2}+{476\cdot36450\over68623}{9520\over9443}<257.
\]

For example, the lower bound on `ln2` uses the first three positive terms
of `2 sum_{j>=0} 1/((2j+1)3^(2j+1))`, while its upper bound follows from
`exp(7/10)>2`. This proves (1). In (10) one may use any computable
cutoff `<k/2` instead of `theta_*`; the balanced choice merely sharpens the uniform power saving.

### A more explicit finite upper bound

For integer `0 <= 2j < k`, let `W_j` consist of vertices with more than `j`
`A` coordinates. Put

\[
 h_j=\sum_{m>j}\binom{k}{m}p^{2k-m},\quad
 U_j=\sum_{m=0}^j\binom{k}{m}p^m
        E\bigl(p^{2(k-m)},p^{k-m}D^m\bigr)
       +\min\{e(G[W_j]),\ 2h_j(1+\lceil\log_2 h_j\rceil)\}.    \tag{12}
\]

Here `E(a,b)` is the **exact cost of the Euclidean construction**, not a
claim about the optimum of a biclique: set it to 0 if a side is 0; otherwise
for `a<=b`, set `E(a,b)=floor(b/a)c(a)+E(a,b mod a)`, with
`c(a)=a/2` when `a` is even and `(3a-1)/2` when `a` is odd; swap the sides
if necessary. The two residual alternatives are all-singleton edges or
(5). Then `tau(G_{p,k}) <= min_j U_j`, a computable exact-integer bound in
addition to (1). One may evaluate the exceptional edge count without
constructing the graph: sum over `s,t>=0`, `s+t<=k`,
`k-s>j`, `k-t>j`, put `r=k-s-t`, and use

\[
 2e(G[W_j])=\sum_{s,t}\binom{k}{s}\binom{k-s}{t}
                 p^{3k-2r}(p-1)^r.                                \tag{13}
\]

The ordered endpoint types are being counted in (13), including the all-A
layer. The verifier implements (12)--(13) and compares them to actual small
partitions. The optimized medium-size certificates below are considerably
better than this universal estimate.

## 3. Parity, the exact lower bound, and finite certificates

For `S subset [k]`, let `V_S` be the set of words with a `B` coordinate
exactly in `S`. Its size is `p^(k+|S|)`. Two type classes have edges only
if their masks are disjoint. Let `I` contain all classes with `|S|>k/2`
and, for even `k`, the middle classes with `1 in S`. Its masks pairwise
intersect, so `I` is independent. Its size is

\[
 \alpha=\sum_{s>k/2}\binom{k}{s}p^{k+s}
      +{\mathbf1}_{2\mid k}{1\over2}\binom{k}{k/2}p^{3k/2}.      \tag{14}
\]

In each complementary mask pair, the larger class is chosen, and the two
classes induce a complete biclique. Match the smaller into the larger:
these vertex-disjoint matchings show that `I` is maximum independent. All
vertex degrees are odd:

\[
 \deg(x)=D^{k-|S|}p^{|S|}\quad(x\in V_S).                         \tag{15}
\]

Every singleton-edge set in a cycle/edge partition has odd degree at each
vertex. It must therefore contain at least `alpha` edges, since it meets
every vertex of `I` and no edge has two ends in `I`. Conversely there is a
`T`-join of exactly `alpha` edges: in each complementary pair give each
larger-class vertex one neighbor in the smaller class, distributed evenly.
The larger/smaller ratio is an odd power of `p`, so all degrees are odd.
Thus the minimum possible singleton count is exactly `alpha`.

Let `P=A^k`, `u=|P|=p^k`, and let a partition have `s` singleton edges
and `c` cycles. The `n-u` vertices outside `P` each have singleton degree
at least 1; hence singleton incidence at `P` is at most `2s-(n-u)`.
Each simple cycle contributes at most `2u` incidence at `P`, so

\[
 2uc\ge uD^k-2s+n-u.
\]

Since `s>=alpha` and `1-1/u>0`, this proves the genuinely global lower
bound

\[
 \boxed{L_{p,k}:=\alpha+
        {uD^k-2\alpha+n-u\over2u}\le\tau(G_{p,k}).}              \tag{16}
\]

The numerator in (16) is a nonnegative multiple of `2u`. For completeness,
one can realize the minimum singleton set so that every vertex outside `P`
has singleton degree 1 and all `P` vertices have the same odd singleton
degree

\[
 d_S(P)={2\alpha-n+u\over u}.                                     \tag{17}
\]

Indeed map an `A` label `x` to `x+1 mod p` and a `B` label `(x,y)` to `x`;
each majority `V_S` then has `p^|S|` preimages at each `P` vertex. For a
non-full majority mask use `p^(k-|S|)` of those preimages per `P` vertex
in a perfect matching to `V_{S^c}`, and connect the remaining preimages to
their image in `P`. For the full mask connect everything to its image in
`P`. Each non-full contribution at `P` is odd minus odd, and the full-mask
contribution is `p^k`, so the common degree is odd. Formula (17) follows
by counting. The remaining core degree is the nonnegative even number
`D^k-d_S(P)`.

Equality in (16) forces **all** the following: exactly `alpha` singletons;
singleton degree 1 at every vertex outside `P`; singleton degree (17) at
every vertex of `P`; and every cycle visits **all** `u` vertices of `P`.
The last condition makes exactness substantially stronger than parity.

| graph | vertices | singleton edges | cycles | certified result |
|:--|--:|--:|--:|:--|
| `F_3` | 12 | 9 | 4 | `tau = 13` |
| `F_3^{x2}` | 144 | 108 | 56 | `tau = 164` |
| **`F_3^{x3}`** | 1,728 | 1,458 | 643 | **`tau = 2101`** |
| **`F_5^{x2}`** | 900 | 750 | 408 | **`tau = 1158`** |
| **`F_7^{x2}`** | 3,136 | 2,744 | 1,488 | **`tau = 4232`** |
| `F_3^{x4}` | 20,736 | 17,496 | 9,600 | `24728 <= tau <= 27096` |

The first five upper counts meet (16); in the final row the displayed
piece count is an upper certificate only. `F_3^{x2}` is the previously
published certificate; the other medium/large certificates are compressed
explicit cycle and singleton lists in `Submission/Certificates/`. They are
not inferred from a solver status. The cube certificate contains 108,000
edges, the `F_5` square 36,450, the `F_7` square 264,992, and the fourth
power 6,480,000; the verifier reconstructs and checks every one.

For every odd `p`, (16) specializes to the exact-integer **lower** bound

\[
 L_{p,2}=p^3(p+1)+{(p^2+p-1)^2-p^2\over2}.                     \tag{18}
\]

Equality has been proved by certificates for `p=3,5,7`, **not** for all `p`.
For `k=1`, a partition of `K_{p,p^2}` into `p` balanced squares and a
Walecki decomposition of `K_p` match (16), proving

\[
 \tau(F_p)={3p^2-1\over2},\qquad
 {\tau(F_p)\over p(p+1)}\to{3\over2}.
\]

The independent set occupies `1-o(1)` of the vertices uniformly even when
`p` varies; see (24) below. Its size also yields an exact asymptotic in a
large two-parameter regime. If odd `p -> infinity` and
`k/[p(p+1)] -> lambda` in `[0,infinity]`, then

\[
 {L_{p,k}\over n}\longrightarrow 1+{1\over2}e^{-\lambda},          \tag{18a}
\]

with `e^(-infinity)=0`. Indeed `alpha/n -> 1`, the last correction
`(n-2alpha-u)/(2un)` in `L/n` is `O(1/u)`, and
`(D/g)^k=(1-1/g)^k -> e^(-lambda)`. Together with (1), this proves the
**actual** asymptotic

\[
 \boxed{\frac{\tau(G_{p,k})}{n}\longrightarrow\frac32
 \quad\text{whenever odd }p\to\infty,\quad k=o(p^2).}            \tag{18b}
\]

In particular it holds for every fixed exponent `k`. By contrast, for each
fixed `p` and `k -> infinity`, `alpha/n -> 1` and the extra term of (16),
divided by `n`, is at most `(D/g)^k/2`; hence `L_{p,k}/n -> 1`. The actual
optimum is not known to have this fixed-`p` limit.

The earlier odd-incidence lower certificate is maximized, on this family,
by `U=P`. To see this, put `v=2alpha-n>=0`, `d_0=D^k`, `d_1=pD^(k-1)`.
For a fixed size `|U|`, its unrounded part is maximized by taking largest
degrees first. When `|U|<=u`, the resulting expression is at most
`d_0-1-v/u`. When `|U|>u`, the same conclusion follows from

\[
 d_0-d_1=(p^2-1)D^{k-1}\ge(p+1)^k=n/u\ge v/u.
\]

Rounding upward is monotone, so another choice of this single-set certificate
cannot improve (16). This does not rule out different lower-bound methods.

## 4. Orbit and tensor-layer stratification: why mixing matters

The subgroup generated by seed automorphisms and coordinate permutations
is transitive on the `k+1` classes indexed by `s=|S|`; these classes have
distinct degrees, so they are also the orbits of the full automorphism
group. Without coordinate permutations the finer type classes `V_S` are
natural orbits.

For disjoint masks `S,T`, put `s=|S|`, `t=|T|`, `r=k-s-t`. The edges
between `V_S,V_T`, for `r>0`, form

\[
 K_p^{\times r}\times K_{p^{2s+t},\,p^{s+2t}},
 \qquad e(V_S,V_T)=p^{3k-2r}(p-1)^r,                             \tag{19}
\]

with `r=0` interpreted as the complete biclique. For each original edge,
let `R` be the coordinates where **both** endpoints are in `A`. This is
exactly its layer in the tensor expansion of
`E(F_p)=E(K_p) disjoint-union E(K_{p,p^2})`. In a fixed `R` layer, a path
alternates between one pair `V_S,V_T` with `T=R^c\S`, except for the
all-A layer. Thus an edge partition whose pieces each stay in one tensor
layer also has its relevant pieces in one pair of type classes.

Let `M` be the intersecting majority-mask family used for `I`. In a pair
`(S,T)` with `S in M` and `T subset S^c`, we have `|T|<=|S|`; every
restricted cycle has length at most `2|V_T|`. Summing edge-count lower
bounds over these disjoint edge sets gives

\[
 \begin{aligned}
 \tau_{\rm tensor\text{-}layer\ restricted}
 &\ge {1\over2}\sum_{S\in M}p^{2|S|}(2p-1)^{k-|S|}\\
 &\ge {1\over4}(p^2+2p-1)^k
  ={n\over4}\left(1+{p-1\over p(p+1)}\right)^k.                 \tag{20}
 \end{aligned}
\]

The second inequality pairs complementary masks: the majority mask has at
least as much weight because `p^2>2p-1`. For each fixed `p` the last ratio
is unbounded. **This is only a restricted-partition lower bound, not a
lower bound on unrestricted `tau`.** Equation (1) proves the unrestricted
family is linear, so any sufficiently small decomposition must mix tensor
layers. Direct inspection of the certificates confirms genuine mixing:
315 of the 643 cube cycles, 117 of the 408 `F_5`-square cycles, 352 of the
1,488 `F_7`-square cycles, and 6,310 of the 9,600 fourth-power cycles use
more than one such layer.

## 5. Four-regular Cayley factors, explicitly

For odd `p`, the map `(x,y) -> (x+y,x-y)` is invertible on `Z_p^2` and
identifies `C_p square C_p` with the 4-regular tensor factor `C_p x C_p`.
The following two Hamilton cycles decompose the torus, without a general
Cayley Hamilton-decomposition theorem. Color red:

* every horizontal edge `(x,y)(x+1,y)`, except the one with `x=y-1`;
* the vertical edge `(y,y)(y,y+1)` in each row.

Each red row is a spanning path, and the red vertical edges join those
paths cyclically. The complementary blue vertical edges are a spanning
path in each column; the omitted horizontal edges join those paths
cyclically. Both colors are therefore Hamilton cycles.

Walecki decomposes `K_p` into `(p-1)/2` Hamilton `p`-cycles, also for odd
composite `p`. Their pairwise tensor products partition `K_p^{x2}` into
`((p-1)/2)^2` 4-regular factors, each split by the two-cycle construction
above. Hence `K_p^{x2}` has a decomposition into exactly `(p-1)^2/2`
Hamilton cycles. Since its `p^2(p-1)^2/2` edges require at least that many
pieces of length at most `p^2`, this also proves
`tau(K_p^{x2})=(p-1)^2/2`. The verifier explicitly checks all their edges
for `p=3,5,7,9,11`. Separate Cayley directions alone would miss this mixing
of a whole 4-regular factor.

## 6. Reversible spectrum and why it does not by itself settle the problem

For the random-walk transition matrix of `F_p`, the spectrum is

\[
 1,\quad -{p^2\over D},\quad
 -{1\over D}\ \text{with multiplicity }p-1,\quad
 0\ \text{with multiplicity }p^2-1.                                \tag{21}
\]

The first two eigenvectors are constant on `A` and on `B`; the latter two
spaces are zero-sum functions supported on `A` and on `B`, respectively.
Reversibility holds for the degree-weighted stationary distribution. The
product walk has all products of the seed eigenvalues, so its absolute
spectral gap is

\[
 1-{p^2\over D}={p-1\over D}.                                    \tag{22}
\]

This gap is independent of `k` for fixed `p`, but tends to 0 as `p` grows.
Moreover the stationary probability of a `B` coordinate is
`theta_pi=p^2/(D+p^2)<1/2`, whereas for the *uniform vertex measure* it is
`p/(p+1)>1/2`. By pairing complementary masks,

\[
 \pi(I)\le {1\over2}
 \left({2p\sqrt D\over D+p^2}\right)^k.                            \tag{23}
\]

Thus a set containing nearly every vertex can have exponentially small
stationary mass. In addition, the minimum degree `p^k` is too small in
the relevant range to directly invoke the previous unweighted
`n^(4/5+epsilon)`-type expansion criterion. The reversible gap alone is
not an unweighted reservoir or a cycle decomposition; (1) avoids that gap.

## 7. Relation to the unbalanced-bipartite/path-reservoir theorems

The prior audited workspace theorem in `RainbowRounding184Audit.md` gives,
for a graph with vertex cover of size `t`, an absolute-constant bound
`tau <= C(n+t f(t))`, hereditary under edge deletions, where
`f(t)=log_2(2t)^5 [ln(2 log_2(2t))]^6` for `t>=2`. It is a paper proof
with the non-elementary inputs identified in that note; it is not assumed
in the proof of (1).

The complement of the maximum independent set above is a vertex cover of
size `t=n-alpha`. Pairing complementary type classes gives

\[
 t\le {n\over2}\left({2\sqrt p\over p+1}\right)^k
   \le {1\over2}n^{17/18}.                                       \tag{24}
\]

For the uniform inequality, `(2 sqrt(p)/(p+1)) g^(1/18)` decreases for
`p>=3`; at `p=3` it is `<1` because `12<(4/3)^9`. Thus the previously
audited vertex-cover theorem yields the stronger-scope, separately
dependent conclusion that **every edge-subgraph** of `G_{p,k}` has an
`O(n)` partition, uniformly in `p,k`. Since `t f(t)=o(n)` uniformly, its
constant is absolute. This hereditary statement uses that earlier theorem;
the explicit constant and leading `3/2` in (1) do not.

The associated path-reservoir router is unnecessary for (1): outside the
chosen exceptional set the graph is already independent, and the twin
bicliques partition all incident edges. Nothing here assumes that the
spectral gap establishes that router's unweighted path hypotheses.

## 8. Reproducibility, search method, and remaining questions

From `/workspace/leanproject`:

```text
python3 Submission/SplitTensor184Verify.py
python3 Submission/SplitTensor184Verify.py --large  # also checks 6.48m edges
python3 Submission/Product184Verify.py --no-solver  # old seed/square checks
sha256sum Submission/Spec.lean
```

`SplitTensor184Verify.py` uses only the Python standard library. It checks
the exact rational inequalities, the seed spectrum, 4-regular torus
partitions, and small actual instances of the twin/peeling construction.
It independently reconstructs every tensor edge, verifies each listed cycle
is simple, and removes every cycle or singleton edge once, detecting omitted,
repeated, and nonexistent edges. It checks the equality conditions in the
exact medium cases. The compressed JSON labels a word in base `g`, with
`A={0,...,p-1}` and the remaining labels in `B`; cycles are vertex lists
without a repeated final starting vertex. The verified SHA-256 digests are:

```text
Spec.lean          c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d
F3Tensor3.json.gz  8b2705400b9be3771fc83e2d2cdbf7da5c6ac85426321f253fbde839d14bf2a6
F5Tensor2.json.gz  05106cd3f6fc814367b2f154bfe5b5387a0c6f70d795cba313fb009066f913fb
F7Tensor2.json.gz  9414fb4cc36dc55a95cdec54d98e124835a5c4cd0e1c6b7aa01c9fc1e7870134
F3Tensor4.json.gz  c5d6096df00991f8c54aed7d5fa079f0b9343b221aae1b2fdb7ed7c71a2f4baa
```

The medium certificates were found by prescribing the balanced minimum
`T`-join, constructing long cycles through the core, and reconfiguring
unions of existing cycles. In particular, feasible circuit constraints
can replace several old cycles by fewer while preserving their entire edge
union; two-cycle rebalancing helps create such exchanges. For the exact
`F_7` square, the last switch replaces eight core-incomplete cycles by two
cycles, both containing all 49 core vertices. A finite solver
was useful for *finding* switches but is not used to verify the partitions
or prove lower bounds. No failed or timed-out optimization is treated as
infeasibility.

Open in this note: exact values for general `p,k`, including `F_3^{x4}`; whether the lower bound (16) is always attained; and whether
`tau(G_{p,k})/n -> 1` for each fixed `p`. Equation (20) shows that a proof
of such a sharper asymptotic cannot simply add the costs of separate
tensor layers. The uniform `O(n)` question for this particular candidate,
however, is resolved by (1).
