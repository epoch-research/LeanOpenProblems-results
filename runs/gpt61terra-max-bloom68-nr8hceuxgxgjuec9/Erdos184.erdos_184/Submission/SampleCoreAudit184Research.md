# Independent audit of the degree-sampled spectral core

## 1. Verdict and quantifiers

I find **no counterexample to Theorem A with its stated large-degree
hypothesis**. Subject to the cited Bilu–Linial inverse-mixing lemma and CFS
corollary, the concentration, exceptional-set, cascade, induced-degree,
absolute-spectrum, connectivity and hereditary-sparsity arguments can be
made rigorous with the constants claimed. A complete independent derivation
is given below. In particular, no step requires `log n = O(d^C)`. This is a
paper audit, not a Lean proof, and it relies on the named published inputs.
There is one literal low-degree quantifier error outside Theorem A: the
raw-isolate assertion in SampleRegularize §5.1 needs `d>=2`, as explained
in §8. It has no effect on the asymptotic theorem.

The quantifiers are essential. For each fixed `eta>0` and `0<delta<1`, one
chooses **one** sufficiently large `d0(eta,delta)`; then, simultaneously for
every `d>=d0`, every order `n`, and every admissible host `G`, the probability
over its edge sample of the existence of a suitable *sample-dependent* `W`
is at least `1-d^(-10)`. For the selected `W`, the assertions hold for
**every** subset and subgraph stated. It is not a claim about a preselected
`W`, a raw spanning sample with high probability, or an `n -> infinity`
limit with `d` fixed. In fact, genuine small-parameter calculations below
show that dropping `d>=d0` is false, and raw isolates show why a high-
probability zero-deletion upgrade is false at unbounded order.

Theorem A's conclusion plus CFS gives a cheap *actual unused reservoir*, not
a partition of the complementary source edges. I also checked the
positive-probability, zero-deletion layer construction (Proposition B) and
the conditional bridge arguments. They yield restricted linear-partition
results, not the all-orders theorem for `0<eta<1/2`. Section 8 proves a
stronger obstruction than a bad prescribed demand family: a particular
favorable sparse, polynomially mixing, multilayer sample can fail to
individually close the paths of **every** source partition. This does not
refute a linear partition; in the same examples the whole graph has a much
cheaper cycle partition by a different method.

A useful spectral quantifier refinement is that the enormous-order issue
can only persist, as `d` grows, for `eta<1/2`: if `d>=2` and `eta>=1/2`,
an elementary fourth-moment argument gives `n<=d(d+1)`. Combining that bound with the
independently checked restricted bridge theorem gives a linear partition
for this subrange. For `eta>1/2`, CFS's linear-minimum-degree theorem already
suffices directly. None of this settles the arbitrarily large-order subrange
`0<eta<1/2`.

## 2. Exceptional sets and all-set consequences

Use the notation of `SampleRegularize184Research.md`:

\[
 q=d^{-\delta},\quad k=qd,\quad
 a=\min\{\eta/2,(1-\delta)/8,1/4\},\quad
 \alpha=d^{-a},\quad u=\alpha/100,\quad
 \rho=\|A_G-(d/n)J\|/d\le d^{-\eta}.
\]

Here `d` is the original regular degree, `R` is sampled independently on
its edges, and `k` need not be an integer. For large `d`, `rho<=1/6` and
`rho<=alpha/8`. Also

\[
 A:=u^2k/9=d^{1-\delta-2a}/90000,\qquad
 1-\delta-2a\ge 3(1-\delta)/4>0.                         \tag{2.1}
\]

Thus `A>=30 ln d` eventually, with a threshold depending only on the fixed
exponents.

For any `S` of size `s<=n/2`, the spectral hypothesis gives

\[
 ds(1/2-\rho)\le |\partial_G S|\le ds.                    \tag{2.2}
\]

Indeed `2e_G(S)<=d s^2/n+rho*d*s`. Define `Z_c` as the union of all
**original-graph connected** sets `S`, `1<=s<=n/2`, whose sampled cut differs
from `q|partial_G S|` by more than `u q|partial_G S|`. The cut count is
binomial on independent original edges. By the two-sided Chernoff bound and
(2.2), the event for one such `S` has probability at most `2e^(-As)`.

For a fixed root, the number of original-graph connected `s`-sets containing
it is at most `(ed)^(s-1)`. To see this, encode a canonical rooted spanning
tree using the `d` neighbor slots at each vertex; this is injective into the
rooted `d`-slot trees, whose number is
`(1/s) binom(ds,s-1) <= (ed)^(s-1)`. For the last inequality, set `j=s-1`;
for `j>=2`, the standard binomial bound gives
`(ed)^j(1+1/j)^j/(j+1)<=(ed)^j`, and `j=0,1` are immediate.
Consequently, uniformly in `n`,

\[
 \Pr(v\in Z_c)\le 2\sum_{s\ge1}(ed)^{s-1}e^{-As}\le4e^{-A}.
                                                                    \tag{2.3}
\]

For the density defects, set `p=2-delta/2`, `K=16/delta` and let `Z_s` be
the union of all original-graph connected `S` satisfying `e_R(S)>K s^p`.
There is no `s<=n/2` restriction here. For a fixed set,
`m=e_G(S)<=s min(s,d)/2` and `t=floor(Ks^p)+1`. If `t<=m`, the binomial
subset bound and `min(s,d)/s^(1-delta/2)<=d^(delta/2)` give

\[
 \Pr(e_R(S)\ge t)
 \le (emq/t)^t
 \le [(e/2K)d^{-\delta/2}]^t
 \le d^{-8s};                                                \tag{2.4}
\]

if `t>m`, the event is impossible. The last step uses `t>=Ks` and
`K delta/2=8`. Summing over connected sets of sizes `s>=2`,

\[
 \Pr(v\in Z_s)\le {e d^{-15}\over1-ed^{-7}}<4d^{-15}.        \tag{2.5}
\]

For `Z=Z_c union Z_s`, linearity and Markov, **without any independence
between the two defects or between membership in `Z` and degrees**, give

\[
 \Pr\!\left(|Z|>{\alpha q n\over100d}\right)
 \le 400d^{1+\delta+a}(e^{-A}+d^{-15})\le d^{-10}             \tag{2.6}
\]

for all sufficiently large `d`. Here `delta+a<1`; the exponential term is
also uniform in the order. A union bound over all `n` vertices is *not*
used: the root bound controls the expected **number** of exceptional
vertices, and Markov controls its fraction.

Two deterministic consequences hold simultaneously on `V\Z`:

* For every `S subset V\Z` with `|S|<=n/2`,
  `||partial_R S|-q|partial_G S||<=u q|partial_G S|`. For disconnected
  `G[S]`, its components are original-connected, have size at most `n/2`,
  and their cut-edge sets are pairwise disjoint and have union `partial_G S`.
  Sum their deviations. The same disjointness is true after sampling.
* For **every** `S subset V\Z`, including `|S|>n/2`,
  `e_R(S)<=K|S|^p`. Sum the nonbad density inequalities over the components
  of `G[S]`; no original or sampled edges join different components, and
  `sum s_i^p <= (sum s_i)^p` because `p>1`.

The singleton cut gives `deg_R(v) in [(1-u)k,(1+u)k]` outside `Z`. For
`S subset V\Z`, `|S|<=n/2`, using the degree sum, the lower sampled-cut
bound, and the host spectral internal-edge estimate gives the sharper raw
sample bound

\[
 e_R(S)\le {k\over2}\left({|S|^2\over n}+\rho|S|\right)
               +u k|S|.                                     \tag{2.7}
\]

This statement is about the raw sample, not about independent edges after
adaptive pruning.

## 3. Why the pruning cascade stays small

Assume the event in (2.6). Start by deleting `Z`, then sequentially delete a
remaining vertex with at least `alpha*k` sampled neighbors already deleted.
For **any** resulting prefix `T` after the initial `Z`, charge each deletion
to its sampled edges to previously deleted vertices. Every such edge is
charged at most once, so

\[
 \alpha k|T|\le e_R(T,Z)+e_R(T)\le d|Z|+e_R(T).              \tag{3.1}
\]

The factor `d`, not `qd`, is the valid worst-case charge for edges incident
to a selected exceptional set. If `|T|<=alpha*n/4`, then (2.7),
`rho<=alpha/8`, and `u=alpha/100` yield

\[
 e_R(T)\le \left({1\over8}+{1\over16}+{1\over100}\right)
                  \alpha k|T|
          ={79\over400}\alpha k|T|< {1\over4}\alpha k|T|.
\]

Thus every such prefix satisfies

\[
 |T|\le {4|Z|\over3\alpha q}\le {n\over75d}.                \tag{3.2}
\]

The first prefix of size at least `alpha*n/8`, if it existed, would still
have size at most `alpha*n/4`: for large `d`, `alpha*n>=8`, since
`n>=d+1`. But (3.2) would contradict its size because `alpha*d>8/75`.
Hence every prefix, including the terminal `T`, obeys (3.2). With
`F=Z union T` and `W=V\F`,

\[
 |F|\le\left({1\over100}+{1\over75}\right){n\over d}
      ={7n\over300d}<{n\over40d}.                            \tag{3.3}
\]

At termination, every vertex in `W` has lost **fewer** than `alpha*k`
sampled neighbors. Combining this with its raw singleton degree gives

\[
 (1-\alpha-u)k\le \deg_{R[W]}(v)\le(1+u)k.                   \tag{3.4}
\]

For sufficiently large `d` the lower bound is positive. Since `W` avoids
`Z_s`, all its induced sets satisfy the density bound, and **no edge inside
`W` is altered**. At most `d|F|<n/40` original edges meet `F`, certainly at
most `n`. These estimates hold for any legal deletion order. A small seed
alone would not bound a cascade without the internal-edge estimate (2.7);
the finite tests include a genuine nonempty toy cascade.

## 4. All cuts, Bilu–Linial, and both spectral signs

Let `m=|W|`, `H=R[W]`. By (3.3) and `n>=d+1`, `m>=d`. Put

\[
 \beta=\rho+u+\alpha+1/d\le2\alpha                         \tag{4.1}
\]

for large `d`. If `S subset W`, `s<=m/2`, the raw cut approximation,
(3.4)'s loss bound, and the spectral cut estimate in `G` imply

\[
 \left||\partial_HS|-ks(1-s/m)\right|\le\beta ks.            \tag{4.2}
\]

The benchmark correction is at most
`k s^2 |1/m-1/n| <= k s |F|/n <= ks/d`. For a larger `S`, apply the same
bound to `W\S`; both the cut and `ks(1-s/m)` are unchanged. Thus the right
side of (4.2) can be written `beta*k*min(s,m-s)` for **all** `S subset W`.

Set `B=A_H-(k/m)J`. The degree bounds and (4.2), including the case of a
large set, give

\[
 |1_S^TB1_S|\le2\beta k|S|.                                  \tag{4.3}
\]

For disjoint `X,Y`, polarization gives
`|1_X^TB1_Y|<=2 beta k (|X|+|Y|)`. Its absolute row sums are at most
`deg_H(v)+k <= (2+u)k < 3k`. Using the smaller of these two bounds and,
for example, `|X|>=|Y|`,

\[
 |1_X^TB1_Y|^2
 \le (4\beta k|X|)(3k|Y|)
 =12\beta k^2|X||Y|.                                         \tag{4.4}
\]

This verifies the **actual** inverse-mixing hypotheses, not merely a
Cheeger inequality. The cited Bilu–Linial lemma
(`/corpus/src/math_0312022/lifts.tex:363-373`, also the zero-diagonal form
at `/corpus/src/1407.2285/simplicial.tex:182-194`) requires a real symmetric
matrix, an `l1` absolute-row bound `M`, a disjoint-indicator bound
`b sqrt(|X||Y|)`, and a controlled diagonal. Its conclusion is
`O(b(1+log(M/b)))` in the present regime `0<b<M`. The all-zero diagonal
form suffices here: apply it to

\[
 B_0=B+(k/m)I,\quad M=3k,\quad b=\sqrt{12\beta}\,k.
\]

The diagonal is exactly zero; disjoint indicators are unaffected; the row
norm does not increase; and `b<M` for sufficiently large `d`. Because
`m>=d` and `beta>=1/d`, subtracting `(k/m)I` costs at most `beta*k`. Hence

\[
 \|A_H-(k/m)J\|\le Ck\sqrt{\beta}\,\log(e/\beta)
                  \le C'k\sqrt\alpha\,\log(e/\alpha).        \tag{4.5}
\]

To pass to the *induced graph's actual degrees*, let `D=D_H` and write

\[
 N_H=vv^T+E,\qquad
 v=\sqrt{k/m}\,D^{-1/2}{\bf1},\qquad
 E=D^{-1/2}BD^{-1/2}.
\]

The first term is positive semidefinite of rank one; it need not itself
have eigenvalue exactly one. Weyl/interlacing gives `lambda_2(N_H)<=||E||`
and `lambda_min(N_H)>=-||E||`. Since (3.4) bounds `D` below,

\[
 \rho(H)\le C''\sqrt\alpha\log(e/\alpha)\le d^{-a/4}       \tag{4.6}
\]

for large `d`, uniformly in `n`. This includes **both** negative eigenvalues
and additional `+1` eigenvalues. With no isolates, `rho(H)<1` implies
connectedness (otherwise `+1` is repeated) and non-bipartiteness (otherwise
`-1` occurs). Thus the component/connectivity claim is justified; it does
not follow merely from the minimum degree.

## 5. CFS, the other sampling note, and the local lemma

The density exponent `delta/2` is in `(0,1)` and `K=16/delta>=1`. The
CFS local-sparsity corollary at
`/corpus/src/1310.0632/1310.0632.tex:212-234` therefore gives one constant
`B_delta` such that **each** edge/vertex subgraph `J subset H` has
`tau(J)<=B_delta |V(J)|`: the actual density inequality is inherited by
`J`. For any `J subset R`, first partition its actual `J[W]`, then pay
its remaining at most `d|F|<=n` edges individually. This is the stated
ambient-`n` bound for the raw sample; it is not a support-size bound and
does not assume that `tau` decreases under deletions. For the **entire**
odd-regular host, parity forces at least `n/2` singleton edges in any
cycle/edge partition. If the host degree is even, the singleton-edge
subgraph of a partition of the host is even and can itself be partitioned
into simple cycles without increasing the piece count.

`DegreeSample184Research.md`, §1, independently uses the same `Z_s` but
removes `D=E(R[Z_s])`, rather than deleting vertices. Every connected bad
set has all its sampled internal edges removed, and component summation
then establishes global density. Since `|D|<=d|Z_s|/2`, its estimates
`E|D|<2nd^(-14)` and `Pr(|D|>n/d^2)<2d^(-12)` are correct. The unaltered
sample can be retained, with `D` merely a certificate: every actual raw
subgraph costs at most `B_delta n+|D|`. This is distinct from the induced
near-regular mixer in Theorem A. Neither the edge alteration nor a small
edge-deletion budget alone preserves small cuts or connectivity.

The factor-two all-cut result in DegreeSample §2 is also weaker than
absolute spectral mixing. For example, take `G=K6` and `R=K3,3`. With
`q=3/5`, every sampled degree is exactly `qd=3`. For every cut,
`e_R(S,S^c)>=e_G(S,S^c)/2`, and `e_R<=e_G`; in particular the claimed
`[q/2,2q]` cut comparison holds. Yet `R` has normalized eigenvalue `-1`
(and `lambda_2=0`), so its absolute nontrivial radius is one. The stronger
near-complete cut profile and two-sided inverse-mixing argument above are
needed. This is a finite illustration, not a counterexample at Theorem A's
asymptotic threshold.

The asymptotic degree-only bottleneck in SampleRegularize §5.1 also checks
out. Fix `0<eta<min(delta,1/2)`. Put `b=p+1` for an LPS prime `p`, start
from a non-bipartite `b`-regular LPS graph on arbitrarily many vertices,
and set `s~b^(1-delta)` (integer).
Choose its order divisible by `s` and sufficiently large; for example, an
LPS prime `ell≡1 (mod 4ps)` gives this divisibility. Hajnal–Szemeredi
partitions the vertices into independent classes of size `s`, since the
number of classes can be made at least `b+1`. Add a clique to every class.
The resulting degree is `D=b+s-1`, and its normalized nontrivial radius is
at most `(2sqrt(b-1)+s-1)/D<=D^(-eta)` for large `b`.

Sample at `q=D^(-delta)` and put `k=qD~s`. A particular clique has all
its internal edges sampled and exactly one of its `sb` original outside
edges sampled with fixed positive probability
`q^binom(s,2) (sb) q (1-q)^(sb-1)`. A conflict graph on clique classes has
maximum degree at most `sb`, so arbitrarily many of these events can be
made independent by taking the original LPS order sufficiently large. For
each growing `b` one can therefore make at least two such classes occur
with probability tending to one. Every class vertex has sampled degree
`s-1` or `s`, and even after arbitrary deletions outside that clique it
still has at least `s-1` neighbors. No sequential procedure that deletes
only vertices whose *current* degree lies outside `[k/2,2k]` can start deleting a
vertex of either class. At termination their cuts have size at most one;
at least one of the two has at most half the total volume, so its cut
Rayleigh quotient gives `lambda_2>=1-2/[s(s-1)]`. The rare bottlenecks are
removed by the exceptional-set construction; they do not refute Theorem A.
The example's range of `eta` and its choice of enormous order are essential.

I also checked the probability bookkeeping in **Proposition B**. Label
each edge `0,1,...,T` with probabilities `1-q,q/T,...,q/T`, and put
`mu=k/T`. Assume its condition

\[
 u^2\mu/9\ge10\ln d+\ln T.                                  \tag{5.1}
\]

For a density-bad connected center of size `s`, assign local-lemma weight
`d^(-5s)`. For each connected small cut, layer and tail, use
`d^(-5s)T^(-s)`. The respective event probabilities are at most
`d^(-8s)` and `d^(-8s)T^(-s)`. The total weight of all centers containing
a fixed vertex is at most

\[
 {d^{-5}\over1-ed^{-4}}+
 {2d^{-5}\over1-ed^{-4}/T}<4d^{-5}.
\]

A cut event depends on edge labels incident to its center; centers at
graph distance at least two use disjoint variables. Thus the dependent
weight sum is at most `4(d+1)s d^(-5)<=3s/8`, and the usual product is at
least `exp(-3s/4)`. Since `d^(-3s)<=exp(-3s/4)`, the asymmetric local
lemma applies. Summing the weights over all events gives the lower bound
`exp(-8n/d^5)` for simultaneous avoidance. This is **positive probability**,
possibly exponentially tiny in `n`, not a high-probability statement.
The avoidance event gives every layer the stated near-regularity and radius
by the same all-cut/inverse-mixing proof with `W=V` and mean degree `mu`,
as well as global sparsity of the union. Summing the individual layer cut
profiles also shows that the union itself has radius at most `d^(-a/4)`
for sufficiently large `d`. The layers are disjoint, not independent of
one another, and source paths may subsequently depend on the fixed outcome.

Finally, the LLV caution in SampleRegularize §4 is correct: in the cited
regularized-adjacency theorem `/corpus/src/1506.00669/llv-concentration.tex:444-457`,
the parameter is `max_ij n p_ij=nq`, not the expected degree `qd`. Its
error and allowed exceptional count therefore do not yield a uniform
`O(sqrt(qd))` induced core when `n/d` is unbounded.

## 6. Restricted cycle partitions, including a weighted-layer check

I checked the bridge calculation in `SpectralBridge184Research.md:185-389`
and the use made of it in Theorem C. Its key hypothesis is a **hereditary
cheap reservoir plus enough fresh, edge-disjoint mixing layers**, not merely
one graph with a small spectral radius. Condition a `2L`-step reversible
walk on the two source endpoints. Pointwise mixing bounds its second-half
marginals using the *reversed* bridge; using a `sigma^t` decay all the way
to the final endpoint would be false. With endpoint load `r`, layer minimum
degree `Theta(mu)`, and bounded degree ratio, the probability that an
individual proposal shares an edge with another is
`O(r L^2/mu)`. This holds even when the source partition was chosen after
the reservoir was fixed: the bridge walks themselves are newly sampled
independently. For a source with `a_i` vertices, its expected number of
own-source visits is

\[
 O\!\left(1+{\ln a_i\over\ln(1/\sigma)}+{L a_i\over n}\right).
                                                                    \tag{6.1}
\]

A source path and its loop-erased connector may share vertices. Their
edge-disjoint union is even; if they have `s` common vertices, its cycle
rank is `s-1`, so it decomposes into at most `s-1` simple cycles. Counting
walk visits is therefore a legitimate cycle-cost bound; the union is not
asserted to be one simple cycle.

The same ingredients actually verify the following **restricted**
regular-graph consequence, which is also the regular case of the later
`JointBridge184Research.md:265-328`; I make no novelty claim:

> For fixed `eta>0` and `0<delta<1`, there is `C` such that every
> `d`-regular strong-spectral `G` has `tau(G)<=Cn` whenever
> `ln n<=d^((1-delta)/2)`.

Here is the independent argument, including the step needed to avoid a
logarithmic number of leftover paths. Bounded `d` is paid by singleton
edges. For large `d`, choose `T=ceil(log_2 d)` in Proposition B; (5.1)
holds since `u^2(k/T)` is a positive power of `d` divided by `O(log d)`.
Fix a favorable spanning sparse union `R` and its layers. Put
`mu=k/T`, `sigma=d^(-a/4)`, and
`L=ceil(ln(C_1 n)/ln(1/sigma))=O(ln n/ln d)`.

Lovasz partitions `G-R` into at most `n/2` paths and cycles. The one-pass
saturated-core reselector from `EndpointRebalancing184Research.md:97-195`
can use `r=ceil(f(d))`, where `f(d)=1+log_2 log_2(2d+2)`. If the initial
path count is `p`, its saturated set has size at most `2p/r`; all erased
edges are internal to that set except at most `2p` crossing edges. The
actual erased internal graph has maximum degree at most `d`, so the
**proved** CFS general bound `tau(X)<=C_0 |V(X)| f(d)` pays it in `O(p)`
pieces. The retained endpoint load is at most `r=O(log log(d+3))`. Write
`p_j` and `w_j` for the number and total source-edge mass of unresolved
paths.

The degree condition gives

\[
 {rL^2\over\mu}
 \le C_{\eta,\delta}
      {r(\ln n)^2\over d^{1-\delta}\ln d}
 \le C_{\eta,\delta}{r\over\ln d}=o(1).                     \tag{6.2}
\]

Choose it small enough that **each** path is marked colliding with
probability at most `1/64`. Consequently the expected total marked weight
is at most `1/64` of the total for both weights `1` and `|E(P_i)|`. Markov
bounds the failure probability for each half-contraction by `1/32`; bounding
the visit count by four times its expectation fails with probability at
most `1/4`. Their sum is less than one, so one outcome in each fresh layer
simultaneously halves `p_j`, halves `w_j`, and controls the visit cost.
After `ceil(log_2 d)` rounds, `w_T<=nd/(2*2^T)<=n/2`, so the remaining
actual source **edges**, not merely paths, can be paid individually.

For the accepted paths, `sum_j p_j<=n`, Jensen gives
`sum_j sum_i ln a_i<=n(ln d+2 ln 2)`, and the simultaneous edge-mass
halving gives `sum_j sum_i a_i<=nd+n`. Summing (6.1) therefore costs

\[
 O\!\left(n+{n\ln d\over\ln(1/\sigma)}+L(d+1)\right)=O_{\eta,\delta}(n).
\]

For the last term, write `n/d=e^x`: since `ln d>=ln 2`,
`(d/n)(ln n/ln d)=e^{-x}(1+x/ln d)` is uniformly bounded. Partition the
actual unused reservoir by its hereditary CFS density. All constructed
pieces are edge-disjoint and exhaust `G`. This proves the displayed
restricted consequence using CFS, Lovasz and Proposition B, not the
Erdos–Gallai conjecture. In particular, any fixed `xi>0` is covered by
`d >= (ln n)^(2+xi)` after choosing a suitable fixed `delta`.

The original Theorem C's weaker `3+xi` range follows too: its `T=ceil(log_2
n)` layers close all paths, but require `mu>>rL^2` and hence a condition of
roughly `d^(1-delta)>>(ln n)^3` up to log factors. The weighted variant
uses only `ceil(log_2 d)` layers and pays the small *edge mass* left over.
Neither capacity condition holds automatically for arbitrarily large `n`.

## 7. An order bound at and above the square-root spectral scale

Assume `d>=2` and `||A_G-(d/n)J||<=sqrt(d)`. Every vertex has at least
`d^2+d(d-1)=2d^2-d` closed walks of length four: the walks
`v-u-v-w-v`, and `v-u-w-u-v` with `w!=v`, are disjointly counted. Hence

\[
 n(2d^2-d)\le\operatorname{tr}(A_G^4)
 \le d^4+(n-1)d^2,
\qquad\text{so}\qquad n\le d(d+1).                           \tag{7.1}
\]

For any `eta>=1/2`, the stated spectral hypothesis implies the premise.
Since `ln(d(d+1))<=d^(1/4)` for all sufficiently large `d`, the restricted
result in §6 with `eta=delta=1/2` applies. The bounded degrees are again
singletons. Thus **all** `d`-regular graphs with
`rho(G)<=d^(-1/2)` have a uniform linear cycle/edge partition, and this
also handles every stronger exponent `eta>=1/2`. The same conclusion
follows from the high-degree class theorem of
`SpectralBridge184Research.md:20-40`, since (7.1) eventually implies its
`d>=(ln n)^16` hypothesis for `delta=1/2`.

For `eta>1/2`, an even simpler direct CFS argument suffices. Put
`theta=d^(1-2eta)<1`. From `tr(A^2)=nd` and the spectral hypothesis,

\[
 n-d\le(n-1)\theta,\qquad
 n\le {d-\theta\over1-\theta}.                               \tag{7.2}
\]

Eventually `theta<=1/2`, so `d>=n/2`, and CFS's established
linear-minimum-degree theorem at
`/corpus/src/1310.0632/1310.0632.tex:41-45` gives `tau(G)=O(n)` directly.
For `eta=1`, the trace-square bound forces `n=d+1` and `G=K_(d+1)`; for
`eta>1` there are no such simple hosts for `d>=2`, since their nontrivial
absolute adjacency radius is at least one.

The threshold matters for the examples below: high-girth Ramanujan
families of arbitrarily large order at a growing degree satisfy the
requested bound for fixed `0<eta<1/2`, not for every `eta>0`.

## 8. What a good mixer does **not** route

First, the degree budget alone rules out arbitrary load-one demands. In
any maximum-degree-`d` host, a radius-`ell-1` ball has at most
`2d^(ell-1)` vertices. If `|W|=n-o(n)` and `n>>d^ell`, greedily pair
`Theta(n)` distinct vertices of `W` at host distance at least `ell`.
Any reservoir on `W` with maximum degree at most `2k` has `O(nk)` edges;
edge-disjoint connectors for these pairs can serve only `O(nk/ell)`.
With `ell=floor(sqrt(kd))`, this is `o(n)`. Non-bipartite LPS graphs
provide arbitrarily large orders for each sufficiently large degree and
every fixed `eta<1/2`, so this is compatible with strong host spectrum.
It says nothing by itself about endpoints of a source partition.

There is also an **all-source-partitions** version, independently derived
here from parity and girth. It applies even to a jointly favorable raw
sample with polynomially many spanning mixers. Fix `0<eta<1/2` and
`0<delta<1`. For arbitrarily large even `d`, take a non-bipartite LPS
`d`-regular graph `G` with `rho(G)<=d^(-eta)` and girth `g>100d`; choose
its order `n` arbitrarily large. For example, take a prime `p≡1 (mod 4)`,
`d=p+1`, and a sufficiently large prime `ell≡1 (mod 4p)`; the
non-bipartite spectrum and girth bounds are stated at
`/corpus/src/2009.00554/dihedralv2.tex:587-588`. Set
`T=floor(d^((1-delta)/4))`. For all sufficiently large `d`, (5.1) holds:
`u^2(k/T)` is at least a positive constant times
`d^((1-delta)/2)`. The local-lemma event from §5 therefore has probability
at least `exp(-8n/d^5)` and gives a locally sparse, fast-mixing spanning
union `R` and `T` pairwise edge-disjoint spanning layers with polynomially
small absolute normalized radius.

Let `O` be the odd-degree vertices of `G-R`. Since `d` is even,

\[
 \mathbb E|O|={n\over2}\bigl(1-(1-2q)^d\bigr)\sim n/2.
\]

Changing one independent edge label changes `|O|` by at most two. For
large `d`, bounded differences gives

\[
 \Pr(|O|<n/3)\le e^{-n/(144d)},\qquad
 \Pr(|O|>3n/4)\le e^{-n/(16d)}.                              \tag{8.1}
\]

The first bound uses `E|O|>=5n/12`, the second `E|O|<=n/2`. For sufficiently
large `d` and then sufficiently large `n`, the sum of the two right sides
is **smaller** than `exp(-8n/d^5)`. Thus the good-layer event and
`n/3<=|O|<=3n/4` have a common outcome. This comparison of exponential
rates is essential; merely intersecting an unspecified positive-probability
event with a high-probability one would be invalid.

For this outcome, consider **any** edge partition of `G-R` into simple
cycles and nontrivial simple paths, selected after seeing `R`. Every odd
vertex is an endpoint of an odd number of paths, so the partition contains
at least `|O|/2>=n/6` paths. If some of these paths have pairwise edge-disjoint
individual links in `R`, their source/link unions are pairwise edge-disjoint
even graphs. Each contains a simple cycle and therefore at least `g`
original edges. Thus at most

\[
 {|E(G)|\over g}={nd\over2g}<{n\over200}                       \tag{8.2}
\]

of the paths can be closed simultaneously, regardless of how the source
partition or links were chosen. Here `W=V` is itself a valid favorable core;
this does not say that every other choice of a pruned core must fail. The
claim is not vacuous: pair incident edges
at each vertex of `G-R`, leaving one unpaired exactly at each odd vertex.
The resulting transition trails have exactly `|O|/2` pairs of distinct
endpoints. Loop-erase them into simple paths and cycles; endpoint load is
one, and the number of cycles is at most `|E(G-R)|/g<n/200`. The total
number of source pieces is less than `3n/8+n/200<n/2`.

The conclusion only refutes **individual closure of all paths**. If a
source singleton is already paid as a piece, it need not be routed; paths
can also be shortened, repacked, or grouped. In fact `G` itself is even,
so it decomposes into simple cycles, all of length at least `g`, using
fewer than `n/200` cycles. Thus it is emphatically not a counterexample to
a linear graph partition. This parity observation is related to the
quotient-parity argument in `JointBridge184Research.md:427-473`; the
singleton-fiber high-girth case above is sufficient here.

I also checked the target note's separate **high-probability long-endpoint**
construction in `SpectralBridge184Research.md:568-679`. At a fresh vertex
of a nonbacktracking transition trail in `G-R`, the incoming edge is known
to be unsampled but the other `d-1` incident edges and the local pairing
are fresh, because a chord or repeat in the first `d` steps would violate
`g>100d`. With `h=d-Bin(d-1,q)`, the chance that the incoming edge is the
unpaired edge is `1/h` when `h` is odd and zero otherwise. Since `qd->∞`,
this conditional stopping hazard lies between `1/(3d)` and `3/d` for
large `d`. An odd start therefore has a fixed positive probability to stop
between `d/2` and `d` steps; those trails are simple and geodesic. The
success indicator depends only on edge variables incident to the radius-`d`
ball and local permutations in that ball. A distance-`2d+1` dependency
bound gives variance at most `2n d^(2d+1)`, whereas the Moore bound gives
`n>=(d-1)^(50d)`. Consequently a linear number of such hard trails occur
with high probability; each is counted at most twice. Odd-degree indicators
have variance at most `n(d+1)`, so the same transition-pairing/loop-erasure
argument gives a full load-one source partition of fewer than `n/2`
pieces. Also `|E(R)|<=qnd` with high probability; hence at most `2qn=o(n)`
of the paths with endpoint distance at least `d/2` can be individually
closed. Joint success over edge samples and pairings implies existence of
such a partition with high probability over the edge sample alone. This
particular raw-complement path family cannot silently be transferred across
an adaptive `O(n/d)` vertex deletion.

For each fixed **`d>=2`**, even a raw no-isolate statement cannot hold
with probability tending to one as `n` grows: at least `n/(d+1)` independent
vertices have independent isolation events of probability `(1-q)^d>0`. The
chance of no such isolate is at most `[1-(1-q)^d]^(n/(d+1))`. This does not
contradict the uniform in `n`, large-`d` exceptional-fraction guarantee of
Theorem A. The restriction `d>=2` corrects the literal wording in
`SampleRegularize184Research.md:429-433`, which says "any `d`-regular host"
and claims `(1-q)^d>0`: when `d=1`, `q=1`, so every edge of a matching is
retained and there are no raw isolates. The theorem already assumes large
`d`, so this is a minor quantifier error in the motivation, not a failure of
Theorem A.

**Remaining gap.** CFS pays each actual subgraph of the sparse reservoir;
it does not pay the dense complement merely from the existence of that
reservoir. Neither Theorem A nor Proposition B supplies the weighted bridge
capacity for unrestricted `n`, or a universal joint source-selection,
repacking, grouped-closing, or dense/sparse structural certificate. The
examples disprove the indicated routing shortcuts, not all possible ways
to combine the core with CFS, and not the full linear-partition conjecture.

## 9. Exact tests and concrete shortcut counterexamples

Run from `/workspace/leanproject`:

```sh
python3 Submission/SampleCoreAudit184ResearchVerify.py
```

The new checker uses only the standard library. Its combinatorial tests use
integers and rational numbers, not floating spectral approximations.

* It exhausts all `59,809` host/sample pairs on labelled hosts with at most
  five vertices using toy `q=1/2`, cut tolerance `3/8`, and density threshold
  `|S|^(3/2)/2`. It checks `26,705` exact rooted-tree counts, `1,841,653`
  all-set inside-`Z_s` repair inequalities, and `5,634` disconnected-host-
  component cut identities. These toy constants are not Theorem A's.
* It exhausts all samples of `C4`, `K4`, `K5`, the triangular prism,
  `K3,3`, and the octahedral graph, and adds one explicit `K8` cascade
  sample. For toy `q=1/2`, `u=1/2`, `alpha=2/5`, it explores all reachable
  deletion states across legal orders and verifies `20,234` charged prefixes,
  the exact terminal
  degree/cut/quadratic bounds, and `87,338` disjoint-discrepancy inequalities.
  The `K8` sample has edge-bit mask `0x62935c2`, initial exception
  `Z={0,4,6}`, subsequent deletion `T={2}`, and survivor `W={1,3,5,7}`.
  This is a bookkeeping test, not an asymptotic probability or spectrum
  proof.
* At the **actual** stated parameters on `K5`, take
  `d=4`, `eta=delta=1/2`. Then `q=1/2`, `a=1/16`, and the required induced
  degrees are exactly 1 or 2. The required `|W|>=4` and `rho(H)<1` force
  the connected non-bipartite maximum-degree-two graph `H` to be `C5` on
  all five vertices. Its radius is `(1+sqrt(5))/4<4^(-1/64)`, and the
  density condition is automatic. There are exactly 12 labelled `C5`
  samples among `2^10`, so the success probability is **`3/256`**, far below
  `1-4^(-10)`. This does not contradict Theorem A: `d=4` is below its
  required `d0`.
* On `K4`, let `d=3`, `eta=1/2`, `delta=log_3(2)`, so `q=1/2` and
  `alpha=(2/3)^(1/8)`. The required degrees are exactly 1 and `|W|>=3`;
  every such positive-degree induced graph is bipartite, so **none** of
  the 64 samples satisfies `rho(H)<1`. Again this tests the indispensable
  large-`d` quantifier rather than refuting the theorem.
* In the strong-spectral host `K6`, the raw sample `K3 union K3` at
  `q=2/5` has every degree exactly `qd=2` but has two components and
  `rho=1`; `K3,3` at `q=3/5` has every degree exactly `qd=3`, is
  connected, satisfies the factor-two all-cut comparison, but has `-1`.
  Each configuration has strictly positive sample probability
  `1259712/30517578125`. These examples disprove degree-only and one-sided
  connectivity/spectrum shortcuts, not the large-degree theorem.
* For the toy density exception in a sampled triangle, the only bad set is
  the fully sampled triangle. Thus `Pr(v in Z_s)=1/8` and
  `E[deg_R(v) 1_(v in Z_s)]=1/4`, whereas
  `qd Pr(v in Z_s)=1/8`; multiplying by `qd` would be an invalid
  independence shortcut. An exact cycle-partition dynamic program also
  verifies `tau(K5)=2<3=tau(K4)`, so `tau` is not deletion-monotone.
* The raw-isolate qualifier is also checked exactly: a `d=1` matching is
  retained with probability one. For `C6`, `d=2` and `q=2/3` (so
  `delta=log_2(3/2)`), the probability of no isolates is `416/729`; the
  probability of no isolates at the three pairwise nonadjacent vertices is
  exactly `[1-(1-q)^2]^3=512/729`.
* For the nonregular diamond `H=K4` minus one edge, take `k=5/2` and
  `m=4`. The checker uses all 30 exact principal minors to prove
  `||D^(-1/2)(A_H-(k/m)J)D^(-1/2)||<4/5`, and a negative determinant
  to prove this error norm exceeds `3/4`. Independently, exact generalized
  eigenvalue determinants give `spec(N_H)={1,0,-1/3,-2/3}` and
  `rho(H)=2/3`. This tests the rank-one normalization and both spectral
  signs without assuming the error norm equals the normalized radius.
* On `C10`, the checker exhausts `15,117` combinations of a reservoir and
  a source path/cycle partition and checks odd-endpoint parity and the
  `|E(G)|/g=1` individual-closure capacity. Separately, five antipodal
  pairs have only one simultaneously routable pair. These are exact finite
  illustrations of §8, not asymptotic spectral examples. The checker also
  verifies `tr(A^4)=324` for the `9`-vertex rook graph `K3 square K3`,
  whose nontrivial eigenvalues are `1,-2`, as a real `eta=1/2` moment test.

I reran the existing `SampleRegularize184ResearchVerify.py`,
`DegreeSample184ResearchVerify.py`, and `SpectralBridge184ResearchVerify.py`;
all passed. These finite tests do not prove Chernoff, CFS, LLL,
Bilu–Linial, or the asymptotic theorems. No input note or `Spec.lean` was
modified. The initial and final SHA-256 of `Submission/Spec.lean` was
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
