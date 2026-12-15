# Erdős 184: layered spectral bridges, a linear class theorem, and routing obstructions

## Status and precise result

This is a **paper proof of a restricted class theorem**, not a proof or
counterexample of Erdős 184. The class theorem and most of its spectral,
probabilistic, and graph arguments are **not Lean formalized**.
`Submission/Spec.lean` is unchanged. The existing `EndpointBalance184.lean`
proves the endpoint reselection and repacking input, but does not close the
resulting paths.
`SpectralBridge184Research.lean` kernel-checks three halving-sum estimates,
the sharp simple-cycle partition of an actual edge-disjoint path union by its
number of common vertices, and a numerical capacity implication. The spectral,
probabilistic, and global routing arguments remain paper proofs.
`SpectralBridge184ResearchVerify.py` gives finite checks, not an all-orders
proof.

All graphs are finite and simple. `tau(G)` is the least number of **simple
cycles and singleton edges in an edge partition**. For a graph without
isolates, let `rho(G)` be the largest absolute value of the eigenvalues of
`D^(-1/2) A D^(-1/2)` after omitting **one** eigenvalue `+1`. In particular,
extra `+1` eigenvalues and the eigenvalue `-1` are included. Thus
`rho(G)<1` implies connectedness and non-bipartiteness. For a regular graph
this is the normalized nontrivial spectral radius in the question.

**High-degree spectral theorem.** Fix `eta>0`, `0<delta<1`, and `kappa>=1`.
There is a constant `C=C(eta,delta,kappa)` such that every `n`-vertex graph
with maximum degree `d>=2`, minimum degree at least `d/kappa`,

\[
 rho(G)\le d^{-\eta},\qquad d\ge(\ln n)^{8/(1-\delta)},       \tag{0.1}
\]

has `tau(G)<=Cn`. In particular, the requested `d`-regular case holds. With
`delta=1/2` one may use the exponent **16** in (0.1). The constants and all
intermediate inequalities are made explicit in Sections 1--4. This theorem
is uniform in `n,d,G` once `eta,delta,kappa` are fixed. It uses Lovász's
path/cycle partition theorem, the stated CFS long-cycle lemma, and matrix
Bernstein; it does not assume the 184 conjecture. We make no literature-wide
priority claim.

The proof keeps the **raw sampled reservoir** for routing. An `O(n)`
alteration is used only to certify that every subgraph of the raw reservoir
has an `O(n)` partition. Actually deleting the exceptional edges can destroy
a layer's expansion. The source partition is made *after* the reservoir is
fixed and uses the complement of the **whole raw reservoir**.

Further conclusions:

* The same proof yields an abstract layered-mixer criterion for graphs whose
  own normalized spectrum is poor, and it handles fixed degree ratio
  `kappa`, not just regular graphs. A concrete connected example has
  `rho(G)->1` while satisfying that criterion (Section 5).
* The exponent-16 degree hypothesis is not established as sharp. It is not
  legitimate simply to remove all degree conditions: for non-bipartite
  Ramanujan graphs of arbitrarily large degree, with high probability the
  source complement of a `d^(-delta)` reservoir has a complete Lovász-sized
  partition with endpoint load one and `Omega(n)` designated hard paths, of
  which at most `o(n)` can be closed by edge-disjoint reservoir links
  (Section 6). The endpoint reselector leaves this particular path family
  unchanged; another source partition or joint repacking is not ruled out.
* The method does not prove a universal `O(n)` bound. A growing-dimensional
  Hamming product is linearly decomposable but defeats a natural static
  reduction to `O(n)` total vertex mass of fixed-parameter spectral blocks,
  fixed-parameter locally sparse blocks, and `O(n)` residual singletons
  (Section 7). This does not exclude other strategies.

## 1. A raw-reservoir hereditary certificate

We use the independent degree-sampling result and proof in
`DegreeSample184Research.md`, Sections 1--2. For completeness its exact
needed form follows. Set

\[
 \epsilon=\delta/2,\quad K=16/\delta,\quad q=d^{-\delta},\quad
 \Gamma_\delta=2+\frac{2(288/\delta)^{1/(1-\delta/2)}}
                         {1-2^{-\delta/(2-\delta)}}.            \tag{1.1}
\]

Let `R_0` contain each edge of a graph of maximum degree at most `d>=2`
independently with probability `q`. With probability at least `1-2d^(-12)`
there is `D subset E(R_0)` such that

\[
 |D|\le n/d^2,\qquad e_{R_0-D}(S)\le K|S|^{2-\epsilon}
       \quad\text{for every }S\subseteq V.                    \tag{1.2}
\]

Moreover, on the **same event**, for every subgraph `J` of the *raw* `R_0`,

\[
 \tau(J)\le \Gamma_\delta n+|E(J)\cap D|
           \le (\Gamma_\delta+1/4)n.                           \tag{1.3}
\]

Here `n` is the ambient order; (1.3) does not assert a bound by a constant
times the support size of `J`. It is not an appeal to monotonicity of `tau`.
The actual unused edges of `D` may be made singletons after routing; used
edges of `D` belong to the constructed cycles.

For the alteration proof, call a connected vertex set `S` in the **original**
graph bad if `e_{R_0}(S)>K|S|^(2-epsilon)`. Put `Z` equal to the union of
all bad sets, and `D=E(R_0[Z])`. For `s=|S|>=2`, writing
`m=e_G(S)<=s min(s,d)/2` and
`t=floor(K s^(2-epsilon))+1`, the binomial-subset union bound gives

\[
 \Pr(S\text{ bad})\le (emq/t)^t
 \le \bigl[(e/2K)d^{-(\delta-\epsilon)}\bigr]^t\le d^{-8s},
\]

with probability zero if `t>m`. We used
`min(s,d)/s^(1-epsilon)<=d^epsilon` and
`K(delta-epsilon)=8`. At a fixed vertex the number of connected `s`-sets is
at most `(ed)^(s-1)`: encode a canonical rooted spanning tree in neighbor
slots, using the rooted `d`-slot tree count
`(1/s) binom(ds,s-1)`. Consequently

\[
 \Pr(v\in Z)\le \frac{e d^{-15}}{1-e d^{-7}}<4d^{-15},\quad
 \mathbb E|D|\le d\mathbb E|Z|/2<2nd^{-14}.
\]

Markov gives (1.2)'s edge bound. A bad connected set in the original sample
is contained in `Z` and has all its sampled internal edges deleted; a
nonbad one remains nonbad. For an arbitrary `S`, sum over the components of
`G[S]` and use `sum s_i^(2-epsilon)<=|S|^(2-epsilon)`.

The numerical `Gamma_delta` follows from the CFS long-cycle lemma: an
`(epsilon,K)`-sparse graph on `n` vertices with `m>2n` edges contains a
cycle of length at least `(m/(18Kn))^(1/(1-epsilon))`. See CFS,
*Cycle packing*, `/corpus/src/1310.0632/1310.0632.tex:212-234`. In the
range `2^(j-1)n<m<=2^j n`, summing the cost of greedy cycles, even from
`j=1`, is bounded by

\[
 \frac{2(18K)^{1/(1-\epsilon)}}
      {1-2^{-\epsilon/(1-\epsilon)}}n.
\]

Stop at `2n` edges and use singletons. Apply this to `J-D`, padded to `n`
vertices, and use `J intersect D` as singletons to obtain (1.3).

## 2. A deterministic layered-mixer criterion

The following is the routing lemma actually established; it also applies
when the host graph itself has no spectral expansion. Let `n>=3`, let the
host `G` have maximum degree `2<=d<=n-1`, and put

\[
 r=2\lfloor\log_2(n+2)\rfloor+3,\qquad
 b_\kappa=\frac53\sqrt{3\kappa}.                               \tag{2.1}
\]

Suppose a spanning edge set `R_0 subset G` has:

1. `tau(J)<=b_R n` for **every** subgraph `J subset R_0`;
2. `T=ceil(log_2 n)` edge-disjoint spanning subgraphs `R_j subset R_0`, each
   with minimum degree at least `k/2`, degree ratio at most `3kappa`, and
   normalized absolute nontrivial spectral radius at most `sigma`, where
   `0<sigma<=1/2`;
3. an integer `L>=1` for which
   \[
      \sigma^L\le\frac{1}{12\kappa\sqrt{3\kappa}\,n},\qquad
      k\ge640\kappa rL^2.                                     \tag{2.2}
   \]

Then

\[
\begin{aligned}
 \tau(G)\le{}&(b_R+5/2+24b_\kappa)n\\
 &+\frac{8b_\kappa n(\ln d+2\ln2)}{\ln(1/\sigma)}
 +80\kappa Ld\bigl(2+\log_2(n/d)\bigr).                       \tag{2.3}
\end{aligned}
\]

In particular, (2.3) is `O(n)` if `b_R,kappa` are bounded,
`log(1/sigma)=Omega(log d)`, and `L=O(log n/log d)`, with fixed implicit
constants. The conditions concern the actual residual reservoir, not just
its original partition number. All layer graphs and source paths may be
chosen adaptively after `R_0` is exposed; no independence between the source
and the sampled layers is required once (2.2) is fixed.

### 2.1. Source paths and endpoint balancing

Apply Lovász to `H=G-R_0`, partitioning its edges into `c` simple cycles and
`p` nontrivial simple paths, `c+p<=n/2`. Lovász's theorem is stated in
CFS, `/corpus/src/1310.0632/1310.0632.tex:10-16`. Apply
`EndpointBalance184.lean`, theorem `reselection_logarithmic_linear`, to the
path family. At cost at most `4p` cycles/singletons, it keeps at most one
contiguous nontrivial subpath of each source path, with maximum endpoint load
at most `2 floor(log_2(2p+2))+3<=r`. Some paths may disappear, and erased
edges of different paths can be repacked together. The designated old cycles
and repacked pieces number at most `c+4p<=2n`.

Write the retained paths as `P_i`, with vertex size `a_i>=2`. Their edges
are still disjoint and outside all of `R_0`. In any later round, for its set
of `p_j` unresolved paths,

\[
 \sum_i(a_i-1)\le |E(G)|\le nd/2,\quad
 \sum_i a_i\le nd,\quad a_i\le n.                             \tag{2.4}
\]

The upper bound `nd` also uses `p_j<=n/2` and `d>=2`. We do not assert that
reselection erases only `O(n)` *edges*.

### 2.2. Conditioned bridges and edge congestion

Fix one layer, its transition matrix `P`, stationary law `pi`, and its
normalized symmetric matrix `N`. Set `R=3kappa`. The degree ratio implies

\[
 1/(Rn)\le\pi(v)\le R/n,\qquad \pi(u)/\pi(v)\le R.
\]

The spectral theorem and reversibility give, for all `t>=0`,

\[
 |P^t(x,v)-\pi(v)|\le\sqrt R\,\sigma^t.                       \tag{2.5}
\]

For `t>=L`, (2.2) implies `3pi(v)/4<=P^t(x,v)<=5pi(v)/4` for all
`x,v`. For every unresolved path with ends `x,y`, independently sample a
`2L`-step random walk **conditioned on ending at `y`**. The denominator
`P^(2L)(x,y)` is positive. This is a bridge distribution, not an
unconditioned walk. The time reversal of this bridge is the corresponding
bridge from `y` to `x` by reversibility.

For an unoriented edge `{u,v}` and a time `t<L`, the bridge's traversal
probability is at most

\[
 \frac53\left(\frac{P^t(x,u)}{\deg(u)}+
                 \frac{P^t(x,v)}{\deg(v)}\right),             \tag{2.6}
\]

because the remaining walk length is at least `L` and both the tail and the
conditioning denominator are within factors `5/4,3/4` of `pi(y)`. For the
second half use the reversed bridge and the finish endpoints. Endpoint load
`r` gives

\[
 \sum_iP^t(x_i,u)\le r\sum_x P^t(x,u)
  =r\sum_x\frac{\pi(u)}{\pi(x)}P^t(u,x)\le3\kappa r.
\]

The same holds for finish endpoints. As every layer degree is at least
`k/2`, (2.6) yields total expected traversal load at most `20kappa r/k`
per time and

\[
 \sum_i\mathbb E N_i(e)\le 40\kappa rL/k,                     \tag{2.7}
\]

where `N_i(e)` counts **all** traversals, including repeats by one walk.
Mark path `i` bad if its walk shares an edge with any other walk. Independent
bridge choices and a union bound over edges give

\[
 \Pr(i\text{ bad})\le
 \sum_e\mathbb E N_i(e)\sum_{h\ne i}\mathbb E N_h(e)
 \le80\kappa rL^2/k,\quad
 \mathbb E B\le p_j/8.                                       \tag{2.8}
\]

This last inequality uses the **slack** in (2.2). Bounding only `E B<=p_j/2`
does not by itself give a positive-probability half-contraction together
with another event.

### 2.3. Correct bridge marginals and visits to the source

For `0<=t<=L`, the exact bridge marginal is

\[
 \Pr(X_t=v\mid X_0=x,X_{2L}=y)
 =\frac{P^t(x,v)P^{2L-t}(v,y)}{P^{2L}(x,y)}
 \le\tfrac53P^t(x,v).                                       \tag{2.9}
\]

For `t>=L` use the reversed bridge and `P^(2L-t)(y,v)`. Consequently the
marginal is `O_kappa(1/n+sigma^min(t,2L-t))`. The proposed bound using
`sigma^t` all the way to `t=2L` is **false**: the bridge is at `y` with
probability one at its last time.

For a source vertex set `S` of size `a`, writing `s=min(t,2L-t)`, (2.5)
and (2.9) imply

\[
 \Pr(X_t\in S)\le 5\kappa a/n+b_\kappa\min(1,a\sigma^s).
\]

Here we have also used the trivial probability bound 1. Since `sigma<=1/2`,

\[
 \sum_{s\ge0}\min(1,a\sigma^s)
 \le 3+\frac{\ln a}{\ln(1/\sigma)}.
\]

Therefore the total number of **walk visits**, including endpoints and
repetitions, to its own source path has expectation at most

\[
 M_i=6b_\kappa+
       \frac{2b_\kappa\ln a_i}{\ln(1/\sigma)}
       +20\kappa L a_i/n.                                    \tag{2.10}
\]

This is the claimed intersection estimate with the endpoint correction; it
is a walk-visit bound and hence also bounds the distinct intersections of
any loop-erased connector with its source.

### 2.4. Simultaneous choice, simple cycles, and geometric sums

In round `j`, let `I_j` count all own-source visits of **all** proposed
bridges and put `M_j=sum_i M_i`. Markov and (2.8) give

\[
 \Pr(B>p_j/2)\le1/4,\qquad \Pr(I_j>4M_j)\le1/4.
\]

Thus one outcome satisfies both `B<=p_j/2` and `I_j<=4M_j`. Fix it; reject
all bad bridges, route the rest, and continue with the untouched next layer.
This works conditionally on every earlier choice. At most `T=ceil(log_2 n)`
rounds are needed, because `p_j<=n/2^(j+1)` and the last unresolved count is
an integer. The layers need not be mutually independent after being fixed.

Chronologically loop-erase each accepted walk into a simple connector `Q_i`.
The connectors in a round are edge-disjoint, and connectors in different
rounds use disjoint layers. All discarded/repeated walk edges remain unused
reservoir edges. `P_i` and `Q_i` are edge-disjoint, but can meet at internal
vertices, in arbitrary orders. If
`s=|V(P_i) intersect V(Q_i)|>=2`, their connected union is even and has
cycle-space dimension

\[
 |E(P_i\cup Q_i)|-|V(P_i\cup Q_i)|+1=s-1.
\]

It partitions into simple cycles, whose edge-disjoint incidence vectors are
linearly independent, so there are at most `s-1`, hence at most `1+I_i`,
cycles. This direct conclusion is kernel-checked for actual simple
walks in `two_paths_ambient_cycle_partition_intersections`: it proves an
ambient edge partition exists with `number of cycles + 1 <= s`. The Lean proof
uses even closed trails and injects the cycles into edges outside a spanning
tree, rather than formalizing a cycle space. This is not an assertion that
the union itself is one simple cycle.
Different unions are edge-disjoint even when they share vertices. At the end,
partition the unused subgraph of `R_0` using property 1.

For the total, Jensen and (2.4) give, with zero contribution for `p_j=0`,

\[
 \sum_i\ln a_i\le p_j\ln(nd/p_j),\quad
 \sum_i a_i/n\le\min(d,p_j).
\]

For `d>=2`, `x ln(nd/x)` increases on `0<x<=n/2`; substituting
`p_j<=n/2^(j+1)` and summing the geometric series gives

\[
 \sum_jp_j\le n,\qquad
 \sum_jp_j\ln(nd/p_j)\le n(\ln d+2\ln2).                     \tag{2.11}
\]

Also

\[
 \sum_j\min(d,p_j)\le d\bigl(2+\log_2(n/d)\bigr).             \tag{2.12}
\]

For (2.12), use `ceil(log_2(n/d))` terms bounded by `d`, then sum the
remaining geometric tail. The accepted paths contribute at most `n/2`
additional `1` terms, and the visits contribute at most `4 sum_j M_j`.
Together with `2n` earlier pieces and `b_R n` unused-reservoir pieces, this
is exactly (2.3).

The length term is truly linear on the claimed scale. Put `t=ln(n/d)>=0`.
Since `ln d>=ln2`, `ln n/ln d<=1+t/ln2`. If
`L<=B ln n/(theta ln d)`, then

\[
 \frac{\theta Ld(2+\log_2(n/d))}{Bn}
 \le e^{-t}(1+t/\ln2)(2+t/\ln2)
 \le 2+\frac3{e\ln2}+\frac4{e^2(\ln2)^2}<5.                 \tag{2.13}
\]

We bounded `t e^(-t)<=1/e` and `t^2 e^(-t)<=4/e^2`. This proves the
nontrivial `L d(1+log(n/d))=O(n)` assertion; it is not the false bound
`nL=O(n)`.

## 3. Simultaneous layer concentration

Fix `eta,delta,kappa` as in the theorem and set

\[
 a=(1-\delta)/8,\quad \theta=\min(\eta/2,a),\quad
 B_\kappa=2+\frac{\ln(12\kappa\sqrt{3\kappa})}{\ln3}.         \tag{3.1}
\]

Take `T=ceil(log_2 n)` and independently label each **original** edge either
`0` with probability `1-q` or label `j` with probability `q/T` for each
`1<=j<=T`, where `q=d^(-delta)`. The union of nonzero labels is exactly the
independent `q`-edge sample `R_0`; each layer is an independent edge sample
*across edges* with probability `beta=q/T`. Different layers are disjoint,
not mutually independent. Put

\[
 \mu=\beta d=d^{1-\delta}/T,\quad M=2nT,\quad
 t_0=10\sqrt{\mu\ln M},\quad
 \alpha=10\kappa\sqrt{\ln M/\mu}.                             \tag{3.2}
\]

If `alpha<=1/2`, then `t_0<=mu/2`. With probability at least
`1-2M^(-10)`, **all** layers simultaneously satisfy

\[
 \|A_j-\beta A_G\|\le t_0,\qquad
 |\deg_j(v)-\beta\deg_G(v)|\le t_0\quad\text{for all }v.     \tag{3.3}
\]

Indeed, for `B_e` with ones at the two off-diagonal entries of edge `e`,
`||B_e||=1` and `sum beta(1-beta) B_e^2<=mu I`. Matrix Bernstein gives
`2n exp[-t_0^2/(2(mu+t_0/3))]` per layer. The scalar Bernstein degree bound
has the same exponent. With `t_0<=mu/2`, the exponent is at least
`(300/7) ln M`; union over all layers and vertices gives the stated loose
failure bound. No layer-independence assumption is made.

On (3.3), each layer has degree between `(1-alpha) beta deg_G(v)` and
`(1+alpha) beta deg_G(v)`. Its minimum degree is at least `mu/(2kappa)`,
its degree ratio is at most `3kappa`, and its stationary law is within a
constant factor of uniform. To control its normalized spectrum, set

\[
 W=\operatorname{diag}\sqrt{\beta\deg_G(v)/\deg_j(v)}.
\]

For `alpha<=1/2`, `||W||<=sqrt(2)` and `||W-I||<=2alpha`. The normalized
layer adjacency differs from `W N_G W` by at most `2alpha` in operator norm,
and `||W N_G W-N_G||<5alpha` because `||N_G||=1`. Weyl's inequality,
with the top eigenvalue of each normalized adjacency equal to 1, gives

\[
 \rho(R_j)\le\rho(G)+7\alpha.                                \tag{3.4}
\]

Thus this really controls the **absolute** nontrivial eigenvalues, not just
an edge-expansion or one-sided spectral gap. It also rules out disconnected
and bipartite layers when the right side is below 1.

## 4. Explicit verification of all parameters

Let

\[
\begin{aligned}
 D_* =\max\{&3,\ 2^{2/\eta},\ 2^{1/\theta},\
              (420\kappa)^{1/(2a)},\\
 & [15360\kappa^2 B_\kappa^2/(\theta^2(\ln2)^2)]^{1/(4a)}\},\\
 C_* =\max\{&D_*/2,\ \Gamma_\delta+3+24b_\kappa
              +(24b_\kappa+400\kappa B_\kappa)/\theta\}.
                                                                  \tag{4.1}
\end{aligned}
\]

These are deliberately enormous, but explicit, finite, and independent of
`n,d,G`. If `d<D_*`, use every edge as a singleton, costing at most
`D_* n/2`. Now assume `d>=D_*` as well as (0.1). Since
`T<=3 ln n`, `ln M<=3 ln n`, and `ln n<=d^a`, (3.2) yields

\[
 \alpha\le30\kappa(\ln n)d^{-4a}\le30\kappa d^{-3a}.
\]

The `(420kappa)^(1/(2a))` term in `D_*` implies `alpha<=1/2` and
`7alpha<=d^(-theta)/2`. The `2^(2/eta)` term implies
`rho(G)<=d^(-eta)<=d^(-theta)/2`; the `2^(1/theta)` term implies
`sigma=d^(-theta)<=1/2`. Hence (3.4) proves every layer has radius at most
`sigma`.

Set

\[
 L=\left\lceil\frac{\ln(12\kappa\sqrt{3\kappa}\,n)}
                         {\theta\ln d}\right\rceil,
 \quad k=\mu/\kappa.
\]

Then `sigma^L` has the required bound, and for `n>=3`, `d<=n-1`,

\[
 r\le8\ln n,\quad
 L\le B_\kappa\frac{\ln n}{\theta\ln d},\quad
 \frac{k}{rL^2}\ge
 \frac{\theta^2 d^{1-\delta}(\ln d)^2}
      {24\kappa B_\kappa^2(\ln n)^4}
 \ge\frac{\theta^2 d^{4a}(\ln2)^2}{24\kappa B_\kappa^2}
 \ge640\kappa.                                                \tag{4.2}
\]

The final inequality is exactly the last term in `D_*`. The first degree
bound in (2.2) follows from (3.3). The raw-reservoir certificate (1.3)
fails with probability at most `2d^(-12)`; all layer conditions fail with
probability at most `2M^(-10)`. Their sum is less than one for `n,d>=3`.
There is no unjustified intersection of merely positive-probability events.
Fix a sample satisfying both.

Apply (2.3) with `b_R=Gamma_delta+1/4` and use
`ln(1/sigma)=theta ln d` and (2.13) with `B=B_kappa`. The result is
`tau(G)<=C_* n`, proving the high-degree theorem including its small-`d`
case. If `n<3`, the conclusion is immediate. For a regular graph take
`kappa=1`. No efficient algorithm for finding the alteration, the favorable
bridge choices, or the CFS decompositions is claimed.

## 5. How far does the spectral class extend?

### A graph outside the global spectral class with the same certificate

Let `n=2m` and first sample `R_0` and its layers from the complete graph
`K_n` using `delta=1/2`. For all sufficiently large `n`, Sections 1 and 3
provide a simultaneous outcome with the raw hereditary certificate and
fast-mixing disjoint layers; their maximum degrees sum to `O(sqrt(n))`.
Add all edges of two disjoint `m`-cliques on equal halves `A,B`, and call
the resulting graph `G`. Then `R_0 subset G`, and the mixer certificate
still applies: `Delta(G)=Theta(n)`, the layer degree is
`Theta(sqrt(n)/log n)`, and the layer spectral radius is a negative power of
`n`. Yet `G` has at most `O(n^(3/2))` edges across `A,B`, while all degrees
are `m-1+O(sqrt(n))`. The cut Rayleigh quotient for the centered indicator
of `A` gives `lambda_2(G)>=1-O(n^(-1/2))`. Thus `rho(G)->1`, although
(2.3) still proves a linear partition. This example can also be treated by
partitioning the cliques and the hereditary cross-reservoir separately;
it is an extension of the certificate, not a claim of a previously unknown
class.

### A sparse-in-degree, non-locally-sparse spectral example

For odd primes `p`, let `F=F_(p^2)` and consider the additive group `F^2`.
Use the symmetric generating set

\[
 \{(x,x^2),(-x,-x^2):x\in F^*\}
 \ \cup\ \{(0,z):z\in\mathbb F_p^*\}.
\]

The two parabola sets are disjoint in odd characteristic, and the vertical
set is disjoint from them. The resulting Cayley graph has

\[
 n=p^4,\quad d=2(p^2-1)+(p-1),\quad
 \rho(G)\le(3p+1)/d=O(d^{-1/2}).                             \tag{5.1}
\]

To see the last bound, diagonalize by additive characters. For a nonzero
quadratic coefficient, the complete quadratic Gauss sum has magnitude `p`:
its squared magnitude is `p^2` after the change of variables `h=x-y` and
summing over `y`. Each nonzero-parabola sum is therefore at most `p+1`; the
vertical subgroup contributes at most `p-1`. If the quadratic coefficient
is zero but the linear one is nonzero, each parabola sum is `-1`. This proves
(5.1). For every fixed `eta<1/2`, these graphs eventually satisfy the theorem
with `delta=1/2`, while `d=Theta(sqrt(n))`. Each vertical `F_p`-coset is a
`p`-clique, so for any fixed `epsilon>0,K` the full graph eventually fails
`(epsilon,K)`-local sparsity. It is not covered by the cited
`h(G)>=40 n^(3/4)F(n)^(1/2)` criterion either, since `h(G)<=d`. This only
compares these specific certificates; it is not a claim that no other known
method handles the example.

## 6. A low-degree obstruction with a full Lovász-sized source partition

This is an edge-budget obstruction even for arbitrarily long links. It is
stronger than a bad prescribed *subfamily*: with high probability the source
**complement of the raw sample** has a complete path/cycle partition of at
most `n/2` pieces, with endpoint load one, containing linearly many hard
paths. The endpoint reselector keeps all of those paths unchanged.

**Theorem 6.1.** Fix `0<delta<1`. Let `G` range over even-`d`-regular
simple graphs with `d->infinity` and girth `g>100d`. Independently sample
each edge into `R_0` with probability `q=d^(-delta)`. With probability
`1-o(1)`, all of the following hold:

1. `R_0` has the hereditary ambient-`n` certificate (1.3) and at most
   `qnd` edges;
2. `G-R_0` has an edge partition into at most `n/2` simple paths and cycles,
   with endpoint load at most one, containing at least `c_0 n` paths whose
   two endpoints are at distance at least `d/2` in `G`, where
   `c_0=e^(-6)/72`;
3. at most `2qn=o(n)` of those hard paths can have mutually edge-disjoint
   links in `R_0`, regardless of the lengths or construction of the links.

**Proof.** Independently of the edge sample, give each vertex a uniform
random permutation of its `d` incident original edges. Let `H=G-R_0`.
Restrict the permutation to the `h(v)` edges of `H` at vertex `v`. If `h(v)`
is odd, leave its first edge **unpaired** and pair consecutive remaining
edges. If `h(v)` is even, pair consecutive edges, leaving none unpaired.
Every edge belongs to exactly one terminal-to-terminal trail or closed trail
in the resulting transition system. There is exactly one terminal at each
odd-degree vertex, and none at any other vertex.

Call a vertex a successful start if it has a terminal and its terminal trail
ends after between `ceil(d/2)` and `d` edges. Since `d` is even,

\[
 \Pr(h(v)\text{ odd})=\frac{1-(1-2q)^d}{2}\longrightarrow\frac12,
 \qquad qd=d^{1-\delta}\longrightarrow\infty.                 \tag{6.1}
\]

Until `d` steps, a nonbacktracking trail visits no vertex twice and has no
chord between earlier vertices: any such repetition or chord would create a
cycle of length at most `d+1<g`. When a fresh vertex is reached, only its
incoming edge has been revealed to be outside `R_0`; its other `d-1` incident
edge states and its permutation are still independent of the exposed past.
Thus its degree in `H` is `h=d-X`, with `X~Bin(d-1,q)`. Given `h`, the
incoming edge is the unpaired edge with probability `1/h` when `h` is odd,
and zero otherwise, by the uniform restricted permutation. Uniformly over
every such history, for sufficiently large `d` this stopping probability is
between `1/(3d)` and `3/d`. For the lower bound, `d` is even and
`Pr(h odd)=[1-(1-2q)^(d-1)]/2 -> 1/2`, while `h<=d`; for the upper bound
use `1/h<=2/d` when `h>=d/2` and
`Pr(h<d/2)<(2eq)^(d/2)=o(1/d)`.

For a fixed start vertex, the chance of being successful is therefore at
least

\[
 \frac13\sum_{j=\lceil d/2\rceil}^{d}
       (1-3/d)^{j-1}\frac{1}{3d}
 \ge \frac{e^{-6}}{18}=:\zeta.                               \tag{6.2}
\]

For `d>=6` we used `ln(1-x)>=-x/(1-x)`. Let `Z` be the number of successful
starts. The indicator for a start `v` depends only on the random vertex
permutations in `B_G(v,d)` and the sampled states of edges incident to that
ball. Indicators at distance greater than `2d+1` are independent. Hence

\[
 \operatorname{Var}Z\le n\max_v|B_G(v,2d+1)|
 \le 2n d^{2d+1},\qquad \mathbb EZ\ge\zeta n.               \tag{6.3}
\]

The Moore bound for `g>100d` gives
`n>=1+d sum_{h=0}^{50d-1}(d-1)^h >= (d-1)^(50d)`, so Chebyshev implies
`Z>=zeta n/2` with probability `1-o(1)`, uniformly over these graphs.
Each successful terminal trail is counted at most twice and is a simple path,
so there are at least
`zeta n/4=c_0 n` such paths. They are geodesic in `G`: a shorter alternative
would create a cycle of length `<2d<g`.

Write `O` for the odd-degree vertices of `H`. Two odd-degree indicators are
independent unless their vertices are adjacent, since the sample edges are
independent. By (6.1), `E|O|<=n/2`, and
`Var|O|<=n(d+1)`. The Moore bound and Chebyshev give `|O|<=3n/4` with
probability `1-o(1)`.

In the transition system there are exactly `|O|/2` terminal trails, and
their endpoints are distinct: a vertex has at most one unpaired edge. Loop
erase each terminal trail into one simple path, partitioning each removed
closed trail and every closed transition component into simple cycles.
All paths still have distinct endpoints. The good trails found above have
length at most `d<g`, so are already simple and remain unchanged. Every
cycle has at least `g` edges, so the total number of resulting cycles is at
most `|E(H)|/g<=nd/(2g)<n/200`. The whole edge partition has fewer than

\[
 |O|/2+n/200\le 3n/8+n/200<n/2                              \tag{6.4}
\]

pieces. These conclusions hold with high probability over the **joint**
edge sample and permutations; consequently, with high probability over the
edge sample there exists a permutation outcome and a partition as claimed.
The raw hereditary certificate (1.3) also holds with probability
`1-O(d^(-12))`, and Chernoff gives `|E(R_0)|<=qnd` with probability
`1-o(1)`.

Every link for a hard pair uses at least `d/2` edges, and links are
edge-disjoint. Therefore at most `|E(R_0)|/(d/2)<=2qn=o(n)` hard paths can
be linked. The endpoint reselection theorem with any positive capacity keeps
this partition's source paths in full: inductively, their original endpoints
are unused as endpoints of earlier paths, so each is the first and last
available vertex of its path. This proves the theorem. ∎

Such graphs occur **inside** the originally requested spectral class. For
primes `p≡1 (mod 4)` and arbitrarily large primes `ell≡1 (mod 4p)`, the
non-bipartite Lubotzky--Phillips--Sarnak graph has even `d=p+1`, absolute
nontrivial eigenvalues at most `2sqrt(p)`, and girth at least `2 log_p ell`.
Choose `ell>p^(50d)`; Dirichlet's theorem supplies arbitrarily large primes
in that progression. Then `g>100d`, and for any fixed `eta<1/2`,
`rho(G)<=d^(-eta)` for large `p`. See
`/corpus/src/2009.00554/dihedralv2.tex:587-588` and
`/corpus/src/2111.03654/main.tex:246` for the LPS properties. The Moore bound
shows these examples are far outside the degree condition (0.1).

This is not a counterexample to Erdős 184 or to the high-degree theorem.
It rules out a blanket routing statement for **every** Lovász-sized source
partition, even after endpoint balancing, in the low-degree range. A proof
might select a different partition or repack the source edges jointly.
Indeed `g>100d` implies `C_4`-freeness, and counting common-neighbor pairs
gives every `s`-vertex induced subgraph at most `s^(3/2)` edges; CFS already
partitions the entire graph in `O(n)` pieces.

### A nonsparse low-degree spectral family, and a different way to handle it

The last local-sparsity observation does not make the entire low-degree
spectral range automatic. Fix `0<eta<1/2` and choose
`0<alpha<min(1,1/(2eta)-1)`. Let `F` be the high-girth LPS graph above,
with `N` vertices and degree `d_0`, and let `s` be an odd integer with
`s~d_0^alpha`. Replace each vertex of `F` by a clique of order `s` and each
edge of `F` by a complete bipartite graph between its two cliques. The
lexicographic blowup `G=F[K_s]` has

\[
 n=sN,\qquad D=s(d_0+1)-1,\qquad
 \rho(G)\le\frac{2\sqrt{d_0-1}+1}{d_0}\le D^{-\eta}          \tag{6.5}
\]

for sufficiently large `d_0`. Indeed, its adjacency matrix is
`A_F tensor J_s+I_N tensor (J_s-I_s)`: on vectors constant in each fiber
its eigenvalues are `s lambda_i(F)+s-1`, and on the orthogonal complement
they are `-1`. The final inequality follows from
`eta(1+alpha)<1/2`. The Moore bound gives
`ln n>=50d_0 ln(d_0-1)` and `D=Theta(d_0^(1+alpha))`, so (0.1) fails for
every fixed `delta` for large `d_0`. Its `s`-cliques show that it also fails
any fixed `(epsilon,K)`-local-sparsity condition. Thus neither the high-degree
theorem nor direct global CFS sparsity covers this family.

Nevertheless this particular family has a linear partition by a different,
explicit blowup argument. In fact, for any simple graph `F` and odd `s>=3`,

\[
 \tau(F[K_s])\le \tfrac32 s\,\tau(F)+\tfrac{s-1}{2}|V(F)|.     \tag{6.6}
\]

To prove it, lift a base cycle of length `ell` to exactly `s` Hamilton cycles
on its `ell` fibers. Label fiber vertices by `Z_s` and the `s` lifted cycles
by `r in Z_s`. On an oriented base edge use the perfect matching of shift
`a_j(r)`. For even `ell`, take pairs `(r,-r)` and add 1 to one shift; for
odd `ell`, take the triple `(r,r,1-2r)` and then pairs `(r,-r)`. Because
`s` is odd, every `r -> a_j(r)` is a bijection, and the sum of the shifts
is 1 modulo `s`. Thus the `s` lifts partition every complete bipartite link,
and each lift is a single cycle through all `ell s` vertices. A base
singleton edge lifts to `K_{s,s}`: pairing shifts `(0,1),(2,3),...` gives
`(s-1)/2` Hamilton cycles and the last matching gives `s` singletons, for
at most `3s/2` pieces. Finally Walecki partitions every odd clique `K_s`
into `(s-1)/2` Hamilton cycles. Different lifted base pieces use disjoint
links, so (6.6) is an **edge partition**, not a cover. Since `F` is
`C_4`-free, `tau(F)=O(N)` by CFS; hence (6.6) gives `tau(G)=O(n)`. This
example identifies an unaddressed range of the layered proof, not an actual
counterexample or a claim that no other known method applies.

## 7. A barrier to a universal sparse/expander block reduction

Let `X=K_t \square ... \square K_t` with `k` factors, `n=t^k`, and
`t,k->infinity`. Its maximum degree is `k(t-1)`, it contains `t`-cliques,
and its second normalized eigenvalue is
`1-t/[k(t-1)]->1`. Thus it is neither globally fixed-parameter locally
sparse nor in the small-spectral-radius class.

Fix parameters `kappa>=1`, `eta>0`, `0<epsilon<1`, and `gamma>=1`. Consider
**any** collection of subgraphs of `X` of either of the following types:

* spectral blocks of maximum degree `D`, minimum degree at least `D/kappa`,
  and normalized nontrivial absolute radius at most `D^(-eta)`;
* `(epsilon,gamma)`-locally sparse blocks.

The blocks may overlap in vertices and need not be induced. If their total
vertex-support mass is `O(n)`, and only `O(n)` edges outside them may be paid
as singletons, then they cannot cover all edges of `X` for large `k,t`.

For the spectral blocks we prove a stronger fact. If a subgraph `H` has
maximum degree `D`, minimum degree at least `D/kappa`, and normalized
`lambda_2(H)<=1/2`, then

\[
 D\le32\kappa(t-1).                                          \tag{7.1}
\]

Let `pi` be its stationary distribution and let `X_1,X_2` be independent
with law `pi`. For every coordinate `j` and value `z` use the indicator
`f_(j,z)`. Every edge of the Hamming product changes exactly one coordinate,
so the sum of the Dirichlet energies of these indicators is exactly 1.
Poincaré's inequality yields

\[
 \mathbb E\operatorname{dist}_{Ham}(X_1,X_2)
 =\sum_{j,z}\operatorname{Var}_\pi f_{j,z}
 \le\frac{1}{1-\lambda_2(H)}\le2.                            \tag{7.2}
\]

Some center `x` has mean distance at most 2; its radius-8 Hamming ball `B`
has stationary mass at least `3/4`. Edges of `H` with both ends in `B`
therefore number at least `vol(H)/4>=D|V(H)|/(4kappa)`. Conversely, for any
`S` in this ball, charge each Hamming edge to an endpoint whose changed
coordinate differs from `x`; each endpoint receives at most `8(t-1)` such
charges. Hence `e_X(S)<=8(t-1)|S|`, proving (7.1). For a spectral block with
`D>=2^(1/eta)`, its `lambda_2<=1/2`; otherwise `D` is already bounded. So
every spectral block has at most
`[32kappa(t-1)+2^(1/eta)] |V(H)|/2` edges.

For locally sparse blocks, intersect a block support with every
one-coordinate `t`-clique fiber. A fiber intersection of size `s` contributes
at most `gamma s^(2-epsilon)<=gamma t^(1-epsilon)s` edges. Every support
vertex occurs in exactly `k` such fibers, and every Hamming edge belongs to
exactly one. Thus a sparse block on `v` support vertices has at most
`gamma k t^(1-epsilon)v` edges.

If total support mass is at most `Cn`, the spectral blocks, sparse blocks,
and singleton remainder cover respectively at most

\[
 O_{C,\eta,\kappa}(nt),\qquad
 O_{C,\gamma}(nkt^{1-\epsilon}),\qquad O_C(n)
\]

edges. Their sum is `o(nk(t-1))`, whereas
`|E(X)|=nk(t-1)/2`. This proves the barrier. For example, taking
`t=k^16` also makes the degree exceed `(ln n)^16` eventually; the missing
assumption is spectral structure, not merely high degree.

The Hamming products themselves have `tau(X)<=5n/4`. For `t>=3`, Walecki
partitions each `K_t` into `h=floor((t-1)/2)` Hamilton cycles and, when `t`
is even, one perfect matching. At each cycle index the Cartesian product of
the `k` selected cycles decomposes into `k` Hamilton cycles by the
Alspach--Godsil theorem; all such indices cost `kh<=n/2`, since
`t^k>=k(t-1)`. The remaining matching directions form disjoint hypercubes.
If `k` is even, write `Q_k=(C_4)^(square k/2)` and use at most `n/4` cycles;
if `k` is odd, use one matching as `n/2` singletons and decompose the
remaining even-dimensional cubes using at most `n/4` cycles. The case `k=1`
has no remaining cube cycles. See `HierarchyRouter184Research.md`, Section
3.1, and the Alspach--Godsil statement at
`/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
Thus (7.1)--(7.2) obstruct a particular static proof architecture, not the
graph's decomposition and not a more flexible method that repacks edges
across blocks.

## 8. Verification and remaining gap

* `lake env lean Submission/EndpointBalance184.lean` succeeds; the printed
  axioms for `reselection_logarithmic_linear` are `propext`,
  `Classical.choice`, and `Quot.sound`, not `sorryAx`.
* `lake env lean Submission/EvenReduction184.lean` succeeds; its
  `even_graph_cycle_decomposition`, used by the new Lean result, has the
  same three axioms and no `sorryAx`.
* `lake env lean Submission/SpectralBridge184Research.lean` checks the
  unweighted and weighted halving remainders, the capped halving sum, the
  sharp ambient simple-cycle edge partition of the union of two edge-disjoint
  simple walks with common endpoints, and the numerical capacity implication.
  The main cycle theorem and its helpers use `propext`, `Classical.choice`,
  and `Quot.sound`, with no `sorryAx` in their printed axiom lists. The file
  does **not** formalize (2.11)'s logarithms, the spectral/probabilistic
  estimates, the global routing iteration, or the class theorem.
* `python3 Submission/SpectralBridge184ResearchVerify.py` checks exact
  rational bridge marginals and edge-use probabilities on a nonregular graph;
  12 actual bridge rounds on `K_4096` minus a perfect matching, with maximum
  18 bad among 2048 load-one sources; all 17,406 edge-disjoint path pairs on
  up to six vertices; the dyadic and log-domain parameter inequalities;
  finite-field spectra for `p=3,5,7,11`; all 2,433 connected nonempty edge
  subgraphs of `Q_3` for the Poincaré inequality; and finite transition-pairing
  examples. In particular, 400 samples of the 4-regular incidence graph of
  `PG(2,3)` check the full parity-transition edge partition and endpoint load
  one; nine binomial examples check the fresh-vertex stopping bounds. Thirty-five
  odd-fiber cycle lifts, five complete-bipartite decompositions, and nine
  blowup spectra test (6.5)--(6.6). The girth-six toy does **not** meet
  `g>100d` or verify concentration. The
  `K_4096` test checks one routing round only: its dense reservoir has no
  certified hereditary sparse property. Floating-point checks are
  corroborations only, not proofs of the parameterized statements.
* `python3 Submission/DegreeSample184ResearchVerify.py` also passes its
  independent finite reservoir checks, including 59,809 host/sample pairs
  through five vertices and 1,052,741 raw-reservoir subgraphs. These tests
  do not replace the alteration proof in Section 1.

The precise unresolved problem is to obtain a uniform linear partition for
arbitrary graphs, or a genuinely different structural/routing theorem that
covers the missing non-spectral, non-sparse cases and the low-degree range.
The observations above neither settle that problem nor turn an edge cover
into a partition. The class theorem relies on the named established inputs;
no assertion is made that its entire proof has been checked by Lean.
