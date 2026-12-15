# Erdős 713: sharp limits, rectangles, and safe joins

## Status

This note does **not** prove or disprove `Erdos713.erdos_713.parts.ii` for one
fixed finite forbidden graph.  It gives unconditional two-sided inequalities,
identifies several invalid reversals, and proves an exact irrational-power
extremal result with an exact rectangular profile for an **infinite** family of
connected bipartite forbidden graphs.  Thus any argument using only the stated
sampling, duality, and safe-disjoint-join properties cannot prove rationality;
it must also use a property special to forbidding one finite graph.  The
probabilistic and asymptotic arguments are mathematical proofs, not claims of
Lean formalization.  The exact isolate reduction, rectangular symmetry and
upper bound, and K4,4 double-cover bounds are independently kernel-checked in
`Submission/RectangularIsolates713.lean`.  No admitted declaration from
`Submission/Spec.lean` is used or changed.

All copies are ordinary edge-preserving injections, not induced copies.  Let
`H` be a finite bipartite graph with at least one edge, `h=|V(H)|`, and write

\[
f_H(N)=\operatorname{ex}(N,H),\qquad
z_H(m,n)=\max\{e(G): G\subseteq K_{m,n},\ H\not\subseteq G\}.
\]

The parts in `z` are labelled, but **no orientation is prescribed for a copy
of H**.  The hosts counted by `f` are arbitrary simple graphs, not just
bipartite graphs.

## 1. Isolates, orientation, and exact finite inequalities

Let `H°` be obtained by deleting every isolated vertex.  If a host `G` has at
least `h` vertices, then

\[
 H\subseteq G\quad\Longleftrightarrow\quad H^\circ\subseteq G. \tag{1}
\]

Indeed, a copy of `H°` can be extended by assigning the isolated vertices to
any unused vertices of `G`; nonedges need not be preserved.  Consequently
`f_H(N)=f_{H°}(N)` for `N>=h`, and
`z_H(m,n)=z_{H°}(m,n)` when `m+n>=h`.  All isolates, including those in
unassigned parts of a partial bipartition, are covered.  Below that threshold,
padding a host with isolates can create `H`; monotonicity should not be used
without this qualification.

For an oriented matrix problem, forbidding only one chosen bipartition of H
is different: for example the `K_{3,2}` host contains `K_{2,3}` as an
ordinary graph, but not with the two vertices of the 2-side placed in the
3-side and the three vertices of the 3-side placed in the 2-side.  For
connected H, ordinary avoidance means excluding both orientations; for a
disconnected H all independent component flips must be considered.  (1) is
also not automatically true for an oriented problem when a prescribed side
has insufficient space for its isolated vertices.

The following hold for every `m,n` and every H with an edge:

* `z_H(m,n)=z_H(n,m)`, and `0<=z_H(m,n)<=min(mn,f_H(m+n))`.
* If `1<=m'<=m` and `1<=n'<=n`, then
  \[
    \frac{m'n'}{mn}z_H(m,n)\le z_H(m',n'). \tag{2}
  \]
  Select uniformly `m'` rows and `n'` columns of an extremizer; each edge is
  retained with probability `m'n'/(mn)`.  The selected graph is H-free.
  If additionally `m'+n'>=h`, padding by isolated vertices and (1) give the
  reverse monotonicity `z_H(m',n')<=z_H(m,n)`.
* Row and column partitioning gives, without a large-order assumption,
  \[
  z_H(m_1+m_2,n)\le z_H(m_1,n)+z_H(m_2,n),\quad
  z_H(m,n_1+n_2)\le z_H(m,n_1)+z_H(m,n_2). \tag{3}
  \]
  This is an **upper** bound: the union of two H-free row blocks need not be
  H-free.  Two full rows on the same two columns are already a `C4`.
* For `N>=m+n` and `N>=2`, including `m=0` or `n=0`,
  \[
  \frac{2mn}{N(N-1)}f_H(N)\le z_H(m,n). \tag{4}
  \]
  In an arbitrary H-free N-vertex extremizer choose disjoint labelled sets of
  sizes m,n uniformly and retain only their crossing edges.  Every original
  edge survives with probability `2mn/[N(N-1)]`.  This proof does not assume
  that the ordinary host is bipartite or that padding is valid.
* Similarly, for `2<=k<=N`,
  \[
  \frac{k(k-1)}{N(N-1)}f_H(N)\le f_H(k). \tag{5}
  \]

Writing `B_H(N)=max_{m+n=N} z_H(m,n)`, (4) and containment yield

\[
 \frac{2\lfloor N^2/4\rfloor}{N(N-1)}f_H(N)
 \le B_H(N)\le f_H(N),\qquad N\ge2. \tag{6}
\]

The factor on the left tends to `1/2`.  Neither inequality may simply be
replaced by an equality, even under a sharp positive power law; see §§3 and 6.

If `H°` is connected, the disjoint union of `H°`-free graphs is `H°`-free.
Thus the ordinary and block-diagonal bipartite extrema are superadditive.  For
`H` with isolates, this statement applies to blocks already of total order at
least `h`; equivalently use `H°` at all orders.  It does not follow for a
disconnected `H°`: two disjoint copies of a star are each `2K2`-free, but
their disjoint union contains `2K2`.

More precisely, let the nonisolated connected components be `H_1,...,H_s` and
`h°=|V(H°)|`.  For `N>=h`, arbitrary hosts satisfy

\[
 \max_i f_{H_i}(N)\le f_H(N)\le \max_i f_{H_i}(N)+h^\circ N. \tag{7}
\]

The same estimate holds with `f` replaced by `z(\,\cdot\,,\,\cdot\,)` and
`N=m+n`.  For the upper bound, greedily find and delete disjoint copies of
`H_1,...,H_{s-1}` until one does not exist.  Then the remainder is free of
that component; if all were found, the remainder is `H_s`-free.  At most
`h°` vertices, hence at most `h°N` edges, were removed.  Pad the remainder on
its original side(s) with isolates; every `H_i` has no isolates.  The lower
bound is containment.  Thus if `f_H~cN^alpha` with `alpha>1`, the maximum of
the component extremal functions has the same sharp equivalent.  This does
**not** by itself give a sharp equivalent for one component: a maximum of
finitely many oscillating functions can converge after normalization.  For
example, for small `epsilon>0`, the functions

\[
 g_\pm(x)=x^\alpha\exp[-\epsilon(\pm\sin\log x)_+]
\]

have maximum `x^alpha`, both have increasing `g_±(x)/x` and decreasing
`g_±(x)/x^2`, and each normalized function oscillates.  These are numerical
models, not asserted graph extremal functions.

## 2. What the sharp ordinary limit gives on fixed-aspect rectangles

Assume from now on `f_H(N)~c N^alpha`, where `c>0` and `1<alpha<2`.  For
fixed `a,b>0`, define

\[
 R_\alpha(a,b)=\inf_{0<x\le a,\ 0<y\le b}\frac{(x+y)^\alpha}{xy}. \tag{8}
\]

For `m=floor(aN), n=floor(bN)`, (2), (4), and the sharp limit imply

\[
 2c\,ab(a+b)^{\alpha-2}
 \le\liminf_{N\to\infty}\frac{z_H(m,n)}{N^\alpha}
 \le\limsup_{N\to\infty}\frac{z_H(m,n)}{N^\alpha}
 \le c\,ab R_\alpha(a,b). \tag{9}
\]

For the upper bound, choose `m'=floor(xN)`, `n'=floor(yN)` in (2), and use
`z_H(m',n')<=f_H(m'+n')`; then take the infimum.  For the lower bound use (4)
with host order `m+n`.  Both directions use uncolored H-freeness; the lower
bound starts from arbitrary ordinary extremizers.

The minimization is explicit.  Put `u=min(a,b)`, `v=max(a,b)`, and
`d=alpha-1`:

\[
 abR_\alpha(a,b)=
 \begin{cases}
 (a+b)^\alpha,&v\le u/d,\\
 \alpha^\alpha d^{1-\alpha}\,v u^{\alpha-1},&v\ge u/d.
 \end{cases} \tag{10}
\]

Indeed, the objective is homogeneous of negative degree `alpha-2`, so a
minimizer has `x=a` or `y=b`.  If `a<=b`, along `y=b` it decreases up to
`x=a`; along `x=a` its derivative in `y` has the sign of `dy-a`.  Thus
`y=min(b,a/d)`.  The two formulas agree at the breakpoint.  The stationary
ratio `a/y=alpha-1` need not be rational.  In particular, optimizing over
integer part sizes does not make a limiting optimizing ratio rational.

The bounds are separated even for balanced parts:

\[
 2^{\alpha-1}c a^\alpha
 \le\liminf \frac{z_H(\lfloor aN\rfloor,\lfloor aN\rfloor)}{N^\alpha}
 \le\limsup \frac{z_H(\lfloor aN\rfloor,\lfloor aN\rfloor)}{N^\alpha}
 \le 2^\alpha c a^\alpha. \tag{11}
\]

Nothing in (9) asserts that the rectangular limit exists.  The exact ordinary
coefficient does have a genuine first-variation consequence: for any sequence
of H-free graphs `G_N` with `e(G_N)=(c+o(1))N^alpha`, and any fixed
`epsilon>0`,

\[
 \left|\{v:d(v)<(\alpha c-\epsilon)N^{\alpha-1}\}\right|=o(N). \tag{11a}
\]

If a positive fraction were below this threshold, delete exactly `floor(sN)`
of them for a sufficiently small fixed `s>0`.  The remaining graph is H-free,
so sharpness at both orders gives
`c<=c(1-s)^alpha+s(alpha c-epsilon)`, impossible for small s.  This is
stronger than a mere Theta bound, but it is only a one-sided degree constraint:
one cannot differentiate the unspecified `o(N^alpha)` error, nor assume the
remaining graph is extremal.  The actual C4 constructions below witness this
slack.

## 3. Fixed-graph counterexamples to two plausible equalities

For the single graph `H=C4`, in arbitrary hosts

\[
 f_{C4}(N)\sim \tfrac12N^{3/2},\quad
 B_{C4}(N)\sim (N/2)^{3/2},\quad B_{C4}(N)/f_{C4}(N)\to1/\sqrt2. \tag{12}
\]

For the first upper bound, each pair of vertices has at most one common
neighbor; hence `sum_v binom(d(v),2)<=binom(N,2)`, and Cauchy--Schwarz gives
`4e(G)^2<=N^2(N-1)+2Ne(G)`.  For the lower bound, on the `Q=q^2+q+1` points
of the projective plane over `F_q`, put an edge between distinct projective
vectors exactly when their dot product is zero.  Two distinct vertices have at
most one common neighbor and every degree is `q` or `q+1`; this polarity graph
has `(1/2+o(1))Q^{3/2}` edges.  Taking prime `q~sqrt(N)` with `Q<=N` and
padding isolates gives the lower bound at all N.  The existence of such a
prime follows, for example, from the prime number theorem.  On the projective
orders the polarity graphs are asymptotically extremal with *every* degree
`(1+o(1))N^(1/2)`, whereas the first-variation threshold in (11a) is only
`(3/4)N^(1/2)`.  Thus replacing that one-sided inequality by equality would
already fail for this fixed graph.

Moreover, these very polarity graphs have maximum cut `(1/2+o(1))e(G)`, so
one cannot improve the half-edge extraction for *every* asymptotically
extremal arbitrary host even for this fixed H.  To see this, let `M` be the
symmetric point-polarity matrix **with** its diagonal entries, so
`M^2=qI+J`: two distinct points have one common perpendicular and each point
has q+1.  Its least eigenvalue is at least `-sqrt(q)`.  Removing the diagonal
gives the simple adjacency matrix `A=M-D`, whose least eigenvalue is at least
`-sqrt(q)-1`.  For any cut vector `sigma in {-1,1}^Q`,

\[
 e_{\rm cross}=\tfrac12 e(G)-\tfrac14\sigma^T A\sigma
 \le\tfrac12e(G)+\tfrac14(\sqrt q+1)Q.
\]

The last error is `o(e(G))`, while a random cut has expected size `e(G)/2`.
This does not contradict (12): the best bipartite C4-free host need not be a
cut of the chosen near-extremizer.

For the bipartite upper bound, if `m<=n` and `e=z_{C4}(m,n)`, counting pairs
of left vertices by their right-side common neighbor gives

\[
 e\le \frac n2+\sqrt{\frac{n^2}{4}+n m(m-1)}
 \le m\sqrt n+n. \tag{13}
\]

The maximum of `m sqrt(N-m)` for `m<=N/2` occurs at `m=N/2`, giving the
upper half of (12), uniformly over all part sizes.  For the lower half use
the point-line incidence graph of a projective plane, with `Q` points and
`Q` lines and `Q(q+1)` edges, and pad to total order N.  Hence maximizing
rectangles is not the same as the ordinary extremal problem, despite the
sharp limit.

More generally, the same incidence graph and (13) show

\[
 z_{C4}(m,n)\sim m\sqrt n\quad\text{whenever}\quad
 m\le n,\quad m/\sqrt n\to\infty. \tag{14}
\]

Choose a prime `q` with `Q<=n` and `Q~n`, keep `min(m,Q)` point vertices,
all Q lines, and pad both sides.  Thus, with
`m=floor(N^(sqrt(2)-1/2))` and `n=N-m`, the *fixed* forbidden graph `C4`
has `z(m,n)~N^sqrt(2)`, although its ordinary sharp exponent is `3/2`.
Prescribing irrationally scaled unequal parts can therefore manufacture an
irrational rectangular exponent without answering the original question.

Symmetry alone does not force the maximizing part sizes to be balanced:
for `H=2K2`, `z_H(m,n)=max(m,n)` when `m,n>=1`, and the maximum at fixed
sum is attained by a one-vertex side.  This example has the rational endpoint
`alpha=1`, which is already trivial for the rationality question.

## 4. When a double cover is safe

For an arbitrary graph G, let `D(G)` have sides `V(G)x{0}` and `V(G)x{1}`,
with `(u,0)(v,1)` an edge exactly when `uv` is an edge of G.  Then
`e(D(G))=2e(G)`.  If `H°=K_{s,t}` is connected complete bipartite, an H° copy
in `D(G)` lies on opposite cover sides in its two color classes.  Projection
is injective within each class; a projection collision across classes would
identify adjacent vertices and create a loop in G.  Thus projection is an
ordinary H° copy in G.  By (1), for all `n>=h`,

\[
 2f_H(n)\le z_H(n,n)\le f_H(2n). \tag{15}
\]

Consequently a sharp `f_H~c n^alpha` yields
`2c<=liminf z_H(n,n)/n^alpha<=limsup<=2^alpha c`.  For the isolate-free
complete bipartite case, mathlib already has the finite inequalities as
`SimpleGraph.two_mul_extremalNumber_le_zarankiewicz_symm` and
`SimpleGraph.zarankiewicz_le_extremalNumber` in
`Mathlib/Combinatorics/SimpleGraph/Extremal/Zarankiewicz.lean`.  Its definition
is uncolored complete-bipartite avoidance, as required here.  The reverse
inequality needed for an equality is not supplied by the covering operation.

This covering argument is specific to complete bipartite nonisolated cores.
If `H°` is not connected complete bipartite, choose a 2-coloring and
nonadjacent vertices u,v on opposite color classes.  In the disconnected
case, choose vertices in different components and flip one component.  Let Q
identify u and v and merge any duplicate edges.  There are no loops, Q has
only `|H°|-1` vertices, and after padding by isolates it remains H°-free.
Nevertheless `H°` embeds in `D(Q)` by sending each vertex to its quotient
vertex in its color layer.  After padding Q to at least h vertices, this is
also a counterexample with isolates in H: the cover has enough unused
vertices to place them.  This applies to `C8` and the cube.  Thus the proof
of (15) cannot be extended by simply projecting arbitrary cover copies.

## 5. Bipartite graph joins are one-sided

Let `J_t(L)=K_{t,t}*L` be the bipartite join (add t vertices on each side,
with every cross-edge incident to an added vertex).  The Erdős--Simonovits
reduction, stated for example in the local survey
`/corpus/src/1306.5167/FureSimSurvE_arXiv_v2_.tex`, says that
`f_L(n)=O(n^beta)` with `1<=beta<2` implies

\[
 f_{J_t(L)}(n)=O\!\left(n^{T_t(\beta)}\right),\qquad
 T_t(\beta)=2-\frac{2-\beta}{1+t(2-\beta)}. \tag{16}
\]

The other direction available for free is only `f_L(n)<=f_{J_t(L)}(n)`,
because `L` is a subgraph of the join.  Hence if both sharp positive powers
exist, their exponents satisfy `beta<=gamma<=T_t(beta)`.  There is no general
matching lower bound, and no sharp limit for the join follows.  Even an
assumed equality `gamma=T_t(beta)` would not quantize `beta`:

\[
 (2-T_t(\beta))^{-1}=(2-\beta)^{-1}+t,
\]

so this rational Möbius transform preserves irrationality in both directions.

For example `Q3` is contained in `J_1(C6)`, and the `C6` upper bound
`O(n^(4/3))` gives the cube upper bound `O(n^(8/5))`; `C4` contained in the
cube only gives the lower bound `Omega(n^(3/2))`.  Similarly
`K_{4,4}=J_1(K_{3,3})` gives the interval `[5/3,7/4]` for a putative sharp
exponent, and standard girth/cycle bounds give `[6/5,5/4]` for `C8`.  Each
interval contains irrational values.  None of these statements establishes
that a sharp constant exists for those three graphs.

## 6. A real graph-class obstruction with an exact asymmetric profile

The following theorem extends the sharp irrational infinite-family example in
`/workspace/erdos713_research/SelfSimilarExtremal713.md` by computing its
entire fixed-aspect rectangular profile.  It is a genuine extremal-graph
construction, not just a numerical model.

**Theorem.** Fix any real `1<alpha<2`, put `beta=2-alpha`, and take
`C>0`, `D>=0` with `C+D>=8/beta`.  Let `F` be the family of **all connected
finite bipartite** graphs J with `e(J)>C |V(J)|^alpha+D |V(J)|`.  Then

\[
 \operatorname{ex}(N,F)\sim 2C N^\alpha. \tag{17}
\]

For every fixed `a,b>0`, its ordinary-uncolored rectangular extremal function
satisfies

\[
 z_F(\lfloor aN\rfloor,\lfloor bN\rfloor)
 \sim C\,ab R_\alpha(a,b)\,N^\alpha. \tag{18}
\]

`R` is the explicit function in (10).  The graph class is subgraph-closed,
closed under disjoint union, and has no equivalent finite forbidden-subgraph
description.  Since D may absorb the size condition, the sharp ordinary
coefficient `2C` can be any prescribed positive real number.  In particular,
for `alpha=sqrt(2), C=14, D=0`, the ordinary sharp constant is 28, the
threshold ratio in the exact rectangular optimization is
`1/(sqrt(2)-1)=sqrt(2)+1`, and all exponents and both limits are proved,
not postulated.  Also `max_{m+n=N}z_F(m,n)~C N^alpha`, so the lower factor
`1/2` in (6) is asymptotically sharp even with an exact ordinary limit.
This is **not** a counterexample for a single fixed H.

### Proof of the theorem: class characterization and ordinary hosts

A graph G is F-free exactly when every disjoint `A,B` satisfies

\[
 e_G(A,B)\le C(|A|+|B|)^\alpha+D(|A|+|B|). \tag{19}
\]

If a cut violates (19), some connected component J of its crossing graph
satisfies `e(J)>C v(J)^alpha+D v(J)`: otherwise summing over components gives
at most `C sum_i v_i^alpha+D sum_i v_i<=C(sum_i v_i)^alpha+D sum_i v_i`.
Conversely, a copy of a forbidden J provides such a violating cut.  The same
convexity shows that disjoint unions of F-free graphs are F-free.  In an
arbitrary host, a maximum cut has at least half its edges, so (19) gives the
upper bound `ex(N,F)<=2C N^alpha+2DN`.

For the lower bound, fix `0<delta<C` and take `G(N,p)` with
`p=4(C-delta)N^(-beta)`.  Its edge count is
`(2(C-delta)+o(1))N^alpha` with high probability.  For disjoint A,B of
total size k, the mean crossing count `mu` obeys

\[
 \mu\le(C-\delta)k^2N^{-\beta}
 \le(C-\delta)k^\alpha.
\]

Set `eta=exp(-2/beta)` and `T_k=Ck^alpha+Dk`.  If `k<=eta N`, the
binomial Chernoff bound gives

\[
 \Pr(e(A,B)>T_k)
 \le(e\mu/T_k)^{T_k}
 \le(k/N)^{(\beta/2)T_k}.
\]

There are at most `(2eN/k)^k` such ordered pairs.  Since
`(beta/2)T_k >= (beta/2)(C+D)k>=4k`, the sum over a fixed k is at most
`[2e(k/N)^3]^k`; summing over `k<=sqrt(N)` and
`sqrt(N)<k<=eta N` separately tends to zero.  For `k>eta N`, Chernoff gives
`Pr(e(A,B)>T_k)<=Pr(e(A,B)>Ck^alpha)<=exp(-d_delta k^alpha)`, where
`d_delta=C log(C/(C-delta))-delta>0`; a union bound over all `3^N` disjoint
pairs is `o(1)` because `alpha>1`.  Thus (19) holds with high probability.
Letting `delta` tend to zero proves (17) in both directions.

### Proof of the exact rectangular profile

In a bipartite host with natural sides L,R, (19) is equivalent to

\[
 e(X,Y)\le C(|X|+|Y|)^\alpha+D(|X|+|Y|)\quad
 (X\subseteq L,\ Y\subseteq R). \tag{20}
\]

Indeed, for any disjoint A,B in the host, all crossing edges are among the
edges of the induced bipartite graph on `(A union B)`, whose natural cut has
the same number of vertices; the converse is immediate.

For the upper bound in (18), take an extremal graph on
`M=floor(aN), K=floor(bN)` vertices.  Sample `floor(xN)` left vertices and
`floor(yN)` right vertices, for fixed `0<x<=a, 0<y<=b`.  (20) and averaging
give

\[
 e(G)\le \frac{MK}{\lfloor xN\rfloor\lfloor yN\rfloor}
  \left[C(\lfloor xN\rfloor+\lfloor yN\rfloor)^\alpha
       +D(\lfloor xN\rfloor+\lfloor yN\rfloor)\right].
\]

Divide by `N^alpha`, let `N` grow, and take the infimum to obtain the upper
bound `C abR`; the D term is lower order because `alpha>1`.

For the lower bound, fix `epsilon in (0,1)` and take a random bipartite
`G(M,K,p)` with

\[
 p=(1-\epsilon)C R_\alpha(a,b)N^{-\beta}.
\]

For any X,Y of total size k, the definition of R gives
`mu=p|X||Y|<=(1-epsilon)C k^alpha`.  Choose a sufficiently small fixed
`eta>0`, depending on `a,b,alpha`, such that
`e R eta^(beta/2)/4<=1` and `e(a+b+1)eta^3<1`.  With
`T_k=Ck^alpha+Dk`, for `k<=eta N`,

\[
 e\mu/T_k\le(eR/4)(k/N)^\beta\le(k/N)^{\beta/2}.
\]

There are at most `[e(a+b+1)N/k]^k` choices of X,Y of total size k, while
`(beta/2)T_k>=4k`, so the same Chernoff and summation as above give `o(1)`
probability of any violation.  For `k>eta N`, a uniform
`exp(-d_epsilon k^alpha)` tail and at most
`2^((a+b+1)N)` choices again give `o(1)`.  The whole random graph has
`((1-epsilon)CabR+o(1))N^alpha` edges with high probability.  It therefore
satisfies (20), hence is F-free.  Letting epsilon tend to zero proves the
lower bound and (18).  For the asserted maximum over total order N, the
balanced case `a=b=1/2`, padding one isolated vertex when N is odd, gives
`B_F(N)>=(C+o(1))N^alpha`, while (20) on the entire natural cut gives
`B_F(N)<=C N^alpha+DN`.

### Why the forbidden family cannot be finite

Suppose `F`-freeness were described by finitely many arbitrary forbidden
(non-induced) graphs `D_1,...,D_r`.  Each `D_i` is not F-free, so it contains
some fixed `J_i in F`.  In `G(N,N^(-beta/2))` the expected number of copies
of each `J_i` is at most

\[
 N^{v(J_i)-(\beta/2)e(J_i)}=o(1),
\]

because `(C+D)beta/2>=4` and
`e(J_i)>C v(J_i)^alpha+D v(J_i)>=(C+D)v(J_i)`.  Thus with high
probability the graph avoids all `D_i`, but has
`(1/2+o(1))N^(2-beta/2)` edges, which is `omega(N^alpha)` and contradicts the
upper bound `2C N^alpha+2DN`.  The same construction shows that every finite
subfamily of F has at least `Omega(N^(2-beta/2))` extremal edges.  No claim is
made about a different single H that might happen to have the same numerical
exponent.

## 7. Sharp ordinary limits do not force rectangular convergence via the listed inequalities

This auxiliary example is a **real numerical array**, not a graph-class
construction.  It shows that the finite inequalities (2)--(6), monotonicity,
row/column subadditivity, and connected block superadditivity do not by
themselves imply a fixed-aspect rectangular limit, even when `f(N)~C N^alpha`.

Fix `beta in (0,1)`, put `alpha=2-beta`,
`epsilon=min(beta,1-beta)/8`, and `C=2^(beta-1)`.  For real `t>=2`, set

\[
 k(t)=2+[1-(2/t)^\beta](1+\epsilon\sin\log t).
\]

For integers `N>=2`, `m,n>=1`, and `t=m+n`, let

\[
 f(N)=C N(N-1)N^{-\beta},\qquad
 z(m,n)=Cmn\,t^{-\beta}k(t),
\]

and set `f(0)=f(1)=0`, `z(m,0)=z(0,n)=0`.  Put `s=(2/t)^beta`.  Then
`k(t)>=2` and, because `s>=2/t` and `epsilon<1`,
`k(t)<=4(1-1/t)`.  Direct differentiation gives

\[
 t\frac d{dt}(t^{-\beta}k(t))<0,\qquad
 t\frac d{dt}(t^{1-\beta}k(t))>0.
\]

Indeed, the first unperturbed derivative has numerator `beta(2s-3)<=-beta`,
while the absolute sinusoidal perturbation is at most `2epsilon`; the second
has unperturbed numerator `3(1-beta)+(2beta-1)s>=1-beta` and perturbation at
most `2epsilon`.

It follows that `z` is symmetric, separately nondecreasing, and satisfies
(2), (3), and `z<=mn`.  The displayed upper bound for k gives `z<=f(m+n)`;
`k>=2` gives (4).  Also `f(N)/[N(N-1)]=C N^(-beta)` is decreasing,
`f(N)/N` is increasing, `f<=binom(N,2)`, and hence (5) and ordinary
superadditivity hold.  To see block superadditivity, write
`z(m,n)=C t h(t) p(1-p)`, with `p=m/t` and
`h(t)=t^(1-beta)k(t)` increasing.  Concavity of `p(1-p)` then gives
`z(m1+m2,n1+n2)>=z(m1,n1)+z(m2,n2)`; zero-edge blocks cause no issue.

Nevertheless, for fixed positive a,b,

\[
 \frac{z(\lfloor aN\rfloor,\lfloor bN\rfloor)}{N^\alpha}
 =Cab(a+b)^{-\beta}
   [3+\epsilon\sin(\log N+\log(a+b))]+o(1),
\]

which oscillates, whereas `f(N)~C N^alpha` exactly.  Integer-valuedness and
actual finite forbidden graphs are *not* claimed for this auxiliary array.

## 8. Sharp gap to close

A successful fixed-H argument needs an additional graph-specific theorem,
not merely the existence of `c`, an optimizing aspect ratio, or the universal
sampling inequalities.  Concrete candidates are: a proved asymptotically
matching lower/upper formula for the relevant `z_H(m,n)` and a separate
reason its determining data come from H; a matching construction for the
Erdős--Simonovits join upper bound; or another rigidity result for a single
finite forbidden H.  None is supplied here.  In particular, neither an
assumed rational-polyhedral profile nor an assumed finite tight certificate
is derived from sharp asymptotics; taking one as automatic would be circular.

## Verification

`lake build Submission.RectangularIsolates713` succeeds and checks the exact
support-copy extension, ordinary and rectangular isolate equalities,
rectangular symmetry and upper bound, both K4,4 finite bounds, and the
double-cover lower bound for any complete-bipartite support with isolates.
The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`.  The script `python Submission/RectangularJoin713Verify.py`
checks the polarity/cover examples, thousands of finite cut cases, the
optimization formula, and the oscillatory numerical-array inequalities.  Its
finite checks are not substitutes for the probabilistic and asymptotic proofs.
`Submission/Spec.lean` retains SHA-256
`ac1c9614997c3245cbc9b271d3bc9ae29d32661c138c874a29237fc5c09224c1`.
