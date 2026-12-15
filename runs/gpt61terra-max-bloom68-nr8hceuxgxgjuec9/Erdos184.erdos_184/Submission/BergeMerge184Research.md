# Berge merging: a global overlap barrier and a pair-repacking trap

## Status

This note does **not** prove or disprove Erdős Problem 184. In particular, it
has no superlinear lower bound for the unrestricted cycle/edge partition
number. `Submission/Spec.lean` is unchanged. The infinite statements below
have ordinary mathematical proofs, with an independent finite checker in
`BergeMerge184Verify.py`. `BergeMerge184.lean` kernel-checks a general finite
incidence double count, abstract incidence-barrier algebra, and finite `K_5`
certificates; it does not formalize the infinite graph constructions or the
Erdős--Gallai target.

The results are limitations on a specific approach, not just limitations on a
fixed initial partition:

1. For the same even graph, the optimal unrestricted cycle partition has
   `Theta(n)` pieces, the optimal partition in which any two pieces have at
   most two common vertices has `n^(3/2)/4 + O(n)` pieces, and the optimal
   partition in which any two pieces have at most one common vertex has
   `Theta(n²)` pieces. In fact, for every fixed integer `b>=2`, capping
   pairwise overlaps at `b` still forces `Theta_b(n^(3/2))` pieces. All these
   optima allow **arbitrary global repacking**; cycles and singleton edges
   are allowed. More generally, every graph with at least `cn²` edges has an
   `Omega_{b,c}(n^(3/2))` lower bound under a fixed overlap cap `b`. The
   sharp leading constant for `b=2` on our family comes from a centered-
   incidence rank bound and an explicit quadratic-polynomial construction.
   The rank argument also gives the universal bound
   `k >= |E(G)|/sqrt(n) - 2n` for any graph with overlap at most two.
2. An initial `Theta(n²)`-square partition of the same graph has no clean
   Berge merge of the kind in the question. Moreover, if a completely
   arbitrary global repacking has no more incidence 4-cycles than that
   initial partition, it still needs `Omega(n^(3/2))` pieces. Any linear-size
   output must have `Omega(n²)` pairs of pieces sharing `Omega(n)` vertices.
   An optimal partition necessarily has exactly `n-1` times as many incidence
   4-cycles as the input. The optimum under the global incidence-4-cycle
   constraint is also `n^(3/2)/4 + O(n)`.
3. A connected family of even graphs has suboptimal cycle partitions from
   which **any number of arbitrary two-cycle repackings**, even allowing the
   number of cycles to increase, can never enable a clean Berge merge. A
   three-piece global repacking does improve each block. This is a move-set
   obstruction; the number of pieces in this family is already linear.

Consequently, a successful proof cannot simply globally eliminate bounded
pair overlaps or monotonically decrease incidence 4-cycles and then apply
clean Berge merging. It must tolerate very large overlap and, in general,
include set-merging moves beyond the specified clean cycles. These statements
leave open whether a different global merging argument can prove `O(n)`.

## 1. What clean Berge merging proves under linearity

Let `D` be a partition of the edges of a simple graph into simple cycles. A
*clean Berge cycle* of length `r>=3` is a cyclically ordered subfamily
`C_0,...,C_{r-1}` with distinct marked vertices `v_i` such that

* `V(C_i) intersect V(C_{i+1}) = {v_i}` for every `i`, and
* nonconsecutive selected cycles are disjoint.

Indices are cyclic. Taking either of the two arcs of `C_i` between
`v_{i-1}` and `v_i` for each `i`, and concatenating them cyclically, gives
one simple cycle. Using all the complementary arcs gives a second. The two
new cycles exactly partition the selected edges, so the move replaces `r`
pieces by two. Their vertex intersection is **exactly the `r` marked
vertices**: the two complementary arcs in one old cycle share only their
ends, and different old cycles share only the prescribed marks. Thus the
move itself creates a pair with `r>=3` common vertices, even when the input
family was linear. In particular, no minimum cycle partition has a clean
Berge cycle.

Call a cycle family *linear* if distinct cycles share at most one vertex.
If a linear family contains an incidence-graph cycle, take a shortest such
cycle. Linearity excludes length 4, so it represents a Berge cycle with
`r>=3`. Consecutive cycles have only their marked intersection. A common
vertex of two nonconsecutive cycles would be either a chord of the shortest
incidence cycle or a two-edge path through an outside vertex; in either case
it creates a strictly shorter incidence cycle. Thus the shortest cycle is
clean. Therefore **a linear cycle partition with no clean Berge cycle has a
forest as its vertex--cycle incidence graph**.

If this forest has `n` graph-vertex nodes, `k` cycle nodes and `c` components,
including isolated graph vertices, then its number of edges is at least
`3k` and exactly `n+k-c`. Hence `k <= (n-c)/2`. This is a valid conditional
lemma, but the global counterexamples below show that linearity, or even
bounded pairwise overlap, cannot in general be imposed on an `O(n)` output.

## 2. An unavoidable increase in incidence 4-cycles

For an arbitrary partition `D=(P_1,...,P_k)` into simple cycles and singleton
edges, let `V(P_i)` be the vertex support, and define

\[
 h_{ij}=|V(P_i)\cap V(P_j)|,\qquad
 Q(D)=\sum_{i<j}\binom{h_{ij}}2.                             \tag{1}
\]

`Q(D)` is exactly the number of (unoriented) 4-cycles in the bipartite
vertex--piece incidence graph. Put `p_v=#{i:v in V(P_i)}`. Every piece uses
at most two incident graph edges at `v`, so `p_v>=ceil(d_G(v)/2)`. The
identities

\[
 S:=\sum_{i<j}h_{ij}=\sum_v\binom{p_v}2,\qquad
 \sum_{i<j}h_{ij}^2=S+2Q(D)                               \tag{2}
\]

give, by Cauchy--Schwarz,

\[
 S^2\le \binom{k}{2}\bigl(S+2Q(D)\bigr).                   \tag{3}
\]

**Universal dense-output obstruction.** Suppose `n>=1`, `M=|E(G)|>=n`, and
put `R=M(M-n)/n`. Every cycle/edge partition satisfies

\[
 2S\ge R,\qquad
 \text{if all }h_{ij}\le b,\quad b\,k(k-1)\ge R.            \tag{3a}
\]

Moreover, if `k<=Cn` for some `C>0`, then at least `R/(4n)` unordered
pairs of pieces have overlap at least `R/(2C²n²)`. In particular, for any
fixed positive density `M=cn²` and fixed `C>0`, at least

\[
 {c²n²-cn\over4}\quad\text{pairs each share at least}\quad
 {c²n-c\over2C²}\quad\text{vertices}.                       \tag{3b}
\]

Consequently `Q(D)=Omega_{c,C}(n^4)` for every such output, because (3b)
gives quadratically many pairs each contributing quadratically many vertex
pairs to `Q`.

These statements apply to **every** global repacking, not a prescribed
starting partition. To prove them, let `I=sum_v p_v`, which is at least
`M` since cycles have as many support vertices as edges and each singleton
has two support vertices. Cauchy--Schwarz gives
`2S=sum_v(p_v²-p_v)>=I²/n-I>=M²/n-M=R`; the second inequality uses
`I>=M>=n`. If `h_ij<=b`, then `2S<=b k(k-1)`, giving (3a). For the last
claim, let `H` count the pairs with `h_ij>=a=R/(2C²n²)`. Since every overlap
is at most `n` and `N<=C²n²/2`,
`S<=nH+aN<=nH+R/4`. With `S>=R/2` this gives `H>=R/(4n)`. The theorem
`dense_incidence_cap` in `BergeMerge184.lean` kernel-checks the cap conclusion
in (3a), including the finite double count and Cauchy--Schwarz, for arbitrary
finite indexed support sets with the bound `M<=I` as an explicit hypothesis.
The graph-specific derivation of that hypothesis remains a paper argument.

Now take `G=K_{2m,2m}`, with `m>=2` and `n=4m`. Pair the `2m` vertices on
each side into `m` disjoint pairs. For each pair on the left and pair on the
right take the induced square. These `m²` squares partition `G`. Any two of
them are disjoint or share exactly two vertices; in particular **no** pair
has exactly one common vertex, so there is no clean Berge cycle. Exactly

\[
 Q_0=2m\binom m2=m^2(m-1)                                 \tag{4}
\]

incidence 4-cycles occur.

For *every* cycle/edge partition of this graph, even one chosen after an
unrestricted global repacking, `p_v>=m` at all `4m` vertices. Therefore
`S>=4m binom(m,2)=2Q_0`. If also `Q(D)<=Q_0`, (3) and the monotonicity of
`S^2/(S+2Q_0)` give

\[
 \binom{k}{2}\ge {S^2\over S+2Q_0}
 \ge { (2Q_0)^2\over 4Q_0}=Q_0.                         \tag{5}
\]

Thus `k(k-1)>=2m²(m-1)` and

\[
 k\ge \left\lceil {1+\sqrt{1+8m^2(m-1)}\over2}\right\rceil
   =\Omega(n^{3/2}).                                        \tag{6}
\]

This holds even if every input piece is discarded and all graph edges are
repacked simultaneously. In particular, no method that ends with at most
`Q_0` incidence 4-cycles can turn this input into `O(n)` pieces.

There is a fully general finite incidence theorem behind the bounded-overlap
obstruction: for any `k` indexed subsets of an `n`-vertex set, if every
vertex lies in at least `t` subsets and every two distinct subsets meet in
at most `b` vertices, then

\[
                 n\,t(t-1)\le b\,k(k-1).                    \tag{6a}
\]

Count ordered triples `(v,i,j)` with `i!=j` and `v` in both subsets. For
each vertex there are at least `t(t-1)` such ordered pairs, and for each of
the `k(k-1)` ordered pairs there are at most `b` vertices. The theorem
`incidence_overlap_bound` in `BergeMerge184.lean` kernel-checks this exact
double count for arbitrary finite types (with natural-number subtraction).

In our graph, impose only that every two output supports meet in at most
`b` vertices, where `b>=1`. Since `S<=b binom(k,2)` and `S>=2Q_0` (or
apply (6a) with `t=m`),

\[
 k(k-1)\ge {4Q_0\over b},\qquad
 k\ge {1+\sqrt{1+16Q_0/b}\over2}
     =\Omega(n^{3/2}/\sqrt b).                              \tag{6b}
\]

For `b=2` this gives (6). The explicit `b=2` construction in Section 3
matches the order of (6b) for **every fixed** `b>=2`. Thus no fixed
pairwise-overlap cap can be imposed on arbitrary global repacking while
retaining `O(n)` pieces; the constrained optimum is `Theta_b(n^(3/2))` for
all fixed `b>=2` and is even larger for `b=1`.

There is a stronger quantitative consequence in the opposite direction.
If a partition has `k<=Cn` pieces for a fixed `C>0`, then at least

\[
 {n(n-4)\over64} \quad\text{pairs of pieces share at least}\quad
 {n-4\over32C^2}\quad\text{vertices}.                       \tag{6c}
\]

Indeed, `S>=2Q_0=n²(n-4)/32`, and `N<=C²n²/2`. Let `H` count the pairs
with overlap at least the indicated threshold `a`. As `h_ij<=n`,
`S<=nH+aN<=nH+n²(n-4)/64`, proving (6c). Thus any linear-size output
requires linearly large pair intersections for quadratically many pairs,
even if all pieces are repacked globally.

On the other hand, the unrestricted optimum is exactly `m`. Label each side
by `Z_{2m}`. The matchings `M_a={(x,x+a):x in Z_{2m}}` partition the edges.
For `j=0,...,m-1`, `M_{2j} union M_{2j+1}` is a Hamilton cycle: alternating
the matchings changes the left coordinate by `-1`. The `m` cycles partition
the graph. Conversely each piece has at most `4m` edges, while the graph has
`4m²` edges, so at least `m` pieces are needed. Equality forces **every**
piece in **every** optimum partition to be a Hamilton cycle. Thus every pair
of optimum pieces has all `4m` vertices in common, and

\[
 Q_{\rm opt}=\binom m2\binom{4m}2=(4m-1)Q_0.               \tag{7}
\]

Indeed, for any fixed `C`, every partition into at most `Cn` pieces has
`Q(D)=Omega_C(n^4)`: (2)--(3) give `S=Omega(n³)`,
`binom(k,2)=O_C(n²)`, and `S<=n binom(k,2)=O_C(n³)`. The input has only
`Theta(n³)` incidence 4-cycles. Thus even a nonoptimal `O(n)` output must
increase the 4-cycle count by a factor `Omega_C(n)`.

The input is not frozen under all switches: for `m>=3`, choose three left
pairs `X_0,X_1,X_2` and two right pairs `{a,b},{c,d}`. In `X_1` use a
valid two-square arc exchange to change the right pairs to `{a,c},{b,d}`;
in `X_2` change them to `{a,d},{b,c}`. The squares on
`X_0 x {a,b}`, `X_1 x {a,c}`, `X_2 x {b,c}` then form a clean Berge
triangle and merge into two 6-cycles. This explicitly shows why (4)--(6)
are not a claim that every pair-switch/clean-merge algorithm is frozen. They
are a global obstruction to bounded-overlap or `Q`-nonincreasing *outputs*.

## 3. Sharp global overlap hierarchy on one family

Let `q=2^s` with `s>=2`, `m=q²/4`, and `G=K_{2m,2m}`. Thus `n=q²` and
`m=4^(s-1)`. Let `tau_b(G)` be the minimum number of cycles and singleton
edges in a partition in which any two piece supports meet in at most `b`
vertices; the minimum is over all global repackings. Write `tau_infinity`
for the unrestricted optimum. Then

\[
\begin{aligned}
 \tau_\infty(G)&=m,\\
 \tau_1(G)&=m^2,\\
 {n^{3/2}\over4}-2n &\le \tau_2(G)\le {n^{3/2}\over4}.
\end{aligned}                                               \tag{8}
\]

For every fixed integer `b>=2`, the same explicit construction and (6b)
give

\[
 {1+\sqrt{1+16Q_0/b}\over2}\le\tau_b(G)
     \le {n^{3/2}\over4},\qquad \tau_b(G)=\Theta_b(n^{3/2}). \tag{8a}
\]

The same sharp lower and upper bounds as for `tau_2` in (8) hold for the
minimum number of pieces subject only to `Q(D)<=Q_0`. The elementary
square-root lower bound (6) also applies to both constrained optima. In
particular, both are `n^(3/2)/4 + O(n)`, whereas `tau_1=Theta(n²)` and the
unrestricted optimum is `Theta(n)`.

### 3.1 The quadratic lower bound and an exact linear-incidence construction

If `h_ij<=1` for every pair, every cycle piece is induced: a graph chord of
it belongs to another piece, which would contain both chord endpoints. In a
complete bipartite graph every induced cycle is a square. Consequently each
piece covers at most four edges and at least `|E(G)|/4=m²` pieces are needed.
This argument also allows singleton edges.

We now construct `m²` squares with pairwise support intersections at most
one. Let `W=F_2^{2s-2}` and `H=W x F_2`, so `|H|=2m`; use a copy of `H` for
each side of `G`. On each pair of binary coordinates of `W` set

\[
 L(u,v)=(v,u+v).
\]

Both `L` and `I+L` are invertible. The `m` pairs

\[
 P_z=\{(z,0),(Lz,1)\},\qquad z\in W,                     \tag{9}
\]

form a perfect matching of `H`. Their nonzero differences
`delta_z=((I+L)z,1)` are all distinct.

For each matching pair `P={p,p+delta}` and each coset `{x,x+delta}` of
`<delta>` in `H`, take the square with left pair `{x,x+delta}` and right
pair `{x+p,x+p+delta}`. This definition is independent of the two choices
of representatives. Every edge `(x,y)` belongs to the unique matching pair
containing `x+y` and then to the unique coset containing `x`, so these
squares partition all edges. If two squares share two left vertices, their
common difference `delta` identifies `P`, and the common left pair then
identifies the square. The same holds on the right. If they share one vertex
on each side, they share an edge, which the partition forbids. Hence distinct
squares share at most one vertex. There are `(2m/2)^2=m²` squares, proving
`tau_1(G)=m²`.

### 3.2 An explicit `Theta(n^(3/2))` partition with overlap at most two

Let `F=F_q`. Identify the graph's two sides with `(A x F)` and `(B x F)`,
where `A,B` partition `F` into equal sets of size `q/2`. The quotient
`K_{q/2,q/2}` has `h=q/4` edge-disjoint Hamilton cycles `H_1,...,H_h`:
label both sides by `Z_{q/2}` and pair the matchings of offsets `2i,2i+1`.
Choose distinct `a_1,...,a_h` in `F`.

For every `i` and every `b,c in F`, take the cycle

\[
 C_{i,b,c} = \bigl((x,a_i x^2+b x+c):
                    x\text{ in the cyclic order of }H_i\bigr). \tag{10}
\]

Each is a simple `q`-cycle. For any graph edge between `(x,y)` and
`(x',y')`, its quotient edge `xx'` lies in a unique `H_i`, and, because
`x!=x'`, there is a unique `b,c` satisfying the two polynomial equations.
Thus (10) partitions all graph edges. There are

\[
 hq²=q³/4=2m^{3/2}                                         \tag{11}
\]

cycles. Distinct polynomials of the same leading coefficient agree at at
most one field element; those with different leading coefficients agree at
at most two. Hence every pair of cycle supports shares at most two vertices.
This proves the upper bound on `tau_2` in (8); Section 3.3 proves the sharp
lower bound.

This construction also satisfies the *global* condition `Q(D)<=Q_0`. Indeed,
only pairs with different leading coefficients can share two vertices. Fix
`i<j` and one `C_{i,b,c}`. For each unordered pair of distinct field
elements `{u,v}`, there is exactly one polynomial with leading coefficient
`a_j` whose difference from the fixed polynomial is
`(a_i-a_j)(X-u)(X-v)`. Therefore

\[
 Q(D)=\binom h2 q²\binom q2
      ={q^4(q-4)(q-1)\over64},\qquad
 Q_0={q^4(q²-4)\over64},                                  \tag{12}
\]

and `Q(D)<Q_0` for every `q>=4`. Combining (6), (11), and (12) already
proves that the best output satisfying `Q(D)<=Q_0` has `Theta(n^(3/2))`
pieces. This is not merely a lower bound for a particular algorithm or
chosen output. The following argument sharpens the leading constant.

### 3.3 A sharp universal centered-incidence lower bound

We prove the following **unconditional theorem for every simple graph** on
`n>=1` vertices with `M` edges. Consider any partition into cycles and
singleton edges, with the incidence parameters `N=binom(k,2)`, `S`, and `Q`
as in Section 2. If

\[
                       Q\le N,\qquad S\ge2Q,                \tag{13}
\]

then

\[
 k\ge {M-n\sqrt{n+1}\over1+\sqrt{n+1}}
       \ge {M\over\sqrt n}-2n.                              \tag{14}
\]

The conditions hold if every pair of supports has at most two common vertices:
then each term `binom(h_ij,2)<=1` and `2 binom(h_ij,2)<=h_ij`. They also
hold for *any* global repacking of `K_{2m,2m}` satisfying `Q<=Q_0`: (5)
gives `N>=Q_0>=Q` and (2) gives `S>=2Q_0>=2Q`. In that graph `M=n²/4`, so
(14) proves

\[
                  k\ge n^{3/2}/4-2n                         \tag{15}
\]

under either constraint. The explicit partition (10) has `k=n^(3/2)/4` and
satisfies both constraints. This proves the asymptotically sharp claims in
(8), now with an additive error of at most `2n`. It also shows that the
universal leading term `M/sqrt(n)` in (14) is attained exactly on this dense
infinite family.

**Proof of (14).** Write `A` for the `n x k` zero-one vertex--piece
incidence matrix and `J` for the `k x k` all-ones matrix. Let
`ell_i=|V(P_i)|`, `I=sum ell_i`, and `B=A^T A-J`. The diagonal entries of
`B` are `ell_i-1`, its off-diagonal entries are `h_ij-1`, and its rank is at
most `n+1`. Since `B` is real symmetric, spectral Cauchy--Schwarz gives

\[
 (I-k)^2\le(n+1)\left[D+2\sum_{i<j}(h_{ij}-1)^2\right],
 \qquad D:=\sum_i(\ell_i-1)^2.                              \tag{16}
\]

Equation (2) and `S>=2Q` yield

\[
  \sum_{i<j}(h_{ij}-1)^2=N-S+2Q\le N.                      \tag{17}
\]

For each unordered graph-vertex pair put
`x_uv=#{i: u,v in V(P_i)}`, and let

\[
 T=\sum_{u<v}x_{uv}=\sum_i\binom{\ell_i}{2},\qquad
 P=\binom n2.
\]

Counting incidence 4-cycles by pairs of graph vertices gives
`sum binom(x_uv,2)=Q`. Cauchy--Schwarz implies
`T²<=P(T+2Q)` and hence `T<=P+sqrt(2PQ)`. Using `P<=n²/2` and
`Q<=N<=k²/2`,

\[
 T\le n²/2+nk,\qquad
 D=2T-I+k\le n²+2nk+k.                                   \tag{18}
\]

Substituting (17)--(18) in (16), the expression in square brackets is at
most `D+k(k-1)<=(n+k)²`. A cycle has as many edges as vertices and a
singleton has two vertices but one edge, so `I>=M`. Consequently

\[
 M-k\le I-k\le\sqrt{n+1}\,(n+k),
\]

which is the first inequality in (14). For the second, write
`r=sqrt(n+1)`. Since `1+r<=sqrt(n)+2`, `r/(1+r)<=1`, and
`M<=n²/2`,

\[
 {M-nr\over1+r}
 \ge {M\over\sqrt n+2}-n
 \ge {M\over\sqrt n}-{2M\over n}-n
 \ge {M\over\sqrt n}-2n.                                  \tag{19}
\]

All inequalities apply to mixed cycle/singleton partitions as well as to
cycle-only partitions. ∎

## 4. Even unrestricted two-piece repacking cannot expose a clean merge

First consider `K_5` and the three-cycle partition

\[
 (0,1,2),\quad(0,3,4),\quad(1,3,2,4).                    \tag{20}
\]

Every cycle partition of `K_5` has two or three cycles: its 10 edges and
minimum cycle length 3 give at most three, while degree 4 gives at least two.
In a three-cycle partition the lengths are `3,3,4`. The two triangles meet
in exactly one vertex: they must meet on five vertices and, being edge
disjoint, cannot share two. Every vertex belongs to exactly two pieces, so
the square meets each triangle in exactly two vertices. Therefore **no
cycle partition of `K_5` has a clean Berge cycle**: with three pieces their
pair intersections have sizes `1,2,2`, and with two pieces `r>=3` is
impossible.

An arbitrary repacking of the union of two edge-disjoint simple cycles into
simple cycles can never use only one cycle: if the two inputs meet, their
union has degree 4 at a common vertex; if they are disjoint, their union is
disconnected. Thus even allowing an arbitrary number of output cycles, each
two-piece repacking is nondecreasing in piece count. Since no cycle
partition of `K_5` admits a clean Berge merge, **no sequence** of these two
kinds of move can turn (20) into two cycles. Yet the unrestricted global
three-piece replacement

\[
 (0,1,2,3,4),\qquad(0,2,4,1,3)                            \tag{21}
\]

partitions the same edges into two Hamilton cycles.

For a connected infinite family, take `r` copies of `K_5` meeting in one
common vertex and otherwise disjoint. The graph is even, has `n=4r+1`, and
every simple cycle lies in one block. Any Berge cycle using pieces from two
blocks must cross between blocks at least twice, repeating the one common
vertex as two marks; it cannot be clean. Hence no cycle partition of the
whole graph has a clean Berge cycle. Starting with (20) in each block gives
`3r` pieces. Any sequence of arbitrary two-piece repackings and clean merges
still has at least `3r`, whereas global repacking by (21) gives the optimum
`2r`. The lower bound `2r` follows blockwise from degree 4. This works even
if two-piece repackings are allowed to increase the number of cycles, and
is **not** a superlinear obstruction to Erdős--Gallai.

There is also a small warning about the phrase "switch two cycles by
exchanging arcs". In the Hamilton partition (21), for any two distinct
vertices `u,v`, their edge is in exactly one of the two cycles. The `u-v`
arc lengths in that cycle are `1,4`, and in the other are `2,3`. Exchanging
a single pair of complementary `u-v` arcs cannot yield two Hamilton
cycles, because none of the sums `1+2,1+3,4+2,4+3` equals 5. Any partition
of `K_5` into two simple cycles must consist of two Hamilton cycles, so no
such two-anchor arc exchange is valid. This does not exclude a more general
four-vertex or simultaneous switch, nor does it affect the global replacement
(21).

## 5. Verification and scope

From the project root run

```text
python3 Submission/BergeMerge184Verify.py
lake env lean Submission/BergeMerge184.lean
sha256sum Submission/Spec.lean
```

The standard-library verifier constructs actual graph-edge partitions for
`q=4,8,16`, checks their incidence counts and pairwise overlaps, and checks
all cycle partitions of `K_5`. These finite checks do not replace the
infinite proofs above. The Lean file proves the general finite load/overlap
double count (6a), its `n=4m` specialization, and the cap consequence of
(3a) including finite Cauchy, with `M<=I` as an explicit assumption. It also
checks the algebraic inference from (3) to (5), the last algebraic step of
the centered-rank bound, the two concrete `K_5` partitions, and the complete
three-piece support-intersection pattern under the stated degree and
triangle hypotheses. Its printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`; it has no `sorry` or new axioms. It
does **not** formalize the graph-specific degree/load or edge/incidence
steps, the `Q` incidence identities, the rank inequality, the infinite
constructions, or `Spec.lean`. The specification's SHA-256 before this work was
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

What remains is the original unrestricted problem: the overlap constraints
used here are provably incompatible with linear output, but unrestricted
partitions of these examples are linear. Neither the sharp constrained
hierarchy nor the `K_5` move trap implies an unrestricted superlinear lower
bound or a universal linear upper bound.
