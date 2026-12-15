# Small-side bipartite cycle decompositions: pairing, obstructions, and a reservoir theorem

## Status

The proposed universal estimate
\(\tau(G)\le C(n+k\operatorname{polylog} k)\) for every bipartite
\(G=(A,B)\), \(|A|=k, |B|=n\), is **not proved or disproved here**.
In particular none of the examples below is a counterexample to Erdős–Gallai.
The note gives:

* the universal partial theorem \(\tau(G)=O(n+k^2(1+\log\log(k+2)))\);
  in particular \(\tau(G)=O(n)\) whenever
  \(n\ge k^2(1+\log\log(k+2))\), with no degree or neighborhood assumptions;
* an exact reduction to an *optimally chosen* proper multigraph coloring;
* a polylogarithmic bound on the number of leftover single edges for **any**
  pairing, based on Tomon's rainbow-cycle theorem, but no linear bound on the
  number of cycles;
* an exact family in which a fixed pairing forces \(\Theta(kn)\) pieces although
  the graph has exactly \(n/2\) pieces, strengthened to complete simple support;
* a proof of linear decomposability for a substantial class with a dense
  codegree reservoir, and a robust unbalanced minimum-degree lemma; and
* a concrete obstruction to balancing path endpoints merely by shortening
  prescribed paths.

The non-elementary inputs are explicitly identified. The original Lean
specification `Submission/Spec.lean` is not changed.

Write \(\tau(G)\) for the minimum number of simple cycles and individual
edges in an edge partition. Let \(N=k+n\). The notation \(O_{p,q}(\cdot)\)
allows constants depending on the displayed fixed positive parameters only.

## 1. Exact pairing reduction

At each \(b\in B\), pair incident edges arbitrarily into disjoint pairs,
leaving exactly one unpaired when \(d(b)\) is odd. A pair \(ab,a'b\)
becomes an \(aa'\)-edge of a multigraph \(H\) on \(A\), with color \(b\).
The original graph is simple, so these are nonloop edges and each color
class is a matching. Parallel edges have different colors. A rainbow simple
cycle of \(H\), **including a digon of two parallel edges**, lifts to a
simple cycle of \(G\); a digon lifts to a 4-cycle. Different auxiliary edges
use disjoint original edges.

Let \(u=|\{b:d(b)\text{ is odd}\}|\). For a fixed pairing \(\mathcal P\), let
\(\rho(H_{\mathcal P})\) be the minimum of \(c+2s\) over edge partitions of
\(H_{\mathcal P}\) into \(c\) rainbow cycles and \(s\) singleton auxiliary
edges. Then the reduction is **exact**:
\[
  \boxed{\tau(G)=u+\min_{\mathcal P}\rho(H_{\mathcal P}).} \tag{1}
\]
Indeed, lift each rainbow cycle, each auxiliary singleton gives two original
singletons, and each unmatched edge gives one. Conversely, in any decomposition
of \(G\), pair at each \(b\) the two edges belonging to each cycle, pair the
remaining singleton edges arbitrarily, and leave at most one unmatched. The
original cycles then map to rainbow cycles. The construction shows that a
uniform upper bound for **some chosen pairing** is exactly the problem, not an
unconditional property of all proper colorings.

### A near-sharp leftover bound, but no cycle-count bound

For any fixed \(0<\epsilon<1\), Tomon's rainbow-cycle theorem says that a
properly edge-colored simple \(k\)-vertex graph with no rainbow cycle has at
most \(C_\epsilon k(\log(2k))^{2+\epsilon}\) edges. This is the rainbow-cycle theorem in
István Tomon, *Robust (rainbow) subdivisions and simplicial cycles*,
arXiv:2201.12309; see `/corpus/src/2201.12309/subdivision_main.tex:33-40`
and the formal restatement at `:322-327`.

Greedily remove rainbow cycles from **any** \(H_{\mathcal P}\) until none
remains. Its residue is simple, because distinct-colored parallel edges would
form a rainbow digon. Tomon's theorem and lifting give a partition of \(G\)
into cycles plus at most
\[
  \boxed{n+2C_\epsilon k(\log(2k))^{2+\epsilon}} \tag{2}
\]
single edges. There can, however, be as many as \(nk/4\) cycles; (2) does
**not** bound \(\tau(G)\) by the displayed expression. The counterexample in
Section 2 shows the cycle-count problem is real, not an artefact of greedy
choices.

For the lower-end obstruction, let \(k=2^d\), take \(G=K_{k,d}\), and let
color \(i\) pair each vertex of \(\{0,1\}^d\) with its coordinate-\(i\)
neighbor. The auxiliary graph is \(Q_d\), with \(kd/2\) edges. In every
closed walk each coordinate is flipped an even number of times, so no cycle
is rainbow. Thus this pairing forces all \(kd=\Theta(k\log k)\) original
edges to be singletons. The graph itself is easily linearly decomposable;
when \(d\) is even it has exactly \(k/2\) cycles by the biclique construction
below. The hypercube shows that (2) cannot have an \(o(k\log k)\) additive
term uniformly for all fixed pairings.

## 1A. A universal bound using weighted forests and random pairings

The pairing reduction does yield an unconditional, though weaker, version of
what is sought.

**Theorem (small-side quadratic-loglog bound).** For every simple
bipartite graph \(G=(A,B)\), with \(|A|=k\) and \(|B|=n\), put
\(L(k)=1+\log\log(k+2)\). There is an absolute constant \(C\) such that
\[
 \boxed{\tau(G)\le C\bigl(n+k^2L(k)\bigr)}. \tag{2a}
\]
In particular, \(\tau(G)=O(n)\) whenever \(n\ge k^2L(k)\), without any
minimum-degree, codegree, or neighborhood-type hypothesis. This leaves the
range \(k\operatorname{polylog}k\lesssim n\ll k^2L(k)\) unresolved, and is
not an \(O(n+k\operatorname{polylog}k)\) theorem. A simpler version of the
argument also yields the explicit \(\tau(G)<9n\) whenever \(k\ge2\) and
\(n\ge k^3\). The existing CFS theorem separately gives the general bound
\(O((n+k)L(k))\), since the bipartite average degree is at most \(2k\);
(2a) removes its logarithmic factor on \(n\) at a quadratic additive cost.

The proof has two independent ingredients. First, the cost of a *fixed*
properly colored multigraph can be bounded by a weighted forest parameter,
with an additive quadratic-loglog loss. Second, independently randomized
pairings make that parameter \(O(n+k\log k)\), simultaneously over all
forests. The proof uses **Pyber's cycle-and-edge cover theorem**, not the Erdős–Gallai
partition conjecture: every simple graph on \(v\) vertices has its edges
covered by at most \(v-1\) cycles and edges. Covers may overlap. See, for
example, Conlon–Fox–Sudakov, arXiv:1310.0632, lines 20–22, or the statement
in `/corpus/src/1912.02068/SimSze9.tex:3349-3355`.

### Weighted forest rounding lemma

Let \(H\) be a loopless properly edge-colored multigraph on \(k\ge2\)
vertices. Write \(m\) for the number of edges of its simple support and
\(w_e\) for the multiplicity of a support edge \(e\). Let
\[
 T(H)=\max_{F\text{ a forest on }A}\sum_{e\in F}w_e,
\]
where missing support edges have weight zero. With \(\rho\) defined in
(1),
\[
 \boxed{\rho(H)\le 2T(H)+4km.} \tag{2b}
\]
No digons are needed for this upper bound, although they remain permitted in
\(\rho\). It is essential that parallel edges have distinct colors, which
properness ensures.

**Proof.** Reserve \(\min(k,w_e)\) copies of each support edge as slack, and
put \(v_e=w_e-\min(k,w_e)\). On the simple support graph consider the
finite fractional *partition* LP
\[
 \min\left(\sum_C x_C+\sum_e s_e\right),\qquad
 \sum_{C\ni e}x_C+s_e=v_e\quad(e\in E),\qquad x_C,s_e\ge0,
\]
where \(C\) ranges over all simple cycles of length at least 3. The identity
matrix of singleton columns gives a feasible LP with full row rank. It has
an optimal basic solution with at most \(m\) positive variables.

We first prove that its value is at most \(T(H)\), paying attention to the
fact that the dual variables \(y_e\) for the equality constraints are
**signed**. The dual constraints are
\[
 y_e\le1,\qquad \sum_{e\in C}y_e\le1\quad\text{for each simple cycle }C.
\]
For an integer \(j\ge1\), let \(Q_j\) be the simple graph of those edges
with \(v_e\ge j\) and \(y_e>0\). Apply Pyber's cover theorem to each
nontrivial component of \(Q_j\). Each covering edge or cycle has dual sum
at most 1, and all \(y_e\) in \(Q_j\) are positive, so overlaps only help:
\[
 \sum_{e\in E(Q_j)}y_e\le r(Q_j)\le r(\{e:v_e\ge j\}),
\]
where \(r(J)=|V(J)|-\#\text{components}(J)\) is the graphic rank, with
isolated vertices included. Since \(v_e\) is a nonnegative integer,
\[
 \sum_e v_e y_e
 \le\sum_{j\ge1}r(\{e:v_e\ge j\}).
\]
The final sum is exactly the maximum weight of a forest with edge weights
\(v_e\): Kruskal's decreasing-weight greedy forest contains a maximal
forest in each threshold graph \(\{e:v_e\ge j\}\). It is at most \(T(H)\)
because \(v_e\le w_e\). Strong LP duality gives the claimed fractional
bound. This use of Pyber does not assume overlapping covers are partitions.

Now floor every variable of an optimal basic solution. Execute
\(\lfloor x_C\rfloor\) copies of each support cycle \(C\), in any order.
The total number of scheduled cycles using \(e\) is at most \(v_e\). Thus,
when a scheduled cycle reaches \(e\), at least \(k\) actual copies of \(e\)
remain: an edge used by any scheduled cycle has \(v_e>0\) and started with
\(w_e-v_e=k\) slack copies. Choose one copy per successive edge of the
cycle, avoiding all previously chosen colors. Since \(|C|\le k\) and
parallel copies have distinct colors, this always works and makes a rainbow
cycle. The choices use distinct auxiliary edges globally.

The number of remaining auxiliary edges is at most
\[
 \sum_e\lfloor s_e\rfloor+km+km.
\]
The first \(km\) bounds the reserved slack; the second bounds fractional
rounding loss because at most \(m\) positive variables were rounded and
one cycle has at most \(k\) edges. Make those edges singletons, each of
which costs **two** original edges on lifting. Therefore the paired cost is
at most
\[
 \sum_C\lfloor x_C\rfloor
 +2\sum_e\lfloor s_e\rfloor+4km
 \le2T(H)+4km.
\]
This proves (2b). ∎

### Improving the loss to \(O(k^2\log\log k)\)

In fact, an additional rounding and layering argument gives
\[
 \boxed{\rho(H)\le 2T(H)+2m+C_0k^2L(k).} \tag{2b'}
\]
This time we also use the **proved general upper bound** of
Conlon–Fox–Sudakov, arXiv:1310.0632, main general theorem
(`/corpus/src/1310.0632/1310.0632.tex:25-30`): every simple graph on \(k\)
vertices decomposes into at most \(C_1kL(k)\) cycles and edges. We do not
use the unproved linear bound for arbitrary graphs.

First, the following elementary sparse-column rounding lemma is useful.
Suppose \(A\) is a \(0,1\) matrix and each column contains at most \(k\)
ones. For every nonnegative vector \(x\), there is a vector \(\widehat x\)
obtained by rounding each coordinate either up or down, with
\[
 \|A\widehat x-Ax\|_\infty\le k. \tag{2g}
\]
To prove it, begin with the fractional parts of \(x\). Call a row *heavy*
if it contains more than \(k\) currently fractional coordinates. The total
number of active incidences is at most \(k\) times the number of fractional
coordinates, so there are strictly fewer heavy rows than fractional
coordinates. Move the fractional coordinates in a nonzero null direction of
the heavy rows until at least one reaches 0 or 1; freeze those coordinates
and repeat. All heavy-row sums are preserved. Once a row becomes non-heavy,
at most \(k\) remaining fractional coordinates can subsequently change, so
its final discrepancy from the original value is at most \(k\). This proves
(2g) without any probabilistic or unproved discrepancy assumption.

Now set \(v_e=w_e-\min(2k,w_e)\), and take an optimal basic solution of the
same fractional partition LP as above, whose value is at most \(T(H)\). Its
columns have support size at most \(k\), and at most \(m\) variables are
positive. Apply (2g), rounding cycles to integer counts \(\widehat x_C\)
and singleton columns to integer counts \(\widehat s_e\). For every support
edge the rounded total demand differs from \(v_e\) by at most \(k\), and
\[
 \sum_C\widehat x_C+\sum_e\widehat s_e\le T(H)+m. \tag{2h}
\]
Schedule the indicated copies of each support cycle. If such a cycle uses
\(e\), then \(v_e>0\), and its total rounded demand, including singletons,
is at most \(v_e+k\). Since \(w_e=v_e+2k\), at least \(k\) actual
parallel copies remain while any cycle is chosen. Greedily avoid earlier
colors around the cycle as before, obtaining edge-disjoint rainbow cycles.
Then set aside \(\widehat s_e\) remaining copies of every \(e\) as auxiliary
singletons. Their paired cost plus the scheduled cycle count is at most
\(2T(H)+2m\), by (2h).

Let \(H_0\) be what remains. If \(v_e=0\), no scheduled variable can use
\(e\), and its remaining multiplicity is \(w_e\le2k\). If \(v_e>0\),
rounding discrepancy bounds the remaining multiplicity between \(k\) and
\(3k\). Thus \(H_0\) has maximum multiplicity at most \(3k\). Form a
bipartite *incidence* graph whose left vertices are support pairs \(e\),
whose right vertices are the original colors, and whose edges represent
copies of \(H_0\). The left degree is at most \(3k\), and the right degree
is at most \(k/2\) because each color of \(H_0\) is a matching. By König's
bipartite edge-coloring theorem, this incidence graph is a union of at most
\(3k\) matchings. Each matching corresponds to a **globally rainbow simple
graph** on \(A\): no pair or original color is repeated in a matching.

Apply the CFS general decomposition bound to each such graph. Every cycle is
rainbow, and an auxiliary singleton costs at most 2, so the \(H_0\) layers
cost at most \(6C_1k^2L(k)\). This proves (2b') with \(C_0=6C_1\). Replacing
CFS here with the elementary longest-cycle bound gives the slightly weaker
\(O(n+k^2\log(2k))\) consequence without using the CFS general theorem. ∎

### Choosing pairings so every forest has small weight

Choose each maximum pairing at \(b\in B\) uniformly and independently.
For odd \(d(b)\), this means adding one dummy vertex, taking a uniformly
random perfect matching, and then deleting the dummy edge. Fix a spanning
tree \(F\) of the complete graph on \(A\). If \(M_b\) is the random matching
at \(b\), put \(X_b=|F\cap M_b|\). The graph \(F[N(b)]\) is a forest; after
adding a dummy if necessary, it has at most \(D-1\) edges on an even number
\(D\) of vertices.

For any graph with at most \(D-1\) edges on \(D\) vertices and a uniform
perfect matching, let \(X\) be their number of common edges. For
\(1\le j\le D/2\), counting sets of \(j\) disjoint prescribed edges gives
\[
 \mathbb E\binom Xj\le
 \frac{\binom{D-1}{j}}{\prod_{i=0}^{j-1}(D-1-2i)}
 \le\frac{2^{j-1}}{j!}. \tag{2c}
\]
For the last inequality, the ratio of the left-hand side to \(1/j!\) is
\(\prod_{i=0}^{j-1}(D-1-i)/(D-1-2i)\), which is decreasing in \(D\ge2j\)
and equals \(2^{j-1}\) at \(D=2j\). Hence
\[
 \mathbb E 2^X
 =\sum_{j\ge0}\mathbb E\binom Xj
 \le Q:=\frac{1+e^2}{2}. \tag{2d}
\]
The bound also holds for \(d(b)\le1\), when \(X_b=0\).

For a fixed \(F\), independence gives
\(\mathbb E 2^{\sum_bX_b}\le Q^n\). By Cayley's formula there are
\(k^{k-2}\) possible spanning trees. A union bound and Markov's inequality
therefore show that there is a choice of pairings for which every spanning
tree has weight at most
\[
 t_0=\frac{n\ln Q+(k-2)\ln k+1}{\ln2};
\]
the probability that one has weight at least \(t_0\) is at most \(e^{-1}\).
Every support forest extends to a spanning tree of the complete graph,
with only nonnegative weights added, so \(T(H)\le t_0\). Applying (1) and
(2b') with \(m\le\binom{k}{2}\) proves (2a), since \(k\log k=O(k^2L(k))\).
Separately, using the simpler (2b) gives the following explicit bound for
\(k\ge2\):
\[
 \boxed{\tau(G)\le n+
 \frac{2}{\ln2}\bigl(n\ln Q+(k-2)\ln k+1\bigr)
 +2k^2(k-1).} \tag{2e}
\]
For \(k\le1\), all edges are singletons and \(\tau(G)\le n\). The explicit
bound (2e) gives \(\tau(G)<9n\) when
\(n\ge k^3\) and \(k\ge2\): use \(\ln Q<3/2\), \(\ln2>2/3\), and
\((k-2)\ln k+1\le k^2\le n/2\). In the bad fixed-pairing path example
below, \(T(H)=\Theta(kn)\);
the random choice is consequently essential to this argument. ∎

**A precise remaining rainbow-rounding question.** If one could improve
(2b), uniformly for properly colored multigraphs, to
\[
 \rho(H)\le C\bigl(T(H)+k(\log(2k))^D\bigr) \tag{2f}
\]
for some fixed \(C,D\), then the random-pairing argument above would prove
\(\tau(G)=O(n+k\operatorname{polylog}k)\) for every bipartite graph. This is a
conditional reduction, **not a claim that (2f) holds**. The hypercube has
\(T(H)=k-1\) and \(\rho(H)=\Theta(k\log k)\), so a bound with just \(CT(H)\),
or with an \(o(k\log k)\) additive term, is false. The path example has
large \(T(H)\), so it does not refute (2f). Our proved (2b') supplies an
\(O(k^2\log\log k)\), not a \(k\operatorname{polylog}k\), additive term.

## 2. A sharp bad-pairing family, even with complete support

Let \(k\ge4\) and \(M\ge k\) be even. Put \(A=\{a_0,\dots,a_{k-1}\}\),
\(B=B_0\dot\cup B_1\), and \(|B_0|=|B_1|=M\). Every \(b\in B_0\) is
adjacent to all of \(A\), and every \(b\in B_1\) is adjacent to
\(a_1,\dots,a_{k-2}\). Thus \(n=2M\) and every \(b\) has degree \(k\) or
\(k-2\).

Use the same pairing at every vertex of \(B_0\):
\((a_0,a_1),(a_2,a_3),\ldots,(a_{k-2},a_{k-1})\). At every vertex of
\(B_1\), use the shifted pairing
\((a_1,a_2),(a_3,a_4),\ldots,(a_{k-3},a_{k-2})\). The resulting properly
colored multigraph is exactly \(M P_k\): \(M\) parallel edges along each
edge of a path on all \(k\) vertices. It is connected, has minimum degree
\(M\), edge-connectivity \(M\), and \((k-1)M\) edges. Its only cycles are
rainbow digons. Since \(M\) is even, pairing parallel colors on every path
edge is optimal, and
\[
  \boxed{\rho(H_{\mathcal P})=\frac{(k-1)M}{2}.} \tag{3}
\]

On the other hand,
\[
  \boxed{\tau(G)=M=n/2.} \tag{4}
\]
The lower bound follows from the degree \(2M\) of \(a_1\), since a cycle
meets a vertex in at most two edges. The two edge-disjoint subgraphs
\(K_{k,M}\) and \(K_{k-2,M}\) each decompose into \(M/2\) cycles. These
cycles induce good pairings with \(M\) rainbow cycles. In particular taking
\(M=k^3\) makes \(n\gg k(\log k)^D\) for every fixed \(D\), while (3) is
\(\Theta(kn)\); this refutes any *arbitrary-pairing* \(O(n+k\operatorname{polylog}k)\)
cycle/singleton conclusion.

For completeness, here is the even-even biclique construction used in (4).
Let \(a=2r\le b=2s\). For each \(j\in\mathbb Z_s\), form the cycle whose
sequence is
\[
  a_0,b_{2j},a_1,b_{2j+1},
  a_2,b_{2(j+1)},a_3,b_{2(j+1)+1},\ldots,
  a_{2r-2},b_{2(j+r-1)},a_{2r-1},b_{2(j+r-1)+1},
\]
closed to \(a_0\), with the \(b\)-pair indices modulo \(s\). The \(2r\)
vertices on each side are distinct, and as \(j\) varies the cycles partition
all edges. There are \(b/2\) cycles, which is optimal by the maximum cycle
length \(2a\).


### The obstruction already occurs in a single complete biclique

There is also an all-twin version. Let \(k\ge3\) be odd and let \(M\) be
an even multiple of \(k\). Take \(G=K_{k,2M}\), splitting its identical
\(B\)-vertices into sets \(B_0,B_1\) of size \(M\). At \(B_0\) pair
\((a_0,a_1),(a_2,a_3),\ldots\), leaving \(a_{k-1}b\) unmatched; at \(B_1\)
pair \((a_1,a_2),(a_3,a_4),\ldots\), leaving \(a_0b\) unmatched. All color
classes have the maximum possible size \((k-1)/2\). Again \(H=M P_k\), but
now \(u=2M\), so the fixed pairing has exact cost
\[
  \boxed{2M+\frac{(k-1)M}{2}.} \tag{3a}
\]
In contrast,
\[
  \boxed{\tau(K_{k,2M})=3M-M/k.} \tag{4a}
\]
For the lower bound, each of the \(2M\) odd-degree vertices of \(B\) forces
a different singleton; with \(s\ge2M\) singles and cycles of length at most
\(2k\), the number of pieces is at least
\(s+(2Mk-s)/(2k)\ge3M-M/k\). For the upper bound, partition \(B\) into
\(2M/k\) blocks of \(k\) vertices. In each \(K_{k,k}\), use the \(k\)
cyclic-offset perfect matchings. Each consecutive pair of matchings with
offsets \(2j,2j+1\) is a Hamilton cycle; the last matching is \(k\)
singletons. This attains the lower bound. For instance \(M=2k^3\) gives
\(n=4k^3\), with a \(\Theta(k)\) gap between the paired and true optima.

The complete-support strengthening below also has an all-twin version: replace
\(k\) pairings at \(B_0\) by the \(k\) near-perfect matchings of the odd-order
one-factorization of \(K_k\). Explicitly, on \(\mathbb Z_k\) the matching
indexed by \(i\) has pairs \(\{i+j,i-j\}\),
\(1\le j\le(k-1)/2\), and leaves \(i\) unmatched. Every color remains a
maximum matching, the simple support becomes complete, and the same \(P,R\)
count defined below applies; the fixed-pairing cost is at least
\(2M+[P-(k-1)R]/2\).

### Strengthening: the underlying simple graph is complete

The obstruction is not just disconnected or sparse simple support. Return
to the even-\(k\) two-biclique example at the beginning of Section 2, and
replace the pairings at \(q=k-1\) vertices of \(B_0\) by the \(k-1\) perfect
matchings of a one-factorization of \(K_k\). Keep all other pairings as before.
The auxiliary simple support is
now \(K_k\), and every color class still has \(k/2\) or \((k-2)/2\) edges.
Every cut has at least \(M-k+2\) auxiliary edges.

Let a **bulk edge** be one coming from an unchanged pairing. There are
\[
 P=M(k-1)-\frac{k(k-1)}2
\]
bulk edges, all supported on \(P_k\). The number of auxiliary edges off this
path is exactly
\[
 R=\binom{k}{2}-(k-1)=\frac{(k-1)(k-2)}2.
\]
Any simple auxiliary cycle of length at least 3 uses an off-path edge, so a
collection of edge-disjoint such cycles has at most \(R\) members and uses
at most \((k-1)R\) bulk edges in total. Every remaining piece meets at most
two bulk edges (a digon meets at most two; a singleton at most one). Hence
\[
 \boxed{\rho(H_{\mathcal P})\ge
   \frac{P-(k-1)R}{2}=\frac{M(k-1)}2-O(k^3).} \tag{5}
\]
With \(M=k^3\), this is still \(\Theta(kn)\), whereas (4) remains exact.
Thus neither large multigraph density, high absolute edge-connectivity, nor
complete simple support can by itself justify a universal fixed-pairing
\(O(n+k\operatorname{polylog}k)\) decomposition. Weighted cut structure or
freedom to re-pair must be used.

## 3. A robust unbalanced minimum-degree lemma

The following lemma is useful beyond complete bicliques.

**Lemma.** Fix \(p,q>0\). If a bipartite graph \(R\) has sides \(X,Y\),
\(d(x)\ge p|Y|\) for \(x\in X\), and \(d(y)\ge q|X|\) for \(y\in Y\), then
for every \(F\subseteq E(R)\),
\[
  \boxed{\tau(R-F)\le C_{p,q}(|X|+|Y|+|F|).} \tag{6}
\]

**Proof.** We use the following proved theorem of Conlon–Fox–Sudakov (CFS),
*Cycle packing*, arXiv:1310.0632: for fixed \(c>0\), any simple
\(v\)-vertex graph of minimum degree at least \(cv\) has a partition into
at most \(C_c v\) cycles and edges. See
`/corpus/src/1310.0632/1310.0632.tex:41-45`. This is a theorem for actual
minimum degree, not a global-density assertion.

Let the smaller side have \(s\) vertices and the larger side \(L\ge s\);
rename \(p,q\) if necessary so every smaller-side vertex has at least \(pL\)
neighbors and every larger-side vertex has at least \(qs\) neighbors.
Randomly order the large side and split it into blocks of sizes between
\(s\) and \(2s-1\). A block is *good* if every smaller-side vertex has at
least half its expected lower bound of neighbors there. Hypergeometric
Chernoff and a union bound make a given block bad with probability at most
\(s e^{-ps/8}\). In a good block, the original graph has minimum degree at
least \(ds\), where \(d=\min(p/2,q)>0\).

For a good block delete \(r\) edges of \(F\). Let \(W\) be the vertices
incident to at least \(ds/2\) of these deleted edges. Then
\(|W|\le4r/(ds)\). If \(|W|\ge ds/4\), then \(r\ge d^2s^2/16\), and all
remaining block edges are at most \(2s^2=O_d(r)\) singletons. Otherwise,
make edges incident to \(W\) singletons, costing at most \(2s|W|=O_d(r)\).
The remaining graph has minimum degree at least \(ds/4\) and at most \(3s\)
vertices, so CFS decomposes it using \(O_d(s)\) pieces. Thus every good
block costs \(O_d(s+r)\).

A bad block is made entirely into at most \(2s^2\) singletons. There are at
most \(L/s\) blocks, so the expected cost of bad blocks is at most
\(2Ls^2 e^{-ps/8}=O_p(L)\); independence between blocks is not needed.
The good-block contributions sum to \(O_{p,q}(L+|F|)\). Some partition of
the large side attains this bound, proving (6). ∎

**Corollary (missing-cell bound).** For every \(G\subseteq K_{k,n}\),
\[
 \boxed{\tau(G)\le C\bigl(k+n+kn-e(G)\bigr).} \tag{7}
\]
Thus, for example, if each \(b\) is missing at most a fixed number of
neighbors in \(A\), then \(\tau(G)=O(k+n)\), regardless of how the missing
neighbors vary. This is not a theorem for arbitrary dense edge count: the
additive number of missing cells matters.

## 4. A dense codegree-reservoir theorem

**Theorem.** Let \(G=(A,B)\), \(|A|=k\ge2\), \(|B|=n\), and let
\(U\subseteq B\) have size \(t>0\). Suppose for fixed \(\beta,\gamma>0\):

1. every \(b\in U\) has at least \(\beta k\) neighbors in \(A\); and
2. every distinct \(a,a'\in A\) have at least \(\gamma t\) common
   neighbors in \(U\).

Then
\[
  \boxed{\tau(G)\le C_{\beta,\gamma}
        \left(N+\frac{N^2}{\gamma t}\right).} \tag{8}
\]
If \(n\ge k\) and \(t\ge\alpha n\) for fixed \(\alpha>0\), this is
\(\tau(G)=O_{\alpha,\beta,\gamma}(n+k)\). In particular, a positive
fraction of \(B\) consisting of universal \(A\)-neighbors suffices, with the
rest of \(G\) completely arbitrary.

**Proof.** We use Lovász's proved path-and-cycle decomposition theorem: an
\(h\)-vertex simple graph partitions into at most \(h/2\) paths and cycles.
CFS gives the following useful bipartite refinement, also directly proved
below: for any integer \(s\ge1\), a bipartite \(h\)-vertex graph can be
partitioned into at most \(h/2\) cycles and paths and at most \(2sh\) singles,
so every path has both endpoints in \(A\) and each \(a\in A\) is an endpoint
of at most \(\lceil h/s\rceil\) paths. See CFS
`/corpus/src/1310.0632/1310.0632.tex:442-453`.

For the refinement, first trim at most one edge from each path end in the
other side. Discard paths of length at most \(4(s-1)\) into singles. For each
remaining path, its first \(s\) and last \(s\) vertices of \(A\) are disjoint.
Assign each path end to one of its \(s\) candidates, always choosing a least
loaded candidate. With \(h_0\) paths, the load never exceeds
\(\lceil2h_0/s\rceil\): otherwise all \(s\) candidates were full before all
\(2h_0\) ends were assigned. Trim each path to its assigned endpoints. The
initial trimming costs at most \(h\), while discarding or trimming each path
costs at most \(4(s-1)\) edges, giving at most \(2sh\) singles in all.

If \(\gamma t<8\), the trivial \(\tau(G)\le kn\le N^2/4\) is already
\(O(N^2/(\gamma t))\). Otherwise put
\(s=\lceil 8N/(\gamma t)\rceil\) and apply the refinement to
\(G_0=G[A\cup(B\setminus U)]\). The maximum endpoint load satisfies
\(L\le\lceil N/s\rceil\le\gamma t/4\). For every path with endpoints
\(x\ne y\in A\), choose a common neighbor \(b\in U\) such that neither
\(xb\) nor \(yb\) was used for an earlier path. There are at least
\(\gamma t\) candidates, and at most \(2L\le\gamma t/2\) are blocked.
Because \(U\) is disjoint from each original path, adding \(xby\) produces a
single **simple** cycle, not merely an Eulerian closed walk. The routes are
edge-disjoint. They use at most \(N\) reservoir edges in total.

The reservoir \(R=G[A,U]\) has minimum degree at least \(\beta k\) on \(U\).
Since \(k\ge2\), condition 2 also gives minimum degree at least \(\gamma t\)
on \(A\). Apply (6) to \(R\) after deleting the route edges: the residue costs
\(O_{\beta,\gamma}(k+t+N)\). Together with at most \(N/2\) original or
closed paths/cycles and \(2sN\) singletons this proves (8). ∎

The same argument yields a precise conditional routing criterion. If
\(G_0\) already has a partition into \(c\) cycles, \(p\) paths with both ends
in \(A\), and \(z\) singles, and its maximum path-endpoint load \(L\) obeys
\(2L<\gamma t\), then
\[
 \tau(G)\le c+p+z+C_{\beta,\gamma}(k+t+2p). \tag{9}
\]
No assertion that such a low-cost, low-load decomposition always exists is
being made. CFS endpoint trimming gives load \(O(N/s)\) at a cost
\(O(sN)\) singles; for a sublinear \(t\) this produces the superlinear term
in (8). Thus (8) does **not** establish the target for an arbitrary reservoir
localized on \(o(n)\) vertices.

## 5. Why shortening prescribed paths cannot generally balance to \(n/k\)

Let \(k\) be divisible by 4 and \(M\ge k\) be divisible by \(k\). Put
\(s=M/2\), and consider \(K_{k,M}\) with \(A=\{a_0,\ldots,a_{k-1}\}\)
and \(B=\{b_0,\ldots,b_{M-1}\}\). For each \(j\in\mathbb Z_s\), take the
simple path
\[
 a_0,b_{2j},a_1,b_{2j+1},a_2,b_{2(j+1)},a_3,b_{2(j+1)+1},\ldots,a_{k-1},
\]
where the even/odd \(b\)-pair indices are modulo \(s\), stopping after the
edge into \(a_{k-1}\). These \(M/2\) paths are edge-disjoint and all visit
\(A\) in the same order. They cover every edge except the \(M\) edges from
\(a_0,a_{k-1}\) to odd-indexed \(b\)'s. Hence they and \(M\) singles are a
partition with \(O(M+k)\) pieces, but every path starts at \(a_0\).

Suppose one is only allowed to shorten these paths at their ends, making
removed edges singles, **requires every remaining endpoint to lie in \(A\)**,
and wants at most \(L=M/k\) remaining path endpoints at each \(a\in A\).
This side restriction is essential: without it, trimming the first edge of
each path moves its start to a distinct vertex of \(B\) at cost only \(M/2\).
Among the first \(k/4\) \(A\)-vertices there is room for
at most \((k/4)L=M/4\) starting endpoints. Thus at least \(M/4\) paths must
be moved past that prefix or discarded. Each incurs at least \(k/2\) singleton
edges, for at least
\[
  \boxed{Mk/8} \tag{10}
\]
singles. Taking \(M=k^3\), an added universal reservoir of size
\(t=M/k=k^2=o(M)\) has only \(t\) edges incident to each \(a\), so this is
exactly the load scale needed to route those paths through it. The obstruction
concerns **this prescribed path family and shortening-only repairs**, not the
graph: \(K_{k,M}\) itself has the \(M/2\)-cycle partition above. Global
reselection or rerouting is essential.

## 6. Neighborhood types and the relation to the full conjecture

Group \(b\in B\) by their exact neighborhood \(T\subseteq A\). Let \(q_T\)
be the size of that group. Each group induces \(K_{|T|,q_T}\). Every complete
bipartite graph has \(\tau(K_{a,b})\le\tfrac32(a+b)\): assuming \(a\le b\),
remove at most one vertex from each odd side as singles, and use the even-even
construction in Section 2 on the rest. Consequently
\[
  \boxed{\tau(G)\le \tfrac32\left(n+
     \sum_{T:q_T>0}|T|\right)\le \tfrac32(n+kq),} \tag{11}
\]
where \(q\) is the number of distinct nonempty neighborhoods. Thus the
requested form holds whenever \(q=\operatorname{polylog}k\), or more generally
when \(\sum_T|T|=O(n+k\operatorname{polylog}k)\). No such restriction is
assumed in the open target; for example, many distinct random neighborhoods
make (11) much weaker than linear.

If a general graph has a vertex cover \(A\) of size \(k\), its edges split
into the bipartite graph from \(A\) to \(V\setminus A\) and the graph on
\(A\). The latter has the elementary \(O(k\log(2k))\) cycle/edge
partition, e.g. by greedily taking long cycles in dyadic edge-count ranges.
The quadratic-loglog theorem (2a) therefore proves the Erdős–Gallai bound
for every class with \(k^2L(k)=O(N)\), and even treating the at most
\(\binom{k}{2}\) internal edges as singletons suffices for that corollary.
A proved
\(O(n+k\operatorname{polylog}k)\) theorem for *all* bipartite graphs would
give the analogous stronger vertex-cover theorem. It would prove
Erdős–Gallai for classes with \(k\operatorname{polylog}k=O(N)\), but would
not itself prove the general \(O(N)\) conjecture, since \(k\) may be
\(\Theta(N)\). Adding isolated vertices to create a long side similarly
changes the allowed linear budget and gives no universal linear conclusion.

## 7. Verification

Run `python3 /workspace/leanproject/Submission/BipartitePairingVerify.py`.
The independent exact verifier checks the even-even biclique formula, both
edge partitions and the degree lower bound in the even path example, the
all-twin odd biclique partitions, both one-factorizations and complete-support
counts, and the prescribed path family. It computes exact rainbow partition
costs for all 81 pairings of
\(K_{4,4}\): the histogram is `{2: 18, 3: 36, 4: 3, 10: 24}`. It checks
(1) by exact cycle-partition dynamic programming for all 512 labeled
bipartite graphs on 3+3 vertices and all 1,000 induced pairing choices.
Hypercube properness and edge counts are checked through dimension 5, with
all cycles enumerated through dimension 3. The verifier also checks the
integer inequality in (2c) for all even \(D\le200\), and enumerates random
matching moments for all 5,381 graphs on \(2\le d\le6\) vertices with at
most \(d-1\) edges. It solves the fractional cycle/singleton LP by exact
rational basis enumeration for all 64 weight vectors in \(\{0,1,2,3\}^3\)
on \(K_3\) and eight representative vectors on \(K_4\), then runs the
rainbow-slack rounding on the latter; 163 genuine color conflicts are
avoided. It checks the sparse-column rounding by exact rational nullspace
moves on 100 additional matrices (1,669 heavy-row steps), and runs the
improved rounding and constructive König layering on eight small LPs,
verifying all edge copies and rainbow layers. Two additional explicit
Hamilton-cycle fractional partitions on \(k=6,8\) exercise the same
rounding and layering at larger sizes. The infinite assertions, including
the quadratic-loglog bound and reservoir theorem, are proved above; finite
computation is not used as proof.
