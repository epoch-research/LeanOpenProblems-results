# Rainbow rounding, random pairings, and an unbalanced bipartite bound

## Status and results

This note gives proofs of the following estimates, subject to the two standard
external inputs identified below. It **does not prove or disprove** the
uniform fixed-coloring conjecture
\(\rho(H)\le C(T(H)+k\operatorname{polylog}k)\). It does prove that conjectured
form for several substantial restricted classes of colorings, and obtains its
intended \(O(n+k\operatorname{polylog}k)\) consequence for *all simple
bipartite graphs*, by choosing suitable pairings rather than requiring the
bound for every fixed coloring. The latter is not a proof of the full
Erdős–Gallai conjecture. These are paper proofs, not a Lean formalization.

All graphs below are finite. A properly edge-colored multigraph has no loops,
and parallel edges have different colors. A cycle may be a digon consisting
of two parallel edges; otherwise it is a simple cycle of length at least 3.
Write \(\rho(H)\) for the minimum \(c+2s\) in an edge partition into \(c\)
rainbow cycles and \(s\) singleton auxiliary edges. For an ordinary simple
graph \(G\), let \(\tau(G)\) be the minimum number of cycles and singleton
edges in an edge partition. If \(w_e\) is the multiplicity of pair \(e\), define
\[
 T(H)=\max_{F\text{ a forest}}\sum_{e\in F}w_e.
\]
Missing pairs have weight zero. For \(k\ge2\), put
\[
 \Lambda=\Lambda(k)=\log_2(2k),\qquad
 \ell=\ell(k)=\lceil\ln(2k)\rceil,\qquad
 \Psi=\Psi(k)=\Lambda^2[\ln(2\Lambda)]^3.
\]
Constants below are absolute unless a subscript says otherwise.

1. **Simple rainbow partition and a universal multiplicative bound.** Every
   properly colored simple graph on \(k\) vertices has a rainbow-cycle and
   singleton partition of \(\rho\)-cost at most \(A k\Psi(k)\). Consequently
   every properly colored multigraph satisfies
   \[
      \rho(H)\le P(k)T(H),\qquad P(k):=\max\{2,2A\Psi(k)\}. \tag{1}
   \]
   This has a polylogarithmic *multiplicative* loss on \(T\), so it is not
   the requested uniform estimate. The simple-graph proof uses a long
   rainbow cycle, not only the extremal bound for graphs without any rainbow
   cycle.

2. **Bounded color classes.** If every color occurs on at most \(p\) edges,
   where \(p\ge1\) is an integer, then
   \[
      \rho(H)\le 2T(H)+C\sqrt{kT(H)\ell}
                         +Ck(p+\ell)\Psi. \tag{2}
   \]
   Thus, for every \(\varepsilon>0\),
   \[
      \rho(H)\le (2+\varepsilon)T(H)
                 +C_\varepsilon k(p+\ell)\Psi. \tag{3}
   \]
   In particular this proves \(\rho(H)=O(T(H)+k\operatorname{polylog}k)\)
   whenever \(p\) is polylogarithmic in \(k\). For arbitrary \(p\),
   one may take the minimum of (2) and the earlier quadratic-additive bound.

3. **Sparse high-multiplicity support.** Fix an integer \(R\ge1\). If the
   simple graph of pairs with multiplicity \(>R\) has arboricity at most
   \(a\), then
   \[
       \rho(H)\le \frac a2 T(H)+A Rk\Psi. \tag{4}
   \]
   Hence the desired form holds for bounded \(a\) and polylogarithmic \(R\),
   with no restriction on color-class sizes. In particular it holds for
   polylogarithmically bounded maximum pair multiplicity.

4. **All bipartite graphs, with a linear unbalanced range.** For every
   simple bipartite \(G=(A,B)\), \(|A|=k\ge2\), \(|B|=n\),
   \[
     \boxed{\tau(G)\le C\Bigl(n+k\Lambda(k)^5
                           [\ln(2\Lambda(k))]^6\Bigr).} \tag{5}
   \]
   If \(k\le1\), simply \(\tau(G)\le n\). In particular \(\tau(G)=O(n)\)
   when \(n\ge k\Lambda(k)^5[\ln(2\Lambda(k))]^6\). Either side can be
   chosen as \(A\). For balanced sides, (5) is only
   \(O(k\operatorname{polylog}k)\), not \(O(k)\).

The two non-elementary inputs are **Pyber's cycle-and-edge cover theorem**
(a graph on \(v\) vertices has an edge cover by at most \(v-1\) cycles and
edges) and the **lopsided local lemma for products of random permutations**.
Pyber's theorem is stated, for example, in Conlon–Fox–Sudakov,
arXiv:1310.0632, lines 19–22 of the local source. The precise permutation
form used below is stated in Harris–Srinivasan, *A constructive algorithm for
the Lovász Local Lemma on permutations*, arXiv:1612.02663, Section 1.2,
`/corpus/src/1612.02663/lllperm-journal3-arxiv.tex:53-75`. Covers are not
assumed to be partitions. The long-cycle argument below is self-contained;
its log-maximal/sprinkling strategy is related to Yan Wang, *Rainbow clique
subdivisions*, arXiv:2204.08804. All other ingredients are proved or are
standard Chernoff, Hall, and LP-duality facts.

## 1. The forest LP and concentrated rounding

For a nonnegative weight vector \(a\) on the pairs of \([k]\), write
\(T(a)=\max_F\sum_{e\in F}a_e\), and write \(r(E')\) for graphic rank.
Kruskal's algorithm gives, for integer \(a_e\ge0\),
\[
 T(a)=\sum_{j\ge1} r(\{e:a_e\ge j\}). \tag{6}
\]
Indeed a single decreasing-weight Kruskal forest is maximal in every
threshold graph. Equivalently, any ordering nonincreasing in \(a\) produces
a maximizing forest.

Consider the fractional **partition**, not cover, LP
\[
 \begin{array}{ll}
 \min&\displaystyle\sum_C x_C+\sum_e s_e\\
 \text{s.t.}&\displaystyle\sum_{C\ni e}x_C+s_e=a_e\quad(e\in{[k]\choose2}),\\
 &x_C,s_e\ge0,
 \end{array} \tag{7}
\]
where \(C\) runs over all simple cycles of length at least 3. Singleton
columns are the identity, so the LP is feasible and has an optimal basic
solution with at most \(m={k\choose2}\) positive variables. Its optimum is
at most \(T(a)\), for integer \(a\). Here is the proof, including the signed
dual issue.

The equality dual has variables \(y_e\in\mathbb R\), with \(y_e\le1\) and
\(\sum_{e\in C}y_e\le1\). For each integer \(j\ge1\), let \(Q_j\) have
edges \(e\) with \(a_e\ge j\) and \(y_e>0\). Apply Pyber's theorem to
each nontrivial component of \(Q_j\). Since the dual weights *on that
component* are positive, overlaps in its cover only increase the sum, and
every covering cycle or edge has dual sum at most 1. Thus
\[
 \sum_{e\in E(Q_j)}y_e\le r(Q_j)\le r(\{e:a_e\ge j\}).
\]
Consequently \(\sum_ea_ey_e\le\sum_jr(\{a_e\ge j\})=T(a)\). Strong
LP duality proves the claim. The terms with \(y_e\le0\) were discarded in
the upper bound; they were not assumed nonnegative.

We will need the following simultaneous rounding statement.

**Dependent-rounding lemma.** For any feasible solution of (7) with integer
right-hand side \(a\), its variables can be rounded individually to their
floors or ceilings so that, with \(D_e\) the rounded total demand at pair
\(e\),
\[
 |D_e-a_e|\le10(\sqrt{a_e\ell}+\ell)\quad\text{for every }e,\qquad
 \sum_C\widehat x_C+\sum_e\widehat s_e
       \le\left\lceil\sum_Cx_C+\sum_es_e\right\rceil. \tag{8}
\]
In particular, for an optimal solution the rounded objective is at most the
integer \(T(a)\). If \(a_e=0\), no positive variable, rounded or otherwise,
uses \(e\).

*Proof.* Keep the integer parts fixed. For two fractional parts \(f_i,f_j\),
let
\[
 \alpha=\min(1-f_i,f_j),\qquad \beta=\min(f_i,1-f_j).
\]
With probability \(\beta/(\alpha+\beta)\) replace the two fractions by
\((f_i+\alpha,f_j-\alpha)\); otherwise replace them by
\((f_i-\beta,f_j+\beta)\). At least one becomes integral. Continue until
at most one is fractional, then round that coordinate up with probability
its value. Every coordinate preserves its expectation. Until the final
rounding the sum is preserved, and afterwards it is a floor or ceiling of
the initial sum.

For any subset of coordinates, the product of their values is a
supermartingale: if both moved coordinates are in the subset, their product
loses the nonnegative conditional variance of the move; if fewer than two
are in it, its expectation is unchanged. The same holds for products of
complements. Expanding the moment-generating function for positive exponents
using the first product inequality, and for negative exponents using the
second, gives the usual independent-Bernoulli Chernoff bounds for the sum
of any specified subset of rounded fractional coordinates. Its mean in row
\(e\) is at most \(a_e\). In particular, using the Bernstein form with
parameter \(10\ell\), the probability that the first inequality in (8)
fails at a fixed row is at most \(2e^{-10\ell}\). There are fewer than
\(k^2/2\) rows, so all inequalities hold simultaneously with positive
probability. The sum bound holds for every outcome. ∎

## 2. Long rainbow cycles and simple-graph partition

We supply the long-cycle estimate, since Tomon's no-rainbow-cycle extremal
theorem alone bounds the number of leftover edges but not the number of
cycles removed.

Call a simple graph \(J\) on \(j\ge2\) vertices **log-maximal** if
\(d(J')/\log_2|V(J')|\le d(J)/\log_2 j\) for each subgraph \(J'\) with at
least two vertices. Put \(L=\log_2j\) and \(d=d(J)\). It follows that
\[
 e(J[U])\le\frac{d}{2L}|U|\log_2|U|\quad(U\ne\varnothing),
 \qquad \delta(J)\ge d/2. \tag{9}
\]
For the second assertion delete a vertex of degree below \(d/2\); the
average degree increases and the logarithmic denominator decreases. In the
application \(j\ge64\), so there is no one-vertex denominator issue.

**Robust connector.** Suppose \(j\ge64\), \(J\) is log-maximal and properly
edge-colored, and
\[
 d\ge 10^{12}L^2[\ln(2L)]^3. \tag{10}
\]
For a forbidden set \(V_0\) of vertices and \(C_0\) of colors with
\(|V_0|+|C_0|\le d/(512L)\), any two vertices outside \(V_0\) are joined
by a rainbow path avoiding \(V_0\) and \(C_0\), of length \(O(L\ln L)\).

*Proof.* Define
\[
 R=\left\lceil4096(L+3)\ln(2L)\right\rceil,\quad
 q=1-2^{-1/R},\quad
 D=\left\lceil2q^{-1}\ln(200R)\right\rceil.
\]
For \(L\ge6\), elementary estimates give
\[
 R\le8192L\ln(2L),\quad \frac1{3R}\le q\le\frac1R,\quad
 D\le3q^{-1}\ln(200R),\quad \ln(200R)\le10\ln(2L).
\]
Together with (10), they imply
\[
 \frac d{512L}+2R+1\le\frac d{64L},\quad
 \frac{qd}{D}\ge\frac1{16},\quad
 \frac{qd}{32L}\ge\ln(100R),\quad
 2e^{-qD}\le\frac1{100R}. \tag{11}
\]
For example, the bound on \(\ln(200R)\) follows because
\((2L)^{10}/[1638400L\ln(2L)]\) exceeds 1 at \(L=6\) and increases
thereafter. The second inequality in (11) follows from
\(qd/D\ge d/[27R^2\ln(200R)]\ge10^{12}/(270\cdot8192^2)>1/16\).
For the next inequality, \(qd/(32L)\ge10^{12}[\ln(2L)]^2/(96\cdot8192)\)
is at least \(10\ln(2L)\). The first follows from the bound on \(R\),
and the last directly from the definition of \(D\). The displayed bounds
on \(R,q,D\) hold for every real \(L\ge6\), not only sampled values.

Fix a starting vertex outside \(V_0\). In each of \(R\) rounds sample every
color independently with probability \(q\), independently of earlier
rounds. Maintain a set \(B\) of reached vertices, each with a rainbow
witness path of length at most the number of elapsed rounds, avoiding
\(V_0,C_0\). Initially \(B\) is the singleton start vertex. For a crossing
edge \(xy\), \(x\in B\), \(y\notin B\), call it permissible if \(y\)
avoids \(V_0\) and the vertices of the witness at \(x\), and its color
avoids \(C_0\) and that witness's colors. A simple graph and proper
coloring ensure that at most \(|V_0|+|C_0|+2R+1\le d/(64L)\) crossing
edges are forbidden at each \(x\). If a permissible edge's color is sampled
in the new round, it extends the corresponding witness.

Suppose \(b=|B|\le j/2\), and set
\[
 \xi=\log_2(j/b),\quad \upsilon=\log_2(2b)+2,\quad
 z=\max(\xi,\upsilon),\quad \theta=\xi/z,\quad g=b\theta/256.
\]
Then \(\xi\ge1\), \(\xi+\upsilon=L+3\), and \(z\ge(L+3)/2\). Let
\(S\subseteq V(J)\setminus B\) be the vertices with at least \(D\)
permissible incident edges from \(B\).

If \(|S|\ge2g\), the colors of these incident edges are distinct at each
vertex of \(S\). Each vertex is missed with probability at most \(e^{-qD}\).
Markov's inequality applied to the number missed shows that at least \(g\)
new vertices are reached except with probability at most
\(2e^{-qD}\le1/(100R)\). No independence between different vertices of
\(S\) is asserted.

Otherwise put \(s=|S|<2g=b\theta/128\) and
\(T=V(J)\setminus(B\cup S)\). The edge sets of \(J[B\cup S]\),
\(J[V(J)\setminus B]\), and \(J[B,T]\) cover all of \(E(J)\), possibly
with overlap. Thus (9), using \(s<b\), gives
\[
 \begin{aligned}
 e_J(B,T)&\ge\frac d{2L}
  [jL-(j-b)\log_2(j-b)-(b+s)\log_2(b+s)]\\
 &\ge\frac d{2L}[b\xi-s\upsilon].
 \end{aligned} \tag{12}
\]
For the last step use
\((b+s)\log_2(b+s)-b\log_2b\le s[\log_2(2b)+2]\).
Because \(s\upsilon<b\xi/128\) and \(\xi\ge1\), deleting the forbidden
edges leaves at least \(db\xi/(4L)\) permissible \(B\)-to-\(T\) edges.
Each color contributes at most \(b\) of them. If \(X\) is the number whose
colors are sampled, the weighted independent-Bernoulli Chernoff inequality
gives
\[
 \Pr(X<\tfrac12\mathbb EX)\le\exp[-qd\xi/(32L)]\le1/(100R).
\]
Each vertex of \(T\) has fewer than \(D\) permissible incident edges, so on
success at least
\[
 \frac{qdb\xi}{8LD}\ge\frac{b\xi}{256z}=g
\]
new vertices are reached, using (11) and \(z\ge L/2\).

Thus, conditional on all earlier rounds, until \(|B|>j/2\) a round increases
\(b\) by a factor at least \(1+\theta/256\), except with probability
\(1/(100R)\). These growth rates suffice in \(R\) rounds: while
\(b\le\sqrt j\), \(\theta\ge1/2\), so at most \(512L+1\) successes reach
\(\sqrt j\). Afterwards, until \(b>j/2\), \(\theta\ge\xi/(L+3)\), and
\(\xi\) decreases by a factor at most \(1-1/[512(L+3)]\) per success.
A further \(512(L+3)\ln L+1\) successes force \(\xi<1\), contradicting
\(b\le j/2\). This total is less than \(R\). A union bound over rounds
therefore gives probability at least \(0.99\) of reaching more than half the
vertices.

The union of the \(R\) rounds is a product random half-sample of the colors.
Randomly split all colors into complementary half-samples. Each endpoint
reaches more than half the vertices by a witness in its own half with
probability at least \(0.99\), so both do so with positive probability.
Their reached sets intersect. Truncate the two witness paths at their first
intersection and concatenate them: the result is simple and rainbow because
the two color sets are disjoint. It avoids the forbidden sets and has length
at most \(2R\). ∎

**Long-cycle consequence.** There is an absolute \(C_0\) such that a
properly colored simple graph \(G\) on \(k\ge2\) vertices and average degree
\(d(G)\ge C_0\Psi(k)\) has a rainbow cycle of length at least
\(d(G)/(1024\Lambda(k))\).

*Proof.* Choose an induced \(J\subseteq G\) maximizing
\(d(J)/\log_2|V(J)|\), among induced subgraphs of size at least 2. It is
log-maximal. If \(j=|V(J)|\) and \(L=\log_2j\), then
\(d(J)/L\ge d(G)/\log_2k\ge d(G)/\Lambda(k)\). Taking \(C_0=10^{12}\),
we have (10) for \(J\), and necessarily \(j\ge64\).

Using \(\delta(J)\ge d(J)/2\), greedily grow a rainbow path of length
\(s=\lfloor d(J)/(1024L)\rfloor\): at each extension, at most \(s\) already
used vertices and \(s\) already used colors forbid incident edges. Here
\(s\ge2\). Forbid the path's internal vertices and its \(s\) colors; their
combined number is at most \(d(J)/(512L)\). The connector joins the two
endpoints avoiding these objects. Its union with the path is a simple
rainbow cycle of length at least
\(d(J)/(1024L)\ge d(G)/(1024\Lambda(k))\). ∎

To prove the simple-graph assertion in item 1, greedily remove a long
rainbow cycle while the current graph has average degree at least
\(C_0\Psi(k)\). In a phase with the current number of edges between
\(M/2\) and \(M\), each removed cycle has at least
\(M/(1024k\Lambda)\) edges, so the phase uses \(O(k\Lambda)\) cycles.
There are \(O(\Lambda)\) phases because a simple graph has at most
\(k^2/2\) edges. The final graph has \(O(k\Psi)\) edges, paid for as
singletons. Since \(\Psi\ge\Lambda^2\), the total \(\rho\)-cost is at most
\(Ak\Psi\) for an absolute \(A\).

## 3. Layering and high-support arboricity

Enumerate the copies of each pair independently and, for each \(i\ge1\),
form a simple layer from the \(i\)-th copy of every pair of multiplicity at
least \(i\). The layers inherit proper colorings. If their support ranks
are \(r_i\), then \(\sum_i r_i=T(H)\) by (6). Apply the simple-graph
estimate component by component. A nontrivial connected component of rank
\(r\) has \(r+1\le2r\) vertices, and \(\Psi\) is nondecreasing. Hence its
cost is at most \(2A\Psi(k)r\). Summing proves (1). Isolated vertices
contribute nothing.

For (4), partition the graph of pairs \(w_e>R\) into \(a\) forests. Pair
parallel copies at each such pair into rainbow digons, leaving at most one
copy there. The number of digons is at most
\(\frac12\sum_{e:w_e>R}w_e\le aT(H)/2\). Every remaining pair has
multiplicity at most \(R\). Put its remaining copies in \(R\) simple
properly colored layers and use the simple estimate on each. This proves (4).
The high-support forests are used only to charge the digons; they need not
be connected or span all vertices.

## 4. Iterative rounding when color classes are small

We now prove (2). Fix \(p\ge1\) bounding the number of edges in any color
class of the original \(H\); this remains a bound after deletions. At a
stage let \(w_e\) be the current multiplicities, and define
\[
 \eta(w)=\left\lceil10\sqrt{(w+100\ell)\ell}\right\rceil+10\ell,\quad
 r(w)=\min\{w,p+\eta(w)\},\quad v(w)=w-r(w). \tag{13}
\]
All are integer-valued on integer \(w\). The increment of \(\eta\) is 0 or
1: the derivative of the unrounded square-root term is at most \(1/2\).
Therefore both \(r(w)\) and \(v(w)\) are nondecreasing in \(w\). A single
Kruskal ordering maximizes all three weight vectors, so
\[
 T(w)=T(r)+T(v). \tag{14}
\]
Also \(\eta(w)\le10\sqrt{w\ell}+120\ell\).

Apply (7) and (8) to \(v_e=v(w_e)\). Its rounded objective is at most
\(T(v)\), and \(|D_e-v_e|\le\eta(w_e)\). If \(v_e>0\), then
\(w_e-v_e=p+\eta(w_e)\), so \(D_e\le w_e-p\). Execute the rounded cycle
instances one by one, leaving singleton demands until afterwards. For each
edge of the current support cycle, its unused copies supply at least \(p\)
distinct colors. Every color appears in at most \(p\) of these lists. For
any set of \(t\) lists, the number of color incidences is at least \(pt\)
and each color is counted at most \(p\) times; hence their union has at least
\(t\) colors. Hall's theorem selects a different color for every edge, so
the cycle is rainbow. Pairs with \(v_e=0\) cannot occur in any scheduled
instance. After all cycles, select the demanded singleton copies. The stage
cost is at most twice its rounded objective, hence at most \(2T(v)\).

Let \(h_e=w_e-D_e\) be the remaining multiplicities. Then
\(h_e\le r(w_e)+\eta(w_e)\), and Cauchy–Schwarz on any forest yields
\[
 \begin{aligned}
 T(h)&\le k(p+240\ell)+20\sqrt{k\ell T(w)},\\
 T(\eta(w))&\le10\sqrt{k\ell T(w)}+120k\ell.
 \end{aligned} \tag{15}
\]
Also \(T(h)\le T(r)+T(\eta(w))\), so by (14) the stage cost is at most
\[
 2[T(w)-T(h)]+2T(\eta(w)). \tag{16}
\]
Set \(B=10000k(p+\ell)\). Whenever \(T(w)>B\), (15) gives
\(T(h)\le T(w)/2\). Repeat while above \(B\). The telescoping parts of
(16) total at most \(2T(H)\), and the square-root errors form a geometric
series. Since each active stage has \(T(w)\ge k\ell\), the \(k\ell\)
errors are absorbed into those square-root errors. The terminal multigraph
has forest weight at most \(B\), and (1) handles it at cost at most
\(P(k)B\). This proves (2). Applying
\(C\sqrt{k\ell T}\le\varepsilon T+C_\varepsilon k\ell\) proves (3).

## 5. A simultaneous rainbow-assignment lemma

The following realization lemma is useful even when color classes are
large. It treats *all* cycle instances simultaneously, rather than choosing
colors greedily on one cycle while ignoring the later ones.

**Permutation-LLL lemma.** Let there be finitely many labeled cycle
instances, each consisting of distinct pairs. For each active pair \(e\),
let \(S_e\) be a set of \(w_e\) available colors, with at most \(w_e\)
instances requiring \(e\). Assume \(w_e\ge W\) for all active pairs and
every color belongs to the pools of at most \(r\ge1\) pairs of each instance.
If \(W\ge64r\), the instances can simultaneously be assigned one color
from each required pair so that each instance is rainbow and no color-copy
at a pair is used twice.

*Proof.* For each pair \(e\), independently choose a uniformly random
injection of its labeled instance slots into \(S_e\), by extending the slots
to a uniform permutation of \(w_e\) positions. A bad event says that two
distinct pairs \(e,f\) in the same instance both receive the same color
\(c\). Its probability is \(1/(w_ew_f)\).

Use the lopsided local lemma for independent random permutations, whose
canonical events are adjacent when they overlap in a domain **or range**
position of any permutation; the relation includes the event itself. Fix
one coordinate \((e,\text{slot},c)\) of a bad event. Among bad events
sharing its range position \((e,c)\), there are at most \(w_e\) slots,
each has at most \(r-1\) possible other pairs for \(c\), and each event
has probability at most \(1/(w_eW)\). Their probability sum is at most
\(r/W\). Among bad events sharing its domain position \((e,\text{slot})\),
there are \(w_e\) possible colors and at most \(r-1\) other pairs for each;
their probability sum is again at most \(r/W\). Counting both coordinates
of the original event gives
\[
 \sum_{A'\sim A}\Pr(A')\le4r/W\le1/16. \tag{17}
\]
Set the local-lemma parameter \(\mu(A)=2\Pr(A)\). Since
\(\prod_{A'\sim A}(1+\mu(A'))\le e^{1/8}<2\), the permutation-LLL
criterion \(\mu(A)\ge\Pr(A)\prod_{A'\sim A}(1+\mu(A'))\) holds. Thus all
bad events can be avoided. This counts *all* domain and range overlaps,
including identical assignments, not just incompatible assignments. ∎

## 6. Proof of the bipartite bound

At each \(b\in B\), uniformly and independently choose a maximum pairing
of its neighbors: for odd degree add one dummy vertex, use a uniform perfect
matching, and delete the dummy edge. Each pair of \(A\)-vertices becomes an
auxiliary edge of color \(b\), producing a proper multigraph \(H\). Let
\(u\) be the number of odd-degree vertices of \(B\). A rainbow auxiliary
cycle, including a digon, lifts to a simple cycle of \(G\); an auxiliary
singleton costs two original singleton edges, and the \(u\) unpaired edges
are singletons. Thus \(\tau(G)\le u+\rho(H)\). The preceding research note
also proves the exact identity after minimizing over pairings, but the upper
bound suffices here.

Let \(\mu_e=\mathbb E w_e\), before any pairings are sampled. If \(d_b\) is
even, the probability of a specified pair of neighbors is \(1/(d_b-1)\);
if \(d_b\) is odd and at least 3, it is \(1/d_b\). For any forest \(F\),
when \(d_b\ge2\), its restriction to the \(d_b\) neighbors has at most
\(d_b-1\) edges. Therefore each \(b\) contributes at most 1 to \(\sum_{e\in F}\mu_e\), and
\[
 T(\mu)\le n. \tag{18}
\]
Vertices of degree 0 or 1 contribute zero.

We next bound how many edges of a **fixed** support cycle a random color can
hit. If \(M\) is a uniform perfect matching on \(D\) even vertices and
\(F\) is any graph with at most \(D-1\) edges, then for \(1\le j\le D/2\)
\[
 \mathbb E{\lvert M\cap F\rvert\choose j}
 \le\frac{{D-1\choose j}}{\prod_{i=0}^{j-1}(D-1-2i)}
 \le\frac{2^{j-1}}{j!}. \tag{19}
\]
The first inequality counts prescribed disjoint edges. Multiplying the
middle expression by \(j!\), its factors are
\((D-1-i)/(D-1-2i)\), which decrease in \(D\ge2j\); at \(D=2j\) their
product is \(2^{j-1}\). Consequently
\[
 \mathbb E2^{|M\cap F|}\le Q:=\frac{1+e^2}{2}. \tag{20}
\]
The empty matching obeys this bound too.

Fix a simple support cycle \(C\), a color \(b\), and a pair \(e\) which
can occur in its random matching. Conditional on \(e\in M_b\), the
remaining matching is uniform on the remaining even vertex set, with the
dummy still present if needed. The restriction of \(C\) to those vertices
becomes a forest after deleting at most one edge. Including the conditioned
edge and this possible deleted edge gives
\[
 \mathbb E\!\left[2^{|M_b\cap C|}\mid e\in M_b\right]\le4Q. \tag{21}
\]
This remains true when \(e\notin C\), when \(C\) is not wholly contained in
the neighborhood, and for odd degrees and the empty remainder.

Now fix \(P=P(k)\) from (1) and \(\delta=1/P\). Define, **before choosing
any matchings**,
\[
 r=\left\lceil\log_2\frac{64Qk^2}{\delta}\right\rceil,\quad
 W=64r,\quad q_*=4Qk^2 2^{-r}\le\delta/16,\quad
 \sigma_e=\sqrt{\mu_e\ell}+\ell,
\]
and the integer target
\[
 v_e=\left\lfloor\max\{0,(1-\delta)\mu_e-40\sigma_e-W\}\right\rfloor. \tag{22}
\]
Since \(v\le\mu\), (18) gives \(T(v)\le n\). Solve (7) for \(v\) and
choose an optimal basic solution; fix one outcome of (8). Let \(D_e\) be
its total rounded demand, including singleton demands. Then
\[
 |D_e-v_e|\le10\sigma_e,\qquad
 \#\{\text{scheduled cycles}\}+\#\{\text{scheduled singletons}\}
     \le T(v)\le n. \tag{23}
\]
All distinct support cycle types of the basic solution form a deterministic
list \(\mathcal C\) of at most \({k\choose2}\le k^2\) cycles. Crucially,
this list and the rounded schedule are fixed *before* sampling the pairings;
there may be many labeled copies of one type.

Call a color \(b\) **bad** if its matching contains more than \(r\) pairs
of any \(C\in\mathcal C\); all its copies are bad. By (21), Markov and a
union bound over the fixed list,
\[
 \Pr(b\text{ bad}\mid e\in M_b)\le q_*
 \quad\text{whenever }\Pr(e\in M_b)>0. \tag{24}
\]
Let \(B_e\) be the number of bad copies of pair \(e\). The summands of
\(B_e\), indexed by \(b\), are independent Bernoulli variables and have
expectation at most \(q_*\mu_e\) in total. Standard Chernoff bounds and a
union bound over pairs give a positive-probability choice of pairings with
simultaneously
\[
 |w_e-\mu_e|\le10\sigma_e,\qquad B_e\le2q_*\mu_e+20\ell\quad\text{for all }e.
 \tag{25}
\]
For the second inequality one can use
\(\mathbb E2^{B_e}\le e^{q_*\mu_e}\) and Markov's inequality, obtaining
failure probability at most \(e^{-20(\ln2)\ell}\) for each pair. The first
has failure probability at most \(2e^{-10\ell}\). Their sum over fewer
than \(k^2/2\) pairs is less than 1; no independence across different
pairs is needed. Fix such a choice.

If \(v_e>0\), then (22), (23), and (25) imply that the number of good copies
left after all its planned demands is at least
\[
 \begin{aligned}
 w_e-B_e-D_e
 &\ge(\delta-2q_*)\mu_e+20\sigma_e-20\ell+W\ge W. 
 \end{aligned} \tag{26}
\]
If \(v_e=0\), no scheduled variable uses \(e\). For each active pair, use
its good copies as the pool in the permutation-LLL lemma. Every good color
occurs on at most \(r\) pairs of each scheduled cycle type by definition,
each pool has at least \(W=64r\) colors, and its cycle-slot count is at most
\(D_e\le w_e-B_e-W\). The lemma simultaneously realizes all scheduled
cycles as edge-disjoint rainbow cycles. Afterwards allocate the scheduled
singleton demands from the remaining good copies. Their total cost is at
most \(2T(v)\le2n\). Bad copies were **not** discarded as singletons: they
are retained in the residual multigraph along with the unused good copies.

Let \(h_e=w_e-D_e\) be all residual multiplicities. From (22), even when
\(v_e=0\), \(v_e\ge(1-\delta)\mu_e-40\sigma_e-W-1\). Therefore (23), (25),
(18), and Cauchy–Schwarz give
\[
 \begin{aligned}
 h_e&\le\delta\mu_e+60\sigma_e+W+1,\\
 T(h)&\le\delta n+60\sqrt{k n\ell}+k(60\ell+W+1).
 \end{aligned} \tag{27}
\]
Apply (1) to the residual. With \(u\le n\), the total lifted cost is at
most
\[
 \begin{aligned}
 n+2n+P T(h)
 &\le4n+60P\sqrt{k n\ell}+Pk(60\ell+W+1)\\
 &\le5n+CkP^2\ell. \tag{28}
 \end{aligned}
\]
Here \(P\delta=1\), Young's inequality absorbs the square-root term, and
\(W=O(\ell+\ln P)=O(P\ell)\). Since
\(P=O(\Lambda^2[\ln(2\Lambda)]^3)\) and \(\ell=O(\Lambda)\), (28) is (5).
This proves the all-bipartite estimate.

## 7. Exact examples and barriers to tempting shortcuts

### 7.1 Forests and dense support: why neither term nor digons can be ignored

If the simple support of \(H\) is a forest, its only cycles are parallel
digons. Thus exactly
\[
 \rho(H)=\sum_e\left(\left\lfloor\frac{w_e}{2}\right\rfloor
                         +2(w_e\bmod2)\right),\qquad T(H)=\sum_e w_e.
 \tag{29}
\]
In particular \(H=MP_k\) with \(M\) even has
\(\rho=(k-1)M/2=T/2\). Thus the \(T\) term is necessary, and large
multigraph average degree alone does not force long simple rainbow cycles.

Conversely, digons alone can be a factor \(k/2\) too expensive even when
\(T\) is small relative to the total edge count. For odd \(k=2s+1\), give
\(2M\) copies of every edge of \(K_k\) globally unique colors. Each of the
\(2M\) simple layers has a Hamilton-cycle decomposition into \(s\)
cycles, so \(\rho\le M(k-1)\). There are \(Mk(k-1)\) copies and each
rainbow cycle has at most \(k\) edges, giving the matching lower bound
\[
 \rho=M(k-1)=T/2,\qquad T=2M(k-1).
\]
Using only digons costs \(M{k\choose2}\). For completeness, the
Hamilton decomposition is Walecki's: on \(\{\infty\}\cup\mathbb Z_{2s}\),
for \(i=0,\ldots,s-1\), use
\[
 \infty,i,i-1,i+1,i-2,i+2,\ldots,i-(s-1),i+(s-1),i-s,\infty.
\]
More precisely, after \(\infty,i\) append \(i-j,i+j\) for \(j=1,\ldots,s-1\),
then append \(i-s,\infty\); this also covers \(s=1\). At \(\infty\) the
incident pairs cover all finite vertices. The finite
edges in the \(i\)-th cycle have endpoint sums \(2i\) or \(2i-1\) modulo
\(2s\), and give every pair with those sums exactly once. As \(i\) varies,
all sums occur.

### 7.2 One and two copies of the hypercube

Let \(k=2^d\) and color each edge of \(Q_d\) by its coordinate. Every
closed walk flips each coordinate an even number of times, so there is no
rainbow cycle. The graph has \(kd/2\) edges and a spanning tree, hence
\[
 \rho(Q_d)=kd,\qquad T(Q_d)=k-1. \tag{30}
\]
This forces an additive \(\Omega(k\log k)\) term in any estimate uniform
over fixed pairings/colorings.

The same support also shows why separately processing simple layers can
lose a logarithmic factor even at multiplicity two. For \(d\ge2\), give
each coordinate-\(i\) edge two copies with colors \((i,0)\) and \((i,1)\).
On the base vertex \(0\), flip coordinates in order
\(1,2,\ldots,d,1,2,\ldots,d\), using label 0 in the first half and label 1
in the second. This is a simple rainbow \(2d\)-cycle. Translate this labeled
cycle by each even-parity element of \(\mathbb F_2^d\). For a fixed
coordinate and label, its one base edge has an even endpoint; even
translations carry that endpoint through all even vertices, and hence use
each copy of that coordinate and label exactly once. The \(k/2\) translated
cycles partition all \(kd\) copies. No rainbow cycle can use more than the
\(2d\) colors, so
\[
 \rho(2Q_d)=k/2,\qquad T(2Q_d)=2(k-1). \tag{31}
\]
Yet each individual \(Q_d\) layer costs \(kd\). Moreover, the usual
8-vertex Gray-code Hamilton cycle of \(Q_3\) has eight support edges but
only six available colors in \(2Q_3\); it cannot itself be made rainbow.
Thus neither arbitrary layerwise partition nor realization of every fixed
support cycle works, even though another excellent partition exists.

### 7.3 A prescribed optimal LP can have large coordinate discrepancy

Let \(t=2^r\ge4\), \(H_t\) be a Sylvester Hadamard matrix, and
\(A=(J+H_t)/2\). Make a chain of \(t\) diamonds between spine vertices
\(v_0,\ldots,v_t\): at stage \(i\) there is a direct edge and a two-edge
detour, and add the shortcut \(v_0v_t\). For each column \(j\) of \(A\),
make a simple cycle that uses the direct edge at stage \(i\) iff
\(A_{ij}=1\), otherwise the detour, and also uses the shortcut. Give each
of these \(t\) cycles fractional weight \(1/2\).

All pair demands are integers: the first row of \(A\) has \(t\) ones and
each other row has \(t/2\); the complementary counts and the shortcut
count are also even. This prescribed fractional solution is actually
**optimal** for (7): its objective is \(t/2\), and the shortcut demand is
\(t/2\), so the singleton/cycle columns covering that row already force
objective at least \(t/2\).

For any coordinate rounding of the \(t\) half-variables, put
\(z_j\in\{-1,1\}\) for twice the rounding error. The direct-edge errors are
\((Az)_i/2\). If \(s=\sum_jz_j\), then \(H_t^T\mathbf1=t e_1\) and
\[
 \|Az\|_2^2=\frac t4\bigl(t-1+(s+z_1)^2\bigr),\qquad
 \max_i\left|\frac{(Az)_i}{2}\right|\ge\frac{\sqrt{t-1}}4. \tag{32}
\]
The support has \(2t+1\) vertices and arboricity at most two: put all
direct edges and one detour edge in one forest, and the other detour edges
and shortcut in the other. Thus (32) refutes a general
\(\operatorname{polylog}(k)\) per-row coordinate-rounding guarantee for a
*prescribed optimal LP solution*. It does not refute the desired \(\rho\)
bound or rule out selecting a different solution; in fact (4) applies to
this support.

### 7.4 Why rescaling a multigraph answer does not prove the graph conjecture

For \(L\ge2\), let a simple theta graph have three internally disjoint
\(u\)-\(v\) paths, each of length \(L\). Any two of its three cycles share
a whole path, so at most one can be used in a partition. Therefore its
ordinary cycle-and-edge partition number is exactly \(L+1\).

Replace every edge by \(2q\) copies with globally unique colors. For each
of the three choices of two paths, take \(q\) cycles, using disjoint blocks
of copies on the two occurrences of every path. These \(3q\) cycles
partition all copies. Every auxiliary cycle has length at most \(2L\),
including digons, and there are \(6qL\) copies, so \(\rho=3q\) exactly.
Thus \(\rho/(2q)=3/2\) while the single-copy partition number is \(L+1\).
Averaging or dividing a multigraph partition cannot by itself convert a
fractional/replicated answer into an ordinary edge partition.

## 8. Scope for Erdős 184 and verification

Equation (5) proves the \(O(n+k\operatorname{polylog}k)\) bipartite estimate
asked for as a consequence in the previous note, and in particular gives
linear decomposability when the other side is at least
\(k\Lambda^5(\ln(2\Lambda))^6\). It relies on the freedom to choose random
pairings. It is not a proof of the stronger fixed-coloring conjecture: the
\(MP_k\) example in `BipartitePairingResearch.md` has a bad fixed pairing
with cost \(\Theta(kn)\), even though the underlying bipartite graph has a
much cheaper pairing and decomposition. Here \(T(MP_k)=\Theta(kn)\), so
the example does not contradict the fixed-coloring conjecture.

Nor does (5), or even the still-unproved uniform estimate, directly prove
the full graph conjecture. For balanced bipartite graphs (5) retains a
polylogarithmic loss. Subdividing every edge of an \(N\)-vertex graph
produces bipartition sizes \(N\) and \(|E(G)|\). At a subdivision vertex,
a cycle uses both incident edges, or both are singleton edges; contracting
therefore gives a decomposition of \(G\) with no more pieces. But the
resulting \(O(|E(G)|+N\operatorname{polylog}N)\) bound is not \(O(N)\)
for dense \(G\). With globally unique colors on a simple graph, the proposed
uniform estimate itself gives only \(O(k\operatorname{polylog}k)\), because
\(T\le k-1\). The theta example rules out the most naive
replication-and-division repair. No reduction to the full Lean specification
is claimed.

Run the companion finite checks with

```text
python3 /workspace/leanproject/Submission/RainbowRounding184Verify.py
```

The script imports some existing graph-enumeration and Walecki helpers from
`BipartitePairingVerify.py` and `Original184Verify.py`. It verifies the
doubled-hypercube partitions through dimension 10, exact
forest costs in 340 small cases, Walecki/digon examples, all sign roundings
of the Hadamard construction for \(t=4,8,16\), and 980 exact dependent
rounding distributions. They check 46,875 comonotone forest identities,
6,000 log-maximal boundary instances, and the displayed connector parameter
inequalities on 5,848 numerical inputs. They enumerate 15,366 conditioned
matching moments (largest observed \(74/15\)), check 1,200 expected-forest
instances, and check 500 dependency neighborhoods in a permutation-LLL
instance with 48,384 atomic bad events. They execute bounded-color Hall
stages and a nonvacuous fixed-LP/random
pairing/assignment pipeline on 120,000 colors. Finally they test the theta
replication family. These are finite sanity checks, not proofs of the
asymptotic theorems or of either external input.

`Submission/Spec.lean` is unchanged. Its SHA-256 before and after this work is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
