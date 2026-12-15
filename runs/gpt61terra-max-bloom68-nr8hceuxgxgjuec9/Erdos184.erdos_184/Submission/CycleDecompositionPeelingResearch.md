# Cycle/edge decomposition: independent attack

## Status and notation

Let \(\tau(G)\) be the least number of edge-disjoint simple cycles and singleton edges whose edge sets partition \(E(G)\). The Lean specification asks whether \(\tau(G)\le C|V(G)|\) for a universal constant \(C\). It is equivalent to the stated big-O version after changing finitely many values of the bounding function. No general proof or unbounded counterexample is obtained here. The statements below are proofs, reductions, or explicit counterexamples to possible intermediate lemmas, not a claimed resolution of the conjecture.

CFS14 proves, among other things, that \(O(n)\) cycles leave at most \(n^{1.9}\) edges, and that a graph with circumference at most \(t\) admits an edge partition into pieces of order at most \(t+2\) and total order at most \(3n\). Its subsequent iteration decreases average degree by a fixed power but costs \(O(n)\) per iteration.

A useful standard reduction is that the conjecture is equivalent to decomposing every Eulerian \(n\)-vertex graph into \(O(n)\) cycles. Indeed, greedily remove cycles from an arbitrary graph until a forest remains; the removed edges form an Eulerian graph and, for \(n>0\), the forest contributes at most \(n-1\) singleton edges. Conversely, in any cycles-and-singletons decomposition of an Eulerian graph, the singleton-edge subgraph also has even degrees and can itself be partitioned into cycles, without increasing the number of pieces.

A warning about “dense graphs”: for any fixed \(0<\alpha<1/2\), a uniform \(O(n)\) theorem for **all** graphs with at least \(\alpha n^2\) edges would already imply the full conjecture. Given an arbitrary \(m\)-vertex graph \(H\), adjoin a disjoint clique of order \(qm\), with fixed \(q\) large enough that \(q^2/[2(q+1)^2]>\alpha\). The resulting graph is \(\alpha\)-dense for large \(m\), has \((q+1)m\) vertices, and its decomposition restricts to one of \(H\). Isolates or low-degree vertices in \(H\) therefore cannot be ignored. CFS14's applicable general theorem assumes linear **minimum** degree, not just positive global edge density.

## 1. Fixed-fraction clearing: an exact target

The following assertion is equivalent to the conjecture, with different absolute constants:

> There are constants \(C,B<\infty\) and \(\rho<1\) such that every \(n\)-vertex graph has at most \(Cn\) edge-disjoint cycles whose removal leaves a graph \(R\) with at most \(\rho n\) vertices of degree greater than \(B\).

For the forward implication, choose the cycles from a \(Cn\)-piece decomposition. There are at most \(Cn\) singleton edges left, and at most \(2Cn/(B+1)\) vertices have residual degree greater than an integer \(B\). Choose \(B\) large compared with \(C\).

Conversely, remove those cycles, put \(W=\{v:d_R(v)>B\}\), and make every residual edge incident to \(V\setminus W\) a singleton. There are at most \(B|V\setminus W|\) such edges. Recurse on the remaining graph on \(W\). The vertex counts form a geometric sequence with ratio at most \(\rho\); the vertices charged for singletons are disjoint across stages. The total cost is at most
\[
  \left(B+\frac{C}{1-\rho}\right)n.
\]
Thus a uniform bounded-degree conclusion on a fixed fraction of the vertices would suffice; a subquadratic residual edge count does not provide it. For example, let \(R\) be the circulant graph of even degree \(2\lfloor n^{0.9}/2\rfloor\). It has at most \(n^{1.9}/2\) edges but every vertex has degree tending to infinity. The empty cycle family already meets the CFS14 edge-count guarantee on this input, so that guarantee by itself cannot establish the strengthened conclusion. This does **not** rule out finding a better packing.

A related direct peeling lemma is useful. Suppose every nonempty residual graph \(H\) in a hereditary class contains nonempty \(S\) with
\[
 |\delta_H(S)|\le b|S|,\qquad \tau(H[S])\le a|S|
\]
for fixed \(a,b\). Decompose \(H[S]\), make the boundary edges singletons, delete \(S\), and iterate. The cost is at most \((a+b)n\), since the peeled vertex sets are disjoint. CFS14's linear-minimum-degree theorem is one sufficient way to prove the second inequality, if the required minimum degree holds in the **actual** graph \(H[S]\).

Alternatively, if \(|N_H(S)|\le q|S|\) and the actual induced graph \(H[S\cup N_H(S)]\) has a decomposition costing \(a|S|\), then decomposing that whole induced graph clears \(S\) for cost \(a|S|\). The supports of these pieces have total size at most \((q+1)n\). This version deletes edges between boundary vertices, so the next residual need not be an induced subgraph: any class assumption must be stable under the resulting edge deletions. The unknown part is finding such locally tractable pieces with uniform constants.

## 2. Why elementary separator accounting loses a logarithm

A small *vertex* boundary does not imply a linear-size *edge* boundary. In \(K_{s,2s}\), taking the side of size \(s\) gives \(|N(S)|=2|S|\) but \(|\delta(S)|=2s^2\). For even \(s\), this boundary itself has a decomposition into \(s\) cycles: split the larger side into two blocks of size \(s\), and decompose each \(K_{s,s}\) into \(s/2\) Hamilton cycles. Thus treating all boundary edges as singletons is the failure, not an actual lower bound.

A recursive sparse-cut example shows why charging each balanced cut's edges as singletons can give \(\Theta(n\log n)\) even when \(n-1\) pieces suffice. Let \(n=2^d\), \(V=\mathbb Z_n\), and include the edges \(\{x,x+2^j\}\) for \(0\le j<d\). Recursively split a residue class modulo \(2^j\) into its two residue classes modulo \(2^{j+1}\). For \(j<d-1\) there are exactly \(n\) crossing edges at level \(j\); at the final level there are \(n/2\). Each cut has only twice as many edges as vertices on its smaller side. Nevertheless singleton charging costs \(n(d-1)+n/2\). On the other hand, for each \(j<d-1\) the offset-\(2^j\) edges form \(2^j\) cycles, and offset \(n/2\) is a matching. The total is
\[
 \sum_{j=0}^{d-2}2^j+n/2=n-1.
\]
Thus edges at one separator scale need to be collected into long cycles, or the recursion must charge only genuinely removed vertices rather than both children at every level.

For cut vertices there is an exact positive result. Let \(\mathcal B\) be the ordinary blocks, including bridge blocks. Every simple cycle lies in one block and every edge in exactly one block, so
\[
 \tau(G)=\sum_{B\in\mathcal B}\tau(B),\qquad
 \sum_{B\in\mathcal B}(|V(B)|-1)=n-\operatorname{comp}(G).
\]
Hence their total vertex order is at most \(2n\), and any unbounded-ratio counterexample would already contain a 2-connected block with unbounded ratio. Cycles can cross a 2-vertex separator, so the same exact additivity is unavailable there.

## 3. A dense-piece/sparse-remainder structural lemma is false

The following tempting strengthening is false for *every* choice of fixed \(\alpha,A,p,K>0\): partition a graph into \(\alpha\)-dense pieces \(F_i\), with \(e(F_i)\ge\alpha|V(F_i)|^2\) and \(\sum_i|V(F_i)|\le Kn\), and a remainder \(R\) satisfying
\[
 e_R(U)\le A\,|U|^2/\log^p(e|U|)\qquad\text{for every }U.
\]
The counterexample is easy to decompose into fewer than \(n/2\) cycles; the false claim is only the proposed accounting structure.

Let \(k\) tend to infinity through odd primes, set \(r=k-1\), and take the Hamming graph \(H=K_k^{\square r}\), on \(n=k^r\) vertices. Two vertices are adjacent when they differ in exactly one coordinate. Each coordinate line is a \(K_k\); every edge lies in exactly one such line. Thus
\[
 e(H)=\tfrac12 n r(k-1).
\]

For every nonempty \(U\subseteq V(H)\),
\[
 e_H(U)\le \tfrac12(k-1)|U|\log_k|U|. \tag{1}
\]
Proof: let \(X\) be uniform on \(U\). A fiber in coordinate \(i\) has size \(s\le k\) and contributes \(\binom{s}{2}\) edges. Concavity of the logarithm gives \(s-1\le(k-1)\log_k s\). Hence the average degree from coordinate \(i\) is at most \((k-1)H_k(X_i\mid X_{-i})\). Sum over \(i\), using
\(\sum_iH_k(X_i\mid X_{-i})\le H_k(X)=\log_k|U|\), which follows from the chain rule and monotonicity under conditioning. This proves (1).

If a subgraph on \(t\) vertices is \(\alpha\)-dense, (1) gives
\(\alpha t\le(k-1)\log_k t/2\). Consequently \(t\le C_\alpha k\) for a constant independent of \(k,r\): put \(x=t/k\) and use \(x\le(1+\log_2 x)/(2\alpha)\) when \(x\ge1\). A dense piece therefore has at most \((C_\alpha k/2)|V(F_i)|\) edges.

For fixed \(A,p>0\) and large \(k\), the remainder condition permits at most \(\binom{k}{2}/2\) edges in each coordinate line. Thus the dense pieces must cover at least half of \(e(H)\), so
\[
 \sum_i|V(F_i)|\ge
 \frac{nr(k-1)}{2C_\alpha k}=\Omega_\alpha(nk).
\]
This contradicts \(Kn\). The same conclusion holds if the remainder is merely required to have \(O(n)\) edges.

Nevertheless \(H\) has an explicit short decomposition. Each \(K_k\) decomposes into \((k-1)/2\) Hamilton cycles, one for each nonzero difference \(\pm d\), since \(k\) is prime. Pair the \(r\) coordinates. For each coordinate pair, other-coordinate assignment, and difference \(d\), the corresponding edges form \(C_k\square C_k\), which decomposes into two Hamilton cycles. A direct construction: in row \(i\), traverse all columns from \(i\) to \(i+1\) using the long way around the row cycle, and then use the vertical edge to row \(i+1\). The unused edges form another Hamilton cycle, traversing the analogous column paths. The resulting total number is
\[
 \frac{r(k-1)}2 k^{r-2}
 =\frac{(k-1)^2}{2k^2}n<n/2.
\]
So a viable proof must permit cycles crossing many dense coordinate lines or use pieces whose relative density is not uniformly bounded below; naively charging every fixed-density cluster separately cannot work.

## 4. Two unconditional, linearly decomposable classes

### 4.1 A logarithmic local-sparsity criterion

Fix \(A>0\) and \(p>1\). If a graph satisfies
\[
 e_G(U)\le A|U|^2/\log^p(e|U|)\quad\text{for all nonempty }U,
\]
then \(\tau(G)=O_{A,p}(n)\). This follows from the CFS14 Pósa lemma and their greedy-long-cycle idea; the logarithmic envelope is a convenient explicit sufficient condition.

Indeed, let \(H\subseteq G\) have \(m\) edges and put \(d=m/n\). Deleting vertices of degree less than \(d\) leaves a nonempty graph of minimum degree at least \(d\). If its circumference is \(T\), Pósa's lemma gives nonempty \(S\) with \(U=S\cup N(S)\), \(|U|\le3|S|\le T+2\le3T\). All edges incident to \(S\) are in \(U\), so
\[
 d|U|/6\le e_G(U)\le A|U|^2/\log^p(e|U|).
\]
For \(d\) above a constant depending on \(A\), this implies
\(T\ge c_{A,p}d\log^p(ed)\): first \(|U|\ge d/(6A)\), then substitute this into the logarithm. Greedily remove such cycles. On the dyadic range \(2^iD\le m/n<2^{i+1}D\), at most
\(2n/[c_{A,p}\log^p(e2^iD)]\) cycles are removed. This is summable over \(i\) precisely for \(p>1\); below the fixed threshold \(D\), use singletons. At \(p=1\) this particular summation is harmonic and proves no linear bound.

### 4.2 A vertex-cover/twin-type criterion

Let \(S\) be a vertex cover of size \(k\), and group vertices outside \(S\) by their exact neighborhood in \(S\). If \(q_T\) is the number with neighborhood \(T\subseteq S\), the corresponding edges form \(K_{|T|,q_T}\). Every complete bipartite graph \(K_{a,b}\) has a decomposition into at most \(\tfrac32(a+b)\) cycles and edges. Consequently, for \(k\ge1\),
\[
 \tau(G)\le \binom{k}{2}+\tfrac32\left(n-k+k2^{k-1}\right). \tag{2}
\]
In particular this is \(O(n)\) whenever \(k2^k=O(n)\), even though the graph can contain arbitrarily large dense bicliques and need not meet the local-sparsity condition above.

For the bipartite bound, assume \(a\le b\). Remove at most one vertex from each odd side and make its incident edges singletons. The residual sides have sizes \(2r\le2s\). Label them \(a_0,\ldots,a_{2r-1}\) and \(b_0,\ldots,b_{2s-1}\). For \(j=0,\ldots,s-1\), use the cycle
\[
 a_0,b_{2j},a_1,b_{2j+1},a_2,b_{2(j+1)},a_3,b_{2(j+1)+1},\ldots,
 a_{2r-1},b_{2(j+r-1)+1},a_0,
\]
with the \(b\)-pair indices taken modulo \(s\). Each cycle is simple because \(r\le s\). As \(j\) varies, every even-indexed \(b\)-vertex is joined to each pair \(a_{2i},a_{2i+1}\) exactly once, and every odd-indexed one is joined to each pair \(a_{2i+1},a_{2i+2}\) exactly once. Thus the even-even graph is partitioned into \(s=b/2\) cycles. Including the removed incident edges costs at most \(b+a+b/2\le\tfrac32(a+b)\). Sum over neighborhood types to obtain (2); shared cover vertices do not compromise edge-disjointness.

## 5. Routing: exact costs and counterexamples

Let \(G=G_0\cup R\) be an edge partition. Lovász gives at most \(n/2\) paths and cycles in \(G_0\). Suppose each path \(P_i\) can be joined at its ends by pairwise edge-disjoint paths \(Q_i\subseteq R\), and the unused edges of \(R\) have a \(Bn\)-piece decomposition. The union \(P_i\cup Q_i\) is Eulerian and decomposes into at most \(|E(Q_i)|\) cycles, since every resulting cycle must use an edge of \(Q_i\). Thus uniformly bounded route length suffices for \(O(n)\) pieces. If \(Q_i\) has no internal vertex on \(P_i\), one cycle suffices regardless of its length.

Neither qualification is automatic. For \(q\) triangles strung together at successive cut vertices, one \(u\)-\(v\) path uses the direct edge of each triangle and a second uses each two-edge detour. Their union requires \(q\) cycles: closing two edge-disjoint paths that meet internally need not produce one cycle. Also \(\tau(R)=O(n)\) alone does not ensure the unused subgraph has a good decomposition. For example, \(\tau(K_5)=2\), whereas a \(K_4\) subgraph has \(\tau(K_4)=3\). A *hereditary* reservoir bound, or directly accounting for its unused edges, is needed.

For fixed maximum degree \(\Delta\ge3\), the ball of radius \(r\) has at most \(1+\Delta\sum_{i=0}^{r-1}(\Delta-1)^i\) vertices. Choose \(r\sim\tfrac12\log_{\Delta-1}n\). For large even \(n\), the graph of pairs at distance greater than \(r\) has minimum degree at least \(n/2\), hence a perfect matching. These \(n/2\) demand pairs have distinct endpoints, but any routes have total length at least \(nr/2>\Delta n/2\), exceeding the total number of available edges. Therefore even bounded-degree expanders cannot edge-disjointly route **arbitrary** such demand pairs; expansion is not a substitute for the required capacity estimate.

Small diameter by itself also does not suffice: two cliques joined by a single bridge have diameter 3, yet every demand between the cliques uses that bridge. Many disjoint endpoint pairs cannot be routed edge-disjointly. CFS14's dense-cut routing uses substantially stronger hypotheses, a suitable reservoir, and careful management of both endpoint and internal congestion.

## 6. An explicit asymptotic \(3n/2\) lower bound, not an unbounded one

Let \(k\) be an odd prime, \(\ell=k^2\), and \(G=K_k\vee\overline{K_\ell}\), the join of a clique \(S\) and an independent set \(I\). Then \(n=k+\ell\). In any decomposition let \(s_X\) be the number of singleton edges between \(S,I\), \(s_S\) the number of singleton edges inside \(S\), and \(t\) the number of cycles. Every vertex in \(I\) has odd degree \(k\), so \(s_X\ge\ell\). The sum of degrees in \(S\) is \(k(k-1+\ell)\); each cycle contributes at most \(2k\) to this sum. Hence
\[
 k(k-1+\ell)\le2kt+s_X+2s_S,
\]
and therefore
\[
 \tau(G)=t+s_X+s_S\ge
 \frac{k-1}{2}+\left(\frac32-\frac1{2k}\right)\ell
 =\frac{3k^2-1}{2}=(3/2-o(1))n.
\]
An explicit matching upper bound up to \(O(k)\) follows from the bipartite construction above. Delete as singletons the \(\ell\) edges from one clique vertex to \(I\) and the \(k-1\) edges from one \(I\)-vertex to the other clique vertices. Decompose the remaining even-even biclique into \((\ell-1)/2\) cycles and the clique into \((k-1)/2\) Hamilton cycles. This uses \((3n-4)/2\) pieces. Thus this family has ratio tending to \(3/2\), not infinity; it recovers the scale of the classical Erdős lower bound.

Another obstacle to a lower-bound attack is Pyber's theorem, quoted in CFS14: all edges can be *covered* by at most \(n-1\) cycles and edges, allowing overlaps. If nonnegative edge prices \(w_e\) satisfy \(\sum_{e\in C}w_e\le1\) for every cycle and \(w_e\le1\) for every singleton, then summing over Pyber's cover gives \(\sum_e w_e\le n-1\). Consequently such a nonnegative edge-pricing argument cannot prove a superlinear decomposition lower bound; it must exploit overlap/integrality or additional restrictions such as the parity used above. This is not a claim about dual formulations allowing negative prices.

## Verification and remaining obstacle

The reproducible script `CycleDecompositionPeelingVerify.py` checks the torus cycle partition for \(k=3,5,7\), the entire Hamming decomposition for \((k,r)=(3,2),(5,4)\), and inequality (1) on all 511 nonempty subsets of \(K_3\square K_3\). It checks the circulant cut counts and \(n-1\)-piece decompositions for \(d=3,4,5,8\), complete-bipartite constructions for small side sizes, and the split-graph upper construction for \(k=3,5,7,11\). For \(K_3\vee\overline{K_\ell}\), \(2\le\ell\le6\), its optional exact integer cycle-packing calculation attains the ceiling of the displayed lower bound. All checks passed; the exact check uses NetworkX and OR-Tools.

The main missing step remains a uniform way to pack cycles that either clears a positive fraction of vertices down to bounded residual degree, or obtains equivalent savings while amortizing all multiscale overlaps. CFS14's subquadratic remainder, local density decomposition with fixed-density blocks, small diameter alone, and individual-pair connectivity each fall short for the explicit reasons above.
