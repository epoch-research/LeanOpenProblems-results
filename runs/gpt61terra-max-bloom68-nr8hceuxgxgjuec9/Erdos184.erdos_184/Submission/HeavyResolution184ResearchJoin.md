# Half-heavy fractional partitions of balanced arbitrary-core joins

## Status and scope

All graphs below are finite and simple, and all cycles are actual **simple**
cycles. Reciprocal degrees are always taken in the original host graph. This
note improves the hypothesis `a>=3k` in
`HeavyResolution184ResearchExtensions.md`, §2, to the balanced range
`a>=k-1`. It does **not** resolve the universal small-threshold fractional
question or give a universal rounding theorem. No literature-priority claim
is made, and `Submission/Spec.lean` was not altered. Exact finite checks are
in `HeavyResolution184ResearchJoinVerify.py`. A further result in §5 proves
an exact near-1 fractional partition for complete split graphs, a linear
1-heavy deficit in that class, and an `O_c(n)` original-degree fractional
bound for split-block graphs for **every** fixed `c<1`.

For a simple graph `H` on `k>=2` vertices and an independent set `A` of
size `a`, write `I_a join H` for the graph containing `H`, every `A`--`H`
edge, and no edge within `A`. The theorem applies whether or not `H` or the
join is even.

**Theorem.** If `a>=k-1`, then `I_a join H` has an exact fractional
partition of its edges into original-`1/2`-heavy simple cycles, with the
sole exception `k=2, a=1, H` edgeless. In the exception the graph is a
two-edge tree and has no cycle. Thus, except in this trivial case,
\[
 \boxed{p_{1/2}(I_a\mathbin{\mathrm{join}}H)=0.}                 \tag{1}
\]
In particular, every signed vector satisfying the `1/2`-heavy-cycle
inequalities has nonpositive total sum; no lower bound or fixed negative
gap is assumed on its entries.

The proof gives a transferable support. In the general even-`k` case each
support cycle contains at least `k/2` vertices of `A`. For odd `k` near the
balanced boundary, the support uses `(k-1)/2` vertices of `A` and also
uses a core-degree contribution to reach `1/2`; this distinction matters
when the cell is embedded in a larger graph. Section 4 states the valid
original-degree transfer without hiding this issue.

## 1. A uniform bipartite filler

We will repeatedly use the following exact construction. Given
`2<=t<=min(k,a)` and a desired common cross-edge load `r>=0`, choose
`t` distinct vertices from each side of `K_{k,a}`, and on those vertices
choose an alternating Hamilton cycle of the resulting `K_{t,t}`. Average
uniformly over choices and label permutations. Every cross edge has the
same inclusion probability, namely `2t/(ka)`, because the cycle has exactly
`2t` edges. Giving this distribution total coefficient
\[
 rka/(2t)                                                        \tag{2}
\]
fills every cross edge to load exactly `r`. Every filler cycle has `t`
vertices of `A` and `t` core vertices. The construction consists of simple
cycles, including the `t=2` four-cycle case.

## 2. Matching-block construction for `k>=4`

Let `B=V(H)`, `|B|=k`; set `D_v=a+d_H(v)` for `v in B` and `D_u=k` for
`u in A`. Start with a one-factorization of the complete graph on `B` if
`k` is even. If `k` is odd, take a one-factorization of `K_{k+1}` and
delete a dummy vertex. This gives `k` near-perfect matchings of `K_k`,
each with a different designated unmatched vertex. In either case,
intersect each matching with `E(H)`. A core edge is present in exactly one
restricted matching.

For a particular restricted matching, regard every matched pair as one
block. Among the other core vertices select some as singleton blocks as
specified below. Suppose exactly `t>=2` blocks result. Choose `t` distinct
vertices of `A`, order the blocks cyclically, and put one chosen `A`
vertex between each consecutive pair of blocks. Traverse the edge of a
matched pair within that block. The resulting cycle is simple, has exactly
`t` vertices in `A`, and contains every edge of the restricted matching.
Average over the specified singleton choices and uniformly over the
injections into `A`. Thus for a fixed core vertex its expected number of
cross incidences, divided by `a`, is the load on each of its cross edges.

### 2.1. Even `k>=4`

Each of the `k-1` original perfect matchings has, after restriction, `h`
matched pairs and `k-2h` unmatched vertices. Choose exactly half of those
unmatched vertices uniformly as singleton blocks. Then the number of blocks
is
\[
 t=h+(k-2h)/2=k/2.                                               \tag{3}
\]
A matched vertex has one cross incidence; an unmatched vertex is selected
with probability `1/2` and, when selected, has two. Hence in each pattern
every core vertex has expected cross incidence 1. Averaging each pattern
with total coefficient 1 gives every core edge load 1 and every cross edge
load `(k-1)/a<=1`. Every cycle has `k/2` vertices of `A` and therefore
original mass at least `(k/2)/k=1/2`. Fill the common cross-edge residual
`1-(k-1)/a` by (2), using the same `t=k/2`; these cycles are also
`1/2`-heavy. This proves (1) for even `k>=4`.

### 2.2. Odd `k>=5` and `k-1<=a<=k+1`

Use the `k` near-perfect matchings. In each one, let `v_j` be its designated
originally-unmatched vertex. It remains unmatched after restriction. Exclude
`v_j`, and choose exactly half of the other unmatched vertices as singleton
blocks. This gives
\[
 t=(k-1)/2>=2.                                                   \tag{4}
\]
In each pattern every core vertex except `v_j` has expected cross incidence
1, while `v_j` has zero. Since every vertex is designated exactly once,
the total cross load is `(k-1)/a<=1`, and every core edge has load 1.
Each cycle contains `t` vertices of `A` and at least one core vertex. As
`D_v<=a+k-1<=2k`,
\[
 W(C)\ge\frac{k-1}{2k}+\frac1{2k}=\frac12.                    \tag{5}
\]
Fill the uniform residual by (2) with this same `t`. Each filler also has
at least one core vertex, so (5) applies to it. This proves the odd balanced
range.

### 2.3. Odd `k>=5` and `a>=k+1`

Use the same near-perfect matchings, but now always include the designated
unmatched vertex as a singleton and select half of the other unmatched
vertices. Then `t=(k+1)/2`. A non-designated core vertex has expected
cross incidence 1, and the designated vertex has incidence 2. Summing over
all `k` patterns, every core vertex has cross incidence `k+1`. The common
cross-edge load is `(k+1)/a<=1`, and every core edge has load 1. Every
cycle has `t/k>1/2` mass already on `A`; fill the uniform residual by (2)
with this `t`. The same construction also works for `k=3, a>=4`, where
`t=2`. This completes all `k>=4` and the stated part of `k=3`. ∎

The total coefficient of all constructed cycles is automatically at most
`n` because each has mass at least `1/2` and the original edge potential
sums to `n/2`. The proof is an exact fractional **packing**; it does not
invoke a fractional cover with unbounded edge congestion.

## 3. The small cases

### 3.1. Two core vertices

If `k=2,a=1`, an edgeless `H` gives the exceptional tree; if `H=K_2`, the
join is a triangle of mass `3/2`.

For `k=2,a>=2`, if the core edge is present, average the triangles through
it over the `a` vertices of `A`, with total coefficient 1. Each cross edge
then has load `1/a`; if the core edge is absent, the load is zero. Fill
the common residual with `K_{2,2}` four-cycles using (2). The triangles
have an `A` vertex of degree 2, and the four-cycles have two, so all cycles
are `1/2`-heavy.

### 3.2. Three core vertices and `a=2` or `3`

For every core edge `uv`, average the triangles `u x v u` over `x in A`,
with total coefficient 1. This saturates every core edge and gives each
cross edge at `v` load `d_H(v)/a`. These triangles are `1/2`-heavy:
their `A` vertex contributes `1/3`, and their two core vertices each
contribute at least `1/5` since `a+d_H(v)<=5`.

Let
\[
 \lambda_v=(a-d_H(v))/2\ge0.                                    \tag{6}
\]
For any core vertex `v`, the other two vertices span at most one edge, so
\[
 \sum_u\lambda_u-2\lambda_v
 =\bigl(a-2e_H(B\setminus\{v\})\bigr)/2\ge0.                  \tag{7}
\]
Therefore the three numbers `lambda_v` are a nonnegative combination of
incidence vectors of core pairs. Explicitly, if `u,v,w` are the three core
vertices, take
\[
 b_{uv}=(\lambda_u+\lambda_v-\lambda_w)/2\ge0.                \tag{8}
\]
For each pair `uv`, average the four-cycles through `u,v` and two distinct
`A` vertices with total coefficient `b_{uv}`. By symmetry each cross edge
at `v` gets load `(2/a)sum_{u!=v}b_{uv}=(a-d_H(v))/a`, exactly its
residual. Each such four-cycle has two vertices of `A` and is `2/3`-heavy
from those vertices alone. This completes the proof of the theorem. ∎

## 4. Edge-disjoint cells, arbitrary core overlap, and the degree caveat

Let a host graph `G` be partitioned into exceptional edges `E_0` and
edge-disjoint cells `G_i=I_{A_i} join H_i` satisfying the theorem. Cells
may share vertices arbitrarily; their cross and core edges must be disjoint.
Let `k_i=|V(H_i)|`, and let `t_i` be a lower bound on the number of `A_i`
vertices in every cycle of the above local construction:

* `t_i=k_i/2` for even `k_i>=4`;
* `t_i=(k_i-1)/2` for odd `k_i>=5` when `a_i<=k_i+1`, and
  `t_i=(k_i+1)/2` when `a_i>=k_i+1` (either choice is allowed at equality);
* `t_i=1` for `k_i=2`, or for `k_i=3,a_i in {2,3}`;
  `t_i=2` for `k_i=3,a_i>=4`.

Suppose at most `q_i` vertices of `A_i` have any incident edge of `G`
outside cell `i`. The other vertices of `A_i` have original degree exactly
`k_i`. Consequently every local support cycle has
\[
 W_G(C)\ge (t_i-q_i)_+/k_i.                                     \tag{9}
\]
If this lower bound is at least `c` for every cell, the local exact
partitions, combined without changing their coefficients, yield
\[
 \boxed{p_c(G)\le |E_0|.}                                       \tag{10}
\]
There is no restriction on outside degrees at core vertices, or on how many
cells meet there. More generally, if all vertices of `A_i` have original
degree at most `L_i k_i`, then `W_G(C)>=t_i/(L_i k_i)`.

In particular, if every `A_i` is private (`q_i=0`), the above construction
gives threshold `1/2` for even `k_i` and for the odd-ceiling case, and
threshold at least `1/3` uniformly over all cell sizes. It is **not** valid
to claim original `1/2` for every odd balanced cell using only private
`A_i`: its local proof in (5) also uses positive core mass, which may be
reduced by outside incidences. An even host imposes additional parity
conditions; no evenness is needed for (9)--(10).

### 4.1. A dense, highly overlapping even family

Let `k>=4` be even, let the shared core be `K_k`, and partition its edges
into `k-1` perfect matchings. For each matching add `a=k-1` private
independent vertices adjacent to all `k` core vertices; use the matching
and its private side as one cell. The cells are edge-disjoint but all share
the whole core. The resulting graph has
\[
 n=k+(k-1)^2,\quad
 |E|=\frac{k(k-1)(2k-1)}2,\quad
 D_{\rm core}=k(k-1),\quad D_{\rm side}=k.                     \tag{11}
\]
It is even, `k`-vertex-connected, and has `n=Theta(k^2)`,
`|E|=Theta(k^3)`. Each cell is in the balanced range `a=k-1` and every
support cycle has at least `k/2` private vertices of original degree `k`.
Their exact partitions give `p_{1/2}(G)=0`. The overlap quantity
`sum_v(D_v-max_i d_{G_i}(v))` equals `k^2(k-2)=Theta(k^3)`, so a transfer
argument requiring this quantity to be `O(n)` does not apply to these
particular cells. For large `k` the whole graph is also a split join covered
by earlier results; this example is an overlap test, not a claim that the
whole graph was previously untreated.

## 5. Complete split graphs up to the sharp threshold 1

This section is a separate strengthening when the core is complete. It
applies for **every** independent-side size, not merely `a>=k-1`. It also
extends the earlier split-block transfer from thresholds below `1/2` to
every fixed threshold below 1.

### 5.1. Near-1 exact partitions and a 1-heavy linear deficit

Let `S=K_k join I_a`, `k>=2,a>=1`, and put
\[
 D=a+k-1,\qquad n=k+a,\qquad T=\frac{ak}{D}.                  \tag{12}
\]
The original degrees in `S` are `D` at clique vertices and `k` at
independent vertices. For `1<=t<=min(k,a)`, make a simple cycle containing
all `k` clique vertices and `t` independent vertices: put the clique
vertices on a path, insert `t-1` distinct independent vertices into
`t-1` path edges, and close the two endpoints through the final independent
vertex. This works also for `t=1` and `k=2`. The cycle has `k-t` clique
edges, `2t` cross edges, and original mass
\[
 \frac{k}{D}+\frac{t}{k}.                                    \tag{13}
\]
Average it over independent permutations within the two parts; call the
distribution `Q_t`. It consists of actual simple cycles and has uniform
edge marginals on each of the two edge types.

**Theorem 5.1.** For every `k>=2,a>=1`:

1. `S` has an exact fractional partition into cycles of mass at least
   \[
     1+\frac1D-\frac1k.                                       \tag{14}
   \]
   In particular, for every `0<c<1`, if `k>=1/(1-c)` then `p_c(S)=0`.
2. At threshold 1, `p_1(S)<=n-1`.

**Proof.** Since `1<=T<=min(k,a)`, both floor and ceiling of `T` are
valid values of `t`. Mix `Q_floor(T)` and `Q_ceil(T)` with expected `t=T`,
and give the mixture total coefficient `D/2`. Its total cross and clique
edge incidences are respectively
\[
 D T=ak,\qquad \frac D2(k-T)=\frac{k(k-1)}2.                  \tag{15}
\]
By symmetry, every edge has load exactly 1. For every support cycle,
`t>=T-1`, so (13) is at least
`k/D+T/k-1/k=1+1/D-1/k`. This proves item 1. In addition, every support
cycle satisfies
\[
 |C|\le 2d_S(v)\quad\text{for every }v\in C,                  \tag{16}
\]
because its length is at most `2k` and every local degree is at least `k`.

For item 2, if `a=1`, then `S=K_{k+1}` and an averaged Hamilton cycle is
an exact 1-heavy partition. Suppose `a>=2`, and set
\[
 t=\left\lceil\frac{k(a-1)}D\right\rceil,
 \quad q=k-t,\quad \Delta=ak-tD.                              \tag{17}
\]
Then `1<=t<=min(k,a)` and (13) is at least 1. Scale `Q_t` until the first
edge type is saturated. If `Delta>=0`, necessarily `q>0`, the clique type
saturates first and the total uncovered cross mass is
\[
 R=\frac{k\Delta}{q}\le D,\qquad
 Dq-k\Delta=(k-1)\bigl(tD-k(a-1)\bigr)\ge0.                 \tag{18}
\]
If `Delta<0`, the cross type saturates first and the total uncovered
clique mass is
\[
 R=\frac{k(-\Delta)}{2t}<\frac{k(a-1)}{2t}\le\frac D2.       \tag{19}
\]
Here `-Delta=tD-ak<a-1` follows from the ceiling in (17), and the last
inequality follows from `tD>=k(a-1)`. This second case includes `q=0`.
Every orbit load is at most 1, so these are genuine fractional packings.
Hence `p_1(S)<=D=n-1`. ∎

The numerical endpoint is nontrivial: some split graphs do have a positive
1-heavy fractional deficit. Item 1 asserts exact coverage below 1 only under
the stated condition on `k`; neither statement is a universal theorem for
arbitrary cores.

### 5.2. A sharp fractional theorem for split-block graphs

Let every edge block of a finite simple graph `G` be either a bridge or a
complete split graph `K_k join I_a` with `k>=2,a>=1`. Write
`r(G)=|V(G)|-cc(G)` including isolated vertices. Then for every `0<c<1`,
with all masses measured in the **original** graph `G`,
\[
 \boxed{\quad p_c(G)\le\frac{6r(G)}{1-c}.\quad}                \tag{20}
\]
No graph-evenness or bounded degree-ratio assumption is required.

**Proof.** Put `eta=(1-c)/2`, and call a split block large if
`k>=1/eta`. In every large block use the exact local partition from
Theorem 5.1. Its local support cycles have mass at least `1-eta=c+eta`.
Delete from this fractional solution only cycles whose **original-host**
mass is below `c`; the surviving cycles are feasible in `G`, independently
across edge-disjoint blocks.

For a block `B`, let `b_v=d_B(v)`, `D_v=d_G(v)`, and
\[
 P_B=\sum_{v\in B} b_v\frac{D_v-b_v}{D_v}.                   \tag{21}
\]
A discarded cycle has local-minus-original mass greater than `eta`.
Using (16) and the exact local edge loads,
\[
 \begin{aligned}
 \eta\sum_{C\ \mathrm{discarded}}x_C|C|
 &\le\sum_v\left(\frac1{b_v}-\frac1{D_v}\right)
       \sum_{C\ni v}x_C|C|\\
 &\le\sum_v\left(\frac1{b_v}-\frac1{D_v}\right)b_v^2
  =P_B.                                                       \tag{22}
 \end{aligned}
\]
Indeed `sum_{C contains v}x_C=b_v/2`. Thus the lost edge mass in large
blocks is at most `sum_B P_B/eta`.

Root each block--vertex incidence forest. As in
`HeavyPackingGlobal184Research.md`, §2, simplicity gives
\[
 \sum_B P_B\le2\sum_B d_B(p(B))\le2r(G),\qquad
 \sum_B(|V(B)|-1)=r(G).                                      \tag{23}
\]
For completeness, each parent contribution to `P_B` is at most
`d_B(p(B))`; at a nonparent vertex the contribution is at most the total
degree of its child blocks, which are charged to their respective parents.
Also `d_B(p(B))<=|V(B)|-1`.

Discard every edge of every small split block. Its edge count is
\[
 ak+\binom k2\le k(a+k-1)=k(|V(B)|-1)
 <\eta^{-1}(|V(B)|-1).
\]
A bridge contributes one edge and obeys the same bound. Equation (23)
therefore bounds all small-block/bridge losses by `r(G)/eta` and all
large-block losses by `2r(G)/eta`. Their sum is (20). ∎

The threshold range is sharp for this *class*: the even graph consisting
of an odd clique with one private triangle at each clique vertex has
`p_1=Theta(n^2)` (the exact formula is in the main note), and every block
is complete split. This is not a small-`c` counterexample; for each fixed
`c<1`, (20) applies.

## 6. Verification and remaining universal gap

From `/workspace/leanproject` run:

```text
python3 -B Submission/HeavyResolution184ResearchJoinVerify.py
sha256sum Submission/Spec.lean
```

The verifier imports no optimizer. It constructs actual cycles with exact
rational coefficients and checks every edge load and every weight using
original degrees. It exhausts all cores on `k=2,3,4,5` for
`a=k-1,...,k+2`, excluding only the tree exception; it also checks random
cores on `k=6,7,8,9` and materializes the overlapping even family for
`k=4,6,8`. It verifies 45 exact near-1 split partitions using 72,976 actual
cycle occurrences, 40 literal 1-heavy packings with residual at most `n-1`,
and 159,201 exact parameter calculations. An even two-block host checks the
original-degree transfer with 2,880 discarded cycle occurrences. These finite
tests are falsification aids, not the asymptotic proof. The unchanged
`Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

Nothing here establishes `p_c(G)=O(n)` for every even graph at any fixed
small `c>0`, or gives an unrestricted superlinear small-`c` deficit. Nor
is a general rounding from an arbitrary fractional solution proved. The
quadratic unrestricted counterexamples for `c>=1`, the signed-dual cut
bound, and the other structural comparisons are in the companion notes.
