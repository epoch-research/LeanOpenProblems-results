# Erdős 184: vertex-reusing gadget amplification and parity restrictions

## Status and notation

No disproof is obtained. In particular, **no family is proved to have
`tau(G)/|V(G)| -> infinity`**, and `Submission/Spec.lean` is not changed.
Here `tau(G)` is the minimum number of simple cycles and singleton edges
whose edge sets partition the finite simple graph `G`. On an even graph an
optimal partition may be taken to contain cycles only: the singleton edges
form an even graph and can themselves be partitioned into cycles.

The main results of this investigation are:

1. A sharp degree-charging inequality shows that even arbitrarily
   vertex-overlapping, edge-disjoint connected gadgets with bounded
   **ambient** edge boundary have only `O(n)` members. It also bounds
   relative, rather than only constant, edge boundaries.
2. A near-dense explicit family partitions its edges into
   `Theta(n^2/(log n)^2)` copies of the prior unbounded-LP-gap ring gadget.
   Summing their isolated optima suggests `Theta(n^2/log n)` pieces, but the
   **actual optimum is exactly `Theta(n/log n)`**: explicit Hamilton cycles
   mix the gadgets. This is a counterexample to the attempted amplification,
   not to Erdős–Gallai.
3. A different overlay retains a fixed proper coloring and simultaneous
   binary cycle-parity constraints, with a naive `Theta(n log n)` local
   tally. It nevertheless has an explicit elementary partition into at most
   `9n` cycles. Thus these restrictions alone do not prevent mixing.
4. A stronger obstruction applies to **any** simple graph with a free
   elementary-abelian-2 group action having a bounded number of vertex
   orbits: it has a linear cycle/edge partition. For elementary-abelian
   Cayley graphs over **any** prime, a uniform `2n` bound follows; for odd
   primes or even-degree bipartite binary graphs, at most `n` cycles suffice.
   The proof uses matroid union and Hamilton decompositions of products of
   cycles.
5. A denser finite-field Sidon compression initially appeared to be a
   candidate, with an isolated gadget tally `Theta(n^(3/2))`. The new
   obstruction **rules it out**: in fact `tau <= 25n/8` for every member.
   Its `k=3` member also has an independently checked 4,368-cycle partition
   and a genuinely mixed 41-cycle. The local tally is only an upper bound,
   never a lower bound.

All new constructions have companion standard-library checks in
`Submission/Amplification184Verify.py`. The script verifies actual edge sets,
not just an optimizer's status. The prior four-port ring is from
`Submission/LPGapResearch.md`; its needed properties are reproved below and
independently checked in the new script.

## 1. The four-port ring used as a seed

Let `P` be the Petersen graph: outer vertices `0,...,4` form a 5-cycle,
`i` is joined to `i+5`, and the inner vertices form the 5-cycle of step 2.
Let `H=L(P)`, with vertices labelled by Petersen edges as follows:

| label | Petersen edge | label | Petersen edge | label | Petersen edge |
|---:|:---:|---:|:---:|---:|:---:|
| 0 | 6,8 | 5 | 7,9 | 10 | 1,2 |
| 1 | 6,9 | 6 | 2,7 | 11 | 5,7 |
| 2 | 0,4 | 7 | 3,8 | 12 | 4,9 |
| 3 | 3,4 | 8 | 1,6 | 13 | 2,3 |
| 4 | 0,5 | 9 | 5,8 | 14 | 0,1 |

Put `F=H-0`, `L=(1,8)` and `R=(7,9)`. The eight paths below are Hamilton
paths in `F`. Each left/right endpoint pair occurs twice, and each of the
26 edges of `F` occurs in four paths.

```text
1  5 12  3  2 14  8 10 13  6 11  4  9  7
1  8 10 14  2 12  3  7 13  6  5 11  4  9
1  8 14 10  6  5 11  9  4  2 12  3 13  7
1 12  5 11  6 10  8 14  4  2  3 13  7  9
8  1  5 12  2 14  4  9 11  6 10 13  3  7
8  1 12  5  6 10 13  7  3  2 14  4 11  9
8 10 14  4  2 12  1  5 11  6 13  3  7  9
8 14 10 13  6  5  1 12  3  2  4 11  9  7
```

For `k>=3`, let `R_k` consist of `k` disjoint copies of `F`, plus the
connector edges `R_j(i)L_j(i+1)` for `j=0,1` and `i` modulo `k`. Then

\[
 |V(R_k)|=14k,\quad |E(R_k)|=28k,\quad
 \boxed{\tau(R_k)=k+2,\qquad \phi(R_k)=2}. \tag{1}
\]

Here `phi` is the fractional cycle/edge **partition** LP, not a cover LP.
For the fractional solution choose an independent fair bit at each connector
interface, and in each block choose uniformly one of the two displayed paths
with the corresponding endpoints. The joined paths are Hamiltonian. Every
edge has inclusion probability `1/2`; multiplying the distribution by 2
assigns total LP weight 2. The edge-count lower bound `28k/(14k)=2` proves
optimality.

For the integral upper bound, use the first displayed path in every block,
and also the path

```text
8 1 12 2 4 14 10 6 5 11 9
```

in every block. The path edge sets and the triangle `(3,7,13)` partition
`F`. Join the first paths with state-0 connectors and the second paths with
state-1 connectors, and retain the `k` triangles. This is a partition into
`k+2` cycles.

For completeness, here is a proof of the lower bound in (1). The Petersen
graph is non-Hamiltonian: a Hamilton cycle uses an even number of its five
spokes. Zero is impossible; two would require the two spoke indices to be
adjacent both in the outer and inner 5-cycles, which is impossible; four
force two disjoint 5-cycles. In `L(P)`, consider the triangle on the three
edges incident to each vertex of `P`. If its edges are red/blue and each
color is a 2-factor without a triangular component, every such triangle is
mixed. Exactly two of its three vertices then have local red degree one.
At a line-graph vertex, local red degree one at one end of the corresponding
Petersen edge forces local red degree one at the other end. The corresponding
Petersen edges form a 2-factor, and its components correspond to red
components: the red connection through each mixed triangle is either a
single edge or a two-edge path. Therefore two Hamilton cycles cannot
partition `H`.

Each `F` block has exactly four ambient connector edges in the isolated
ring. A partition must contain a piece wholly in each block. Otherwise its
26 internal edges would be covered by at most two crossing cycles. A cycle
using all four boundary edges has at most 12 internal edges; two cycles
using two each have at most 13 each. Equality would give two edge-disjoint
Hamilton paths whose endpoints are the four ports; adjoining vertex 0 closes
them into a forbidden Hamilton decomposition of `H`. These `k` internal
pieces are distinct, and a further piece is needed for the connectors.

The extra unit in `k+2` uses this finite port fact: if `F` is partitioned
into a Hamilton cycle and two vertex-disjoint paths with the four ports as
endpoints, the paths pair `1` with `8` and `7` with `9`. To see it, color
the Hamilton cycle red, the paths blue, and put back vertex 0 with all four
new edges blue. Every Petersen triangle not containing 0 is mixed: a
monochromatic triangle would be a separate red or blue component. If a
triangle containing 0 is entirely blue, its two ports are paired by one
blue path, giving the stated pairings. Otherwise the port-to-port edge in
both such triangles is red; the mixed-triangle argument again constructs a
Petersen 2-factor whose components correspond to the single red component,
contradicting Petersen non-Hamiltonicity. This proves the port fact.

If there were only `k+1` pieces in the ring, one crossing cycle would have
to contain every connector, and each block would have exactly one internal
piece. The crossing cycle uses four cut edges and at most 12 internal edges
per block, so each internal piece is a 14-edge Hamilton cycle and the two
crossing paths span the block. The port fact pairs the left ports and right
ports internally, making the crossing edges form `k` separate cycles, not
one. This proves (1). The script additionally exhausts all 160 Hamilton
cycles of `H` and all 52 of `F`, and checks the relevant finite facts.

## 2. An overlap-aware small-boundary budget

**Theorem 2.** Let `G` be a simple graph on `n` vertices, and let
`H_1,...,H_s` be connected, nonempty-edge subgraphs whose edge sets are
pairwise disjoint. Their vertex sets may overlap arbitrarily. Put

\[
 h_i=|V(H_i)|\ge2,\quad m_i=|E(H_i)|,\quad
 \Delta_i=\Delta(H_i),\quad b_i=|\delta_G(V(H_i))|.
\]

Then

\[
 \boxed{\sum_i
 \frac{(2m_i)^2}{2m_i(h_i-1)+\Delta_i b_i}
 \le n.} \tag{2}
\]

In particular,

\[
 \sum_i\frac{4m_i}{2(h_i-1)+b_i}\le n. \tag{3}
\]

If all `b_i <= b`, then `s <= (b+2)n/4`. More generally, if all
`b_i <= lambda(h_i-1)`, then

\[
 \sum_i\frac{m_i}{h_i-1}\le\frac{2+\lambda}{4}n,
 \qquad s\le\frac{2+\lambda}{4}n. \tag{4}
\]

If each ambient edge occurs in at most `r` gadgets instead of one, the
right-hand sides of (2) and (3) may be multiplied by `r`.

**Proof.** Let `d_i(v)=deg_{H_i}(v)` and `d(v)=deg_G(v)`. For
`v in V(H_i)` let `b_i(v)` count edges from `v` to outside `V(H_i)`.
Simplicity gives `d(v) <= h_i-1+b_i(v)`, and
`sum_v b_i(v)=b_i`. By Cauchy–Schwarz,

\[
 \sum_{v\in V(H_i)}\frac{d_i(v)}{d(v)}
 \ge \frac{(2m_i)^2}{\sum_v d_i(v)d(v)}
 \ge \frac{(2m_i)^2}{2m_i(h_i-1)+\Delta_i b_i}.
\]

Sum over `i`. Because gadget edges are disjoint,
`sum_i d_i(v) <= d(v)` for every nonisolated `v`, so the total charge is
at most `n`. This proves (2). Since `Delta_i <= m_i`, (3) follows. Since
`m_i >= h_i-1 >= 1`, each summand in (3) is at least `4/(b+2)` when
`b_i<=b`; this gives the uniform bound. The relative-boundary assertion is
immediate from (3). With edge multiplicity at most `r`, replace
`sum_i d_i(v) <= d(v)` by `<= r d(v)`. ∎

The uniform bound is sharp for every even `b`: in
`K_{b/2+2}`, take every edge as a separate two-vertex gadget. Each has
boundary `b`, and there are exactly `(b+2)n/4` of them. Disjoint unions
also attain equality. In particular, six edge gadgets in `K_4` attain the
`b=4` bound.

For actual four-port blocks, use their parameters `h=14`, `m=26`,
`Delta=4`, `b<=4` in (2). Any edge-disjoint family of such `F` copies,
with **full ambient** boundary at most four even if their vertices overlap,
has at most

\[
             \boxed{\frac{173}{676}n}\tag{5}
\]

members. This rules out superlinear amplification by counting one distinct
forced piece per such block, regardless of crossing or nested vertex sets.
It does **not** show that an arbitrary copy with boundary four retains the
port certificate: other ambient edges may lie inside its vertex set. Nor
does it handle a growing number of obligations per gadget unless their
constituent obligations also satisfy the hypotheses. Unbounded edge
multiplicity is another possible escape, but then additivity itself has to
be proved.

A second, simple nested-cut obstruction is useful. If a recursive tree
splits vertex sets into two nonempty disjoint parts, with at most `b`
crossing edges per split, and each leaf `J` has `tau(J)<=C|V(J)|`, then

\[
 \tau(G)\le Cn+b(\#\text{leaves}-1)\le(C+b)n. \tag{6}
\]

Decompose leaves and make each crossing edge a singleton; each edge is
charged at its unique split. For an even `G`, convert all singletons back
to cycles. This does not cover an arbitrary overlapping-separator
construction or an unresolved hard leaf.

## 3. Prime-cyclic amplification fails spectacularly

The next general device embeds **any** finite simple gadget `H` into a
circulant graph so that every gadget edge is used exactly once globally.

Let `h=|V(H)|>=4`, `m=|E(H)|`, and choose a prime `q>=h`. For
`0<=i<h`, define the integer labels

\[
 a_i=2qi+(i^2\bmod q),\qquad B=a_{h-1}.
\]

All nonzero **ordered** differences `a_i-a_j` are distinct. Indeed, if
`a_i-a_j=a_s-a_t`, the bounded remainders force `i-j=s-t`; reducing modulo
`q` then gives `i+j congruent to s+t (mod q)`. Together with `i-j=s-t`
and oddness of `q`, this gives `i congruent to s (mod q)`; since all indices
lie in `0,...,q-1`, it follows that `i=s,j=t`. The choice of the least prime
`q>=h` gives `B<4h^2` by Bertrand's postulate. For a prime `p>2B`, all
unordered differences remain distinct modulo `p` up to sign.

Let `D` be the `m` difference classes of the edges of `H` in the group
`F_p^*/{+1,-1}` of size `M=(p-1)/2`. Choose `r<=floor(M/m^2)` scale
classes greedily: after choosing `alpha`, forbid `alpha D D^{-1}`, at most
`m^2` classes. The greedy rule therefore always finds `r` scales. For each
chosen `alpha` and every `t in F_p`, take the copy

\[
 H_{\alpha,t}: i\longmapsto \alpha a_i+t.
\]

These `pr` copies have pairwise disjoint edges: distinct scales have
disjoint difference sets, while within a scale each difference corresponds
to a unique base edge and the `p` translates use all its edges once. Every
nonzero difference in `F_p` is a Hamilton step. Consequently their union
`G` is even and has the **exact** values

\[
 |V(G)|=p,\quad |E(G)|=pmr,\quad
 \boxed{\tau(G)=\phi(G)=mr}. \tag{7}
\]

The upper partition consists of the `mr` difference Hamilton cycles; the
lower bound is `|E(G)|/p`. In this particular partition each such cycle
contains one edge from **every one of the `p` copies in its scale layer**.
Thus it is maximally mixed, not an internal piece of a single gadget.

Apply this to `H=R_k`, so `h=14k` and `m=2h=28k`. Take `p` to be the
least prime greater than `2^h`, and

\[
 r=\left\lfloor\frac{p-1}{2m^2}\right\rfloor.
\]

Bertrand gives `2^h<p<2^(h+1)`, so `p>2B` for `h>=42`, and the family is
fully specified by finite least-prime and greedy choices. Writing `n=p`,

\[
\begin{aligned}
 h&=\Theta(\log n), & r&=\Theta(n/h^2),\\
 \#\{R_k\text{ copies}\}&=nr=\Theta(n^2/(\log n)^2),\\
 |E(G)|&=\Theta(n^2/\log n), &
 \tau(G)&=\Theta(n/\log n),\\
 \sum_{\alpha,t}\tau(H_{\alpha,t})
   &=nr(k+2)=\Theta(n^2/\log n). \tag{8}
\end{aligned}
\]

The last line is a **valid upper bound** obtained by decomposing gadgets
separately, not a lower bound. The true optimum in (7) is smaller by a
factor `n(k+2)/(28k) = Theta(n)`. Every copied `R_k` still has its own
fractional value 2 and integral value `k+2`; both its large gap and all its
edges are genuine. What fails is the inference that their local obligations
survive in the ambient graph. For example every 14-vertex block `S` now has

\[
 |\delta_G(S)|\ge14(2mr-13), \tag{9}
\]

because the ambient degree is `2mr`. Its original four-edge-cut proof
therefore does not apply.

### Small exact tests of mixing

* Two edge-disjoint copies of `R_3` on the **same 42 vertices** were found
  by a guided CP-SAT search. Four listed Hamilton cycles, checked directly in
  the script, partition their 168 edges. Thus their union has exact optimum
  `4`, not `5+5`. The six four-port block boundaries, previously all 4,
  become `[50,48,46,42,44,46]`.
* There is also an explicit 173-vertex cyclic example. In the vertex order
  `14i+v-1` for block `i` and port label `v`, the labels are

```text
0 172 168 100 1 90 35 105 41 51 171 116 145 86
115 170 72 155 161 88 2 82 7 60 148 6 10 143
47 141 56 125 45 122 104 129 135 146 169 121 93 167
```

  The 84 edge differences of `R_3` are all distinct modulo 173 up to sign;
  only differences 36 and 67 are missing. Its 173 translates are
  edge-disjoint and partition `K_173` minus the two corresponding Hamilton
  cycles. The graph has 14,532 edges and **exact** `tau=84`, whereas the
  sum of the 173 isolated `R_3` optima is 865. The three original blocks
  have ambient cut sizes `[2174,2174,2172]`, not 4.

In the CP-SAT search for a four-cycle partition of the isolated `R_3`, the
solver returned `UNKNOWN` at 90 seconds; that is **not** an infeasibility
certificate. The lower bound `tau(R_3)=5` comes from the proof in Section 1,
not from the timeout. The two-copy optimum 4 is certified by four explicit
cycles plus the edge-count lower bound.

## 4. A binary/chromatic overlay that still decomposes linearly

One might hope to defeat the prime construction by making every difference
an involution, so that single-difference Hamilton cycles disappear. The
following construction really does impose many binary cycle constraints,
but it is still linearly decomposable.

Let `H=R_k`, `h=14k`. Here is an explicit proper four-coloring by elements
of `F_2^3`. In the order `14i+v-1` for each block, use block patterns
`A, B, ..., B, C`, with `k-2` copies of `B`, where

```text
A = 0 1 2 4 1 0 0 1 1 2 2 4 1 0
B = 1 0 1 1 0 1 0 0 2 2 4 2 4 4
C = 1 0 1 1 0 1 2 0 0 2 2 2 0 4
```

Each pattern is proper on `F`, and the four connector types `A->B`,
`B->B`, `B->C`, `C->A` are proper; the script checks these finite facts.
All four colors occur, so write `q_c=4`. The first four vertices have
colors `0,1,2,4`, making the linear map below surjective.

In `F_2^h`, let `e_i` be the coordinate basis and let `f(e_i)=c_i`.
Put `K=ker f`, so `|K|=2^(h-3)`. For each `t in K`, take the copy
`H_t` on vertices `t+e_i`. If an edge of `H_t` equalled an edge of `H_s`,
uniqueness of the supports of `e_i+e_j` would give the same base edge and
either `s=t` or `s+t=e_i+e_j`. The latter is impossible because
`f(e_i+e_j)=c_i+c_j != 0`. Thus the copies are edge-disjoint. Their union
has exactly

\[
 N=q_c|K|,\qquad |E|=28k|K|,\qquad
 \sum_{t\in K}\tau(H_t)=\frac{k+2}{q_c}N=\Theta(N\log N). \tag{10}
\]

It is `q_c`-partite and even. Moreover, for every closed cycle `C`, if
`S_C` is the set of base edges whose directions occur an odd number of
times on `C`, then

\[
       \sum_{ij\in S_C}(e_i+e_j)=0. \tag{11}
\]

Equivalently, `S_C` is an even subgraph of the base ring. These are genuine
simultaneous parity restrictions, not a relaxation. Nevertheless:

**Theorem 4.** The binary overlay above has a cycle-only partition into at
most `9N` pieces. This bound has a completely elementary proof; Section 5
improves it using classical matroid and hypercube theorems.

**Proof.** The active vertices are the `q_c` cosets `e_{i_c}+K`, one for
each used color. For a fixed pair of colors, the base edges between them
form a bipartite graph of maximum degree 4. Partition its edges into at most
four matchings. This follows, for example, by adding dummy vertices and
parallel edges to make it 4-regular, using Hall's theorem to remove four
perfect matchings, then restricting back to the original edges.

Take one such base matching of `t>=1` edges. Relative to the two coset
representatives, each base edge has a voltage `v_s in K`. If `v_0` is the
first voltage, the vectors `v_s+v_0`, `s>0`, are linearly independent:
each contains a coordinate belonging to its own base edge and no other,
since the base edges form a matching. After relabelling one side by `v_0`,
the lifted matching class is a disjoint union of hypercubes `Q_t` on
`2|K|` vertices in total.

We use the following completely elementary cube bound:

> Every `Q_t`, `t>=1`, has a cycle/edge partition with at most
> `(3/4) 2^t` pieces. If `t` is even, it has an all-cycle partition with
> `(2^t+8)/12` cycles, one Hamiltonian.

For `Q_2` use its 4-cycle. For even `t>=4`, take the previous partition of
`Q_{t-2}`, choose one Hamilton cycle of length `L`, and view
`Q_t=Q_{t-2} square C_4`. The chosen cycle times `C_4` decomposes into two
Hamilton cycles; the other cycles are copied to the four layers. This gives
`F(t)=4F(t-2)-2=(2^t+8)/12`. To see the two-cycle torus partition directly,
write its vertices `(i,j) in Z_L x Z_4`, `L` even. Color the horizontal
edge `(i,j)(i+1,j)` red when `i` is even for `j=0,1,2`, and when `i` is
odd for `j=3`; color the vertical edge `(i,j)(i,j+1)` red when `i,j` have
the same parity. All remaining edges are blue. Each color is 2-regular.
Starting at `(2r,0)`, each color advances in eight steps to `(2r+2,0)`;
for red the seven intermediate vertices are

```text
(2r+1,0) (2r+1,3) (2r+2,3) (2r+2,2)
(2r+3,2) (2r+3,1) (2r+2,1)
```

and for blue they are

```text
(2r,3) (2r+1,3) (2r+1,2) (2r+2,2)
(2r+2,1) (2r+1,1) (2r+1,0).
```

These walks visit all `4L` vertices once. For odd `t>=3`, remove one
coordinate matching and decompose the two copies of `Q_{t-1}`; this costs
at most `(3/4)2^t`. For `t=1` use its one edge.

Thus each lifted base-matching class costs at most `(3/4)2|K|=3|K|/2`
pieces. There are at most `4 binom(q_c,2)` classes, so the total is at most

\[
 \frac32\cdot4\binom{q_c}{2}|K|
 =3(q_c-1)N=9N.
\]

The singleton remainder is even, because the entire overlay is even, and
may be replaced by cycles without increasing the number of pieces. ∎

For a fully materialized test, the script uses the 15-vertex `L(P)` seed
(which has `phi=2`, `tau=3`) rather than a 42-bit ambient space. It checks
4,096 edge-disjoint copies, 20,480 active vertices and 122,880 edges, and
actually constructs 16,152 edge-disjoint cycles covering all edges. It also
checks the independent-voltage property for `R_k`, `k=3,4,5`, and the
hypercube decomposition in dimensions 1 through 9.

## 5. A general binary-Cayley amplification obstruction

The following result is stronger than the matching-class argument above. It
uses two classical results, both stated in the proof: the matroid union
rank criterion and Hamilton decomposability of even-dimensional hypercubes.

**Lemma 5A (binary Cayley graph).** Let `V=F_2^d`, `n=|V|`, and let
`S subset V\{0}` be a set of distinct generators of **even** size. Then the
simple Cayley graph `Cay(V,S)` has a cycle-only partition into at most
`3n/2` cycles. If there is a linear functional `lambda` with
`lambda(s)=1` for all `s in S`, it has a cycle-only partition into at most
`n` cycles. For odd `|S|`, the corresponding cycle/edge bounds are `2n`
and `3n/2`, respectively.

The second hypothesis is equivalent to the Cayley graph being bipartite:
an odd dependence among the generators would give an odd closed walk, and
in the absence of such a dependence the assignment `lambda(s)=1` extends
linearly from the span of `S` to `V`. Empty generator sets require no pieces.

**Proof.** An independent generator set of even size `t` induces a disjoint
union of `Q_t` components. The classical even-cube Hamilton decomposition
(also cited in Section 6) gives `t/2` cycles per component, hence a cost of
exactly

\[
                  n\frac{t}{2^{t+1}}.                         \tag{B1}
\]

It remains to partition `S` into suitably large even independent sets. We
use this form of the **matroid union theorem**: if matroids `M_i` on a common
finite ground set have rank functions `r_i`, the ground set is a union of
sets independent in the respective `M_i` exactly when
`|X|<=sum_i r_i(X)` for every subset `X`; see
`/corpus/src/1302.3811/1302.3811.tex:47-55`. For completeness, the criterion
can be proved by induction: split at a nonempty proper tight subset, using
restriction and contraction; if there is no such subset, every proper
nonempty subset has at least one unit of slack, so contract any element
that is a nonloop in one matroid and apply induction.

Let `m=|S|>=2` be even, take an even `t>=2`, and write
`m=ell*t+r`, `0<=r<t`. Thus `r` is even. Apply matroid union to `ell`
rank-`t` truncations and one rank-`r` truncation of the binary linear
matroid on `S`. If `X subset S` has rank `s`, their total rank on `X` is

\[
              \ell\min(t,s)+\min(r,s).                         \tag{B2}
\]

For `s>=t` this is `m`. For `s<t`, it is at least `ell*s`. In the general
case `|X|<=2^s-1`; in the affine-hyperplane case `|X|<=2^(s-1)` because
`lambda` is nonzero on the span of `X`. The ratios `(2^s-1)/s` and
`2^(s-1)/s` are nondecreasing. It therefore suffices, respectively, that

\[
 \ell(t-1)\ge 2^{t-1}-1
 \quad\text{or}\quad
 \ell(t-1)\ge 2^{t-2}.                                         \tag{B3}
\]

When (B3) holds, matroid union gives independent groups of sizes
`t,...,t,r`: their capacities sum to `m`, so a cover of all `m` elements
must be disjoint and fill every capacity. Omit the last group when `r=0`.
Since nonzero `r` is even, its contribution in (B1) is at most `n/4`.

For the general case choose the **largest even** `t>=2` for which the
first inequality in (B3) holds. The choice `t=2` is feasible and the
maximum exists because the condition fails once `t>m`. By maximality, with
`a=floor(m/(t+2))`,

\[
 a(t+1)<2^{t+1}-1,\quad\text{hence}\quad
 a(t+1)\le2^{t+1}-2.
\]

Write `m=a(t+2)+b`, `0<=b<=t+1`. If `r=0`, this implies

\[
 m\le\frac{t+2}{t+1}(2^{t+1}-2)+t+1\le3\,2^t.
\]

If `r>=2`, it implies

\[
 m-r\le\frac{t+2}{t+1}(2^{t+1}-2)+t-1\le5\,2^{t-1}.
\]

The last inequalities are direct for `t=2`; for `t>=4` they follow from
`2^(t-1)>=t+1`. Explicitly, after multiplying by `t+1`, the respective
differences are `2^t(t-1)-t^2+3` and
`2^(t-1)(t-3)-t^2+2t+5`, both nonnegative. Using (B1), the first case costs
at most `3n/2`; the second costs at most `5n/4+n/4=3n/2`.

For the affine case put `d_0=floor(log_2 m)` and use the following adaptive
choice:

* if `d_0` is odd, take `t=d_0+1`;
* if `d_0` is even and `m <= (3/2)2^d_0`, take `t=d_0`;
* if `d_0` is even and `m > (3/2)2^d_0`, take `t=d_0+2`.

All three values are even and at least 2. In the first two cases,
`m>=2^(t-1)`, and

\[
 \left\lfloor\frac{2^{t-1}}t\right\rfloor(t-1)\ge2^{t-2}.
\]

For `t=2,4` this is direct; for `t>=6`, the left side is at least
`(2^(t-1)/t-1)(t-1)`, which is at least `2^(t-2)` because
`2^(t-2)>=2t`. In the third case, `d_0=2` is impossible; for `d_0=4`,
`m>=26` and `ell(t-1)>=4*5>=16`. For even `d_0>=6`,

\[
 \ell(d_0+1)>
 \left(\frac{3\,2^{d_0-1}}{d_0+2}-1\right)(d_0+1)
 \ge2^{d_0}=2^{t-2},
\]

since `2^(d_0-1)(d_0-1)>=(d_0+1)(d_0+2)`. Thus (B3) always holds.
The large-group cost `nm/2^(t+1)` is respectively `<n/2`, `<=3n/4`,
and `<n/4` in the three cases. Adding at most `n/4` for the remainder
proves the `n` bound. For odd `m`, remove one generator: its edges form a
matching of `n/2` singleton edges, and the remaining degree is even. ∎

**Theorem 5B (bounded-orbit barrier).** Let a finite simple graph `G` admit
a free action by an elementary abelian 2-group with `q>=1` vertex orbits.
Then

\[
             \boxed{\tau(G)\le\frac{3q+1}{2}|V(G)|.}           \tag{B4}
\]

If `G` is even, the partition can be chosen to contain cycles only.
Consequently no sequence with bounded `q` can refute Erdős 184, regardless
of how many gadgets overlap inside those orbits.

**Proof.** Write the acting group as `K`, with `|K|=a`, and identify each
orbit with a `K`-torsor. Inside an orbit, translation-invariant edges form a
binary Cayley graph, costing at most `2a` pieces by Lemma 5A. Between two
orbits, translation-invariant edges are a union of distinct voltage
matchings; identifying the two orbits with `F_2 x K` gives a bipartite
binary Cayley graph, costing at most `3a` pieces. Decompose these edge sets
separately. The total is

\[
 2qa+3\binom q2a
 =\frac{3q+1}{2}\,qa,
\]

which is (B4), since `qa=|V(G)|`. For an even `G`, the union of the
singleton edges is even and can be repartitioned into cycles without
increasing the piece count. Degree-zero Cayley pieces contribute nothing. ∎

There is a useful refinement when `G` is even and there are **no edges
inside the orbits**. In each orbit pair, first remove one voltage matching
if its degree is odd, then apply the `n` bound of Lemma 5A to the remaining
`2a` vertices. The removed matchings form an even graph on the `q` orbit
labels. Its simple color cycles lift to at most `a` graph cycles each.
For `q=4` that even label graph is empty or a single triangle or 4-cycle,
so

\[
             \boxed{\tau(G)\le\tfrac{13}{4}|V(G)|.}            \tag{B5}
\]

For a general fixed `q`, the same argument gives at most
`[2 binom(q,2)+floor(binom(q,2)/3)]a` cycles. These are unconditional
bounds, not an appeal to the open Hamilton-decomposition conjecture for
arbitrary abelian Cayley graphs.

The verifier constructs actual independent-group partitions for 49,397
small or deterministic-random binary sets, checks 5,238 integer threshold
instances, and explicitly decomposes two 64-vertex Cayley graphs: one
with 62 arbitrary generators into 46 cycles, and one with 32 affine
hyperplane generators into 31 cycles. It also materializes partitions of
96 deterministic examples with one to four free binary-group orbits,
including edges both inside and between orbits; 59 are even and are checked
cycle-only. It separately checks Hamilton partitions of `Q_2`, `Q_4` and
`Q_6` edge by edge. These tests are not used in place of the infinite proof.

### Odd-prime transitive overlays

**Theorem 5C.** If `p` is any odd prime, every finite simple undirected
Cayley graph on `F_p^d` has a cycle-only partition into at most `n=p^d`
cycles. The constant is uniform in both `p` and `d`.

**Proof.** Choose one representative from each antipodal pair of nonzero
generators, and let `m` be the number of representatives. The empty graph
is trivial. Choose the largest `t>=1` such that

\[
 \left\lfloor\frac mt\right\rfloor(t-1)
 \ge\frac{p^{t-1}-1}{2}.                                      \tag{B7}
\]

The condition holds for `t=1` and fails for `t>m`. Write `m=ell*t+r`,
`0<=r<t`. If `X` has `p`-linear rank `s`, its representatives lie in a
space with at most `(p^s-1)/2` antipodal pairs. Since
`(p^s-1)/s` increases with `s`, (B7) and the matroid-union criterion (B2)
give independent groups of sizes `t,...,t,r`, omitting `r=0`.

For an independent group of size `u`, its generator edges induce disjoint
copies of the Cartesian product `C_p^u`. The classical product-of-cycles
Hamilton decomposition gives `u` Hamilton cycles per component, so its
cost is exactly `n*u/p^u`. It remains to show

\[
       \frac{\ell t}{p^t}+\frac r{p^r}\le1,                   \tag{B8}
\]

where the last term is zero for `r=0`.

By maximality, if `a=floor(m/(t+1))` and
`m=a(t+1)+b`, `0<=b<=t`, then

\[
             at<\frac{p^t-1}{2},\qquad
             at\le\frac{p^t-3}{2}.                            \tag{B9}
\]

If `t=1`, this gives `m<=p-2`, and (B8) is immediate. Suppose `t>=2`.
If `r=0`, (B9) and `b<=t` give `m<=p^t`: after multiplying by `2t`, this
follows from `(t-1)p^t>=2t^2-3t-3`, which holds since
`p^t>=3^t>=2t+1`.

If `r>=1`, (B9) gives `m-r<=m-1<=a(t+1)+t-1`. Consequently
`m-r<=(p-1)p^(t-1)`: after multiplying by `2t`, this follows from

\[
 p^{t-1}\big((t-1)p-2t\big)\ge(2t+1)(t-3).                   \tag{B10}
\]

For `t=2`, (B10) is immediate for `p=3` and for `p>=5`. For `t>=3`, its
left coefficient is at least `t-3`, while `p^(t-1)>=2t+1`. Therefore the
large-group term in (B8) is at most `(p-1)/p`, and the remainder term is
at most `1/p` because `r<=p^(r-1)`. This proves (B8) and the theorem. ∎

Combining Theorem 5C and Lemma 5A, **all** simple Cayley graphs on
finite elementary abelian groups of prime exponent have `tau<=2n`, with a
cycle-only `n` bound when `p` is odd. This is much weaker than requiring a
Hamilton decomposition of the entire Cayley graph, and does not assume the
open Alspach conjecture.

The verifier checks 12,286 actual odd-prime matroid partitions and 25,298
integer threshold cases, and explicitly partitions the 81-vertex `p=3`
example with 19 antipodal generator pairs into 81 cycles. It also constructs
12 Hamilton cycles for `K_25` and 24 for `K_49`, proving those finite
optima by the edge-count lower bound. Product-of-cycles templates are
checked edge by edge; no optimization status is used as a proof.

## 6. A compressed finite-field overlay, now ruled out

The uncompressed binary graph has `N=Theta(2^h)`, so its `h` independent
coordinate constraints come with exponentially many vertices. To reuse
vertices more aggressively, use the Sidon set

\[
          A=\{(x,x^3):x\in\mathbb F_Q\}\subseteq\mathbb F_Q^2,
          \qquad Q=2^r. \tag{12}
\]

It is Sidon in characteristic 2: if `a_x+a_y=a_u+a_v` with `x!=y`, then
`s=x+y=u+v!=0`, and
`x^3+y^3=s^3+sxy` determines `xy=uv`. Hence the unordered pairs are equal
as roots of `z^2+sz+xy`.

Use the same explicit four-coloring of `R_k`. Let `M` be its largest
color-class size, let `Q` be the least power of 2 with `Q>=8M`, and take the
lexicographically first monic irreducible polynomial of degree `r` to
represent the field. Assign distinct `x_i` whose first three coordinate bits
are `c_i`, using the remaining bits in increasing vertex order. This is
possible since `Q/8>=M`. Put `a_i=(x_i,x_i^3)` and let
`f:F_Q^2 -> F_2^3` extract those first three bits of the first coordinate.
Again `K=ker f` has order `Q^2/8`, and form all copies `t+a_i`, `t in K`.
Sidon uniqueness and `f(a_i+a_j)=c_i+c_j!=0` prove that their edges are
pairwise disjoint. With `q_c` used colors and `N=q_c Q^2/8`,

\[
\begin{aligned}
 &N=\Theta(k^2),\qquad |E|=28kQ^2/8=\Theta(N^{3/2}),\\
 &\#\text{copies}=Q^2/8=N/q_c,\qquad
 \sum_t\tau(R_k)=\frac{k+2}{q_c}N=\Theta(N^{3/2}). \tag{13}
\end{aligned}
\]

The graph is simple, even, and four-partite, with `q_c=4`. The local sum
in (13) is, again, an **upper bound only**. Its immediate edge-count lower
bound is

\[
       \tau(G)\ge\left\lceil\frac{28k}{q_c}\right\rceil
       =7k=\Omega(\sqrt N), \tag{14}
\]

which is sublinear. The translations by `K` act freely with four orbits,
and there are no edges inside an orbit. Thus Theorem 5B already gives
`tau(G)<=13N/4`; the sharper `25N/8` bound is proved below. In particular,
this compressed overlay is **not** a counterexample. The general
Conlon–Fox–Sudakov theorem gives a weaker separate `O(N log log k)` upper
bound; see `/corpus/src/1310.0632/1310.0632.tex:28-30`.

For every global cycle, the set `T` of base vertices incident to an odd
number of its odd-occurring direction labels satisfies
`sum_{i in T} a_i=0`. The Sidon property rules out `|T|=2` and `|T|=4`, so
`T` is empty or has at least six elements. Also each color contributes an
even number of elements to `T`: the projected closed color walk uses an
even number of edges incident to each color. This is weaker than (11). The verified
`k=3` graph even contains a simple 41-cycle with
`T={0,1,5,25,33,38}`, so the stronger uncompressed even-subgraph constraint
is genuinely lost. The cycle's vertices are listed in the verifier.

### Exact reduction to cubelike pieces

For a fixed pair of colors `a,b`, choose a representative `i_c` in each
color and define the voltage of base edge `ij` by

\[
  v_{ij}=a_i+a_j+a_{i_a}+a_{i_b}\in K.
\]

The corresponding lifted graph between the two cosets is the Cayley graph
on `F_2 x K` with generators `(1,v_{ij})`. Its components are connected
**bipartite cubelike graphs**. Different base edges give distinct generators.
This is an exact reduction, not a claim that those components have
Hamilton decompositions.

The numbers of base edges between the six color pairs are, by inspection
of the four-color block patterns,

| color pair | 01 | 02 | 04 | 12 | 14 | 24 |
|:---:|---:|---:|---:|---:|---:|---:|
| number | `7k+5` | `5k+3` | `4k-4` | `4k+4` | `5k-5` | `3k-3` |

Each increment of `k` adds one `B` block and one `B->B` connector, so
these counts are affine in `k`; the checked `k=3,4` values certify the
formulas for all `k>=3`.

If `k` is odd, all six numbers are even. If `k` is even, precisely the
pairs `01,02,14,24` are odd, and each has at least two distinct voltage
generators. Remove one matching from each odd pair. Lemma 5A partitions
each of the six remaining even bipartite Cayley graphs into at most
`2|K|` cycles. For even `k`, choose the four removed matchings so their
voltage sum is nonzero: after fixing three, at most one of two distinct
choices on the fourth pair can make the sum zero. These matchings form a
4-color cycle whose lift is `|K|/2` cycles of length 8. For odd `k` there
is no residual. Since `N=4|K|`, this proves the unconditional bound

\[
 \boxed{\tau(G)\le
 \begin{cases}3N,&k\text{ odd},\\ (25/8)N,&k\text{ even}.
 \end{cases}}                                                  \tag{B6}
\]

Exactly the same argument also applies to the uncompressed binary overlay
of Section 4. The finite tests below explicitly materialize both an odd and
an even case, including the nonzero-voltage residual cycles.

For a potentially better upper bound, partition each generator set into even-sized
linearly independent sets and at most one leftover generator. This is
always possible: while at least two generators remain, greedily choose a
basis and, if it has odd size, remove one chosen generator before taking
the group. Distinct vectors with first coordinate 1 are pairwise independent.
A size-`t` group induces disjoint copies of `Q_t`. The leftover color-pair
graph is even, because the original graph and all removed groups are even.
Decompose this four-vertex graph into cycles. A residual color cycle
with total voltage zero lifts to `|K|` cycles; with nonzero voltage it lifts
to `|K|/2` cycles, because the voltage has order 2.

The classical theorem that `Q_t` for even `t` has a Hamilton decomposition
follows from the Hamilton decomposition of products of cycles; see
`/corpus/src/1905.10114/1905.10114.tex:103-109` or
`/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
It yields the following **certified upper bound** for any such grouping:

\[
 \frac{\tau(G)}N\le \frac1{q_c}
 \left[\sum_{\text{even independent groups }j}\frac{t_j}{2^{t_j}}
 +\sum_{\text{residual color cycles }D}
    \begin{cases}1,&\nu(D)=0,\\ 1/2,&\nu(D)\ne0.\end{cases}\right]. \tag{15}
\]

The matroid-union argument in Section 5 supplies an all-`k` choice of such
groups with a uniformly bounded right-hand side, proving (B6). The greedy
grouping used in the table below may give a smaller bound on particular
instances, but its finite behavior is not used to prove (B6).

For comparison, a stronger **conditional** bound would follow if every
connected positive-even-degree bipartite Cayley graph on an elementary
abelian 2-group had a Hamilton decomposition: then this family would satisfy
`tau(G)<=9N/4`. Indeed, on each color pair remove one matching if its
degree is odd, costing `|K|` singleton edges. Each positive-even-degree
regular bipartite component of degree `d` has at least `2d` vertices, so
its Hamilton decomposition costs at most `|K|/2` cycles over all components.
Degree-zero components contribute nothing. There are six pairs, giving at
most `9|K|=9N/4` pieces; evenness removes singletons. This
Hamilton-decomposition premise is **not assumed to be proved**, and (B6)
does not depend on it.

### Tests, not asymptotic extrapolations

For `k=3`, the field is `F_128` with polynomial `x^7+x+1`. The active graph
has `N=8192`, 2,048 edge-disjoint copies of `R_3`, and 172,032 edges. The
isolated-gadget sum is 10,240, whereas the verifier explicitly constructs
and checks a partition into **4,368 cycles**. The checked independent
vectors together with the even-cube Hamilton theorem improve the upper bound
to 2,028, so `21<=tau(G)<=2028`; no optimum is claimed. Both are feasible
upper bounds, not greedy lower bounds.

The new balanced-group proof itself is also materialized edge by edge.
For `k=3` it produces 13,056 cycles, a valid but weaker certificate than
4,368. For `k=4`, with `N=32,768`, 8,192 ring copies and 917,504 edges,
it produces **57,088 cycles**, including the 4,096 eight-cycles in the
nonzero-voltage residual lift. Both materializations use explicit checked
Hamilton decompositions of `Q_2`, `Q_4`, and `Q_6`; no solver is needed to
verify them.

The script also checks the field/Sidon labels and independent-generator
ranks symbolically for the following values. The last column is the valid
upper bound (15), using the classical even-cube Hamilton theorem; the
large graphs are **not** explicitly materialized or solved.

| `k` | active `N` | isolated sum / `N` | RHS of (15) |
|---:|---:|---:|---:|
| 3 | 8,192 | 1.25 | 0.2476 |
| 5 | 32,768 | 1.75 | 0.4684 |
| 10 | 131,072 | 3.00 | 0.3403 |
| 40 | 2,097,152 | 10.50 | 0.3840 |
| 80 | 8,388,608 | 20.50 | 0.7376 |
| 160 | 33,554,432 | 40.50 | 0.7549 |

These table entries are evidence of additional mixing in the tested instances
only; the all-`k` uniform bound is proved separately in (B6), not by
extrapolation. The script also reports a fully elementary cube upper bound,
which is weaker and itself grows in these tests.

## 7. Verification and the remaining problem

Run from `/workspace/leanproject`:

```text
python3 Submission/Amplification184Verify.py
```

The program checks the Petersen and port facts by exhaustive finite
Hamilton-cycle enumeration, ring upper decompositions and fractional
certificates, the 42- and 173-vertex examples, all translated edges of the
7,069-vertex Sidon example, a two-scale packing, and the degree-charge
inequality for 50,342 connected subgraphs of all graphs on 2 through 5
vertices. It also checks the explicit hypercube and binary-matroid
partitions, materializes the uncompressed `L(P)` overlay and compressed
`k=3,4` overlays, and checks every edge of their displayed partitions.
The infinite theorems do not rely on solver infeasibility, floating-point
optimization, or on extrapolating these tests.

For ordinary signed cycle/edge LP dual weights, Pyber's cover theorem
already gives an `O(n)` bound: discard negative edges and cover the
positive-edge subgraph by at most `n` cycles and edges. Each cover piece
has dual weight at most 1, and its edges have positive weight, so the total
positive weight—and hence the original dual objective—is at most `n`.
Thus even the unbounded local LP gap in (1) does not by itself provide a
superlinear lower certificate. The unresolved task is to find genuinely additive
**integral** constraints that survive the large ambient boundaries and
mixed cycles above, or to prove that these and other possible overlaps can
always be rounded in `O(n)`. Nothing here resolves that task.
