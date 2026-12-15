# Erdős 184: telescoping separators, sampled routers, and the remaining core

## Status

This note **does not prove or disprove** Erdős 184. In particular, it does not
change or fill either `sorry` in `Submission/Spec.lean`. Its graph-theoretic
results are paper arguments, not Lean proofs. The abstract separator-recursion
arithmetic is separately machine-checked in `HierarchyPotential184.lean`.
The all-bipartite estimate used below is the result of
`RainbowRounding184Research.md`, subject to the independently documented
audit in `RainbowRounding184Audit.md` and its cited Pyber-cover and permutation
local-lemma inputs. We also use the established theorems explicitly listed in
Section 1. We do **not** assume a universal cycle-decomposition lemma.

The main results are:

* A strengthened random-reservoir argument gives a linear partition when
  `h(G) >= 128 n^(7/9) F(n)^(4/9)`. This improves the exponent `4/5` in
  `GlobalPathRouter184Research.md`; it is still a sublinear-expansion **class
  theorem**, not a theorem about arbitrary graphs. Its short-connector scale
  `sqrt(n/h)` is generally best possible up to constants.
* For every fixed vertex connectivity `k` and interface budget `D>C_b`, there is a
  universal recursion with **combined** peeled and leaf vertex mass at most
  `k n`. It uses actual boundary partitions, permits cycles to mix original
  strength levels, and leaves only explicitly characterized `k`-connected
  cores. A version of the core characterization is purely structural and
  contains no unknown `tau` condition. A core of order `m` remains outside
  the proved good class after deletion of up to `Omega(m/F(m))` arbitrary
  vertices. A uniform linear theorem on the core class is **equivalent** to
  the original conjecture; it is not proved here.
* If the conjecture is false, then either bipartite graphs have unbounded
  normalized partition number, with witnesses necessarily outside the audited
  unbalanced range, or there are increasingly vertex-connected superlinear
  cores for which **every large induced subgraph** fails a specified collection
  of proved sparse, router, product, and strength-cell certificates. The cores
  are weakly expanding at the new `7/9` scale. Independently, every hypothetical
  superlinear family stays superlinear after arbitrary deletion of
  `O(n/F(n))` vertices and `O(n)` edges. This is a precise necessary
  alternative, not an asserted counterexample.
* A Hamming product remains linearly decomposable if all edges incident to a
  sufficiently small coordinate box are changed arbitrarily. This includes a
  4-connected graph with a four-edge cut around the box which still defeats
  fixed-density pieces plus a hereditary sparse remainder.
* A strength-hierarchy example shows that rank, one-level maximum degree, and
  the usual strong-child capacity cannot by themselves pay for a local cover,
  even with growing vertex connectivity. Its unrestricted partition is linear.
  A separate exact fractional 2-factor example explains why selecting or
  integer-combining a prescribed optimal cycle support is not an automatic
  rounding argument.

All constants in the structural reductions below are independent of the input
graph once the displayed parameters are fixed. No claim of efficient
recognition of the exceptional class is made.

## 1. Notation and established inputs

For a finite simple graph `G`, let `tau(G)` be the minimum number of simple
cycles and singleton edges whose **edge sets partition** `E(G)`. A cycle is
always a simple cycle; a closed trail or a quotient digon is not being counted
as one. Write `n=|V(G)|`, and for `t>=2` define

\[
 F(t)=[\log_2(2t)]^5[\ln(2\log_2(2t))]^6,
 \qquad F(0)=F(1)=1.
\]

`F` is nondecreasing, and `F(t)` is polylogarithmic. The audited estimate
provides an absolute `C_b>=1` such that, for **either** choice of the two
bipartition sides of sizes `t,N`,

\[
 \tau(B)\le C_b\{N+tF(t)\}.                                  \tag{1}
\]

The zero- and one-vertex cases are immediate. The other established inputs are:

1. Lovász's edge partition of a `v`-vertex simple graph into at most `v/2`
   paths and cycles; see CFS, `/corpus/src/1310.0632/1310.0632.tex:10-16`.
2. For fixed positive parameters, CFS's linear partition theorems for
   hereditary sparse graphs and for graphs of linear minimum degree; see the
   same source at `:41-45` and `:212-234`.
3. Walecki's Hamilton decomposition of a complete graph, with one perfect
   matching left when its order is even. The Cartesian product of any finite
   collection of **individual simple cycles** has a Hamilton decomposition
   (Alspach--Godsil; explicitly stated in
   `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`).
   We do not assume the much more general Bermond product conjecture.
4. The bounded-congestion routing and endpoint-trimming arguments in
   `GlobalPathRouter184Research.md`, whose needed form is also proved below.

A graph `R` on at most `n` vertices with a vertex cover `U`, `|U|=t`, satisfies

\[
 \tau(R)\le C_0\{n+tF(t)\}.                                  \tag{2}
\]

Indeed, apply (1) between `U` and its complement, and apply the elementary
`O(t log(2t))` longest-cycle partition to `R[U]`; this is absorbed by
`tF(t)`. The elementary bound follows by removing a cycle of length at least
`m/t` while the residual on `t` vertices has `m>t` edges, charging at most
`t` cycles per dyadic range, then using singletons. Equation (2) is hereditary
under **arbitrary edge deletions**, since `U` remains a vertex cover. The
cases `t<=1` need no inside-`U` argument.

This also gives an unconditional resilience statement for any hypothetical
hard sequence. If `R subset V(G)` has order `t`, and `E'` is any set of edges
of `G-R`, partition `G-R-E'`, use `E'` as singletons, and apply (2) to all
edges incident to `R`. Thus

\[
 \tau(G-R-E')\ge \tau(G)-C_0\{n+tF(t)\}-|E'|.                \tag{2a}
\]

In particular, if `tau(G_j)/n_j -> infinity`, then uniformly after deleting
any `t` vertices with `tF(t)<=n_j` and any fixed multiple of `n_j` additional
edges, the remaining graphs still have normalized partition number tending
to infinity. For instance, deleting any `floor(n_j/F(n_j))` vertices is
allowed. Here `n_j -> infinity` because `tau(G_j)<=binom(n_j,2)`. The
remaining order is positive for large `j`: if `t>=n_j/2`, then `tF(t)>n_j`
eventually. Inequality (2a) is about actual partitions and does not assert
that `tau` is monotone under arbitrary deletions.

For `n>=2`, write

\[
 h(G)=\min_{1\le |S|\le n/2}{e_G(S,V(G)\setminus S)\over |S|}.
\]

The numerator counts actual edges, not vertex expansion or a quotient cut.

## 2. A `7/9` high-expansion router

### 2.1. Two-round layer growth

Let `G` have `n>=2` vertices and edge expansion at least `s>0`. Simplicity
gives `s<=n-1`, and singleton cuts give `delta(G)>=s`. Fix a root `x` and put
`N_1={x} union N_G(x)`. As long as `|N_i|<3n/4`, set

\[
 M_i=\{z\notin N_i:d_G(z,N_i)\ge s|N_i|/(4n)\},\qquad
 N_{i+1}=N_i\cup M_i.                                         \tag{3}
\]

The construction is deterministic once `G,s,x` are fixed. If `a=|N_i|` and
`c=n-a`, the vertices outside `N_i union M_i` account for at most
`sac/(4n)<=s min(a,c)/4` edges of the cut. Thus `M_i` is nonempty.

For `i>=2`, vertices outside `N_i` were rejected at the preceding round, so
`e(N_{i-1},V\N_i)<=s|N_{i-1}|c/(4n)<=sac/(4n)`. Discarding these edges and
the edges from `N_i` to `V\(N_i union M_i)` from the cut of `N_i`, with
possible double subtraction, gives

\[
 e(M_{i-1},M_i)\ge {s\over2}\min(a,c)\ge {sa\over6}.       \tag{4}
\]

The last inequality uses `a<3n/4`. By simplicity and AM--GM,

\[
 |M_{i-1}|+|M_i|\ge\sqrt{2sa/3}.                             \tag{5}
\]

Let `u=|N_{i-1}|`. Since `u>=|N_1|>=s`, (5) and
`sqrt(2/3)>=7/9` imply

\[
 |N_{i+1}|-u\ge {7\over9}\sqrt{su}
 \ge {2\over3}\sqrt{su}+{s\over9},\qquad
 \sqrt{|N_{i+1}|}\ge\sqrt u+{\sqrt s\over3}.               \tag{6}
\]

Apply this to disjoint pairs of additions. If `K` additions are made before
reaching a terminal set `N^*(x)` of order at least `3n/4`, then

\[
 K\le 6\sqrt{n/s}+1.                                         \tag{7}
\]

Moreover every `z in M_i` has at least `s^2/(4n)` neighbors in `N_i`, and
`|N^*(a) intersect N^*(b)|>=n/2` for every pair of roots.

### 2.2. A sampled core robust to *all* bounded faults

**Lemma 1.** Let `0<q<=1` and suppose

\[
 q s^{9/4}\ge4096 n^{7/4}.                                  \tag{8}
\]

Put

\[
 \ell=\lceil32\sqrt{n/s}\rceil,\quad
 H=\lceil\sqrt{n\ell}\rceil,\quad
 b={qs^2\over8n}.                                             \tag{9}
\]

There is a set `U` with `|U|<=2qn` such that every vertex of `G` has at least
`qs/2>=2 ceil(sqrt(n))` neighbors in `U`. In addition, for all distinct
`a,b in U`, all `F_fault subset E(G[U])` of maximum degree at most `3H`, and
all `W subset U` of order at most `H`, there is a simple `a`--`b` path in
`G[U]-F_fault`, of length at most `ell`, whose internal vertices avoid `W`.

**Proof.** Sample every vertex independently with probability `q`. Chernoff
bounds and a union bound over all roots and pairs imply positive probability
of simultaneously having

\[
\begin{aligned}
 |U|&\le 2qn,\\
 |N_G(v)\cap U|&\ge qs/2 &&(v\in V),\\
 |N_G(z)\cap N_i\cap U|&\ge b &&(z\in M_i,\text{ every root}),\\
 |N^*(a)\cap N^*(b)\cap U|&\ge qn/4 &&(a\ne b).
\end{aligned}                                                \tag{10}
\]

For example, the failure probability is at most

\[
 e^{-qn/3}+ne^{-qs/8}+n^2e^{-qs^2/(32n)}+n^2e^{-qn/16}.
\]

There are at most `n^2` root/layer-vertex requirements because a vertex
enters at most one `M_i` for each root. From (8) and `s<=n`,
`qs^2/n>=4096 sqrt(n)`; also `qn>=qs>=qs^2/n`. The displayed failure bound is
less than 1, e.g. it is at most `4n^2 exp(-128 sqrt(n))<1`. In particular
`qs/2>=2 ceil(sqrt(n))`.

Write `X=n^(3/4)s^(-1/4)`. Since `n/s>=1`, the ceilings in (9) give

\[
 H\le (\sqrt{33}+1)X<7X,\quad H\ge\lceil\sqrt n\rceil,
 \quad b\ge512X>40H,\quad qn/4\ge b.                       \tag{11}
\]

The bound on `b` follows directly from (8); the last inequality uses `s<=n`.
Fix `U` satisfying (10). Given `a,b,F_fault,W`, let

\[
 T=W\cup N_{F_{\rm fault}}(a)\cup N_{F_{\rm fault}}(b)\cup\{a,b\}.
\]

Then `|T|<=7H+2<=9H`. Choose `z` in the sampled intersection in (10) outside
`T`, possible by (11). From `z`, descend the layers for root `a`: when the
current vertex belongs to `M_i`, choose a neighbor in `N_i intersect U`
outside `T` and not joined to it by a fault edge. At most `|T|+3H<=12H<b`
candidates are forbidden, and the layer index strictly decreases. When the
walk reaches `N_1(a)`, its current vertex is not `a` and is not a fault
neighbor of `a`, so take the final edge to `a`. Do the same for `b` using the
same `z`.

Each root walk has length at most `K+1`, so their concatenation has length at
most `12 sqrt(n/s)+4<=16 sqrt(n/s)<=ell`. It avoids fault edges; all of its
internal vertices avoid `W`, including when `a` or `b` lies in `W`, because
both roots were excluded from `T` at internal steps. Loop-erasure gives the
required actual simple path, without increasing its length. This construction
works for **every** fault set after the one sampling; there is no union bound
over fault sets. ∎

### 2.3. Closing actual Lovász paths

For completeness, here is the relevant router accounting. Apply Lovász to
`G[V\U]`: it gives at most `n/2` cycles and nontrivial paths in total. Put
`r=ceil(sqrt(n))`. By trimming first edges into singleton pieces, one can
make every vertex an endpoint of at most `r` remaining paths, using at most
`n` singletons. If an overloaded vertex `v` has more than `r` ends, their
first neighbors are distinct. If all have endpoint load at least `r`, the
number of ends is at least `(r+1)^2>n`, a contradiction. Trimming to a
nonfull neighbor decreases the total endpoint excess; a length-one path is
made a singleton. Thus at most the original number of ends, at most `n`,
trims are needed.

Assign a fresh neighbor in `U` to each path end, with capacity `r` at each
reservoir vertex. At most `r-1` neighbors were used at the current outside
vertex, and at most `floor(2p/r)<=r` reservoir vertices are full, where
`p<=n/2` is the number of paths. The sampled degree `>=2r` makes the greedy
assignment possible.

Close the paths one by one. If the two assigned reservoir vertices agree,
use the two distinct attachment edges through that vertex. Otherwise apply
Lemma 1, avoiding the already used core edges and all vertices with `H`
previous internal connector visits. At every time the used core edges have
maximum degree at most `r+2H<=3H`; the number of saturated internal vertices
is at most `(ell-1)p/H<=n ell/(2H)<=H`. The new outside path plus its
connector is one simple cycle because their internal vertices are on opposite
sides of `U`; attachment and core-edge choices make the cycles edge-disjoint.
Every unconsumed edge touches `U`, so (2) partitions the remainder. Therefore
Lemma 1 yields

\[
 \tau(G)\le C\{n+qnF(n)\}                                  \tag{12}
\]

for an absolute `C` whenever (8) holds.

Set `s=h(G)` and `q=1/(4F(n))`. If

\[
 \boxed{h(G)\ge128\,n^{7/9}F(n)^{4/9}},                     \tag{13}
\]

then `q s^(9/4)>=128^(9/4)n^(7/4)/4>=4096 n^(7/4)`, so (8) holds and
(12) is `O(n)`. Thus (13) proves a new restricted linear theorem. It is
asymptotically stronger than the earlier `32 n^(4/5)F(n)^(2/5)` condition,
since the ratio of the two scales, ignoring fixed constants, is
`(F(n)^2/n)^(1/45) -> 0`.

There is also the parametric bound, with an absolute `C`,

\[
 \boxed{\tau(G)\le Cn\left[1+F(n)\min\left\{1,
        {4096n^{7/4}\over h(G)^{9/4}}\right\}\right].}      \tag{14}
\]

For positive `h`, use (12) with the displayed fraction as `q` if it is at
most 1. Otherwise, or if `h=0`, use (2) with `U=V(G)`; interpret the fraction
as infinity when `h=0`. The one-vertex graph is trivial.

### 2.4. Why the connector-length scale is sharp

Let `G=P_t[K_m]`, the chain of `t>=2` `m`-cliques with all edges between
consecutive cliques, and put `n=tm`. Its diameter is `t-1`. If a cut side
`A` has at most `n/2` vertices and every clique contains at most `m/2` of
`A`, its internal clique-cut edges number at least `m|A|/2`. Otherwise some
clique has more than `m/2` vertices of `A` and another has at most `m/2`;
adjacent cliques at the transition have at least `m^2/2` crossing cut edges.
Hence `h(G)>=m/t`. Taking the first `floor(t/2)` whole cliques gives
`h(G)<=m/floor(t/2)`. Thus `diam(G)=Theta(sqrt(n/h(G)))`. This does not prove
that the exponent in (13) is optimal: only the general connector-length scale
is shown sharp.

## 3. Products survive an arbitrary small box corruption

### 3.1. The two elementary product ingredients

For positive `a,b`,

\[
 \tau(K_{a,b})\le {3\over2}(a+b).                           \tag{15}
\]

Indeed, `K_{s,s}` has `s` cyclic perfect matchings; pairing consecutive
matchings gives `floor(s/2)` Hamilton cycles, and if `s` is odd the remaining
matching gives `s` singletons. This costs at most `3s/2`. Euclidean tiling of
`K_{a,b}` by square complete bipartite graphs has total square side mass
`a+b-gcd(a,b)`, proving (15).

If `P` is an arbitrary full Cartesian product of complete graphs on `N`
vertices, then

\[
 \tau(P)\le {5N\over4}.                                     \tag{16}
\]

For a proof, use Walecki to partition each factor into Hamilton cycles and
possibly one perfect matching. At cycle index `j`, let `s_j` factors be
active and choose an anchor factor with the largest number of cycles. The
product of the active individual cycles, for each choice of inactive
coordinates, decomposes into `s_j` Hamilton cycles. Its cost is
`N s_j/product_{active i} k_i`; every nonanchor active factor has order at
least 3, so `s_j<=3^(s_j-1)` bounds this by `N/k_anchor`. Summed over all
indices, the cost is at most `N/2`.

The matching directions form vertex-disjoint hypercubes. For an even number
`h` of directions, `Q_h=(C_4)^(square h/2)` costs at most `N/4` cycles. For
odd `h`, leave one direction as at most `N/2` singleton edges and decompose
the remaining even-dimensional cubes using at most `N/4` cycles. This proves
(16), also covering `K_1` and `K_2` factors. See
`CycleOverlapFactorResearch.md` for the more general 2-factor version.

### 3.2. Box theorem

Let `P=square_(i=1)^r K_{k_i}` on vertex set `V`, with `n=|V|`. Choose a
nonempty coordinate box `Q=product_i T_i`, where each `T_i` is nonempty and
contained in the `i`th coordinate set. Fix `0<=theta<1` and require, for
each **proper** `T_i`, that `|T_i|<=theta k_i`. Let `G` be any simple graph
on `V` satisfying

\[
 G[V\setminus Q]=P[V\setminus Q];                             \tag{17}
\]

all edges touching `Q` may be added or deleted arbitrarily. Then

\[
 \boxed{\tau(G)\le
 \left({5\over4}+{3\over2(1-\theta)}\right)(n-|Q|)
        +C_0\{n+|Q|F(|Q|)\}.}                              \tag{18}
\]

**Proof.** Process the proper coordinates in their natural order. With the
first `i-1` coordinates already restricted to `T_j`, let `A_i` consist of the
vertices whose `i`th coordinate is outside `T_i`. The sets `A_i` partition
`V\Q`, and each induced `P[A_i]` is a full product, costing at most
`5|A_i|/4` by (16).

The edges from `A_i` to the not-yet-peeled part of `V\Q` differ only in
coordinate `i`. Fixing all other coordinates gives either a complete
bipartite fiber `K_{k_i-|T_i|,|T_i|}` or no fiber: in a fixed fiber the
remaining vertices with coordinate in `T_i` are either all in `Q` or all
outside it. If the current full product has order `N_i`, (15) bounds the sum
of the fiber costs by `3N_i/2`. Since
`|A_i|=N_i(k_i-|T_i|)/k_i >= (1-theta)N_i`, the interface costs at most
`3|A_i|/[2(1-theta)]`. These actual edge sets are disjoint across peels and
cover all edges of `G[V\Q]`.

All remaining edges touch `Q`, so (2) partitions them, even after arbitrary
changes to those edges. Summing `|A_i|=n-|Q|` proves (18). ∎

In particular, `|Q|F(|Q|)=O(n)` gives `tau(G)=O_theta(n)` with an absolute
constant for fixed `theta`. This is a deletion-robust statement for the
specified box, **not** for arbitrary subgraphs of a Hamming product.

### 3.3. A 4-connected weak-expansion test that still defeats dense clusters

Take `P=K_k^(square(k-1))`, `n=k^(k-1)`, for large `k`, and let `Q` fix the
first seven coordinates to zero. Then `|Q|=n/k^7`, and

\[
 F(|Q|)=O(k^5(\log k)^{11}),\qquad |Q|F(|Q|)=o(n).          \tag{19}
\]

Keep the product edges inside `Q` and outside `Q`, but keep only four
vertex-disjoint original edges between them. The two sides are 4-connected:
if `A` is connected, `A square K_k` remains connected after deleting at most
three vertices for `k>=5`, because every `K_k` fiber remains connected and
at least one of the `k` matching edges survives between adjacent fibers.
Apply this to `Q` and to the outside product
`(K_k^(square 7)-{0}) square K_k^(square(k-8))`; the first factor is connected
by the same observation. The four cross edges have distinct endpoints, so
removing three vertices cannot destroy them all. Removing their four endpoints
on one side does disconnect the graph. Thus its vertex connectivity is
exactly 4, and the cut `Q` gives `h(G)<=4/|Q|`. By (18) and (19), it still
has an `O(n)` partition.

It also still defeats the proposed fixed-density-cluster plus hereditary
sparse-residue certificate. For any `U` in the ambient Hamming product,
conditional entropy on coordinate fibers gives

\[
 e_P(U)\le {k-1\over2}|U|\log_k|U|.                         \tag{20}
\]

Indeed, if `s_i(x)` is the size of the `i`-fiber through a uniformly random
`x in U`, then `s_i-1 <= (k-1) log_k s_i`, and
`sum_i E log_k s_i <= log_k |U|` by the entropy chain rule. A subgraph with
at least `alpha |U|^2` edges therefore has support `|U|<=C_alpha k`: for
`x=|U|/k>=1`, (20) yields
`x<=(1+log_2 x)/(2alpha)`, which bounds `x`.

For each of the `k-8` remaining coordinate directions there are
`(n-|Q|)/k` intact `K_k` lines outside `Q`; these lines have pairwise
disjoint edge sets, even across directions. A fixed `(epsilon,gamma)`
hereditarily sparse remainder retains at most `gamma k^(2-epsilon)=o(k^2)`
edges on each line. Thus fixed-density pieces must cover `Omega(n k^2)`
edges. Each has at most `O_alpha(k)` edges per support vertex, so their total
support is `Omega_alpha(nk)`, not `O(n)`. This is a method obstruction, not a
lower bound on `tau`.

## 4. Original-strength budgets and a local-capacity failure

### 4.1. Strength and the linear global charges

For an edge `e`, let `kappa(e)` be the maximum edge connectivity of a
(nontrivial) subgraph containing `e`. Maximal `q`-edge-connected vertex sets,
with singleton sets included, form a partition `Pi_q`: overlapping
`q`-connected subgraphs have `q`-connected union. Let `c(G)` be the number
of connected components. The standard inverse-strength estimate is

\[
 \sum_{e\in E(G)}{1\over\kappa(e)}\le n-c(G).                 \tag{21}
\]

For completeness, fix an integer `q` and a parent `P in Pi_q`, and let its
`Pi_(q+1)` children be `C_1,...,C_t`. If `t>1`, repeatedly split unions of
whole children by a cut of at most `q` edges: such a cut exists because a
union of two or more distinct maximal children is not `(q+1)`-connected, and
it cannot split one child. The `t-1` cuts account for every edge between
children once, so there are at most `q(t-1)` of them. These are precisely the
edges of strength `q` inside `P`. Summing `|{e:kappa(e)=q}|/q` over all
`q` telescopes the differences `|Pi_(q+1)|-|Pi_q|` from `c(G)` to `n`,
proving (21).

Put `L_j={e:2^j<=kappa(e)<2^(j+1)}` and
`r_j=|Pi_(2^(j+1))|-|Pi_(2^j)|`; the ranks telescope to
`sum_j r_j=n-c(G)`. Consider each active parent `P in Pi_(2^j)` separately,
and let `Delta_(j,P)` be the maximum degree of `L_j[P]`. Then

\[
 \sum_{j,P}\Delta_{j,P}\le3n.                                \tag{22}
\]

Here is the hierarchy charge, using original strengths throughout. Write
`k=2^j`. An `L_j` edge crosses two `Pi_(2k)` children. Two distinct children
have fewer than `2k` edges between them, for otherwise their union would be
`2k`-edge-connected. Thus the number of `L_j` neighbors of one vertex in a
child `C` is at most `min(|C|,2k-1)`. Charge this capacity uniformly to the
vertices of `C`, for every child of every active parent. The total capacity
bounds the left side of (22).

For a fixed vertex, let `j*` be its last active level. If its last child is
non-singleton, its size is at least `2^(j*+1)+1` by simplicity, all earlier
children contain it, and its total charge is less than
`sum_(j<=j*) 2^(j+1)/|C|<2`. If its last child is a singleton, its last
active parent is nontrivial `2^j*`-strong and has at least `2^j*+1` vertices;
each earlier child contains this parent. The earlier charges sum to less
than 2 and the last charge is 1. Summing over vertices proves (22). The
stronger `3(n-c(G))` form and further rank/matroid consequences are proved
in `StrengthGlobal184Research.md`.

These inequalities yield a genuine proved good-class certificate. Choose at
most one vertex in each active original level-parent and remove its incident
level edges; (22) makes at most `3n` singleton edges. Suppose all but at most
`n` further edges of the remaining graph can be covered by pairwise
edge-disjoint subgraphs `F_i` contained in that remaining graph, each
contained in one original `L_(j_i)`, with

\[
 \delta(F_i)\ge2^{j_i}/4,\qquad |V(F_i)|\le16\cdot2^{j_i}.  \tag{23}
\]

Every edge of `F_i` has strength less than `2^(j_i+1)`, so (21) gives
`sum_i |V(F_i)|<=16n`. Also (23) gives
`delta(F_i)>=|V(F_i)|/64`. CFS's linear-minimum-degree theorem partitions
each cell in `O(|V(F_i)|)` pieces. Thus this entire class has a uniform
`O(n)` partition, although its cells may overlap in vertices. No claim is
made that every graph has such a certificate.

### 4.2. Rank, degree and child capacity still do not clear one level

Let `k>=4` be a power of two, `t>=2`, and `4<=sigma<=k`. Take `t` cliques
of order `2k+1` sharing exactly a common set `S` of size `sigma`, and let
`W_i` be the private part of clique `i`. Add independent vertices `y_i`,
each joined to exactly `k` vertices of `W_i`. There are

\[
 n=\sigma+t(2k+2-\sigma)                                    \tag{24}
\]

vertices. The graph is `sigma`-vertex-connected: after fewer than `sigma`
deletions, a vertex of `S` remains, and every surviving `y_i` retains a
neighbor in its clique. Deleting all of `S` separates the lobes.

The union of the cliques is one `2k`-strong component: each clique is
`2k`-edge-connected and the cliques overlap. Adding any `y_i` with its `k`
edges witnesses strength at least `k` for those edges, while its degree
gives the matching upper bound. All clique edges have strength exactly `2k`:
the upper bound follows from the `2k`-degeneracy order deleting all `y_i`,
then all private vertices, then `S`. Thus the entire graph is one `k`-strong
parent, whose `2k`-strong children are the clique union and `t` singletons.
At its low dyadic level,

\[
 r_j=t,\quad \Delta(L_j)=k,\quad
 \sum_C\min(|C|,2k-1)=2k-1+t.                               \tag{25}
\]

Every simple cycle meets at most `sigma` distinct lobes: if it meets `S`,
deleting its `S` vertices leaves at most `|S|` path segments, each in one
lobe; if it avoids `S`, it lies in a single lobe. It uses at most two low
edges at each `y_i`. Consequently even an overlapping cover of the `kt`
low edges, freely using **all** stronger edges, needs at least

\[
 kt/(2\sigma)                                                \tag{26}
\]

cycles and singleton edges. For `t=k` and fixed `sigma`, (26) divided by any
fixed multiple of the quantities in (25) tends to infinity. The same holds
with `sigma=floor(sqrt(k))`, when vertex connectivity tends to infinity and
is `Theta(n^(1/4))`. Thus a per-parent clearing lemma costing only the rank,
maximum degree, and child capacity cannot be assumed.

This is not an Erdős-184 counterexample. Partition `K_S` and each `K_{W_i}`
by Walecki, each `K_{S,W_i}` by (15), and make the `kt` low edges singletons.
Since `|W_i|=2k+1-sigma>=max(k,sigma)`, these actual edge-disjoint pieces
cost at most `6n` uniformly. Higher-level structure can pay globally even
when the proposed local low-level budget cannot.

### 4.3. A forest and a 2-factor support are not automatic exchanges

If `T` is any spanning forest and every piece in a cycle/edge **cover** uses
at most `B>=1` edges outside `T`, that cover has at least
`(|E(G)|-(n-c(G)))/B` pieces. On odd `K_n` this is `Omega(n^2/B)`, whereas
Walecki uses `(n-1)/2` cycles. Therefore even a hierarchy-respecting forest
cannot by itself be used only through fundamental cycles; global cycles must
be allowed many nonforest edges.

There is also a small exact 2-factor obstruction. In `K_{2,2,2}` with parts
`{0,1},{2,3},{4,5}`, take the Hamilton cycles

```text
C1 = 0 2 1 4 3 5       C2 = 0 2 5 1 3 4
C3 = 0 3 1 4 2 5       C4 = 0 3 5 1 2 4
D  = 0 4 2 5 1 3.
```

Each edge belongs to exactly two `C_i`, and every pair of cycle labels occurs
on two edges. Hence `1/2` times the sum of the four cycle vectors is the
edge vector, a fractional partition of cost 2. It is optimal because there
are 12 edges and a cycle or singleton has at most 6 edges. The four columns
are independent: a linear relation has `a_i+a_j=0` for all pairs, and a
triangle forces `a_i=0`. Thus this is an extreme feasible support. Integer
coefficients `z_i` reproducing the edge vector would have `z_i+z_j=1` for all six pairs,
which forces `z_i=1/2`; no such integer or binary combination exists. Its
minimum signed `l_1` error is exactly 4 edges: at least two of the six pair
equations must fail, since the other five contain a triangle whose three
equations have no integer solution. Each failed pair occurs on two edges,
and `(z_1,z_2,z_3,z_4)=(1,1,0,0)` attains four errors. Nevertheless `C1,D` are
edge-disjoint and partition the graph, with
`2 1_D=-1_C1+1_C2+1_C3+1_C4`. A successful exchange introduces a new cycle;
the support obstruction is not an integrality gap for this graph. The
all-orders quadratic support-discrepancy amplification is in
`GlobalExchange184Research.md`.

## 5. A universal recursion with a purely structural exceptional class

Let `C` be **any** class of simple graphs containing all edgeless graphs,
and suppose a proved absolute `C_g` satisfies `tau(J)<=C_g |V(J)|` for every
`J in C`. Fix an integer `k>=1` and a real `D>C_b`. For a graph `H` and
`A subset V(H)`, let `partial_H A` denote the bipartite graph of actual edges
between `A` and `V(H)\A`, and let `S=N_H(A)\A` be the external neighbor set.

Define the **structural exceptional class** `E_str(k,D,C)` to consist of
simple graphs `H` of order greater than `k` which remain connected after
deleting any fewer than `k` vertices, and such that, for every nonempty
`A subset V(H)` with `H[A] in C`, both

\[
 e_H(A,V(H)\setminus A)>D|A|,\qquad
 |S|F(|S|)>\left({D\over C_b}-1\right)|A|                   \tag{27}
\]

hold. This definition uses edge counts, neighbor counts, and membership in a
**proved** class; it contains no cycle-decomposition hypothesis. In
particular every such graph has minimum degree `>D` (apply the first
condition to a singleton), and does not itself belong to `C` (take `A=V`).

**Theorem 2 (telescoping recursion).** For every simple `n`-vertex graph `G`,
there are actual edge-disjoint subgraphs `H_1,...,H_m` in `E_str(k,D,C)` and
an actual cycle/edge partition of every other edge, such that

\[
\begin{gathered}
 M_{\rm peeled}+M_{\rm small}+\sum_i |V(H_i)|
 \le n+(k-1)\max(n-k,0)\le kn,\\
 \tau(G)\le k\max\{C_g+D,(k-1)/2\}\,n+\sum_i\tau(H_i).
\end{gathered}                                                \tag{28}
\]

Here `M_peeled` is the sum of the orders of the peeled sets and `M_small` is
the sum of the orders of the terminal graphs of order at most `k`. In
particular, for each fixed `k,D,C`, a uniform linear partition bound on
`E_str(k,D,C)` is **equivalent** to the original universal linear bound.

**Proof.** Work on actual current simple subgraphs, not quotient multigraphs.
At a current `H`, stop and make all edges singletons if `|V(H)|<=k`.
Otherwise, if there is a nonempty `A` with `H[A] in C` and either inequality
in (27) fails, partition `H[A]` and its entire boundary, remove `A`, and
recurse on `H-A`. A failing first inequality makes boundary edges
singletons. If the second fails, (1), with sides `S` and `A`, gives

\[
 \tau(\partial_H A)\le C_b\{|A|+|S|F(|S|)\}\le D|A|.
\]

Thus the peel costs at most `(C_g+D)|A|` pieces. Importantly, the boundary is
partitioned as **one actual bipartite graph**; its cycles may mix arbitrarily
many original strength levels and may cross vertex separators introduced
later. No independent cost is charged to every strength level.

If no peel is available and `H` is not `k`-vertex-connected, choose a
separator `S_0` of size `p<k`. Let `A,B` be nonempty unions of components of
`H-S_0`. Split into the two actual subgraphs on `A union S_0` and
`B union S_0`; assign all edges internal to `S_0` to the first child only.
There are no `A`--`B` edges, so the child edge sets partition `E(H)`. Both
child orders are smaller than `|V(H)|`. If no separator exists, `H` is an
exceptional core. The recursion terminates.

For the mass bound let `phi(s)=max(s-k,0)`. If a split of order `s>k` has
child orders `s_1,s_2`, then `s_1+s_2=s+p` and `s_i>=p+1`. If both
`s_i>k`,
`phi(s_1)+phi(s_2)=s+p-2k<=s-k-1`. If at least one `s_i<=k`, the other is
at most `s-1`, giving the same bound (and if both are at most `k`, both
potentials are zero). A peel never increases potential. Tracking the sum of
potential over the current recursion frontier gives at most
`phi(n)=max(n-k,0)` separator splits.

A peel replaces order `s` by a charged mass `|A|` and remaining order
`s-|A|`. A split replaces order `s` by total child order `s+p`. Consequently
there is the **exact** identity

\[
 M_{\rm peeled}+M_{\rm small}+\sum_i|V(H_i)|
 =n+\sum_{\rm splits}|S_0|.
\]

Since each `|S_0|<=k-1`, the first line of (28) follows. A small leaf of
order `v<=k` costs at most `v(v-1)/2 <= (k-1)v/2` singletons. Summing the
actual disjoint edge partitions proves (28). The core orders have sum at most
`kn`, so any uniform linear bound on the exceptional class yields a uniform
linear bound for all graphs. The converse is immediate because the class
consists of simple graphs. ∎

The mass bound does not justify independently clearing an arbitrary
hierarchy of cuts. For example, recursively split every block of `K_(3^h)`
into three equal subblocks. At a level where blocks have order `3a`, their
cross edges form disjoint `K_{a,a,a}` graphs. Each has `3a^2` edges and a
cycle has at most `3a` edges, so level-respecting pieces cost at least `a`
per block, or `n/3` per level. All `h` levels therefore cost at least
`nh/3`, whereas Walecki partitions the whole `K_n` in `(n-1)/2` cycles.
Here no vertices are removed when a level is processed, so there is no
analogue of the peeled-set charge in (28); global cycles must be allowed to
mix levels.

The proof of Theorem 2 allows a fixed separator vertex to appear in several
children, but **never** duplicates an edge. It does not claim that an
arbitrary cycle crossing a separator can be glued from child cycles. The only
cycles closed at a peel are those genuinely provided by (1) or by the
boundary certificate.

There is a useful hereditary-deletion consequence of the structural core
condition. Put `c_D=D/C_b-1>0` and let `H in E_str` have order `n`. Then

\[
 H[V(H)\setminus R]\notin C\quad\text{whenever}\quad
 |R|\le {c_D n\over F(n)+c_D}.                               \tag{28a}
\]

Indeed, for `A=V(H)\R` and its external neighborhood `S subset R`,
monotonicity of `F` gives
`|S|F(|S|)<=|R|F(n)<=c_D(n-|R|)=c_D|A|`, contradicting (27) if `H[A]` were
good. For fixed `D`, this says that deleting up to `Omega(n/F(n))` arbitrary
vertices cannot produce any graph in `C`. For example, with `D=2C_b`,
`|R|<=n/(F(n)+1)` is allowed. This conclusion uses only the audited
unbalanced theorem, not the unproved full bipartite linear bound.

### 5.1. A concrete proved good class

Fix `K=10`, `theta=1/2`, and let `C` be the union of the following intrinsic
certificates on a graph `J` of order `v`:

1. `e(J)<=Kv`;
2. `e_J(U)<=|U|^(3/2)` for every `U subset V(J)`;
3. `J` has a vertex cover of size `t` with `tF(t)<=v`;
4. `v>=2` and `h(J)>=128 v^(7/9)F(v)^(4/9)`;
5. the almost-universal-codegree criterion of
   `GlobalPathRouter184Research.md`: for some `s>=32 ceil(sqrt(v))F(v)`,
   the graph of pairs with fewer than `s` common neighbors has maximum
   degree at most `ceil(sqrt(v))`;
6. a full Hamming product, or a graph satisfying (17) with `theta=1/2` and
   `|Q|F(|Q|)<=v`;
7. the original-strength hub-plus-dense-cell certificate (23), with at most
   `v` further exceptional edges;
8. the edges of `J` can be partitioned into at most ten subgraphs, each
   satisfying one of items 1--7 on its own vertex set, plus at most `10v`
   remaining edges.

There is a single constant `C_g` for their union: use singletons for item 1,
CFS for item 2, (2) for item 3, Section 2 for item 4, the cited router theorem
for item 5, Section 3 for item 6, and Section 4 for item 7. If `C_base` bounds
items 1--7, item 8 costs at most `(10C_base+10)v`, even if the subgraphs'
vertices overlap. The class contains all edgeless graphs. Its definition can
be enlarged by any other **proved** uniform linear class without affecting
Theorem 2. None of its certificates is asserted to exist for every graph.

The structural exceptional class now consists of `k`-connected, minimum
`>D` graphs in which every induced graph satisfying **any one** of these
certificates has both a large edge interface and an external neighborhood
violating the audited unbalanced threshold (27). By (28a), after deleting up
to `c_D n/(F(n)+c_D)` vertices the induced graph still fails every item,
including the ten-subgraph-plus-linear-edge closure. In particular it cannot
be converted to any item 1--7 certificate by deleting at most ten times its
order in edges. The `7/9` expansion certificate fails even for the core
itself, because the whole core is not in `C`.

## 6. A necessary alternative if the conjecture fails

For a sharper logical alternative, define `E_tau(k,D,C)` by replacing (27)
with the exact condition

\[
 \tau(\partial_H A)>D|A|\quad
 \text{for every nonempty }A\text{ with }H[A]\in C.          \tag{29}
\]

The same recursion and mass proof work if it peels whenever (29) fails. This
is a finite optimization statement, not an assumption that a cheap boundary
exists. Moreover `E_tau subset E_str`, because `tau(B)<=e(B)` and (1) imply
both inequalities in (27). Theorem 2 is therefore also valid with
`E_tau` as the leftover class, allowing its boundary cycles to mix all
levels. Neither exceptional-class theorem is a proof that its cores have
linear partitions.

Fix any `0<beta<1` and the concrete class in Section 5.1. If the original
universal linear conjecture is false, then **at least one** of the following
holds.

**(Bipartite obstruction.)** There are simple bipartite graphs `B_j` with
`tau(B_j)/|V(B_j)| -> infinity`. Writing `t_j` for the smaller side,

\[
 {t_j F(t_j)\over |V(B_j)|}\longrightarrow\infty.          \tag{30}
\]

Thus these witnesses lie outside the `tF(t)=O(N)` range already handled
linearly by the audited theorem; they need not have linearly balanced sides.

**(Self-similar weak-expansion obstruction.)** There are graphs `H_j` with
orders tending to infinity, vertex connectivity tending to infinity, minimum
degree tending to infinity, and `tau(H_j)/|V(H_j)|>j`, such that every
induced subset `A` with `|A|>=beta |V(H_j)|` fails **every** certificate in
Section 5.1. In particular, for all sufficiently large `j`, every such `A`
has `e(H_j[A])>10|A|`, contains a set `U` with
`e_H(U)>|U|^(3/2)`, has no vertex cover `t` satisfying `tF(t)<=|A|`, and
obeys

\[
 h(H_j[A])<128\,|A|^{7/9}F(|A|)^{4/9}.                      \tag{31}
\]

The cores themselves also satisfy (29), hence the structural inequalities
(27), for thresholds tending to infinity. More strongly, (2a) shows that for
any fixed `K` their normalized partition numbers still tend to infinity
uniformly after deleting any vertices with `tF(t)<=|V(H_j)|` and then any
`K|V(H_j)|` edges. This is a necessary obstruction, not a claim that any such
superlinear family exists.

**Proof of the alternative.** Take any `k_j,D_j -> infinity` with
`D_j>C_b`. Because the conjecture is assumed false, for each `j` choose a
graph `G_j` whose normalized `tau` is greater than

\[
 k_j\max\{C_g+D_j,(k_j-1)/2\}+k_j j.
\]

Apply the `E_tau` recursion. If every core had `tau(H)<=j|V(H)|`, (28) and
its core-mass bound would contradict this choice. Select a core `H_j` with
`tau(H_j)>j|V(H_j)|`. It has vertex connectivity at least `k_j`, minimum
degree greater than `D_j`, and order tending to infinity.

If infinitely many selected cores have a good induced `A_j` of order at least
`beta|H_j|`, let `S_j` be its external neighborhood and let `B_j` be the
boundary graph on `A_j union S_j`. Equation (29) gives

\[
 {\tau(B_j)\over |V(B_j)|}>\beta D_j\to\infty,
\]

because `|V(B_j)|<=|V(H_j)|`. With the smaller bipartition side `t_j`, (1)
gives

\[
 {t_jF(t_j)\over |V(B_j)|}>
 {\beta D_j\over C_b}-1\to\infty,
\]

which is (30). If this does not happen infinitely often, all sufficiently
late selected cores have **no** good induced set of relative size at least
`beta`. Each property in (31) and in the preceding paragraph is then the
negation of its corresponding proved certificate. ∎

Equivalently, if a uniform linear theorem for all bipartite graphs were
separately proved, then (29) with `D` chosen sufficiently large would force
all its exceptional cores to have no good induced subset of any prescribed
positive relative size. We do **not** assume that currently unproved
bipartite linear theorem.

## 7. Verification and limitations

`lake env lean Submission/HierarchyPotential184.lean` checks the abstract
separator/peel trace, the potential drop, the exact identity
`mass=n+sum_separator_orders`, the split-count and separator-order bounds,
and the combined mass bound `mass<=kn` for `k>=1`, without `sorry`.
`#print axioms` for the main arithmetic theorems reports only `propext` and
`Quot.sound`, not `sorryAx`. This formalizes the recursion arithmetic only;
it does **not** formalize the graph recursion, the router, the bipartite
theorem, or Erdős 184.

`Submission/HierarchyRouter184Verify.py` checks actual edge partitions and
finite instances; it does not replace the infinite proofs. In particular it:

* exhausts all 27,475 connected labelled graphs on 2--6 vertices, checking
  the two-round layer inequalities and all roots, plus 2,313 strict rational
  lower bounds on the expansion; checks actual short routes under sampled
  vertex and edge faults; and checks the constants by exact integer arithmetic
  in large-parameter test instances;
* checks exact cut dynamic programs for 77 clique chains, explicit Hamming
  box partitions and arbitrary incident-edge alterations, and a 36-vertex
  4-connected corrupted-box graph with a four-edge cut and a checked
  nine-piece partition;
* checks 19,800 small graph/parameter instances of the separator recursion
  for `1<=k<=6`, exact edge accounting and the combined mass identity, plus
  828,750 feasible separator potential inequalities and overlapping `K_5`
  chains forcing several genuine separator splits;
* checks the four-cycle fractional support and its new two-cycle exchange;
  checks 200 small instances of deletion resilience by exact partition
  optimization and verifies `tau(K_5)=2<3=tau(K_4)`; computes strengths
  independently by recursive min-cuts for four finite instances of Section
  4.2, checks their stated hierarchy data and actual linear partitions, and
  samples simple cycles against the lobe bound.

The verifier imports the prior finite certificates and uses `python-igraph`
and NetworkX. The general product-of-cycles theorem, Lovász and CFS inputs,
and the independently audited bipartite estimate are external mathematical
inputs, not claims inferred from these tests. No superlinear counterexample is
constructed. The unresolved content is precisely the uniform linear
partition problem on the exceptional cores in (27), or, in the sharper
conditional alternative, excluding the bipartite or self-similarly hard
families above. `Submission/Spec.lean` remains unchanged.
