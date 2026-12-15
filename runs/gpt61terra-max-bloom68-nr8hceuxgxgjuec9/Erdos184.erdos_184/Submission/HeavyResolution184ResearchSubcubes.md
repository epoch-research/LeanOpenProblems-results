# Long subcubes: signed cancellation and unrestricted integral repacking

## Scope and results

This note gives global constructions for Cartesian products of bounded-degree
graphs. Exact fractional coverage is proved for sufficiently many **regular**
factors; unrestricted integral `O(n)` remainder is proved even when the
factors are nonregular. Neither construction assumes the factors are
Hamiltonian, bridgeless, even, connected, or have perfect matchings. The cycles
switch between many coordinate cells; they are not selected from any
prescribed fractional support. A later follow-up,
`HeavyResolution184ResearchBipartiteProducts.md`, proves exact fractional
2-heavy coverage for products of arbitrary bipartite factors with the same
two side degrees, including nonregular star powers, without edge-transitivity
or identical factors. It shows why Hamilton subcubes alone can be insufficient
there, gives original-degree transfer across overlapping product cells, and
constructs additional unrestricted integral star switches. It does not
establish exact coverage for arbitrary nonregular products. All graphs are
finite and simple, all cycles are simple, and all masses use the **original
product degrees**.

The results are special-class theorems, not an answer to the universal
small-`c` question. They apply in particular to even products of bounded-degree
regular factors with bridges and no perfect matchings. They do not prove an
additive-`O(n)` rounding theorem for arbitrary graphs. No claim of literature
priority is made. `Submission/Spec.lean` is unchanged.

Let `F_i` be a nonempty `d_i`-regular simple graph, `1<=d_i<=B`, and let
\[
 G=\mathop{\square}_{i=1}^{h}F_i,\qquad
 n=|V(G)|,\quad D=\sum_{i=1}^{h}d_i,\quad
 B=\max_i d_i,\quad K=2B-1.                                  \tag{1}
\]
The factors may be disconnected. The product is `D`-regular, so
`W_G(C)=|C|/D`. For a real threshold `c>0`, put
\[
 k=\max\{2,\lceil\log_2(cD)\rceil\},\qquad
 T=\sum_{i=1}^{h}(2d_i-1)=2D-h.                              \tag{2}
\]
We prove:

**Fractional subcube theorem.** If
\[
                          kB\le D,                            \tag{3}
\]
then `G` has an exact fractional partition into actual `c`-heavy cycles of
length exactly `2^k`. In particular
\[
 \boxed{p_c(G)=0,\qquad \sum_{e\in E(G)}y_e\le0}              \tag{4}
\]
for every signed assignment satisfying the `c`-heavy cycle inequalities;
(4) needs no upper or lower bound on individual `y_e`.

**Integral subcube theorem.** If
\[
                    \left\lfloor T/K\right\rfloor\ge8k,      \tag{5}
\]
then an unrestricted integral packing of original-`c`-heavy cycles leaves at
most
\[
 \boxed{p_c^{\rm int}(G)\le
       \frac{K}{2}\left(1+\frac4{\mathrm e}\right)n.}       \tag{6}
\]
The packing is constructed from balanced matchings in the factors and
Hamilton decompositions of even-dimensional subcubes. The only external input
for (6) is the classical Hamilton decomposition of even hypercubes, cited in
§3. It is not an LP-support rounding argument. Condition (5) also implies
(3), so both conclusions hold together.

For fixed `B,c`, both conditions eventually hold as `h` increases. A simple
sufficient condition for (5), and hence for both conclusions, is
\[
 h\ge8(2B-1)\max\{2,\lceil\log_2(cBh)\rceil\}.             \tag{7}
\]
Thus for **every** fixed `B,c>0`, products of sufficiently many arbitrary
positive-degree `B`-bounded regular factors satisfy `p_c=0` and
`p_c^{int}=O_B(n)`. In fact, for **all** numbers of factors,
`p_c^{int}(G)<=C_{B,c}n` and therefore
`p_c^{int}(G)<=p_c(G)+C_{B,c}n`: if (7) fails, then `h` is bounded in terms
of `B,c`, so the trivial remainder `|E(G)|=nD/2` is linear. An explicit
finite choice is obtained by letting `H_{B,c}` be one plus the maximum
integer `h>=1` that fails (7), with maximum 0 if none fails, and taking
`C_{B,c}=max{K(1+4/e)/2, B(H_{B,c}-1)/2}`. This is unrestricted rounding
in this product class, not in arbitrary graphs. The results remain true
when the product degree is even and every factor itself has bridges and no
perfect matching.

**Arbitrary bounded-degree factors.** The integral conclusion extends much
further. Fix `B` and `c>0`. For *any* Cartesian product of finite simple
factors of maximum degree at most `B`, including nonregular and disconnected
factors and isolated vertices,
\[
 \boxed{p_c(G)\le p_c^{\rm int}(G)\le C'_{B,c}\,n.}          \tag{7a}
\]
Consequently `p_c^{int}<=p_c+C'_{B,c}n` by a new unrestricted construction,
not by selecting an LP support. For the small-threshold range `0<c<=1`, the
constant may be chosen as `C'_{B,1}`, independent of `c`.

More quantitatively, if each factor has no isolated vertices, write
`Delta_i=max_v d_{F_i}(v)`, `m_i=|E(F_i)|`,
\[
 A=\sum_i\Delta_i,\quad q_i=\min\{2\Delta_i-1,m_i\},\quad
 T'=\sum_iq_i,\quad L=\max\{2,\lceil\log_2(cA)\rceil\}.     \tag{7b}
\]
With `K=2B-1`, the proof in §3.3 gives the same explicit bound (6) whenever
\[
                  \lfloor T'/K\rfloor\ge4KL.                  \tag{7c}
\]
Here the cycle mass is checked using the original **nonregular** product
degrees, bounded above by `A`. A sufficient condition depending only on
`h,B,c` is `h>=4K^2 max{2,ceil(log_2(cBh))}`. Isolated coordinates are
handled by splitting into actual product components; small numbers of active
coordinates are covered by the trivial `|E|=O_{B,c}(n)` bound. No exact
fractional zero claim is made in (7a) for general nonregular factors.

**Exact integral amplification by hypercube axes.** There is also a full
integral result without a bounded-degree hypothesis. Let
`G=(square_i H_i) square Q_h`, where each `H_i` is `d_i`-regular and every
odd-degree `H_i` has a perfect matching. Put `D=h+sum_i d_i`,
`R=sum_i floor(d_i/2)`, and let `k_even` be the least even integer at least
2 with `2^{k_even}>=cD`. If `h>=(R+1)k_even`, then
\[
 \boxed{p_c^{\rm int}(G)=
 \begin{cases}0,&D\text{ even},\\n/2,&D\text{ odd}.\end{cases}}  \tag{7d}
\]
In the odd case parity makes `n/2` optimal. This construction directly
refactorizes the entire product, and the factor degrees can grow with the
number of vertices. It uses the same cited product-of-cycles theorem as (6).

## 1. A balanced selection of coordinate sets

We use the following elementary hypersimplex fact. If `a_i in [0,1]` and
`sum_i a_i=k` is an integer, there is a probability distribution `mu` on
`k`-subsets `S subset {1,...,h}` with `Pr(i in S)=a_i`. To see this, the
polytope `{x in [0,1]^h: sum x_i=k}` has only 0--1 vertices: if two
coordinates are fractional, one can perturb them in opposite directions;
a single fractional coordinate is impossible because the sum is integral.
Hence the polytope is the convex hull of the incidence vectors of its
`k`-subsets. For rational `a_i`, the distribution can be chosen rational.

Under (3), take
\[
 a_i=\frac{kd_i}{D}\le1,\qquad \sum_i a_i=k.                 \tag{8}
\]
In particular `k<=h`. Let `mu` be the distribution above, and set
\[
 \lambda_S=\frac Dk\mu(S),\qquad
 \sum_{S\ni i}\lambda_S=d_i.                                 \tag{9}
\]

## 2. Exact fractional cancellation using actual cubes

For each `S` with `mu(S)>0`, choose one edge `e_i` of `F_i` for every
`i in S`, and fix a vertex of every other factor. Their Cartesian product is
an actual `Q_k` subgraph of `G`. A binary reflected Gray code is a Hamilton
cycle of `Q_k`: the sequence `t xor (t>>1)`, `0<=t<2^k`, changes one bit
between successive entries and also on closing the sequence.

Average this cycle over all bit translations and coordinate permutations.
The automorphism group is transitive on cube edges, and a Hamilton cycle
contains `2^k` of the `k 2^{k-1}` cube edges. Hence each edge appears with
probability `2/k`; multiplying the distribution by `k/2` gives an exact
fractional **Hamilton-cycle partition** of the cube, including when `k` is
odd. One can instead average over translations and cyclic coordinate shifts.

On each cube for `S`, multiply that local partition by
\[
             \frac{\lambda_S}{\prod_{i\in S}d_i}.              \tag{10}
\]
Fix an original product edge in direction `i`. For each `S` containing `i`,
the choice of the `F_i` edge is forced, and at the given coordinate in every
other selected factor there are exactly `d_j` choices of an incident edge.
All other coordinates are fixed. The total load contributed by that `S` is
therefore
\[
 \frac{\lambda_S}{\prod_{j\in S}d_j}
       \prod_{j\in S\setminus\{i\}}d_j
 =\frac{\lambda_S}{d_i}.
\]
Summing over `S` and using (9), every original edge has load exactly 1.
Every output cycle has original mass `2^k/D>=c`, even when its factor edges
are bridges. Duplicate cycles simply have their coefficients added. This
proves the fractional theorem, and summing the heavy-cycle inequalities
against the exact partition gives (4). ∎

This proof is independent of the cycle-cone theorem, factor Hamiltonicity,
and any factor perfect matching. It works for unequal degrees and gives a
literal signed comparison, not merely an estimate of nonnegative duals.

## 3. Integral repacking by equitable matching colors

We use the classical fact that `Q_{2r}` has a Hamilton-cycle decomposition
for every `r>=1`. It follows from the Hamilton decomposition of Cartesian
products of cycles, e.g. the Kotzig and Aubert--Schneider results summarized
in `/corpus/src/1905.10114/1905.10114.tex:107-111`, since
`Q_{2r}=C_4 square ... square C_4`. This is an explicitly cited external
input; the fractional proof above does not use it.

### 3.1. An elementary balanced edge coloring

A finite simple `d`-regular graph has a proper edge coloring with
`q=2d-1` colors: greedily color the edges, since at most `2d-2` colors are
forbidden at either endpoint combined. The color classes can be made
**equitable**, with their sizes differing by at most 1. Indeed, if one color
class is at least two larger than another, their union consists of
alternating paths and even cycles. Some component has one more edge of the
larger color; swapping its two colors decreases the sum of squared color
class sizes. Iteration terminates with an equitable coloring.

Every one of these color classes is a matching covering more than one quarter
of the factor vertices. To verify the small cases as well, write
`m=|V(F)|d/2`. Since `|V(F)|>=d+1`, one has `m>=q` for `d>=2`; it is also
true for `d=1`. Equitability gives matching size at least `floor(m/q)`,
and `floor x>=x/2` for `x>=1`. Therefore the covered fraction is at least
\[
 \frac{2\lfloor m/q\rfloor}{|V(F)|}
 \ge \frac{d}{2q}=\frac{d}{4d-2}>\frac14.                  \tag{11}
\]
The graph may be disconnected, and no color class need be a perfect matching.

### 3.2. Global scheduling and the parity repair

In factor `i`, choose the equitable `q_i=2d_i-1` matchings. Regard them as
`q_i` tokens belonging to coordinate `i`. Allocate each coordinate's tokens
to consecutive slots modulo `K`, continuing a single running count. Since
`q_i<=K`, no coordinate occurs twice in a slot. The `K` slot sizes differ
by at most 1; denote them by `g_j`. By (5),
\[
              g_j\ge\lfloor T/K\rfloor\ge8k.                  \tag{12}
\]
The product edges lifted from the tokens in a slot induce a disjoint union
of hypercubes `Q_q`: each chosen matching is either active at a coordinate
vertex, giving a `K_2` factor, or inactive, giving an isolated vertex.
Different slots partition the product edges.

For a component `Q_q` in any slot:

* if `q<=k`, leave all its edges;
* if `q>=k+1` is even, use a Hamilton decomposition of `Q_q`;
* if `q>=k+1` is odd, leave one of its coordinate perfect matchings and
  Hamilton-decompose each of the two remaining `Q_{q-1}` components.

The last dimension is even and at least 2. Every displayed cycle has
length at least `2^k`, and hence is original-`c`-heavy. These are edge-disjoint
across all components and slots. The discarded matching in a good odd cube
contributes at most one uncovered incidence per vertex in that slot.

Choose a product vertex uniformly. In a fixed slot, its `q` active
coordinates are independent Bernoulli variables, each with success
probability greater than `1/4` by (11). If the slot has size `g`, its mean
is at least `g/4`. Since `k<=g/8`, the multiplicative Chernoff bound gives
\[
 \Pr(q\le k)\le \exp(-g/32).                                  \tag{13}
\]
For completeness, if the mean is `mu`, Markov's inequality applied to
`2^{-q}` gives `Pr(q<=mu/2)<=exp[-(1-ln 2)mu/2]<=exp(-mu/8)`, using
`ln 2<3/4`. A bad vertex has at most `k` uncovered incidences, while a good vertex has
at most one. Thus the uncovered edges in this slot are at most
\[
 \frac n2\left(1+k\mathrm e^{-g/32}\right)
 \le\frac n2\left(1+\frac g8\mathrm e^{-g/32}\right)
 \le\frac n2\left(1+\frac4{\mathrm e}\right),                 \tag{14}
\]
since `max_{x>=0} x e^{-x/32}=32/e`. Summing over the `K` slots proves
(6). The product need not be even; when it is even, the uncovered graph is
also even, because each packed cycle removes degree two at its vertices. ∎

Finally, (5) implies `2D-h=T>=8kK`, and hence
`D>=4kK>=kB`, proving (3). Also `T>=h`, `D<=Bh`, and (7) imply (5).
The constant in (6) is not optimized.

### 3.3. Nonregular factors and isolated components

Now suppose factor `F_i` is arbitrary with no isolated vertices and maximum
degree `Delta_i<=B`. Let `n_i=|V(F_i)|` and `m_i=|E(F_i)|`. Color its edges
with `q_i=min{2Delta_i-1,m_i}` colors: if `q_i=m_i`, assign distinct colors;
otherwise use the greedy coloring from §3.1. The same alternating-component
swaps make the colors equitable. Each color is nonempty and is a matching
covering a fraction at least
\[
 \frac{2\lfloor m_i/q_i\rfloor}{n_i}
 \ge\frac{m_i}{q_i n_i}\ge\frac1{2q_i}\ge\frac1{2K},      \tag{15}
\]
because `m_i>=n_i/2` and `m_i>=q_i`. Schedule these `q_i` tokens in `K`
slots by the same running modular rule. Every slot has at least
`floor(T'/K)` distinct coordinates. On a uniform product vertex, the
active-coordinate indicators are independent and have mean at least
`g/(2K)` in a slot of size `g`.

Under (7c), `L<=g/(4K)`, so the Chernoff argument from §3.2 gives
`Pr(q<=L)<=exp[-g/(16K)]`. Leave the `q<=L` components, and apply the same
Hamilton decomposition/parity repair to the others. At every product vertex,
the **original** degree is at most `A=sum_i Delta_i`; consequently every
output cycle has mass at least `2^L/A>=c`, even though the product is not
regular. The uncovered edges in one slot are bounded by
\[
 \frac n2\left(1+L e^{-g/(16K)}\right)
 \le\frac n2\left(1+\frac g{4K}e^{-g/(16K)}\right)
 \le\frac n2\left(1+\frac4{\mathrm e}\right).                 \tag{16}
\]
Summing slots proves (6) under (7c). Since `T'>=h` and `A<=Bh`, the
sufficient condition following (7c) indeed implies it.

Finally allow isolated vertices and disconnected factors. Every actual
connected component of the product is the product of one connected component
from each factor. Delete its isolated coordinate components; its remaining
factors have no isolated vertices and maximum degree at most `B`. Original
host degrees do not change on passing to a graph component. The sufficient
condition above holds whenever the number of active coordinates is large
enough in terms of `B,c`; otherwise the component's maximum degree is itself
bounded in terms of `B,c`, and leaving all its edges costs only a linear
number. Summing the two bounds over the vertex-disjoint product components
proves (7a). Explicitly, let `H'_{B,c}` be one plus the maximum integer
`h>=1` failing `h>=4K^2 max{2,ceil(log_2(cBh))}`, with maximum 0 if none
fails. One may take
`C'_{B,c}=max{K(1+4/e)/2, B(H'_{B,c}-1)/2}`. If `B=0` the graph is
edgeless. For `0<c<=1`, apply the same argument at threshold 1 to obtain a
constant independent of `c`. ∎

### 3.4. Exact integral amplification with unbounded base degree

We now prove (7d). In every even-regular base factor, partition its edges
into spanning 2-factors; in every odd-regular factor, first remove the
specified perfect matching and then 2-factorize. The 2-factorization follows
by orienting Euler tours, forming the regular bipartite graph of tails and
heads, and using Hall's theorem to partition it into perfect matchings.
Simplicity prevents directed 2-cycles. Thus there are exactly `R` 2-factor
tokens and `t=|{i:d_i odd}|` matching tokens.

Reserve a distinct set of `k_even` hypercube coordinate axes for each
2-factor token; this uses `R k_even` axes. With the other coordinates fixed,
each token and its assigned axes induce disjoint products
`C_ell square Q_{k_even}`. The cube is a product of `k_even/2` 4-cycles,
so the cited product-of-cycles theorem supplies a Hamilton decomposition.
Its simple cycles have length `ell 2^{k_even}>=cD`. Distinct token groups
have disjoint edges, even when several tokens belong to the same base factor.

The remaining `h-R k_even` cube axes together with the `t` base-factor
perfect-matching axes form disjoint cubes of dimension
\[
 q=h-Rk_{\rm even}+t\ge k_{\rm even},\qquad
 q\equiv D\pmod2.
\]
If `q` is even, Hamilton-decompose each cube. If `q` is odd, leave one
matching direction and decompose each remaining `Q_{q-1}`. As `k_even` is
even, odd `q>=k_even` implies `q-1>=k_even`. In either case all cycles
have original mass at least `2^{k_even}/D>=c`, and the only remainder in
the odd case is one perfect matching of size `n/2`. The lower bound follows
because removing cycles from an odd-regular graph leaves odd residual degree
at every vertex. This proves (7d). ∎

## 4. Overlapping cells with bridges and no perfect matching

Let `F` be the following explicit cubic graph. Start with a center `z`.
For each of three disjoint copies of `K_4`, subdivide one edge once and
join the new subdivision vertex to `z`. Then
\[
 |V(F)|=16,\qquad |E(F)|=24,\qquad d_F=3.
\]
The three edges incident to `z` are bridges. Deleting `z` leaves three odd
5-vertex components, so `F` has **no perfect matching**: a matching can use
only one of the three bridges, leaving two odd components unmatched. Every
cycle lies in a single 5-vertex component, so it has at most five vertices.

For `G_h=F^{square h}`,
\[
 n=16^h,\quad D=3h,\quad |E(G_h)|=3hn/2=\Theta(n\log n).
\]
Each product vertex lies in `h` edge-disjoint copies of `F`, one in each
coordinate. For any fixed `c>0`, when `h>5/(3c)` every cycle contained in a
single such cell is `c`-light. Restricting the support to cells therefore
leaves **every** edge, but this is not an unrestricted deficit. By (3),
`p_c(G_h)=0` for all sufficiently large `h`; in fact `p_1(G_h)=0` for every
`h>=4`, since `2^h>=3h`. By (6), for all sufficiently large `h`,
\[
 p_c^{\rm int}(G_h)\le\frac52\left(1+\frac4{\mathrm e}\right)n<7n.
\]
For `c=1`, `h>=64` is a sufficient explicit condition: here `K=5`,
`T=5h`, and (5) reduces to `h>=8 ceil(log_2(3h))`. For `h>=64` put
`b=ceil(log_2(3h))`. If `b=8`, then `h>=64=8b`; if `b>=9`, then
`h>2^{b-1}/3>=8b`, with the last bound following by induction from `b=9`.
Taking `h` even makes the original product graph even. The packed cycles
cross many cells and can use lifts of the factor's bridges; no factor perfect
matching or fixed-support rounding is assumed.

A smaller literal certificate uses `F square K_2^7`, of order 2048 and
degree 10. At `c=4/5`, take `k=3`; the fractional theorem applies because
`3B=9<=10`. Label the cubic axis 0. Among 3-subsets of the eight axes, set
`mu(S)=3/70` when `0 in S`, and `mu(S)=1/350` otherwise. Their inclusion
probabilities are `9/10` for axis 0 and `3/10` for each bit axis, as
required by (8). Use the 24 translated/cyclically shifted Gray cycles in
each 3-cube, each of local coefficient `1/16`. Equations (9)--(10) assign
coefficient `1/336` per occurrence when axis 0 is present and `1/1680`
otherwise. There are respectively 16,128 and 8,960 actual cubes, and
602,112 actual 8-cycle occurrences; every one of the 10,240 product edges
has load exactly 1.

For a signed test put `y=epsilon` on cubic-axis edges and `y=-15epsilon` on
bit-axis edges. Every heavy cycle uses a bit edge, and between successive
bit edges it can use at most 15 cubic-axis edges, so this is feasible for all
heavy cycles, not just the displayed support. Taking `epsilon` arbitrarily
small tests weak negative entries. The factor-contained cycles are all
light, yet every original edge has load 1. This finite example is a test of
global switching, not a superlinear-deficit counterexample.

A separate literal **nonregular even** instance is `K_{1,3} square Q_11`:
it has 8192 vertices, original degrees 12 and 14, and 51,200 edges. The
checker constructs 5,120 edge-disjoint original-`2/7`-heavy 4-cycles,
including cycles using lifts of the star's bridge edges, and verifies the
30,720-edge even remainder. This finite instance need not satisfy the
sufficient asymptotic condition (7c); its cycles and remainder are checked
directly.

There is also an infinite nonregular even family with a sharper linear
bound. Let `S_h=K_{1,3}^{square h}`. Then
\[
 n=4^h,\qquad |E(S_h)|=3hn/4=\Theta(n\log n),\qquad
 h\le d_{S_h}(v)\le3h.
\]
Every degree has the parity of `h`, so the graph is even for even `h`.
Its coordinate cells are stars and contain no cycles at all. For every
`h>=400`, the construction gives
\[
 \boxed{p_1^{\rm int}(S_h)\le\left(\frac54+\frac2{\mathrm e}\right)n<2n.}
                                                                  \tag{17}
\]
Indeed, each factor has three one-edge color classes, each active with
probability `1/2`; there are `K=5` slots of sizes
`g_j>=floor(3h/5)>=20L`, with `L=ceil(log_2(3h))`. The last inequality
holds at `h=400` and thereafter: for example,
`3h/5-1>=20(log_2(3h)+1)` at 400 and the difference is increasing. In a
slot `q` is binomial `(g_j,1/2)`, so `Pr(q odd)=1/2` and
`Pr(q<=L)<=exp(-g_j/16)`. The expected uncovered incidence is at most
`1/2+L exp(-g_j/16)<=1/2+4/(5e)`. Summing five slots and dividing by two
gives (17). The cycles use original degrees, and this example asserts no
zero fractional deficit. It is another unrestricted global repacking, not a
fixed-support disproof.

The exact amplification (7d) is also materialized for `K_4 square Q_9`:
its 2048 vertices have degree 12, and 192 actual 64-cycles partition all
12,288 edges. Every cycle contained in a `K_4` factor cell is 1-light.
For `K_4 square Q_8`, the same construction uses 176 actual 1-heavy cycles
and leaves a perfect matching of 512 edges; parity proves optimality. These
checks illustrate the unrestricted exact construction, not the full
unbounded-degree theorem.

## 5. Verification and remaining gap

`HeavyResolution184ResearchSubcubesVerify.py` checks equitable colorings on
176 regular and 204 nonregular graphs, the hypersimplex weights, literal
Gray-code cube cycles, and the 602,112-cycle exact fractional certificate
above. It checks actual integral cycles and remainders in the bridged and
nonregular hosts, 3,000 regular and 1,000 nonregular schedules, exact
binomial-tail comparisons, star-power remainder expectations, and product
components with isolated coordinates. Exact integer or rational arithmetic
is used for the asserted edge loads,
cycle masses, and degrees. Finite tests are falsification aids, not a
substitute for the proofs or the cited hypercube Hamilton-decomposition
theorem.

The crucial missing step remains to remove the **Cartesian product**
hypothesis. Neither (4) nor (6) establishes a universal `O(n)` fractional
bound or unrestricted additive-`O(n)` integral rounding. See
`HeavyResolution184Research.md` for the signed cut inequalities and the
unresolved weak-credit regime.
