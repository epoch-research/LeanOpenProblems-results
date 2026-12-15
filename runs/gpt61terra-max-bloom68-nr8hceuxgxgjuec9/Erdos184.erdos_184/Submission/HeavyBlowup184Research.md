# Heavy-cycle packings in arbitrary equal blow-ups

## Scope and conclusions

This is an independent attack on the original-degree heavy-cycle strategy;
it **does not** resolve Erdős 184 or the universal optimized-packing question.
In particular, no unrestricted superlinear counterexample at a fixed
`0 < c < 1` is obtained.  `Submission/Spec.lean` is not modified.  The
following is a genuinely unrestricted positive theorem: it constructs new,
simultaneously edge-disjoint cycles rather than selecting cycles from a
prescribed fractional support.  It rules out a naive equal-blow-up
amplification of a fixed finite heavy-packing obstruction.

For a finite simple graph `H`, let `H[I_N]` replace every vertex by an
independent set of `N` clones and every edge by a complete bipartite graph
between the corresponding clone sets.  Original degrees in this blow-up
are `D_(v,i) = N d_H(v)`.  If `H` is disconnected, apply the statements to
its nontrivial components; isolated clone classes contain no edges.

**Theorem A (unrestricted integral bound).**  Suppose `Delta(H) <= B`,
where `B >= 1` is fixed, and put `G=H[I_N]`, `n=|V(G)|`.  For every
positive integer `N`, even or odd,

\[
  p^{\rm int}_1(G)\le
  \Bigl(1+B^2\binom{B+1}{2}+B^2\Bigr)n.                     \tag{A}
\]

Here `p^int_1` is the minimum number of edges not covered by **arbitrary**
edge-disjoint simple cycles whose original-degree mass is at least 1.
If `G` is even, the resulting remainder is automatically even.  The base
may have arbitrarily many vertices, bridges, unequal degrees, and no
Hamilton cycle.  The bound is uniform over all such bases of degree at
most `B`.  It also applies to every fixed base, with a base-dependent
constant.  For `c <= 1` the same packing is `c`-heavy.

**Theorem B (exact fractional and integral partitions).**  Let `H` be
connected with at least one edge, order `h`, maximum degree `d`, and a
proper vertex coloring using `q <= d+1` colors.

* If `N >= max(2d,d^2-1)`, then `H[I_N]` has a zero-deficit fractional
  partition into actual original-1-heavy cycles.
* If `N` is a multiple of `2 d^(q-1)`, then `H[I_N]` has an **exact
  integral partition** into `d N/2` original-1-heavy cycles.  Each cycle
  has length `2|E(H)| N/d`, meets fiber `v` in `d_H(v)N/d` vertices,
  and has original mass exactly `h/d > 1`.  The number of cycles is
  optimal, since the graph has a vertex of degree `d N`.
* If `H` is 3-colorable, **or** `d` is a prime power, the same exact
  conclusion already holds whenever `2d` divides `N`.

The full-partition assertion has no fixed-degree hypothesis.  In particular,
for any 3-colorable base, it applies whenever `2d` divides `N`.  For a
base of maximum degree at most fixed `B`, the same `N` works for *all*
components if it is divisible by `lcm_{1<=d<=B}(2 d^d)`.

**Corollary C (original degrees through arbitrary block cuts).**  Fix
`0<c<1`.  Let every nonbridge block of an arbitrary graph `G` be an equal
blow-up of a simple base of maximum degree at most `B`.  Then
\[
 p^{\rm int}_c(G)\le
 \Bigl(1+\tfrac32 C_B+\tfrac{B}{1-c}\Bigr)
       (|V(G)|-\operatorname{cc}(G)),\qquad
 C_B=1+B^2\binom{B+1}{2}+B^2.                                \tag{C}
\]
The weights here are the **degrees in all of `G`**, not the degrees in an
individual block.  An even graph has no bridges, so the initial `1` may
be omitted.  Blocks can have arbitrary articulation overlap and unbounded
whole-graph degree.  The proof below accounts explicitly for discarded
cycles; merely resetting block degrees would not prove this claim.

The constant in (A) grows with the base degree `B`; this is **not** a
universal `O(n)` theorem.  Nor does it prove or refute an unrestricted
superlinear obstruction for an arbitrary, non-blow-up graph.  The integral
proof cites the colored detachment theorem of Bahmanian--Rodger, and the
fractional proof is elementary.  No literature-priority claim is made.

## 1. Background and why the distinction matters

For a simple cycle `C` in a graph `G`, define
\[
 W_G(C)=\sum_{v\in C}1/d_G(v).
\]
The edge potential `a_uv=(1/d_G(u)+1/d_G(v))/2` has
`sum_e a_e=n_+/2`.  Thus a packing of original-`c`-heavy cycles has at
most `n_+/(2c)` cycles.  A universal integral `O(n)` residual at one
fixed `c>0` would prove a linear cycle/edge partition after the standard
forest parity correction; a fractional statement alone would not.

The reviewed `HeavyResolution184Research.md` gives genuinely unrestricted
quadratic failures at `c=1` (including 3-connected even graphs), while
`HeavyDual184Research.md` explains the signed dual, forced weak negative
credits, and quadratic *support-only* rounding failures.  The maximal
packing counterexample in `HeavySwitch184Research.md` is not a counterexample
to optimized packing: a global switch covers the same graph.  The results
below similarly distinguish literal global cycles from a prescribed
support, and they make no small-threshold universal claim.

## 2. An Euler-tour fractional partition

Double every edge of connected `H`.  Its connected even multigraph `2H`
has an Euler tour of length `2m`, where `m=|E(H)|`.  In the cyclic list
of tour positions, a vertex `v` occurs exactly `d_H(v)` times.  Repeat the
whole tour `s=floor(N/d)` times.  At the `s d_H(v) <= N` occurrences of
`v`, choose distinct clones of `v`.  The resulting closed walk is a
simple cycle when its length is at least 3.  This is automatic for `s>=2`,
including the base `K_2`; it has
\[
 |C|=2sm,\qquad W_G(C)=\sum_{v\in H}\frac{s d_H(v)}{N d_H(v)}
                         =\frac{hs}{N}.                         \tag{1}
\]
Every base edge has exactly `2s` lifted edges on the cycle.

Average this cycle over independent uniform permutations of the `N` clones
in each fiber.  Each edge of a fixed complete bipartite interface has
probability `2s/N^2`, even when the two base-edge occurrences use the
same role pair.  Giving this distribution total coefficient `N^2/(2s)`
therefore loads **every actual edge exactly once**.  This is a fractional
partition into simple cycles, not merely a cover or an LP solution on
contracted edges.

Write `N=ds+r` with `0<=r<d`.  Since `h>=d+1`, if `N>=d^2-1` then
\[
 \frac{hs}{N}=\frac hd\Bigl(1-\frac rN\Bigr)
 \ge\frac{d+1}{d}\Bigl(1-\frac{d-1}{N}\Bigr)\ge1.           \tag{2}
\]
The extra condition `N>=2d` makes `s>=2`.  This proves Theorem B's first
item, including all signs of an arbitrary signed packing dual: applying
the exact partition to its heavy-cycle inequalities gives `sum_e y_e<=0`.

## 3. Simultaneous detachment input

We use Theorem 2 of Bahmanian--Rodger, *Multiply Balanced Edge Colorings of
Multigraphs*, `/corpus/src/1710.03836/Multiply_Balanced_Edge_Colorings_of_Multigraphs.tex`,
lines 75--84.  Its needed loopless special case is the following.  Detach
each vertex of a finite edge-colored multigraph into `t` clones.  The
result can be chosen so that each total pair multiplicity is floor or
ceiling of the original multiplicity divided by `t^2`, each color-degree
at a clone is floor or ceiling of its old color-degree divided by `t`,
and a color whose all degree/clone ratios are even integers preserves the
number of connected components on its edge-induced support.  The result
is loopless.  All colors are detached **at once**.

Consequently, if the total multiplicity between allowed slot pairs is
exactly `t^2` and zero otherwise, the detached uncolored graph is exactly
the relevant simple complete-interface blow-up.  If a selected color is
connected on its support and every old color-degree is 0 or `2t`, it
detaches to one connected simple 2-regular graph, hence one simple cycle.
No assumption that previously selected cycles survive is made.

## 4. Role slots and exact pair balancing

Return to connected `H`, its `2H` Euler tour, and its `q`-coloring.  Give
each of the `d_H(v)` tour occurrences of `v` distinct role labels
`0,...,d_H(v)-1`.  Regard these role occurrences as the vertices of a
cyclic role multigraph `T`; consecutive tour positions are joined.  `T`
is a connected 2-regular multigraph.  For `H=K_2`, it is the two-vertex
cycle with two parallel edges.  Every base edge occurs twice in `T`.

Suppose initially `N'=dt` for an integer `t>=2`.  Divide each fiber into
`d` slots, each of size `t`.  For each shift vector
`z=(z_1,...,z_q) in (Z/dZ)^q`, map the role with label `r` at vertex `v`
to slot `(v, r+z_color(v))`.  Distinct roles of one base vertex go to
distinct slots.  Let `P_z` be `t` parallel copies of each edge of the role
cycle, mapped to these slots.  It is connected on its support and every
slot has `P_z`-degree either 0 or `2t`; `|E(P_z)|=2mt <= hdt=hN'`.

For a base edge `uv`, the two endpoint colors differ.  Independent uniform
shifts therefore put each of its two role-edge occurrences uniformly among
all `d^2` ordered slot pairs.  For every allowed pair of slots,
\[
 \mathbb E_z\,m_{P_z}(\text{slot pair})=\frac{2t}{d^2}.        \tag{3}
\]
Thus the total template coefficient `beta=t d^2/2`, distributed uniformly
over the shifts, exactly fills each slot-pair capacity `t^2`.

For Theorem B's integral part, use all `d^q` shift vectors equally.  Each
has coefficient
\[
 \alpha=\frac{t}{2d^{q-2}}.                                    \tag{4}
\]
If `N=dt` is divisible by `2d^(q-1)`, this is an integer.  Put `alpha`
separately colored copies of each `P_z` into a common slot multigraph.
Equation (3) makes the total multiplicity exactly `t^2` at every allowed
slot pair.  Detach all slots simultaneously as in Section 3.  Each color
becomes a simple cycle; together the colors partition **all** edges of
`H[I_N]`.  Each contains `t d_H(v)` vertices in the `v`-fiber, so its
mass is `h/d>1` and its length is `2mt`.  There are
`d^q alpha=td^2/2=dN/2` colors.

There are two useful smaller, exactly pairwise-independent shift families.
For `q<=3`, choose `x,y` uniformly and independently in `Z/dZ` and use
`z_1=x`, `z_2=y`, and, if needed, `z_3=x+y`.  Each pair is uniform on
`(Z/dZ)^2`, even for composite `d`.  Hence the `d^2` shift patterns have
individual coefficient `t/2`, integral whenever `2d | N`.

If `d` is a prime power, regard the `d` slots as the finite field `F_d`.
Give each role a distinct field label.  Assign the `q<=d+1` colors distinct
slopes in the projective line `F_d union {infinity}`.  For uniform
`x,y in F_d`, use shift `a x+y` for slope `a`, and shift `x` for the
infinite slope.  Any pair is uniform because the corresponding two linear
forms are independent.  Again there are only `d^2` patterns, each with
coefficient `t/2`; simultaneous detachment gives the full partition for
`2d | N`.  The case `d=1` is the single edge and also works with `N` even.
This proves Theorem B completely.

## 5. Polynomial-in-degree integral remainder for all blow-up sizes

For arbitrary `N`, put `t=floor(N/d)`, `N'=dt`, and `r=N-N'<d`.
First assume `N>=max(2d,d^2-1)`.  A role-template cycle uses `td_H(v)`
vertices in fiber `v`; using the **original** `G=H[I_N]` degrees, its mass
is `ht/N >= 1` by (2).  Thus deleting the `r` clones in each fiber does
not change the degree used for the heavy test.

The full uniform shift distribution in (3) can be replaced by a small
mixture.  For each shift vector record all indicators of the events
`(z_i,z_j)=(a,b)`, for `i<j` and `a,b in Z/dZ`.  There are at most
`M=binom(q,2)d^2` coordinates.  By Carathéodory's theorem the vector of
uniform pair marginals is a convex combination of at most
\[
 K\le M+1\le 1+d^2\binom{d+1}{2}                               \tag{5}
\]
actual shift vectors.  (All coefficients may be chosen rational, although
rounding only needs nonnegativity.)  Let their weights be `p_j` and put
`alpha_j=beta p_j`.  Their total multiplicity is exactly `t^2` at each
allowed slot pair.  Allocate `floor(alpha_j)` distinct colors of template
`P_j` and put every unallocated edge into a residual color.  These integer
multiplicities are nonnegative, and one simultaneous detachment gives a
literal packing of simple original-1-heavy cycles.  The residual among
retained clones has exactly
\[
 \sum_j\{\alpha_j\}|E(P_j)| \le K hN'\le K hN.                 \tag{6}
\]
All edges incident to deleted clones add at most
\[
 m(N^2-N'^2)\le 2mNr\le hdNr\le d(d-1)hN.                     \tag{7}
\]
This yields `p^int_1 <= (K+d(d-1)) hN` for the large-`N` case.

If `N<max(2d,d^2-1)`, the empty packing leaves at most
`mN^2 <= (dN/2)hN < d^3 hN` edges.  The upper bound in (5) is at least
`d^3`, so the claimed coefficient covers this case too.  Apply the
argument separately to every nontrivial component, use `d<=B`, and sum.
This proves (A).  The cycles are not required to belong to the fractional
orbit in Section 2; the detached colors are selected simultaneously.

## 6. Block transfer with the original host degrees

For each nonbridge block `F`, write `b_v=d_F(v)` and
`D_v=d_G(v)`.  The local blow-up has `max b_v/min b_v<=B`.  Apply
Theorem A inside each block with its **local** degrees, and discard from
these packings every cycle with original host mass `<c`.  The local
uncovered edges over all nonbridge blocks total at most
`C_B sum_F |V(F)|`.  Since every such block has at least three vertices,
standard block-tree accounting gives `sum_F |V(F)| <= 3r/2`, with
`r=|V(G)|-cc(G)`.  There are at most `r` bridge edges, which we leave
uncovered.

It remains to bound the total length of discarded cycles.  Put
`p_{F,v}=1-b_v/D_v`.  For a discarded local-1-heavy cycle `C`,
\[
 W_F(C)-W_G(C)=\sum_{v\in C}\frac{p_{F,v}}{b_v}
 >(1-c)W_F(C).                                                  \tag{8}
\]
(The strict inequality uses `W_F(C)>=1` and `W_G(C)<c`.)  Since
`|C|<=max b_v W_F(C)` and at most `b_v/2` edge-disjoint local cycles
visit `v`, the sum of their lengths is at most
\[
 \frac{B}{2(1-c)}
 \sum_{v\in F}b_v\Bigl(1-\frac{b_v}{D_v}\Bigr).            \tag{9}
\]
The following block-tree charge is at most `2r` when summed over all
blocks, including bridges:
\[
 \sum_F\sum_{v\in F}b_v\Bigl(1-\frac{b_v}{D_v}\Bigr)\le 2r.
                                                                    \tag{10}
\]
For completeness, root each block--vertex incidence tree, with parent
vertex `p(F)` for every block.  Then
`S=sum_F d_F(p(F))<=sum_F(|V(F)|-1)=r`.  The terms at parent vertices
sum to at most `S`.  At a nonparent vertex `v` in `F`, the contribution
is at most `D_v-b_v`, the sum of the degrees at `v` in its child blocks;
summing these contributions is at most `S` as well.  Combining (9)--(10)
with the local and bridge leftovers proves (C).  In an even graph every
cut has even size and hence there are no bridges.

## 7. A shared-petal small-threshold amplifier that does not work

This is a concrete unrestricted application, not a lower bound from a
prescribed support.  Fix `0<c<1`, choose an integer `k>=1` with
`3/(k+2)<c`, and let the base consist of a triangle on `u_1,u_2,u_3`
with `k` private leaf vertices adjacent to each `u_i`.  Write `d=k+2`;
the base has `h=3(k+1)`, `m=3(k+1)`, maximum degree `d`, and is
3-colorable.  Let `N` vary through multiples of `2d`.  The blow-up `G`
is even, has `n=3(k+1)N` vertices, and the complete tripartite core has
`3N^2=Theta_c(n^2)` edges.  Every core vertex has original degree `dN`,
so every core cycle has original mass at most `3/d<c`.

There is a maximal bad packing leaving **exactly** those core edges:
for each core fiber and each of its `k` private leaf fibers, decompose
their `K_{N,N}` into `N/2` Hamilton cycles by pairing consecutive
cyclic perfect matchings.  Each cycle has original mass `1+1/d`, and all
noncore edges are used.  No heavy cycle remains in the core.

However, the graph itself has a **full unrestricted** 1-heavy partition
by Theorem B's 3-colorable case.  It consists of `dN/2` cycles, each of
length `6(k+1)N/d` and original mass `3(k+1)/d>1`.  The global cycles can
enter and leave a cloned leaf block through different clones of its core
vertex.  Thus replacing private padding by groups shared within a core
cluster really can make the light core quadratic, but the same sharing
also enables unrestricted global refactorization.  It is not an
all-packing counterexample, for any choice of the fixed `c`.

## 8. Another example and the remaining question

Take any connected base consisting of a triangle with one pendant edge.
It has `h=4`, `m=4`, `d=3`, and `q=3`.  For every `N` divisible by 6,
Theorem B partitions its `4N^2` edges into `3N/2` cycles, each of length
`8N/3` and original mass `4/3`.  The base has a bridge, is nonregular, and
is not Hamiltonian.  The blow-ups are even and have `n=4N`, so this is a
quadratic-edge, globally refactorized family, not an `O(n)`-edge tautology.

For any fixed base `H`, Theorem A implies that an equal blow-up cannot
amplify a finite obstruction to superlinear unrestricted integral deficit
at `c<=1`.  The same is true uniformly for *variable* bases of bounded
maximum degree.  There remains no uniform bound from (A) when the base
degree grows, no theorem for arbitrary graphs, and no unrestricted
small-`c` counterexample.  An adversarial maximal packing, a fixed-support
rounding barrier, or this special-class theorem is not a resolution of the
original universal question.

`HeavyBlowup184Verify.py` checks the tour/role identities, all pair-marginal
capacities and original weights for several bases and many finite graphs;
it also checks exact literal integral partitions for small examples using
CP-SAT, literal orbit fractional loads, the rounding/deletion arithmetic,
and the concrete quadratic light-core packing in Section 7.  These finite calculations do
not replace the detachment theorem or the proofs above.

Reproduce from `/workspace/leanproject` with

```text
python3 -B Submission/HeavyBlowup184Verify.py
sha256sum Submission/Spec.lean
```

The verifier checked 141 connected atlas base graphs, 1,252 atlas block
charges, exact orbit loads, the `F_4` pair marginals, and literal CP-SAT
cycle partitions including a nonregular bridge base, an `N=8` original-
degree equality case after clone deletion, and an odd-template rounding.
For the `c=1/4` shared-petal test it checked `n=936`, 22,308 bad-packing
edges, 2,028 light-core edges, and an exact aggregate for a 169-cycle
1-heavy full detachment.  The aggregate test is not itself a CP-SAT
materialization of those 169 cycles; their existence is by the cited
detachment theorem.  The unchanged specification hash is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
