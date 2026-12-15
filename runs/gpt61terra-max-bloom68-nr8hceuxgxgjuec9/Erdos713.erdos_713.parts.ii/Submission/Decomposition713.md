# Decompositions of extremal functions and sharp-power switching

## Status and conventions

This is a partial, unrestricted reduction, not a proof or disproof of the
irrational-sharp-exponent question for a single finite graph. All graphs are
finite, simple, and copies are **non-induced**. Write `f_F(n)=ex(n,F)` for
arbitrary `n`-vertex host graphs. A sharp power means
`f_F(n)=(c+o(1))n^a`, with `c>0`; it is stronger than `Theta(n^a)`.
For an edgeless forbidden graph there is no free host once its order fits;
where an extremal-number convention is needed below, take the empty maximum
to be zero. Otherwise the statements are for sufficiently large `n` or have
a free host.

The component and 2-core identities, the minimal-witness switching result,
the bouquet, rooted gluing and C4-flower lemmas, and the infinite-family
model below are mathematical proofs. The independent Lean module
`Submission/Decomposition713.lean` kernel-checks the analytic switching lemma
and binary graph switching consequence, the latter with a no-isolates padding
hypothesis. `Submission/LeafPeeling.lean` kernel-checks the 2-core bound.
`Submission/UniversalComponents713.lean` proves an all-orders linear-gap and
binary sharp-maximum identity for **arbitrary** finite summands, including
isolates. `Submission/UpperLog713.lean` kernel-checks finite maxima, invariance
under linear additive errors, sharp-power-to-upper-log transfer, the 2-core
identity, and arbitrary binary disjoint sums. It also gives the finite-maximum
sharp-envelope conclusion **assuming** the linear-gap inequality. The
independent `Submission/Gluing713.lean` kernel-checks the analytic
asymmetric-bound and mixed-error sharp-equivalence implications, including a
graph theorem **assuming** the mixed bound. The many-component graph
inequality and minimality, rooted gluing inequality and block-tree, C4-flower,
and infinite-family proofs are **not** claimed to be formalized in Lean. None
of these modules imports or invokes the specification. The accompanying Python
program gives finite regression checks, not a proof of an infinite theorem.

## 1. Exact disconnected-component and 2-core reductions

Delete the isolates of `H`, obtaining `H°`. For `n>=|H|`, a copy of `H°`
extends to `H` by placing the isolated vertices on unused host vertices;
therefore `f_H(n)=f_H°(n)`. Let the non-isolated connected components of `H`
be `F_1,...,F_s`, with `s>=1`, put `h_i=|F_i|`, and set

    M(n) = max_i f_{F_i}(n),       q = sum_i h_i - max_i h_i.

For every `n>=|H|`,

    M(n) <= f_H(n) <= M(n) + q*n - q*(q+1)/2.                 (1)

In particular `f_H(n)=max_i f_{F_i}(n)+O_H(n)`. To prove the upper bound,
put a largest component last and greedily select disjoint copies of the
preceding components. At the first failure, the remaining graph is free of
that component. If the first `s-1` selections succeed, the remainder must be
`F_s`-free, for otherwise the disjoint copies form `H°`. At most `q` vertices
were removed.
Adding isolated vertices preserves `F_i`-freeness, since each `F_i` has no
isolates. On an `n`-vertex graph at most `q*n-q*(q+1)/2` edges meet a set of
at most `q` vertices; this quantity is increasing for `q<=n`. The lower bound
is immediate from `F_i ⊆ H`.

The linear error is genuinely needed: for `H=2K_2`, its two components have
extremal function zero, while `f_H(n)=n-1` for `n>=4`. This also shows that a
sharp exponent 1 for a disconnected graph need not pass to a component.
The no-isolate condition in the padding argument is essential at small
orders: for instance forbidding three isolated vertices makes the extremal
sequence drop from 1 at order 2 to 0 at order 3 under the empty-maximum
convention.

If one `F_j` contains every other `F_i`, or more generally if
`f_{F_i}(n)<=f_{F_j}(n)+O(n)` for all `i`, then

    f_H(n) = f_{F_j}(n) + O_H(n).                             (2)

The same conclusion holds when all the other components are forests. More
generally, any component dominated by the maximum of the others up to
`O(n)` can be removed without changing `f_H` by more than `O(n)`.

If at least one component contains a cycle then `M(n)/n -> infinity`, so (1)
actually gives `f_H(n) ~ M(n)` **without assuming a sharp power**. To see
superlinearity, if `F` contains a cycle of length `l`, take `G(n,p)` with
`p=c_0 n^{-1+1/(l-1)}` for a sufficiently small constant `c_0` and delete one
edge from each `l`-cycle. This gives a `C_l`-free, hence `F`-free graph with
`Omega(n^{1+1/(l-1)})` edges. Conversely every fixed forest has `O(n)`
extremal number by low-degree deletion and greedy tree embedding.

Let `C(H)` be the unique 2-core, the terminal graph under repeatedly deleting
vertices of degree at most one. Unconditionally,

    f_{C(H)}(n) <= f_H(n) <= f_{C(H)}(n)+C_H*n.                (3)

For one deleted vertex `x`, use a host-minimum-degree pruning at threshold
`|H|-1`; any remaining copy of `H-x` extends greedily across the leaf. If
`x` or another vertex is isolated, either work on the support and relocate
isolates or use the kernel-checked `LeafPeeling.extremal_delete_bounds`; do
not assume padding is automatically safe. Iteration gives (3). It follows
that any sharp law with `a>1` transfers **both ways with the same c and a**
between `H` and its 2-core.

There is also a coarser but all-orders form for an arbitrary disjoint sum,
including isolates. Put `C_J=|J|*max(|J|-2,0)`. For every `m<=n`,

    f_J(m) <= f_J(n)+C_J*n.                                   (3a)

Indeed the 2-core has no isolates, so its extremal function is nondecreasing,
and (3) gives (3a) with this explicit `C_J`. If `H=F disjoint-union J`, then
for **all** `n` (with the empty-maximum convention above),

    max(f_F(n),f_J(n)) <= f_H(n)
      <= max(f_F(n),f_J(n))+(|F|+C_J)*n.                      (3b)

To see this, either a host is `F`-free, or delete a copy of `F`; the
remainder is `J`-free, at order `n-|F|`. The deleted vertices account for at
most `|F|n` edges, and (3a) bounds the remainder at order `n`. This gives a
uniform linear gap without incorrectly padding `J`-free graphs. Both (3a)
and (3b), as well as the associated binary superlinear sharp-maximum
identity, are kernel-checked in `Submission/UniversalComponents713.lean`.

Combining (1) and (3) gives the unrestricted reduction

    f_H(n) = max_{F in A(H)} f_F(n) + O_H(n),                  (4)

where `A(H)` consists of the inclusion-maximal isomorphism types among the
connected components of the 2-core; repeated or contained components can be
deleted. Every member of `A(H)` has minimum degree at least two and is
bipartite when `H` is. If `A(H)` is empty, `f_H=O(n)`. If `A(H)={F}`, every
sharp superlinear law of `H` passes to this connected subgraph exactly. If
there are several incomparable components, (4) is a finite maximum, not an
individual sharp-equivalent reduction.

For a bipartite `H` with at least two edges, a positive sharp law has
`1<=a<2`: a matching or a star supplies `Omega(n)` (according as `H` has
adjacent edges or is itself a matching), and `H ⊆ K_{s,t}` gives a
Kovari--Sos--Turan bound `O(n^{2-1/s})`. Consequently an irrational sharp
exponent lies strictly between 1 and 2, and the linear errors above vanish
on its scale.

### An unrestricted reduction for upper logarithmic exponents

Define, for any finite graph `F`,

    u(F) = limsup_{n->infinity} log(f_F(n)+n)/log n.          (4a)

Only `n>=2` matters. The added `n` handles forests and zero extremal
functions uniformly; `u(F)` is always finite and lies in `[1,2]`. From (4),

    u(H) = max(1, max_{F in A(H)} u(F)),                      (4b)

with the inner maximum over the empty set omitted. Indeed, if `M` is the
maximum in (4), then `M+n <= f_H+n <= C_H*(M+n)` for large `n` (and the
same bound holds with `M=0` when `A(H)` is empty). For nonempty `A(H)`,
`log(M+n)/log n` is exactly the maximum of the finitely many normalized
logs. Finite maxima commute with limsup, and multiplication by a fixed
positive constant changes a normalized log by `o(1)`. A cyclic 2-core
component has `u(F)>1` by the random-graph lower bound above.

Consequently, **every** bipartite `H` with `f_H~c n^a`, `a>1`, has a
connected minimum-degree-two 2-core component `F` with `u(F)=a`. Unless
`H` is already connected and equal to its 2-core, this is a proper subgraph.
Thus a sharp irrational exponent always passes to a smaller *upper
logarithmic* exponent in the reducible case; this does not establish that a
sharp equivalent passes. In particular, the following stronger connected-graph
statement would resolve the original sharp question for all finite
bipartite graphs: every connected bipartite graph of minimum degree at
least two has a **rational upper logarithmic exponent**. This hypothesis
does not assert a sharp limit, or even `Theta(n^{u(F)})`.

For a minimum-order disconnected sharp-irrational witness, the stronger
switching theorem below makes **every** component satisfy `u(F_i)=a`.
By contrast, liminf of a finite maximum need not equal the maximum of the
individual liminfs. The infinite-family model in Section 5 gives genuine
graph extremal functions with precisely this strict inequality. None of
these logarithmic observations proves rationality of `u(F)` for all
connected finite bipartite `F`.

## 2. What a sharp maximum does and does not imply

Suppose `a>1` and `f_H(n)~c n^a`. By (1), or by (4),

    max_i f_{F_i}(n)/n^a -> c.                                 (5)

At least one component satisfies `limsup f_{F_i}(n)/n^a=c`; every component
has limsup at most `c`. This does **not** by itself imply that any individual
ratio converges, or even that any `f_{F_i}` is `Theta(n^a)`.

There are useful sufficient conditions:

* If one index `j` satisfies `limsup max_{i != j} f_{F_i}(n)/n^a < c`, then
  `f_{F_j}(n)~c n^a`. In particular this holds if all other components are
  `o(n^a)`.
* If all but at most one of the normalized component ratios converge, then
  some component has limit `c`: either one of the convergent ratios has
  limit `c`, or their maximum is eventually separated from `c` and the last
  ratio must converge to `c`.
* If every component is known to have `Theta(n^{r_i})` for a rational
  `r_i`, (1) makes the sharp exponent of `H` the rational number
  `max_i r_i`, even if none of the corresponding sharp constants is known.
  The additive `n` term can be included as an extra rational exponent 1.

A stronger necessary condition is available for a minimum-order hypothetical
counterexample. Suppose there exists a finite bipartite graph with a sharp
irrational exponent, and choose `H` with the **fewest vertices**, over all
such graphs and exponents. Then `H` has minimum degree at least two, by (3).
If it is disconnected with components `F_1,...,F_s`, `s>=2`, then:

1. The `F_i` form an antichain under non-induced graph containment. More
   generally no `f_{F_i}` is bounded by `max_{j!=i} f_{F_j}+O(n)`.
2. For every `i` there is `delta_i>0` such that for every `N` and `epsilon>0`
   some `n>=N` satisfies `max_{j!=i} f_{F_j}(n)/n^a <= c-delta_i` and
   `|f_{F_i}(n)/n^a-c|<epsilon`. In particular each component has limsup
   `c` and liminf strictly below `c`; the maximizing components must
   genuinely switch.
3. No component has `Theta(n^r)` for any rational `r`. If one has
   `Theta(n^r)` for any real `r`, its exponent must equal the same
   irrational `a`. No component has any sharp positive power: a rational
   sharp exponent contradicts the preceding assertion, and an irrational
   one would be a smaller counterexample.

Proof: every `F_i` and every graph obtained by deleting one component is
smaller and bipartite. If the normalized maximum of the remaining components
converged to `c`, (1) would make the latter graph a smaller counterexample.
It lies below the envelope in (5), so its failure to converge means that it
falls a fixed positive distance below `c` infinitely often. Then the deleted
component is uniquely responsible for (5) along those indices. This applies
to every `i`. Containment or `O(n)` dominance would prevent such a unique
win. Finally `Theta(n^r)` and the positive finite limsup force `r=a`.

This is an unrestricted reduction to either a connected minimum-degree-two
witness or a very special switching antichain; it does **not** rule out the
second case. In Lean, `indispensable_component_switches` proves the analytic
part for one sequence versus the maximum of all the others, and
`disjoint_sum_component_switches` specializes it to two actual components.
The existence and graph-theoretic minimality argument for arbitrarily many
components is the mathematical proof above, not a Lean claim.

## 3. One-vertex bouquets: general Theta and a sharp special case

For a graph `F` with a designated vertex `r` and an integer `t>=1`, let
`F_r^{vee t}` be `t` copies of `F` sharing only `r`. Suppose `F` is connected
with at least one edge. Set `d=(t-1)(|F|-1)`. For all `n`,

    f_F(n) <= f_{F_r^{vee t}}(n)
      <= 2^{2d+2} f_F(n) + d*n.                                (6)

Proof. In an `F_r^{vee t}`-free host `G`, for each `v` choose a maximal
family of rooted `F`-copies whose petals are disjoint. There are at most
`t-1`. Their nonroot vertices form a set `S_v` of size at most `d` meeting
every rooted copy at `v`. The unordered pairs `{v,w}` with `w in S_v` are at
most `d*n`. Select each vertex independently with probability 1/2, and keep
a selected vertex `v` only if no vertex of `S_v` was selected. The kept set
`I` has no conflict pair, so `G[I]` is `F`-free. Each host edge outside the
conflict pairs has probability at least `2^{-2d-2}` of having both ends in
`I`. As `F` has no isolates, pad `G[I]` to order `n` by isolates. Averaging
proves (6).

If the designated root is adjacent to every other vertex of `F`, every
rooted `F`-copy meets `S_v` at a root-neighbor. Simply delete all conflict
edges, obtaining the sharper `f_{F_r^{vee t}}<=f_F+d*n`. A bipartite graph
with a universal root is a star, so this observation alone does not reduce
arbitrary cyclic bipartite blocks.

For a useful class of block trees, let `F` be connected, vertex-transitive,
and contain a cycle. Suppose a connected graph `H` contains `F` and every
block of `H` is a non-induced subgraph of `F` (bridges are blocks). Then

    f_H(n) = Theta(f_F(n)).                                    (7)

Indeed embed `H` in a fixed tree `T` of copies of `F` glued one vertex at a
time: vertex transitivity lets each block's attachment vertex be sent to the
chosen host articulation. At each step, if `J` is the already constructed
tree of copies and `v` is the next attachment, a copy of `F` through `v` is
contained in `J`; transitivity maps the root of the next copy to `v`. Thus
`J vee_v F ⊆ J vee_v J`. Apply (6) finitely many times, and use
`f_F(n)=omega(n)` because `F` contains a cycle. Containment gives the reverse
inequality. For example any fixed cactus whose cyclic blocks are all `C4`
(and with arbitrary bridges) has `Theta(n^{3/2})` extremal growth; if its
cyclic blocks are all `C6`, the corresponding known order is
`Theta(n^{4/3})`. These statements determine any sharp exponent, but (7)
**does not transfer a sharp coefficient** and does not by itself prove that a
sharp limit exists.

### Edge-rich gluing and heterogeneous block trees

The following uses, and strengthens quantitatively in this situation, the
edge-gluing idea of Kupavskii--Polyanskii--Tomon--Zakharov,
`arXiv:2010.07191`, Section 4. Let `A` and `B` be fixed graphs without
isolated vertices, each with a distinguished edge. Glue those edges, with no
other identifications, and suppose an automorphism of `B` swaps its two
endpoints. This makes the two possible endpoint identifications isomorphic;
call the resulting single graph `T`. For every `0<delta<=1/2`,

    f_T(n) <= f_A(n)/(1-delta)^3 + f_B(n)/delta^3.             (7a)

To prove this, call a host edge `A`-bad if, conditional on retaining its
endpoints, a random `(1-delta)`-vertex subset contains a copy of `A` through
the edge in its distinguished-edge role with probability at most `delta`.
For a random such subset `U`, retain each `A`-bad edge in `G[U]` if there is
no such copy of `A` through it in `G[U]`. The retained subgraph is `A`-free:
otherwise its distinguished edge would contradict its retention. Padding is
safe since `A` has no isolates. Each `A`-bad edge survives with probability
at least `(1-delta)^3`, so there are at most
`f_A(n)/(1-delta)^3` of them. Similarly, at most `f_B(n)/delta^3` host edges
are `B`-bad, where a `B`-bad edge has success probability at most `1-delta`
when other vertices are retained with probability `delta`. If an edge is
bad for neither pattern, color all other vertices red or blue independently
with probabilities `1-delta,delta`; give both colors to the edge endpoints.
The probabilities of an `A` copy in red and a `B` copy in blue sum to more
than 1. They therefore coexist, meet only on that edge, and give `T`.
The edge-flip hypothesis is essential for claiming a bound for a *single*
specified gluing by this argument: without it, the conclusion is for the
family of both endpoint identifications, not necessarily either member
alone. For example, gluing two `P3`s along a distinguished end edge gives
`K_{1,3}` or `P4`, depending on the endpoint identification; their extremal
numbers at `n=4` are 4 and 3 respectively.

Optimizing `delta`, with zero values interpreted by continuity, gives an
absolute constant `C` such that

    max(f_A,f_B) <= f_T
       <= f_A + C*(f_A^(3/4)*f_B^(1/4) + f_B).               (7b)

All functions in (7b) are evaluated at the same `n`. For example, when
`0<f_B<=f_A/16`, take `delta=(f_B/f_A)^(1/4)` in (7a); for larger `f_B`
use `delta=1/2`. Thus if `f_B=o(f_A)`, then `f_T~f_A`; unlike a mere
`Theta` bound, this preserves every sharp coefficient.

Now let `J,F` be connected, `F` have an edge, and designate roots `u,r`.
Let `D_r(F)` be **two disjoint** copies of `F` with an extra edge joining
their roots, and let `J+` be `J` with a new leaf at `u`. Glue the leaf edge
of `J+` to the connecting edge of `D_r(F)`. The latter has an automorphism
swapping that edge's endpoints, and the resulting graph contains the
one-vertex sum `J_u vee_r F`. Leaf peeling and (7a) therefore give

    f_{J vee F}(n) <= [f_J(n)+(|J|-1)n]/(1-delta)^3
                         + f_{D_r(F)}(n)/delta^3.              (7c)

Consequently, **without any symmetry condition on `F`**, the sufficient
condition `n+f_{D_r(F)}=o(f_J)` implies `f_{J vee F}~f_J`.
The bridge-double function is a genuine additional quantity; it is not
silently identified with `f_F` in general.

There is a useful sufficient condition for controlling this quantity. If
some automorphism of `F` sends `r` to a neighbor `s` of `r`, then

    f_{D_r(F)}(n) = O_F(f_F(n)+n).                            (7d)

Proof: form `W=F_r^{vee 2}`, choose `s` in its first petal, and form
`K=W_s^{vee 2}`. In one copy of `W`, take its second petal as the first
`F` of `D_r(F)`; its root is adjacent to the common `s` through the first
petal. In the other copy of `W`, take its first petal as the second `F`,
using the automorphism to place root `r` at `s`. The two `F` copies are
disjoint and the intervening edge is present, so `D_r(F) subset K`. Two
applications of (6) prove (7d). Explicitly, if `h=|F|`, the right side can
be bounded by

    2^(6h-2) f_F(n) + (h-1)*(2^(4h-2)+2)n.

Combining (7b)--(7d) yields the following actual one-cut-vertex bound, for
this root hypothesis, with a constant depending only on `J,F`:

    max(f_J,f_F) <= f_{J vee F}
      <= f_J + C_{J,F}*[f_J^(3/4)*(f_F+n)^(1/4) + f_F+n].     (7e)

In particular, if `n+f_F=o(f_J)`, then `f_{J vee F}~f_J`. If
`f_J=O(n^a)` and `f_F=O(n^b)` with `1<=b<a`, (7e) explicitly bounds the
additive difference by `O(n^((3a+b)/4))`. This is a sharp equivalence when
`f_J=Theta(n^a)`, but it does **not** assert a linear additive error.
Vertex-transitive `F` always satisfies the root hypothesis, but so do many
non-vertex-transitive graphs: for example every vertex of the ladder
`P_m square K2` moves to an adjacent vertex by the rail-swap automorphism.

Iterating (7e) gives a heterogeneous block-tree theorem. Let connected `H`
have an edge, root its block-cut tree at an arbitrary block `B0`, and assume
that, for each other block `B`, an automorphism of `B` sends its parent
articulation vertex to an adjacent vertex of `B`. Bridges `K2` satisfy this.
Put `M_B(n)=max_B f_B(n)`. Then

    M_B(n) <= f_H(n) <= C_H*(M_B(n)+n).                       (7f)

Indeed attach blocks in parent-before-child order, and absorb the mixed
term in (7e) into `f_J+f_B+n`. Just as in (4b), (7f) also gives the exact
upper-logarithmic identity `u(H)=max_B u(B)`, even when the blocks switch.
If any block is cyclic, `M_B=omega(n)` and `f_H=Theta(M_B)`. If in addition
`B0` is cyclic and every other block has
`f_B=o(f_{B0})`, induction using the *sharp* part of (7e) gives

    f_H(n) ~ f_{B0}(n).                                       (7g)

Thus a sharp superlinear exponent and coefficient pass both ways in this
dominant-block case. The root block `B0` is unrestricted: for instance,
all but one block may be vertex-transitive. If every cyclic block is known
`Theta(n^r)` for some rational `r`, (7f) excludes a sharp irrational exponent
for `H`, even if no block's leading coefficient is known. A concrete sharp
case is any fixed connected cactus with exactly one `C4` block, all other
cyclic blocks `C6`, and arbitrary bridges: iterating (7e) gives
`f_H=f_C4+O_H(n^(35/24))=(1/2+o(1))n^(3/2)`. Equal-order subordinate blocks
are *not* covered by (7g), and (7f) alone does not transfer a sharp
coefficient.

There is also a converse form useful in the irrational-witness reduction.
Under the hypotheses of (7f), suppose `f_H~c n^a` with `a>1`, and every
block other than `B0` has `f_B=o(n^a)`. Then (7f) forces
`f_{B0}=Theta(n^a)` (and `B0` is cyclic), so (7g) applies and
`f_{B0}~c n^a`. Thus strict dominance can be checked against the *known
sharp scale of H*, without initially knowing the order of `B0`.

In particular, let `H` be a connected minimum-order hypothetical bipartite
sharp-irrational witness with at least two blocks. Suppose that for every
block `B` and vertex `v in B`, some (possibly vertex-dependent) automorphism
of `B` sends `v` to a neighbor. At least two distinct blocks must have
positive limsup of `f_B(n)/n^a`: otherwise root at the unique such block,
apply the preceding paragraph, and get a smaller witness. Each such block
has `u(B)=a`; its normalized ratio has no limit, and it has neither any
sharp positive power law nor `Theta(n^r)` for rational `r`. This is a
necessary co-dominance/oscillation condition, not an
exact block maximum or an assertion that these blocks uniquely win. It does
not cover cut-vertex blocks that fail the rooted automorphism condition.

### A linear-removal theorem for four-cycle flowers

For a flower of four-cycles there is a substantially stronger result. Let
`B_t` be `t>=1` copies of `C4` meeting in exactly one common vertex and
otherwise vertex-disjoint. Define `d=t-1` and `K=3t`. Every `B_t`-free
`n`-vertex graph can be made `C4`-free by deleting at most

    C_t*n,    C_t = 2*d^2 + 3*d*(1 + binom(K-1,2)).            (8)

Consequently, for all `n`,

    f_C4(n) <= f_{B_t}(n) <= f_C4(n)+C_t*n,
    f_{B_t}(n) ~ (1/2)n^{3/2}.                                (9)

Proof of (8). Call an unordered pair `uv` **heavy** if it has at least `K`
common neighbors, and let `D` be the graph of heavy pairs. `Delta(D)<=d`:
otherwise, at a vertex `v` with `t` distinct heavy partners `w_i`, choose
two common neighbors for each `v,w_i`, avoiding all partners and previous
choices. At most `(t-1)+2(t-1)` vertices are excluded at each step, so
`K=3t` suffices; the resulting `t` squares form `B_t` at `v`.

For every vertex `x`, the matching number of `D[N_G(x)]` is at most `d`.
Given `t` disjoint heavy pairs inside `N_G(x)`, choose for each pair one
common neighbor outside `x`, all pair endpoints, and all earlier choices.
Again `3t` suffices, and the resulting squares form `B_t` at `x`. A maximal
matching covers the edges of `D[N_G(x)]` with at most `2d` vertices; because
`Delta(D)<=d`, that induced heavy graph has at most `2d^2` edges. Therefore

    sum_{uv heavy} |N(u) intersect N(v)|
       = sum_x e(D[N_G(x)]) <= 2d^2*n.

For each originally heavy pair `uv`, delete the edges from `u` to its
original common neighbors with `v`. This costs at most `2d^2*n` edges and
leaves all pair-codegrees at most `K-1`.

In the remaining graph, at each `v` choose a maximal collection of
rooted `C4`s disjoint away from `v`. It has at most `d` members, and the
union `S_v` of their petals has at most `3d` vertices and meets every rooted
square. Form at most `3d*n` conflict pairs `{v,w}`, `w in S_v`, and delete
the host edges among those pairs. Every surviving square has a conflict
pair on a **diagonal**, since the conflict partner of any chosen vertex lies
on that square but cannot be joined to it by a surviving square-edge. A
fixed diagonal lies in at most `binom(K-1,2)` squares, by the codegree
bound. Thus at most `3d*n*binom(K-1,2)` squares remain; delete one edge from
each. This proves (8), including extra host edges and non-induced copies.
The final asymptotic in (9) is the classical C4 extremal asymptotic.

## 4. Where gluing principles fail

**Gluing over more than one vertex can change even the exponent.** Two copies
of `P3`, glued along their two nonadjacent endpoints, form `C4`. Yet
`f_{P3}(n)=floor(n/2)` whereas `f_C4(n)=Theta(n^{3/2})`.

Even gluing along a **connected** fixed subgraph can change the leading
constant. Two copies of `C4` with a common `P3` form `K_{2,3}`. Furedi's
sharp theorem gives

    f_C4(n) ~ (1/2)n^{3/2},
    f_{K_{2,3}}(n) ~ (sqrt(2)/2)n^{3/2}.                     (10)

Thus the difference from the maximum of the two constituent extremal numbers
is `Theta(n^{3/2})`, not `O(n)`. The copies share three vertices and two
edges, not just a cut vertex. A derivation of (10) and the construction is
reproduced in `/workspace/erdos713_research/SelfSimilarExtremal713.md`;
Furedi's general result is stated in the corpus at
`/corpus/src/2107.10610/2107.10610.tex`, Introduction.

The following is a distinct obstruction for a **one-vertex gluing**. Let
`F=K_{2,3}` rooted at one of the two vertices of degree 3, and let
`H=F_r^{vee 2}`. For each prime power `q`, take the point-line incidence
graph of the projective plane of order `q`, and duplicate every point (not
lines). There are `M=q^2+q+1` points and lines, so the resulting graph has
`n=3M` and `2M(q+1)` edges. The two clones of a point have `q+1` common
line-neighbors, clones of distinct points have exactly one, and two lines
have exactly two common neighbors. Thus every `K_{2,3}` has its 2-side equal
to a point's two clones. All copies rooted at a clone share the other clone,
and no line can be a degree-3-side root. The host is therefore `H`-free.

To make it `F`-free, for each of the `M` twin pairs one must reduce its
number of common neighbors from `q+1` to at most 2. Since the edge sets for
different point pairs are disjoint, at least `M(q-1)=Omega(n^{3/2})` edge
deletions are necessary. Deleting exactly that many suffices. This refutes
the general *linear edge-removal* strategy even for a one-vertex bouquet of
a 2-connected bipartite block.

The removal obstruction can even occur at the **sharp extremal density of
`F`**. Fix integers `b>=2, k>=1`, let `F=K_{2,bk+1}` be rooted at a
vertex of degree `bk+1`, and let `H=F_r^{vee b}`. By Furedi's sharp theorem,
choose a `K_{2,k+1}`-free graph `Q_N` on `N` vertices with
`e(Q_N)=(sqrt(k)/2+o(1))N^(3/2)`. Replace each vertex by `b` independent
clones and each edge by a complete bipartite graph between clone groups.
The resulting graph `G_N` has `n=bN` vertices and

    e(G_N)=b^2 e(Q_N) ~ (sqrt(bk)/2)n^(3/2) ~ f_F(n).          (10a)

Clones from *different* base vertices have at most `bk` common neighbors,
so the 2-side of every `F` copy is inside one clone group. A copy rooted at
`v` therefore uses another clone from `v`'s group. There are only `b-1`
possible partners, whereas the `b` petals of `H` require `b` distinct
partners. Thus `G_N` is `H`-free.

Yet making `G_N` `F`-free needs `Omega(n^(3/2))` edge deletions. Choose a
fixed pair of clones in each group. In the group of a base vertex of degree
`d_i`, they have `b*d_i` common neighbors; at least `(b*d_i-bk)_+` incident
edges must be deleted. A deleted edge is counted for at most two groups, so

    deletions >= (1/2) sum_i (b*d_i-bk)_+
              >= b*e(Q_N) - (bk/2)N = Omega(n^(3/2)).        (10b)

In the smallest case `b=2, k=1`, keeping only the two parallel copies of a
`C4`-free base graph deletes `2e(Q_N)` edges and is `K_{2,3}`-free. Together
with (10b), the optimal deletion count is `(2+o(1))e(Q_N)`, i.e. asymptotically
half the edges of `G_N`. Taking projective polarity graphs for `Q_N` gives
an explicit subsequence; the Python checks cover several finite examples.
This is a genuine failure of sparse stability/removal even **near** the
numerical `F` extremum, for an `H` with a single cut vertex and identical
2-connected bipartite blocks.

Neither construction proves `f_H(n)>f_F(n)+O(n)`: being far from `F`-free,
even at `(1+o(1))f_F(n)` edges, is not a numerical extremal-number gap.
A general `f_H=max_B f_B+O(n)` theorem remains unproved here, including
under the hypotheses of (7e)--(7g). Without those hypotheses, transfer of a
sharp irrational limit to one block is also unproved. The multi-vertex
overlap examples above do not purport to refute such a theorem restricted to
a single cut vertex.

## 5. A genuine infinite-family switching countermodel

The following construction shows that (5), even supplemented by genuine
graph extremal functions for connected bipartite forbidden graphs and their
usual sampling and disjoint-union properties, is insufficient to force an
individual sharp component. The families are infinite; they are not a
counterexample for one fixed finite `H`.

Take `a=sqrt(2)`, `epsilon=0.1`, `C=20`, `p=a-epsilon>1`,
`q=a+epsilon<2`, and `beta=2-q>0`; `C*beta>8`. On the logarithmic coordinate
`s>=0`, let `T_j=3^j`. On each interval `[T_j,3T_j]` put the triangle of
height `epsilon*T_j`, with slopes `+epsilon` and `-epsilon`. Put the triangles
of even index into `phi_0` and of odd index into `phi_1`, taking both to be
zero before 1. Their supports are disjoint except at endpoints. Define

    b_i(x) = C*x^a*exp(-phi_i(log x)),  x>=1.                 (11)

Each `phi_i` is `epsilon`-Lipschitz, `b_i(x)/x` increases,
`b_i(x)/x^q` decreases, and `b_i(x)>=C*x^p`. Also
`max(b_0(x),b_1(x))=C*x^a`. At the peaks `log x=2*T_j`, the active
normalized function has value `C exp(-epsilon*T_j)` and the other has value
`C`. Each normalized function therefore has liminf 0 and limsup `C`; indeed
its upper and lower logarithmic exponents are `a` and `a-epsilon/2`.

For each `i`, let `F_i` be the family of **all connected bipartite graphs**
`J` with `e(J)>b_i(v(J))`. Then

    ex(n,F_i) ~ 2*b_i(n).                                      (12)

Proof. Since `b_i(x)/x` increases, `b_i` is superadditive. A graph `G` avoids
`F_i` exactly when every disjoint `A,B` satisfies
`e(A,B)<=b_i(|A|+|B|)`: a violating crossing graph has a connected component
violating its own budget, and a forbidden connected bipartite copy provides
a violating cut. A maximum cut gives `ex(n,F_i)<=2*b_i(n)`.

For the lower bound fix `0<delta<1` and use `G(n,r_n)` with
`r_n=4(1-delta)b_i(n)/n^2`. For a cut of total size `k`, its expected crossing
edge count `mu` obeys

    mu <= (1-delta)b_i(k)*(k/n)^beta.

For `k<=eta*n` with small enough fixed `eta`, Chernoff gives
`Pr(e(A,B)>b_i(k)) <= (k/n)^{beta*b_i(k)/2} <= (k/n)^{4k}`.
There are at most `(2e*n/k)^k` such cuts; the sum is `o(1)` after splitting
at `sqrt(n)`. For `k>eta*n`, the Chernoff tail is `exp(-Omega(b_i(k)))`
and `b_i(k)>=C*(eta*n)^p`, which beats all `3^n` cuts because `p>1`. The
whole random graph has `(2(1-delta)+o(1))*b_i(n)` edges with high probability.
Letting `delta` tend to zero proves (12).

Let `P_i` be the `F_i`-free class, and `P=P_0 union P_1`. Each `P_i` is a
subgraph-closed class closed under disjoint union. The class `P` is also
subgraph-closed and

    ex(n,P)=max(ex(n,F_0),ex(n,F_1)) ~ 2C*n^{sqrt(2)}.          (13)

Neither component-family extremal function is `Theta(n^{sqrt(2)})`, much
less sharply equivalent to a positive constant times that power. Their upper
logarithmic exponents are both `a`, their lower logarithmic exponents are
both `a-epsilon/2`, and the union class has both exponents equal to `a`.
The class `P` can be described by forbidding all unions of one `F_0`
obstruction and one `F_1` obstruction with every possible overlap; these
union obstructions need not themselves be bipartite, and there is no assertion
of a single forbidden graph.

In fact none of `P_0`, `P_1`, or `P` has a finite forbidden-subgraph
description. If finitely many graphs described one of these classes, each
would contain some fixed `J in F_0` (or in the appropriate `F_i`). In
`G(n,n^{-beta/2})`, the expected number of copies of any fixed `J in F_i` is
at most `n^{v(J)-beta*e(J)/2}=o(1)`, since `e(J)>C v(J)` and
`C beta/2>4`. With high probability this random graph avoids the finite
list but has `Theta(n^{2-beta/2})=omega(n^a)` edges, contradicting the upper
bound. This explicitly identifies the finite-forbidden-graph rigidity that
is missing from the switching model.

## 6. Sources, verification, and remaining gap

* Furedi's sharp `K_{2,t}` theorem, including (10): Gerbner,
  `arXiv:2107.10610`, Introduction, in `/corpus/src/2107.10610`.
* Kupavskii--Polyanskii--Tomon--Zakharov, *The extremal number of surfaces*,
  `arXiv:2010.07191`, Section 4, in `/corpus/src/2010.07191/main.tex`, gives
  the edge-rich gluing method. The unequal-retention sharpening (7a) and the
  bridge-double/block consequences are proved above.
* Bukh--Conlon, `arXiv:1506.06406`, studies powers of rooted trees and
  achieves every rational exponent in `(1,2)` for a finite *family*, in
  `Theta` order; its allowance for additional overlap configurations is
  relevant when trying to pass from a family to one fixed gluing.
  Jiang--Jiang--Ma, `arXiv:2007.02975`, further studies the single-graph
  rooted-power problem.
* `lake build Submission.Decomposition713 Submission.UniversalComponents713
  Submission.UpperLog713 Submission.Gluing713 Submission.LeafPeeling` succeeds.
  The printed theorem axioms are only `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx` occurs. `python3
  Submission/Decomposition713Verify.py` checks small graph flower deletion
  instances, bridge-double embeddings, edge-orientation examples,
  projective-plane and polarity blowups, and the switching profiles. These
  are regression checks, not a substitute for the proofs.
* The specification was neither edited nor imported by these modules.

The remaining obstruction is precise: rule out the antichain switching in
Section 2 using properties special to finitely many *single-graph* extremal
functions, or prove a valid sharp gluing/deletion principle for the relevant
cut-vertex blocks. Merely knowing every connected graph's *sharp* exponent is
rational is not, via (4) alone, enough to resolve a disconnected graph whose
components have no sharp laws. No general block-level linear error, graph
counterexample to that particular cut-vertex claim, or unrestricted
single-graph irrational witness is asserted here.
