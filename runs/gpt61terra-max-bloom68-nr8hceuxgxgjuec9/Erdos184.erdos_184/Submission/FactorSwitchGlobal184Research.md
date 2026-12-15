# Global factor switches: perfect-pair rigidity, multi-color escape, and cut reduction

## Status and results

**The Erdős–Gallai conjecture is not proved or disproved here.** In particular,
I do not prove a universal linear bound on the minimum number of components
in a 2-factorization, and I do not produce a graph whose *minimum* has
superlinear size. `Submission/Spec.lean` was not changed. The statements
below are mathematical proofs, not Lean theorems.

There are five main results.

1. **A universal nonlocal switch for two triangle factors.** For any two
   edge-disjoint spanning triangle factors with `m` triangles each, their
   cubic bipartite incidence graph has a spanning 2-factor with `b<=m/2`
   cycles. Switching all those cycles simultaneously gives two spanning
   factors with exactly `2b<=m` components, down from `2m`, and changes
   exactly `2m` edges even after relabeling. The minimum size of *any*
   nontrivial two-color switch is exactly the incidence girth. Pairing
   colors proves a linear `nu` bound for triangle systems whose pairwise
   incidence girth is comparable to their number of colors. I construct
   a connected, unbounded-degree family with this property and
   `nu<=2n/3`; its starting triangle count divided by `n` is unbounded.
   A separate opposite-matching argument gives the same halving guarantee
   for any pair of spanning 4-cycle factors. Explicit 4-edge-connected
   5- and 6-cycle examples show that their one-edge-per-component switch
   cannot simply be generalized to arbitrary longer factors. Even in
   4-edge-connected graphs, the triangle incidence-switch scheme can also
   leave linearly many cycles per pair.
2. **An unrestricted bounded-color depth barrier.** The affine-line
   triangle factorization of `K_{3^d}` starts with quadratically many
   components. If each parallel round refactors disjoint blocks of at most
   `h` colors, then after `r` rounds it still has at least
   `((3^d-1)/2) 3^{max(d-h^r,0)}` components, regardless of switch support
   or orientations. For fixed `h`, reaching `O(n)` needs
   `Omega(log_h log n)` rounds. Nevertheless Walecki's Hamilton
   factorization gives the true optimum `(n-1)/2`.
3. **An all-orders obstruction to two-color matching switches.** For every
   `t >= 4` I construct an explicitly specified even, `2t`-regular simple
   graph on `n=3p` vertices, together with a factorization into `pt`
   triangles and a balanced orientation. In the associated bipartite graph,
   the union of *every pair* of the `t` perfect matchings is one alternating
   cycle of length `6p`. Thus an arbitrarily large two-color switch within
   the directed-matching model can only exchange the two color names.
   Since the displayed count is `(t/3)n`, its ratio to `n` is unbounded.
   The construction is deterministic; the modulus is explicit and need not
   be prime.
4. **A genuinely nonlocal three-color escape, and a stronger four-color
   factor.** In those very same directed graphs, three specified colors can
   be refactored to save at least `(2p-38)/3` components. Four specified
   colors can be refactored so that one new factor has at most 18
   components, saving at least `p-18` overall. Both switches preserve the
   fixed orientation *and* one incoming and one outgoing edge of each
   color at each vertex. The completions are honest perfect matchings, not
   cycle covers or relaxed solutions. They change at least the stated
   savings in edge colors, even after a global relabeling of the final
   colors. An unoriented whole-layer exchange gives `t` Hamilton factors,
   so in fact `tau(G)=nu(G)=t`. These examples are emphatically **not**
   superlinear-optimum counterexamples.
5. **Palette-exact cut identities and a linear-support reduction.** For a
   fixed palette size `q`, the optimum is additive over block-cut trees;
   an eligible 2-edge cut has an exact cap-and-splice formula with a `-1`
   correction. Recursing on nontrivial 2-edge cuts has a telescoping
   `sum(|leaf|-2)` budget. Consequently the universal `nu=O(n)` question is
   equivalent, up to an absolute constant, to the same question for
   2-connected even simple graphs in which every 2-edge cut isolates a
   degree-2 vertex. Suppression yields a further exact reformulation on
   4-edge-connected even **multigraphs**, with the indispensable weight
   `|V| + parallel-edge excess`.

The obstruction in item 3 is deliberately stated with its full hypothesis:
**each color must remain a directed 1-in/1-out factor in the fixed
orientation**. Merely fixing orientations of the graph's edges while
requiring only undirected degree 2 does *not* impose that condition. In
fact, after discarding the per-color orientation constraint, even a pair of
our original triangle factors has an improving whole-layer Hamilton
exchange. Hence item 1 does not rule out unrestricted two-factor switches.
Similarly, the three- and four-color constructions apply to these explicit
families, not to every factorization. No iteration of them is assumed.

The preceding workspace result `TwoFactor184Research.md` establishes the
loop regularization, a universal `O(n^2/log n)` bound, frozen bounded-size
switch examples, and a large unavoidable vertex-load example. The present
perfect-pair construction is a different, unbounded-support obstruction;
the cut identities keep track of the global factor palette rather than
assuming subgraph monotonicity.

## 1. Definitions and the fixed-palette warning

Let `G` be a finite simple even graph. A **factor** is an edge subgraph with
vertex degrees 0 or 2; its nonisolated components are simple cycles. For
`q >= Delta(G)/2`, define

\[
 \nu_q(G)=\min\left\{\sum_{i=1}^{q} c(F_i):
 E(G)=\dot\bigcup_{i=1}^{q}E(F_i),\ \deg_{F_i}(v)\in\{0,2\}\right\}.
\]

Empty factors are allowed. Petersen's theorem, or the loop-regularized
Euler-orientation/Hall argument in `TwoFactor184Research.md`, ensures
existence. Put `nu(G)=nu_{Delta(G)/2}(G)`, and `nu=0` for an edgeless graph.
Padding empty colors proves only the palette monotonicity

\[
 \nu_{q+1}(G)\le\nu_q(G).                                     \tag{1.1}
\]

We never assume the reverse inequality. In particular, restricting a
`q`-coloring of a subgraph to its *own minimum* number of colors is not
justified by relabeling. For example, three edge-disjoint triangles can
intersect pairwise at three distinct vertices and require three colors if
those three cycles are kept indivisible; their union nevertheless has a
different two-cycle, two-color factorization. The verifier checks this
example exactly.

Let `tau(G)` be the minimum number of simple cycles and singleton edges in
an edge partition. For even `G`, `tau(G) <= nu(G)`. A universal
`nu(G) <= C|V(G)|` for even graphs would imply the specification: delete a
parity-correcting forest of at most `n-c(G)` edges, partition the even
remainder by factors, and keep the deleted edges as singletons.

There is **no edge-deletion monotonicity**, even for even graphs and a fixed
palette. For any prime `p >= 7`, let `H` be one affine triangle factor on
`3p` vertices and `G` the union of it with a second, distinct affine
triangle factor as in Section 2. Then

\[
 \nu_2(H)=p,\qquad \nu_2(G)=2.                                \tag{1.2}
\]

The first graph is a disjoint union of triangles, and the second has two
Hamilton factors by (2.3) below. This also gives `nu(H)=p`, `nu(G)=2`.
Thus neither a restricted-class upper bound nor a good factorization can be
passed to an arbitrary even edge subgraph.

For a balanced orientation `D` of a `2t`-regular graph, a **directed
factorization** means a partition into `t` spanning subdigraphs with
indegree and outdegree exactly 1 at each vertex. Its factors are directed
cycle covers. The associated bipartite graph has a left and a right copy of
each vertex and an edge `u_L v_R` for each arc `u -> v`; directed factors
are perfect matchings. Let `nu_D` denote the minimum component count among
these directed factorizations. It may exceed `nu`: an undirected factor
need not be consistently directed by `D`.

## 2. Explicit perfect-pair triangle systems

Fix an integer `t >= 4`, and set

\[
 L=\operatorname{lcm}_{1\le j\le t-1}(2^j-1),\qquad
 p=12L+1,\qquad A=\{1,2,4,\ldots,2^{t-1}\}\subset\mathbb Z_p. \tag{2.1}
\]

Here `p` can be composite. It is odd, coprime to 3, exceeds 100, and for
any distinct `a,b in A`, `a-b` is a unit modulo `p`. Indeed, if
`a=2^i`, `b=2^j`, `j>i`, then `b-a=2^i(2^{j-i}-1)`, and `p` is coprime
to each factor. The slopes are distinct because `p>2^{t-1}`.

Take three parts `V_0,V_1,V_2`, each a copy of `Z_p`. Write `i_x` for
`(i,x)`. For `a in A`, `x in Z_p`, let

\[
 T_{x,a}=(0_x,\ 1_{x+a},\ 2_{x+3a}).                         \tag{2.2}
\]

For fixed `a`, these `p` triangles partition all vertices. Their three
interfaces have offsets `a`, `2a`, `3a`. Two different slopes cannot use
the same undirected edge: their offset difference is a unit times 1, 2,
or 3. Their union `G_t` is therefore simple, `2t`-regular, has
`n=3p`, `|E|=3pt`, and the displayed factorization has `pt` components.

### 2.1 True optimum, and why reaching it is global

Let `pi` be any derangement of the `t` slopes, for example the cyclic
shift in (2.1). In new factor `a`, take the `01` and `12` matchings of
slope `a`, and the `20` matching of slope `pi(a)`. Every edge is used once.
Following a factor around the three parts takes

\[
 0_x\longmapsto 0_{x+3(a-\pi(a))}.                            \tag{2.3}
\]

The translation step is a unit modulo `p`, so each factor is a Hamilton
cycle. Conversely, any cycle or singleton has at most `3p` edges, while
there are `3pt` edges. Thus

\[
 \boxed{\tau(G_t)=\nu(G_t)=t,\qquad
       {pt\over |V(G_t)|}={t\over3}\longrightarrow\infty.}   \tag{2.4}
\]

This Hamilton factorization need not be directed in the orientation
introduced below. It already shows that the construction is not a
counterexample to `nu=O(n)` or to Erdős–Gallai.

There is also a quantitative support bound. In **any** final factorization,
an original triangle with no recolored edge remains a whole component: its
color has already used both incident edges at each triangle vertex. The
original triangles are edge-disjoint, so a final factorization with `c`
components requires at least `pt-c` recolored graph edges, even after any
permutation of the final color names. In particular, reaching (2.4)
requires at least `t(p-1)` changes. More generally, reaching `Cn` components
for fixed `C` and `t>3C` requires at least `(t-3C)p` changes.

As in the prior note, the triangle-intersection argument also rules out
any nontrivial degree-preserving recoloring of at most five edges in these
examples, even without a direction constraint. For distinct slopes put
`d=a-b`. Triangles of the two slopes intersect exactly when their indices
differ by an element of `{0,d,3d}`. Its six nonzero ordered differences
`+/-d,+/-2d,+/-3d` are distinct: `d` is a unit and `p>6`. There is no
`K_{2,2}` in the two-factor triangle-intersection graph, hence no
alternating 4-cycle. The at-most-five-edge lemma in
`TwoFactor184Research.md`, Section 2, then applies. We do not assert that
this particular family is frozen under *every* fixed switch size.

### 2.2 Orientation and the perfect-pair theorem

Orient each triangle positively, `0 -> 1 -> 2 -> 0`, **except** reverse
`T_{-2a,a}` and `T_{a,a}` in factor `a`. These two triangles are distinct
because `3a` is a unit. Denote the resulting outgoing permutation by
`\sigma_a`.

**Theorem 2.1.** For all distinct `a,b in A`, the permutation
`\sigma_a^{-1}\sigma_b` is one cycle of length `3p`. Consequently the
bipartite matchings for these two colors form one `6p`-cycle, and every
replacement of those two directed factors by two directed factors using
the same edges is just the original pair or its global swap.

**Proof.** We give the finite arithmetic behind the assertion, rather than
inferring it from examples. Write `\sigma_a^+` for the all-positive
permutation. If `d=b-a`, then

\[
 P:=(\sigma_a^+)^{-1}\sigma_b^+:
 \quad 0_x\mapsto0_{x+d},\quad
       1_x\mapsto1_{x+2d},\quad
       2_x\mapsto2_{x-3d}.                                    \tag{2.5}
\]

All three translations are `p`-cycles. Interchange `a,b` if necessary:
the relative permutation is then inverted, which does not change whether it
is a single cycle. Scaling all coordinates by the unit `a^{-1}` lets us
take `a=1`, `b=r=2^m`, `q=r-1`, and

\[
 p=6qh+1,\qquad h=2L/q\ge2.                                  \tag{2.6}
\]

Let `alpha` be the product of the two positive 3-cycles on the reversed
triangles of slope 1, and `beta` the corresponding product for slope `r`.
Then `\sigma_1=\sigma_1^+ alpha`, `\sigma_r=\sigma_r^+ beta`, and

\[
 \sigma_1^{-1}\sigma_r=P\gamma,\qquad
 \gamma=(P^{-1}\alpha^{-1}P)\beta.                            \tag{2.7}
\]

The four marked triples, listed by their coordinates in parts 0, 1, 2,
are

\[
\begin{array}{c|rrr}
     &0&1&2\\\hline
 A_1&-q-2&-2q-1&3q+1\\
 A_2&1-q&2-2q&3q+4\\
 B_1&-2q-2&-q-1&q+1\\
 B_2&q+1&2q+2&4q+4
\end{array}                                                     \tag{2.8}
\]

The `A` triples support `P^{-1} alpha^{-1} P`, oriented in the order
`0 -> 2 -> 1 -> 0`; the `B` triples support `beta`, oriented
`0 -> 1 -> 2 -> 0`. The only coincident marks in the cases used below are
`A_2^1=B_1^1` when `q=3`. Superscripts denote parts.

Let `s` send each marked point to the next marked point along its `P`-cycle.
Since every part has a marked point, the cycles of `P gamma` correspond
exactly to the cycles of `s gamma` on the marked points. Using

\[
 q^{-1}\equiv-6h,\quad (2q)^{-1}\equiv-3h,\quad
 (-3q)^{-1}\equiv2h\pmod p,
\]

one obtains the following cyclic successor orders. The label in each row
means the mark in the indicated part.

| `q` | part 0 | part 1 | part 2 |
|---|---|---|---|
| 1 | `A2 B2 B1 A1` | `A2 B2 A1 B1` | `A2 A1 B2 B1` |
| 3 | `B1 A1 A2 B2` | `A1 (A2=B1) B2` | `A1 A2 B1 B2` |
| at least 7 | `B1 A1 A2 B2` | `A1 B1 A2 B2` | `A1 A2 B1 B2` |

For example, for `q>=3`, the positions on the three `P`-cycles, in the
order `A1,A2,B1,B2`, are respectively

\[
\begin{array}{c|rrrr}
0&12h-1&6(q-1)h&12h-2&6(q-1)h+2\\
1&3h-1&6(q-1)h&3(q+1)h&6(q-1)h+2\\
2&2h-1&8h-1&2(q+1)h&(2q+8)h-1.
\end{array}                                                     \tag{2.9}
\]

All these representatives lie in `[0,p)` under the stated hypotheses.
For `q=1`, reducing separately gives the first row of the successor table;
`h>=2` excludes the small accidental coincidence.

To check that the resulting `s gamma` is a single cycle, here are its
complete orbits, starting at `A1^0`; put `X=A2^1=B1^1` in the middle row.
The cycles close back to `A1^0`:

```text
q=1:  A1^0 B2^2 B1^0 A2^1 B2^0 A1^1 A2^0 A1^2 B1^1 A2^2 B2^1 B1^2
q=3:  A1^0 A2^2 B2^1 A1^2 X    B2^2 B1^0 B2^0 A1^1 A2^0 B1^2
q>=7: A1^0 A2^2 B2^1 A1^2 B1^1 B2^2 B1^0 A2^1 B2^0 A1^1 A2^0 B1^2
```

These contain every distinct mark. Thus `P gamma`, hence
`\sigma_1^{-1}\sigma_r`, has one cycle. Scaling back proves the assertion
for every pair of slopes.

Finally, in the bipartite double, following a `b`-matching edge and then
an `a`-matching edge backwards applies `\sigma_a^{-1}\sigma_b`. The
union is one alternating `6p`-cycle, which has exactly two perfect
matchings. Any two-color directed refactorization uses those two matchings,
so it only preserves or exchanges the colors. Any *sequence* of such
moves also leaves the unordered factorization unchanged. ∎

This is a nonlocal rigidity statement: there is no bound on the number of
edges a two-color directed switch may inspect or change. It is nonetheless
specific to the directed matching model, as emphasized above.

### 2.3 A universal parallel switch for any two triangle factors

The following **undirected** theorem is not restricted to the affine
examples. Let `R,B` be edge-disjoint spanning triangle factors on the same
`3m` vertices. Form their intersection graph `X`: the left and right nodes
are the red and blue triangles, and an edge represents a shared graph
vertex. `X` is simple cubic bipartite on `2m` nodes. It is simple because
two edge-disjoint triangles cannot share two vertices. Indeed, `R union B`
is the line graph `L(X)`.

**Theorem 2.2 (parallel triangle switch).** Let a spanning 2-factor `Z` of
`X` have `b` cycles of lengths `2s_1,...,2s_b`. Then:

1. A two-color switch of exactly `2m` graph edges replaces `R,B` by two
   spanning factors, each with `b` components, of lengths `3s_1,...,3s_b`.
   The minimum number of changed edges remains `2m` if the final two color
   names may be exchanged.
2. If `g` is the girth of `X`, the **minimum size of any nontrivial
   two-color recoloring** of `R union B`, preserving degree 2 of each color
   at every vertex, is exactly `g`.

A 2-factor `Z` always exists: remove a perfect matching from the cubic
bipartite graph `X`. Its cycles have length at least 4, so `b<=floor(m/2)`;
more generally `b<=floor(2m/g)`. In particular the new pair has at most
`m` total components, versus `2m` initially. If `g>=6`, it has at most
`2 floor(m/3)`.

**Proof.** A cycle of `X` alternates red and blue triangle nodes. Its
edges are distinct original graph vertices, and the two incident cycle
edges at each node are two vertices of that triangle; join them by the
corresponding original graph edge. The result is a simple alternating graph
cycle, with the same length. Different cycles of `Z` are vertex-disjoint
in the original graph. Switch red and blue on all of them simultaneously.

Every original triangle contributes exactly one switched edge. On an
`X`-cycle of length `2s`, the `s` red triangles each retain a two-edge
path. These vertex-disjoint paths are joined cyclically by the `s` switched
blue edges to form one simple red cycle of length `3s`; similarly for
blue. Therefore the component counts and lengths are exactly as stated,
and precisely `m` old red and `m` old blue edges change color. Each new
factor retains `2m` edges of its old color and gains `m` of the other, so
exchanging the two names would change `4m`, not `2m`, edges.

For the girth assertion, the construction on a shortest `X`-cycle gives a
switch of `g` edges. Conversely let `D` be the changed graph edges of any
nontrivial two-color recoloring and `U` their incident graph vertices. At
each `u in U`, the number of changed old red edges equals the number of
changed old blue edges, because both old and new red degrees are 2. Thus
`deg_D(u)>=2`, and `|D|>=|U|`. Regard `U` as a set of edges of `X`. Every
triangle node incident to one of these edges is incident to at least two:
a touched vertex has a changed edge of that triangle's color, whose other
endpoint is also touched. Hence the nonempty incidence subgraph induced by
`U` as an edge set has minimum degree at least 2, so it contains a cycle.
Consequently `|D|>=|U|>=g`. This argument also covers changed sets that are
not simple alternating cycles. ∎

This batches many switches without assuming that an improving switch can
be repeated on the resulting nontriangle factors. If `G` has `t` spanning
triangle factors and `X_ij` is the incidence graph of factors `i,j`, let
`mu(X_ij)` be the minimum number of cycles in a 2-factor of `X_ij`. For
any matching `P` of the color indices, the constructions on its disjoint
pairs have disjoint color sets and give

\[
 \nu(G)\le 2\sum_{\{i,j\}\in P}\mu(X_{ij})
              +m(t-2|P|)\le m\left\lceil\frac t2\right\rceil
 \quad\text{for a maximum matching }P.                        \tag{2.10}
\]

In particular, if every pairwise incidence girth is at least `g`,

\[
 \nu(G)\le 2\Big\lfloor\frac{2m}{g}\Big\rfloor
                 \Big\lfloor\frac t2\Big\rfloor
                 +m(t\bmod 2)
          \le \left(\frac{2t}{g}+1\right)m.                  \tag{2.11}
\]

Thus `g>=alpha*t` implies `nu(G)<=((2/alpha)+1)n/3`. The exact change
support for the displayed paired switches is `2m floor(t/2)`, even after
permuting all final color names: each switched factor overlaps its own old
color in `2m` edges, its partner in `m`, and all other old colors in zero.

For the affine systems of Section 2, all `X_ij` have girth at least 6;
Theorem 2.2 also exhibits an improving undirected two-color switch in the
family of Theorem 2.1. It must violate the fixed **per-color** directed
condition somewhere, since Theorem 2.1 forbids such a directed switch.
The bound (2.10) alone is still `O(nt)`; nothing here asserts that it can
be iterated on the new nontriangle factors.

### 2.4 Connected unbounded-degree examples with a linear bound

The favorable hypothesis `g>=2t` is nonvacuous even when `t` tends to
infinity. We give an elementary finite-group construction; no prime,
random-graph, or unproved high-girth existence assumption is needed.

**Finite free-ball lemma.** Given `d,L>=1`, there is a finite group generated
by `d` distinguished elements with no nonempty freely reduced relation of
length at most `L`. To construct it, take the finite set of all such words.
For each word make a disjoint path with one directed, letter-labelled edge
per letter. For a generator `z`, prescribe a partial permutation by mapping
each edge labelled `z` forward and each edge labelled `z^{-1}` backward.
These prescriptions are injective: a conflict at a path vertex would
require consecutive inverse letters, which a reduced word does not have.
Extend every partial permutation to a full permutation of the finite union
of paths by bijecting the unused sources and targets. In the resulting
finite permutation group, each word sends the start of its own path to a
different endpoint, so it is nonidentity. Ordering the paths and pairing
unused points lexicographically makes the construction deterministic.

Fix `t>=2`. Apply the lemma with `d=2(t-1)` and `L=4t`; call the
distinguished generators `a_2,...,a_t,b_2,...,b_t`, and set
`a_1=b_1=1`. Let `H` be the generated finite group and put `m=|H|`. For
`x in H`, make the triangles

\[
 T_{x,i}=\bigl(0_x,\ 1_{x a_i},\ 2_{x b_i}\bigr),\quad 1\le i\le t.
                                                                    \tag{2.12}
\]

For `i!=j`, their pairwise triangle-incidence graph is the bipartite group
cover with red nodes `x`, blue nodes `y`, and

\[
 y\in\{x,\ xu,\ xv\},\qquad
 u=a_i a_j^{-1},\quad v=b_i b_j^{-1}.                          \tag{2.13}
\]

The words `u,v` freely generate a rank-2 subgroup of the ambient free
group: they are nontrivial reduced words in disjoint `a`- and `b`-alphabets,
and nonzero powers of either have no cancellation. In the finite quotient,
`1,u,v` remain distinct, so (2.13) is simple. Equivalently, factors `i,j`
share no graph edge: equality on the three interfaces would respectively
say `u=1`, `v=1`, or `u=v`, all forbidden by relations of length at most 4.
Thus the `t` triangle factors form a simple `2t`-regular graph on `3m`
vertices. It is connected: factor 1 has identity triangles, and moving
out along a factor `i` edge and back along a factor 1 edge on interface
`01` or `02` realizes right multiplication by `a_i` or `b_i`; these
generate `H`.

Every graph in (2.13) has girth at least `2t`. Indeed, a cycle of length
`2s<2t` would give labels `e_1,...,e_{2s}` from `{1,u,v}`, consecutive
labels different, with

\[
 e_1e_2^{-1}e_3e_4^{-1}\cdots e_{2s-1}e_{2s}^{-1}=1.         \tag{2.14}
\]

After deleting identity labels, the formal word in `u,v` is nonempty and
freely reduced: adjacent nonidentity labels are either different, or are
separated by one identity label and have the same exponent sign. Its
substitution in the `a,b` generators remains nontrivial and has length at
most `4s<4t`, contradicting the free-ball lemma. This proves the girth
claim for every pair simultaneously.

By Theorem 2.2, any nontrivial undirected **two-color** recoloring of the
original factorization changes at least `2t` graph edges. At the same time,
pairing colors and applying (2.11) gives

\[
 \boxed{\nu(G_t)\le 2\Big\lfloor\frac mt\Big\rfloor
                         \Big\lfloor\frac t2\Big\rfloor
                         +m(t\bmod2)
 \le\begin{cases}m,&t\text{ even},\\
                   (2-1/t)m,&t\text{ odd}.\end{cases}}       \tag{2.15}
\]

Thus `nu(G_t)<=2|V(G_t)|/3` for a connected family of unbounded degree,
although the displayed triangle count is `tm=(t/3)|V(G_t)|`. The existence
and bound are proved for all `t`; the finite verifier also checks a much
smaller concrete `t=4` instance. The switch-size assertion is only for
moves involving two colors: no analogous lower bound on arbitrary
multicolor moves is claimed.

### 2.5 Why the particular parallel-switch scheme still has a gap

The incidence girth or minimum 2-factor count in (2.10) cannot be assumed
favorable in an arbitrary graph, even after the 2-edge-cut reduction below.
There are connected simple cubic bipartite graphs `X_r` with `22r` nodes
such that **every** 2-factor has at least `r` components. Hence this
particular switch scheme on `L(X_r)`, which has `n=33r` vertices and is
4-edge-connected, always returns at least `2r=2n/33` components. This is
not a lower bound on all factorizations of `L(X_r)`.

Here is an explicit construction and proof. Begin with two center nodes,
one in each bipartition class, and three disjoint copies of `K_{3,3}`.
In each copy delete one edge `l_j r_j` and add the edges from the left
center to `r_j` and from `l_j` to the right center. The resulting cubic
bipartite graph `X_*` has 20 nodes. Its three six-node lobes each have a
2-edge cut. A Hamilton cycle would have to cross each cut twice, requiring
all three edges at either center, a contradiction. Thus every 2-factor of
`X_*` has at least two components. Choose an edge `e` inside one lobe that
lies on a 4-cycle, so `X_*-e` is connected.

For `r>=3`, let the cubic bipartite host have left and right copies of
`Z_r` and edges `i_L (i+d)_R` for `d=0,1,2`. Replace each of its `r`
matching edges `i_L i_R` by a disjoint copy of `X_*-e`, joining the left
host endpoint to the right endpoint of `e` and the left endpoint of `e` to
the right host endpoint. The resulting `X_r` is connected, cubic, simple,
bipartite, and has `2r+20r=22r` nodes. In any 2-factor, the two attachment
edges of each copy are either both used or both unused. If unused, its
restriction gives a 2-factor of `X_*` with at least two cycles. If used,
adding back `e` to its restriction gives a 2-factor of `X_*`; at most one
of its at least two cycles uses `e`, so another is internal to that copy.
The `r` disjoint copies therefore force at least `r` 2-factor cycles.

Finally, for any connected cubic bipartite `X`, Hall splits its edges into
three perfect matchings, so it has no bridge: a bridge would lie in every
perfect matching by cut parity. A connected bridgeless cubic graph has no
cut vertex. Its line graph is 4-regular and has no cut vertex. For an edge
cut of `L(X)`, partition the edges of `X` into the two sides; each vertex of
`X` incident with both sides contributes exactly two cut edges. There
cannot be only one such mixed vertex, since that would be a cut vertex of
`X`. Thus every nonempty line-graph edge cut has at least four edges. In
particular `L(X_r)` is a 4-edge-connected, 2-connected even simple graph,
already in the essential class of Section 4.

### 2.6 A second universal switch: quadrilateral factors

The triangle theorem has a distinct extension to length 4.

**Theorem 2.3 (parallel square switch).** Let `R,B` be edge-disjoint
spanning factors, each consisting of `m` 4-cycles on the same `4m` vertices.
There is an undirected two-color switch changing exactly `2m` edges, even
after the best relabeling, that replaces them by two spanning factors with
`b<=floor(m/2)` cycles each. If the switched alternating cycles have lengths
`2s_1,...,2s_b`, each new factor has cycle lengths `4s_1,...,4s_b`.
Consequently, if a `2t`-regular graph is factored into `t` square factors,
then

\[
 \boxed{\nu(G)\le m\left\lceil\frac t2\right\rceil.}        \tag{2.16}
\]

**Proof.** In every red square pair its opposite vertices; do the same in
every blue square. The two collections are perfect matchings on the graph
vertices. Their union is an even-cycle multigraph, allowing a 2-cycle if an
opposite pair occurs in both matchings. Two-color this multigraph and let
`U` be one bipartition shore in each component. In every original square,
`U` contains one endpoint of each opposite pair, hence exactly two
*adjacent* vertices. Select the unique original square edge joining them.

At every vertex of `U`, exactly one selected red and one selected blue edge
are incident; no selected edge meets a vertex outside `U`. Thus the
selected edges form vertex-disjoint alternating cycles, each of length at
least 4. Each original square contributes one selected edge, so these
cycles use exactly `2m` graph edges. On an alternating cycle of length
`2s`, deleting one selected edge from each of `s` distinct old red squares
leaves `s` vertex-disjoint three-edge paths. The switched blue edges join
them into one simple red cycle of length `4s`; similarly for blue. The
cycles cover all original squares and give the stated component counts.
Each new factor keeps `3m` old-color edges and gains `m` of the opposite
color, so the best relabeling changes exactly `2m` edges. Pairing disjoint
colors proves (2.16), leaving an odd color untouched. ∎

As a useful scale check, `K_{2t,2t}` on `n=4t` vertices has `t` square
factors with `m=t` each: pair its bipartite translation matchings with
offsets `a` and `a+t`, `0<=a<t`. The initial `t^2=n^2/16` components
remain only bounded by order `t^2` in (2.16). Yet pairing offsets `2a` and
`2a+1` instead gives `t` Hamilton factors, so here `tau=nu=t`. The general
bound (2.16) alone must not be mistaken for a linear bound or iterated
without a new invariant.

### 2.7 The one-edge-per-component strategy can fail at lengths 5 and 6

In both Theorems 2.2 and 2.3, the simultaneous switch changes exactly one
edge in *each* old component of each color. This mechanism is not automatic
for longer cycles, even on connected 4-edge-connected simple graphs. Here
are two explicit obstructions; neither rules out different kinds of switch.

For length 5, let the six red cycles be `(5i,5i+1,...,5i+4)`, `0<=i<6`,
and the six blue cycles be

```text
15 24 10 12  9    8 22 14 20  6    5 29 16 11 25
 1 13  2 28 19    4 18  7 17 26   23 21 27  0  3
```

They are spanning, edge-disjoint 5-cycle factors on 30 vertices. If a
recoloring changed one edge of each original red and blue cycle, its
endpoint set `U` would contain precisely two adjacent vertices on every
cycle. Choose the red edge on cycle `i` by an index `z_i in Z_5`; there are
`5^6=15625` possible tuples. Filter these in the displayed blue-cycle
order, keeping a tuple only when its `U` meets the new blue cycle in two
adjacent vertices. The exact survivor counts are

```text
15625 -> 2400 -> 600 -> 100 -> 6 -> 1 -> 0.
```

The unique tuple after five filters is `(2,1,0,1,4,2)`, with
`U={2,3,6,7,10,11,16,17,20,24,27,28}`; it meets the last blue cycle at
`27,3`, which are not adjacent there. Thus no such switch exists.

Length 6 is especially relevant because the triangle switch can produce
6-cycles. Take red cycles `(0,1,2,3,4,5)`, `(6,7,8,9,10,11)`, and
`(12,13,14,15,16,17)`, and blue cycles

```text
12  9 14  7  3  0    15  8 11 16  6 17    2  5 10 13  1  4
```

Again the two factors are spanning and edge-disjoint. The `6^3=216` red
edge choices have `40`, then `4`, then `0` survivors under the three blue
constraints. After the second constraint the only tuples are
`(1,1,2)`, `(1,2,2)`, `(4,1,2)`, `(4,2,2)`; the last blue cycle meets
`U` in `{1,2}` or `{4,5}`, neither adjacent in that cycle. The verifier
performs these enumerations and certifies 4-edge-connectivity of both
unions by max flow. These examples do not show that the specific output of
a triangle switch has the same obstruction, and they do not preclude a
switch changing multiple edges in some components.

### 2.8 An unrestricted bounded-color switching-depth obstruction

Even arbitrarily large *undirected* switches do not suffice in a bounded
number of parallel rounds when each switch involves only a bounded number
of colors. This is a depth obstruction, not a lower bound on `nu`.

Let `d>=2`, `n=3^d`, and `t=(n-1)/2`. Identify the vertices of `K_n` with
`F_3^d`. For each one-dimensional subspace `D`, take the spanning factor
whose triangles are the affine lines `x+D`. There are `t` directions, and
each edge belongs to the unique direction of its difference. This gives a
factorization with `tn/3=n(n-1)/6` triangles.

For `h>=2`, a **parallel `h`-color round** partitions the current colors
into disjoint blocks of size at most `h`. In each block, arbitrarily
refactor the union of its edges into the same number of degree-0-or-2
factors. There is no limit on changed edges and no orientation constraint.
Blocks, refactorizations, and color relabelings may be chosen adaptively
between rounds.

**Theorem 2.4.** After `r` such rounds, the total number `c_r` of cycle
components satisfies

\[
 \boxed{c_r\ge t\,3^{\max(d-h^r,\,0)}.}                       \tag{2.17}
\]

In particular, for every fixed `h,r`, the count is still `Omega(n^2)` as
`d` grows. For fixed `h>=2`, reaching `c_r<=Cn` requires

\[
 r\ge\log_h\!\bigl(\log_3(t/C)\bigr)
   =\Omega(\log_h\log n)                                    \tag{2.18}
\]

whenever `t>C` and the expression is positive. This remains true if a
switch may inspect or recolor *all* edges of its color block.

**Proof.** Initially associate to each color its 1-dimensional direction
subspace. After each round, associate every output color in a block with
the sum of the input subspaces of that block. Every edge of that output
factor has difference in the associated subspace, so every component lies
within one of its affine cosets. Its subspace dimension is at most `h^r`.

Every factor remains spanning: `K_n` has degree `2t`, and with only `t`
colors of maximum degree 2, all colors must have degree 2 at every vertex.
A factor whose edge differences lie in a subspace of dimension `s` has at
least `3^{d-s}` components, one or more in each coset. Summing over the
`t` factors proves (2.17). The weaker bound `c_r>=tn/3^{h^r}` gives the
necessary condition `3^{h^r}>=t/C` and hence (2.18). ∎

For one pairwise round (`h=2`) the exact minimum is even explicit. Any two
independent directions span a 9-vertex affine plane, and their pairwise
incidence graph is the disjoint union of `n/9` copies of `K_{3,3}`. The
union of those two factors has no edges between the planes, and each new
spanning factor needs at least one cycle in every plane. Theorem 2.2
attains this with one Hamilton 9-cycle of each color per plane. Therefore,
for any pairing of all but at most one color, the least possible total after
unrestricted refactoring is

\[
 \boxed{c_1={2n\over9}\left\lfloor{t\over2}\right\rfloor
                +{n\over3}(t\bmod2)=\Theta(n^2).}             \tag{2.19}
\]

This says more than failure of the particular incidence switch: *every*
independent one-round two-color refactoring has the same quadratic
obstruction. It does not rule out a growing number of rounds or overlapping
color operations.

The true optimum here is nevertheless exactly `t`. For completeness, label
the vertices `infinity` and `Z_{2t}`. For `j=0,...,t-1`, take the Hamilton
cycle

\[
 \infty,j,j-1,j+1,j-2,j+2,\ldots,j-(t-1),j+(t-1),j-t,\infty.
                                                                    \tag{2.20}
\]

These cycles partition all edges: the finite edges of cycle `j` have
endpoint sums `2j-1` or `2j` modulo `2t`, exhausting the `t` odd-sum and
`t-1` even-sum pairs; its two infinity-neighbors are `j` and `j-t`.
Each residue sum and infinity-edge occurs once. Since `|E(K_n)|=tn` and a
cycle or edge contains at most `n` edges, `tau(K_n)>=t`; the Hamilton
factorization gives

\[
 \boxed{\tau(K_{3^d})=\nu(K_{3^d})=t.}                        \tag{2.21}
\]

Thus this explicit depth barrier does not refute the desired stronger
`nu=O(n)` bound, let alone Erdős–Gallai.

## 3. Simultaneous directed switches

### 3.1 Three colors suffice and force a linear-size change

Use the factors with slopes `1,2,4`. Put

\[
 m=(p-19)/3.
\]

This is an integer since `p=1 mod 12`. For `j=0,...,m-1`, set
`x=10+3j`. These disjoint triples lie in the interval `[10,p-10]`. In the
slope-2 directed matching replace the three arcs

\[
 0_x\to1_{x+2},\quad 0_{x+1}\to1_{x+3},\quad
 0_{x+2}\to1_{x+4}
\]

by

\[
 0_x\to1_{x+4},\quad 0_{x+1}\to1_{x+2},\quad
 0_{x+2}\to1_{x+3}.                                          \tag{3.1}
\]

The first new arc belongs to slope 4, the other two to slope 1, and all
are positively oriented: the exceptional reversed-triangle indices lie
outside the chosen interval. The old and new target sets coincide, so
performing all replacements yields another perfect matching `M` of the
three-color bipartite graph.

Each replacement composes the slope-2 permutation with a 3-cycle on three
vertices in **distinct** old triangles. It merges those three triangles
into one 9-cycle. Different triples meet disjoint old triangles. Thus `M`
has exactly `p-2m` directed cycle components. Removing its matching from
the 3-regular bipartite union leaves a 2-regular bipartite graph; alternate
its cycles to obtain two further perfect matchings. All resulting directed
cycles have length at least 3, since `G_t` is simple and has no oppositely
oriented copies of one edge. Each remaining factor therefore has at most
`p` components. We have constructed a true three-color switch with

\[
 \boxed{c_{\rm after}\le3p-2m
                 ={7p+38\over3}<3p.}                          \tag{3.2}
\]

The other `t-3` colors remain unchanged. By the untouched-triangle
argument it recolors at least `2m=(2p-38)/3` edges under *every* final
relabeling. Theorem 2.1 says no sequence of two-color directed switches
can achieve it.

Scaling coordinates by any slope `a=2^i` gives the same construction on
`a,2a,4a`. Apply it to disjoint consecutive triples of colors. This gives
an actual directed factorization satisfying

\[
 \nu_D(G_t)\le tp-2m\lfloor t/3\rfloor.                       \tag{3.3}
\]

The right side is still superlinear in `n` as `t` grows. It is an **upper
bound**, not a lower bound on `nu_D`; and (3.3) does not iterate on the
new, generally nontriangular factors.

### 3.2 Four colors make one factor have at most 18 components

This stronger explicit switch uses slopes `1,2,4,8`. On interface `i ->
i+1 mod 3`, a positive slope-`a` matching has the following shift and the
following two forbidden source rows (where the original triangle was
reversed):

\[
\begin{array}{c|c|c}
 \text{interface}&\text{shift}&\text{forbidden source rows}\\\hline
 0\to1&a&-2a,\ a\\
 1\to2&2a&-a,\ 2a\\
 2\to0&-3a&a,\ 4a
\end{array}                                                     \tag{3.4}
\]

Use this elementary matching gadget. On three rows `x,x+delta,x+2delta`,
replace the common shift `2delta` by shifts `4delta,delta,delta`,
respectively. The old and new three-target sets agree. In the three
interfaces start with the indicated base shifts and perform the indicated
two disjoint gadgets:

\[
\begin{array}{c|c|c|c}
 \text{interface}&\text{base shift}&\delta&\text{gadget starts}\\\hline
 0\to1&2&1&-5,\ 2\\
 1\to2&4&2&-6,\ 4\\
 2\to0&-12&-6&4,\ 22
\end{array}                                                     \tag{3.5}
\]

For instance, the last row uses slopes `2,4,8`; the first two use slopes
`1,2,4`. Inspection using (3.4) shows that all selected arcs have the
positive orientation and that every forbidden base row is replaced. All
listed residues are distinct where required because `p>100`. Thus (3.5)
defines three bijective layer matchings contained in the four original
colors, and together they form a directed factor `F`.

Each layer matching differs from its base translation at six source rows.
The composition around the three layers therefore differs from translation
by `2+4-12=-6` on at most 18 rows. Since `gcd(6,p)=1`, the base translation
is one `p`-cycle. Every cycle of the modified permutation meets its set
of exceptional rows unless there are none; consequently `F` has at most
18 components. Deleting `F` from the four-color bipartite union leaves a
3-regular bipartite graph. Hall's theorem splits it into three perfect
matchings, each contributing at most `p` directed cycles. Hence

\[
 \boxed{c_{\rm after}\le3p+18<4p.}                            \tag{3.6}
\]

This is a four-color directed switch, with all other colors untouched; it
recolors at least `p-18` edges even after relabeling. For disjoint
consecutive four-color groups, scaling (3.5) gives the independent bound

\[
 \nu_D(G_t)\le tp-(p-18)\lfloor t/4\rfloor.                   \tag{3.7}
\]

Again no claim is made that the new residual factors admit another such
switch, or that either (3.3) or (3.7) proves a linear bound.

## 4. Exact cut identities with a fixed global palette

All identities in this section use a single `q >= Delta(G)/2`. Isolated
vertices are allowed and never counted as components.

### 4.1 Block-cut trees

Let `B` range over the nontrivial blocks of an even graph `G`. Every edge
lies on a simple cycle, so there are no bridges; every cycle lies in one
block, and every block is itself even. Then

\[
 \boxed{\nu_q(G)=\sum_B\nu_q(B)\le\sum_B\nu(B).}              \tag{4.1}
\]

For the lower bound, restrict each factor to each block. For the upper
bound, choose optimal `q`-factorizations of the blocks and process the
block-cut forest from a root. At an articulation `v`, the colors used by a
block number exactly `d_B(v)/2`. Permute each new child block's colors so
that its colors at `v` avoid all already used there. This is possible
because the sum over incident blocks is `d_G(v)/2 <= q`. The resulting
same-color cycles are vertex-disjoint. The final inequality is only the
valid padding inequality `nu_q(B)<=nu(B)`; it is not an equality assertion.

### 4.2 A 2-edge cut

Suppose a cut `delta(S)` has exactly two edges, and its two endpoints on
**each** side are distinct. Form `H_S` by retaining `G[S]`, adding a new
vertex `w_S`, and joining it to the two cut endpoints on `S`; form `H_T`
similarly on `T=V\S`. Both caps are simple and even, and their maximum
degrees are at most `Delta(G)`. Then

\[
 \boxed{\nu_q(G)=\nu_q(H_S)+\nu_q(H_T)-1.}                    \tag{4.2}
\]

Every cycle crosses a cut evenly, so the two cut edges lie on one and the
same simple cycle, and no other cycle crosses the cut. Replacing that
cycle's path on the opposite side by the private cap path gives
`q`-factorizations of `H_S,H_T`, increasing the total component count by
one. This proves the lower bound in (4.2).

Conversely, each cap has exactly one cycle using its new degree-2 vertex.
Permute one cap's palette so these two cycles have the same color, delete
both cap paths, and join the resulting two vertex-disjoint terminal paths
with the two original cut edges. This produces one simple cycle; all other
cycles remain unchanged. The original sides are vertex-disjoint, so there
is no additional color conflict. This proves the reverse inequality. The
same formula holds for disconnected sides, provided the four cut endpoints
are as stated.

The palette in (4.2) really is `q` on both sides. Replacing it by
`Delta(H_S)/2` or `Delta(H_T)/2` in the lower-bound direction would require
an additional, unproved color-compression argument.

### 4.3 Telescoping support and the essentially 4-edge-connected target

Call a 2-connected even simple graph **essential** if every cut of size 2
isolates one vertex. Such a vertex necessarily has degree 2. The triangle
is included. The term is used here only with this explicit definition.

Start with a 2-connected even block `B`. If it has a 2-edge cut whose two
sides both have at least two vertices, the cut endpoints are distinct on
each side: otherwise their common endpoint would be a cut vertex. Each
induced side is connected: each of its components has an even number of
edges to the opposite side, and connectedness of `B` makes that number
positive; the entire cut has only two edges. Cap the two sides as above.
Both children are again 2-connected and even. To see 2-connectivity, after
deleting an old vertex, every component remaining inside a side must contain
one of the surviving cut terminals, since `B` minus that vertex is connected;
the new cap path joins the two terminals when both survive. Deleting the
cap vertex leaves the connected induced side. Each child has fewer vertices,
so the recursion terminates at essential leaves.

If the recursion has `r` cuts and leaves `L_1,...,L_{r+1}`, then

\[
 \sum_i(|V(L_i)|-2)=|V(B)|-2,\qquad
 \nu_q(B)=\sum_i\nu_q(L_i)-r.                                 \tag{4.3}
\]

The first identity holds at each split because the two children have
orders `|S|+1` and `|T|+1`; the second follows from (4.2). Each leaf has at
least three vertices, so `sum_i |V(L_i)| <= 3(|V(B)|-2)`. For a block-cut
forest, `sum_B(|V(B)|-1)=n-c(G)`, including isolated graph components in
`c(G)`.

**Theorem 4.1.** If there is a constant `C` such that
`nu(H)<=C|V(H)|` for every essential graph `H`, then every even simple
`G` satisfies

\[
 \boxed{\nu(G)\le3C\,(|V(G)|-c(G)).}                          \tag{4.4}
\]

The converse implication, with the same class restriction, is immediate.
Thus the existence of a universal linear `nu` bound is equivalent to the
essential-graph case, up to an absolute constant.

**Proof.** Set `q=Delta(G)/2`. By (4.1), (4.3), and padding,

\[
\begin{aligned}
 \nu(G)&=\sum_B\nu_q(B)
 =\sum_B\left(\sum_{L\in\mathcal L(B)}\nu_q(L)-r_B\right)\\
 &\le C\sum_B\sum_{L\in\mathcal L(B)}|V(L)|
 \le3C\sum_B(|V(B)|-2)
 \le3C(n-c(G)).
\end{aligned}
\]

No deletion monotonicity, support overlap bound, or palette compression is
used. ∎

### 4.4 Suppression and the necessary parallel-edge weight

Define `nu^m(M)` for an even loopless multigraph just as `nu`, but permit a
2-edge cycle using two distinct parallel edges. For a loopless multigraph
put

\[
 \operatorname{exc}(M)=\sum_{\{u,v\}:m_{uv}>0}(m_{uv}-1).
\]

An essential graph other than a triangle has no adjacent degree-2 vertices:
two such vertices would give a nontrivial 2-edge cut. Suppress all degree-2
vertices. The resulting loopless even multigraph `M` has minimum degree at
least 4, no cut vertex, and is 4-edge-connected. For the last assertion,
a 2-edge cut of `M` cannot isolate one vertex; assign each subdivider in
the original graph to one side of its core edge to obtain a nontrivial
2-edge cut of the essential graph. Connected even multigraphs have no
odd cuts, so a smaller nonzero cut is also impossible.

Every original degree-2 vertex must have both incident edges in one color.
Conversely, every multigraph cycle lifts to a simple graph cycle; a digon
lifts to a triangle or longer because at most one edge of a parallel class
was unsubdivided. Hence factorization counts and admissible palettes are
preserved exactly. If `s` degree-2 vertices were suppressed, then

\[
 \nu_q(H)=\nu_q^m(M),\qquad
 |V(M)|+\operatorname{exc}(M)\le |V(H)|=|V(M)|+s.             \tag{4.5}
\]

Conversely, for **any** loopless even multigraph, subdividing all but one
edge of each parallel class once gives a simple even graph `S(M)` with

\[
 \nu_q(S(M))=\nu_q^m(M),\qquad
 |V(S(M))|=|V(M)|+\operatorname{exc}(M).                      \tag{4.6}
\]

For the 4-edge-connected graphs considered here the maximum degree is
unchanged by subdivision. Combining (4.4)–(4.6) gives the following exact
reformulation: a universal simple-graph `nu=O(n)` theorem is equivalent,
up to an absolute factor, to a constant `C` such that every 4-edge-
connected loopless even multigraph with no cut vertex satisfies

\[
 \boxed{\nu^m(M)\le C\bigl(|V(M)|+\operatorname{exc}(M)\bigr).} \tag{4.7}
\]

The implication from the simple theorem uses the canonical lift (4.6); the
reverse uses (4.5), the essential-graph reduction, and treats the triangle
separately. This is not a proof of (4.7).

The excess term cannot simply be dropped. For `M` consisting of two
vertices joined by `2r` parallel edges, `r>=2`, the graph is even,
4-edge-connected and has no cut vertex, but `nu^m(M)=r` while `|V(M)|=2`.
Its canonical simple lift has `2r+1` vertices and `r` cycles. Thus a
purported unweighted `O(|V(M)|)` theorem for arbitrary multigraph cores is
false; and a theorem only for simple 4-edge-connected cores cannot be
silently applied to these multigraphs.

## 5. Verification and precise remaining gap

From `/workspace/leanproject`, run

```text
python3 Submission/FactorSwitchGlobal184ResearchVerify.py --large
sha256sum Submission/Spec.lean
```

The standard-library verifier does all of the following.

* Tests the universal parallel switch on all 2,065 labelled simple cubic
  bipartite graphs with `m=3,4,5`, with literal edge ownership, component
  lengths, and the optimal relabeling support checked. For the cube and
  Fano incidences it exhausts *all* candidate changed-edge sets below the
  respective girth and finds one of girth size, not restricting to simple
  alternating cycles. It also checks
  connected and disconnected families with up to 30,000 graph vertices,
  including a connected girth-6 family for which the chosen incidence
  2-factor consists entirely of hexagons.
* Checks all 34 edge-disjoint square-factor partners of a fixed factor on
  eight vertices, random square factors through 12,000 vertices, and the
  square and Hamilton factorizations of `K_{200,200}`. For the explicit
  5- and 6-cycle obstructions, it exhausts respectively 15,625 and 216
  candidate edge choices and verifies 4-edge-connectivity by max flows.
* Constructs the affine complete-graph system for `d=2,...,6`, checks the
  exact one-round pair counts, and verifies Walecki Hamilton decompositions.
  For `d=6`, the original 88,452 triangles become 29,484 cycles after one
  paired round, whereas the true optimum is 364. On `d=5` it additionally
  performs actual adaptive `h=2,3,4` color-block moves and verifies edge
  ancestry, `F_3` ranks, cycle lengths, and the round lower bound.
* Checks 208,632 nonbacktracking label words in the high-girth construction
  against free reduction, and constructs finite free-ball permutation
  quotients for 35,528 reduced words using 242,256 path vertices, checking
  each word on its own path.
  Independently, a concrete `S_7` example has `t=4`, 15,120 graph vertices,
  all six incidence girths at least 8, and a checked pairwise-switch
  factorization with component counts `[420,420,1008,1008]`; its minimum
  renamed change count is 20,160. This small quotient satisfies the girth
  condition directly; it is not asserted to satisfy the stronger `4t`
  free-ball hypothesis of the all-`t` construction.
* Enumerates all 96 perfect matchings of `X_*`, each with a two-component
  complementary 2-factor. It checks `X_r` through `r=500`; for `r=3` it
  also certifies 4-edge-connectivity by unit-capacity max flows and checks
  2-connectivity by all single-vertex deletions of the line graph.
* Checks the marked-point order table for 320 parameter cases including
  `q=2^80-1`, and independently compares it to 21 full permutation
  calculations. These are tests of the symbolic proof, not an induction
  from finite samples.
* Checks actual simple-graph edge ownership, degrees, `pt` triangles,
  every Hamilton escape edge, and all pairwise `6p`-cycle certificates.
  The `--large` run includes `t=7`, `p=117181`, `351543` vertices and
  `2460801` edges. The default run includes `t=6`, `p=39061`.
* Constructs and completes the three- and four-color switches with actual
  perfect matchings. It verifies edge-by-edge color ownership and computes
  the minimum number of changed colors over all renamings of the switched
  slots. For `t=6`, the respective output factor counts are
  `[15,13033,26041]` and `[5,17670,3913,17050]`; the minimum renamed
  changes are `91110` and `161852`. These particular counts are finite
  certificates, not the general theorem's constants.
* Exactly enumerates all factor candidates for the eligible separators of
  all 1,024 even labelled graphs on six vertices. It checks 2,160 two-cut
  instances and 420 articulation splits, each for both the minimum global
  palette and one extra color. It also tests a 100-block `K_5` cut chain,
  exact digon lifts up to 100 parallel edges, and the strict even-subgraph
  nonmonotonicity example.

The recorded `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

**What remains.** The universal parallel switches start with *spanning
triangle factors* or *spanning square factors*. An arbitrary even graph
need not have either, and there is no established incidence-girth bound
proportional to the number of colors or proved way to iterate the switches
on the longer cycles they produce. Their general bound `m ceil(t/2)` is
still superlinear when `t` grows. Section 2.5 shows that the particular
triangle incidence-switch scheme can leave linearly many cycles per pair
even in 4-edge-connected graphs; Section 2.7 disproves a naive
one-edge-per-component extension to general 5- and 6-cycle factors. The
unrestricted depth obstruction in Section 2.8 rules out boundedly many
parallel bounded-color rounds, but not a number of rounds that grows with
`n`. The four-color switch and its three-color variant are proved only for
the displayed affine triangle systems. None of these results bounds the
weighted multigraph cores in (4.7) linearly.

The rigidity theorem blocks unrestricted *two-color moves inside the
balanced directed-matching model*, not general undirected two-color
rearrangements; its examples actually have optimum `t`. A superlinear lower
bound for `nu_D` alone would not refute `nu=O(n)`, and a superlinear lower
bound for `nu` alone would not refute the original Erdős–Gallai statement
because arbitrary cycle partitions need not be factor-colorable. Neither
kind of counterexample is proved here.
