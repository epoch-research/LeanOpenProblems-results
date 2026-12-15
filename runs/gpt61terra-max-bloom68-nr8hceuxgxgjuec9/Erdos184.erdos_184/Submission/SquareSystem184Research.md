# Square systems: global incidence switches, local rigidity, and genuine partitions

## Status and conventions

**The universal Erdős–Gallai `O(n)` conjecture remains unproved and
undisproved here.** In particular, the results do not reduce arbitrary
graphs to square-partitionable graphs. No superlinear lower bound, including
singleton edges, is obtained. `Spec.lean` was not modified. These are
mathematical proofs, not Lean formalizations.

All graphs are finite and simple. A *square* is a simple 4-cycle. A square
system is a specified edge partition into squares; their vertex sets may
overlap. It is *linear* if any two square vertex sets meet in at most one
point. Let `tau(G)` be the minimum number of simple cycles and singleton
edges in an **edge partition**. A square factor is a set of vertex-disjoint
squares covering all vertices.

For every square-partitionable graph, degrees are even. In any partition,
the singleton edges therefore form an even graph, which can be partitioned
into simple cycles, at most one per three of its edges. Thus an optimal
partition can be chosen cycle-only; conversely every lower bound used below
is valid with singles allowed. In particular, a vertex of degree `2t` gives
`tau >= t`, since each cycle or singleton contributes at most two of its
incident edges.

The principal results are:

* An **arbitrary-overlap global switch** for two square factors. If their
  4-regular bipartite incidence multigraph has a 2-factorization with `b,c`
  components, their actual union has a cycle partition of size at most
  `min(2b+c,b+2c)`. Parallel incidence edges and 2-cycles are allowed.
* A sparse, linear **affine/projective class** with completely arbitrary
  independent square orders: for `t` even, an explicit partition into
  exactly `t` Hamilton cycles, which is optimal even allowing singles. Its
  input can have `pt=omega(n)` squares and degree `2t=o(n)`. For odd `t` a
  uniform `<n/2` partition is proved; coherent orders give exact `t` for
  every `t>=2`.
* For every `t,L>=2`, a finite linear system with `t` square factors,
  no Berge cycle of length at most `L`, and hence no nontrivial nonworsening
  switch on at most `L` original squares. When `L>=t`, a global parallel
  switch nevertheless constructs at most `3n/4` cycles. The construction is
  elementary and works for arbitrary square orders. Hence **no fixed local
  merging radius can be universal**, even on systems with `omega(n)` input
  squares.
* An explicit four-fiber affine system has Berge girth exactly six, is
  rigid under all switches of at most five original squares, yet admits the
  optimal Hamilton partition above. A second linear, Berge-triangle-free
  system has unbounded ordinary graph codegree. Thus linear hypergraph
  incidence does not imply bounded graph codegree.
* In a dense affine `F_4` square system, every one-round repacking of
  bounded-size groups of factors costs `Omega(n^2)` pieces, even with singles;
  a published dense-regular theorem nevertheless gives an optimal linear
  Hamilton partition. Bounded-color factor-preserving rounds need
  `Omega(log log n)` depth.
* An elementary cyclic family and a nonregular two-hub family handle
  **unbounded pair overlap** and give actual optimal or `n/4` partitions.
  `K_{2,2k}` disproves any claim that every collection of original squares
  admits a strict local reduction.
* A `C4`-free projective-incidence obstruction shows that retaining all but
  `O(n)` original edges and adding only `O(n)` helper edges cannot generally
  make a graph square-partitionable. A two-clone path example shows that
  simply projecting or deleting the helpers of a square blowup is invalid.

The switch in Section 1 is different from the opposite-matching switch in
`FactorSwitchGlobal184Research.md`, Section 2.6. Section 4 also uses the
latter switch, with an explicit girth count. The affine whole-layer exchange
for coherent orders is an instance of the cyclic successor principle in
`GlobalExchange184Research.md`; its extension to **arbitrary square orders**
uses the new incidence/parity argument below. We make no claim of literature
priority.

## 1. A switch for arbitrary two-factor incidence

Let `R,B` be edge-disjoint square factors on the same `n=4m` vertices.
Construct a bipartite multigraph `X`: its `m` red nodes are the red squares,
its `m` blue nodes are the blue squares, and each original graph vertex is
an incidence edge joining the two squares containing it. Thus `X` is
4-regular; its edges are individually labeled even when parallel. A
2-factor of a multigraph may have a 2-cycle of parallel edges.

**Incidence-switch theorem.** Suppose `E(X)=E(Z) dot-union E(W)`, where
`Z,W` are spanning 2-factors with `b,c` components. There is an explicit
cycle-only edge partition of `R union B` with at most

\[
        \boxed{\min(2b+c,\,b+2c)}.                              \tag{1}
\]

Such 2-factorizations exist: 4-regular bipartite multigraphs have four
perfect matchings by Hall's theorem, and we group them in pairs. The theorem
does not assert that `b,c` are universally bounded.

**Construction and proof.** Consider a component of `Z`, with its nodes
`Q_0,...,Q_{r-1}` in cyclic order, and label by `x_i` the incidence edge
from `Q_i` to `Q_{i+1}`. This includes `r=2`. At `Q_i`, the distinct points
`x_{i-1},x_i` split its actual square into two internally disjoint paths.
Assign one path to trail 0 and the other to trail 1; an independent bit at
each node swaps the assignments. Concatenating corresponding paths around
`Z` gives two closed edge-disjoint trails.

Each connector `x_i` is already used once in each trail and occurs in no
other square of this two-factor union. Each remaining point is a `W` edge.
If both of its endpoint nodes lie in this `Z` component, it is a *chord*;
to avoid a repeated vertex in a trail, its two path occurrences must be
assigned different trail colors. This is one XOR equation on the two node
bits. The chord multigraph has maximum degree two, because each square has
only two nonconnector points. Satisfy every equation on each path component,
and all but at most one on each chord-cycle component. A chord cycle is an
entire component of `W`, so over all components of `Z` the number `q` of
unsatisfied equations is at most `c`.

A `W` point linking two different `Z` components occurs only once in each
component's trails and is harmless; output cycles are allowed to meet at
vertices. Each unsatisfied chord causes exactly one extra occurrence of a
vertex in one trail. Splitting closed trails at repeated vertices yields at
most `2b+q <= 2b+c` simple cycles, with precisely the same edges. No
2-edge cycle can appear, since the original graph is simple and its square
edges are disjoint. Exchange `Z,W` for the other bound in (1). Every step
is a finite path/bit computation and uses only the original edges. ∎

### The two-Hamilton parity case

Suppose both `Z` and `W` are Hamilton cycles of `X`. Let `theta` count the
square nodes whose two `Z` connector points are opposite in their square.
Then **even `theta` gives two Hamilton cycles of the original graph**.
Indeed, the chord graph is the one even cycle `W`. At a square, its two
`W` points lie on different connector paths exactly when the connectors
are opposite. Adding the XOR equations around `W` shows that they are all
consistent exactly when `theta` is even. Every `Z` point is then on both
trails, and each `W` point appears exactly once on each trail, so the two
trails are simple and span all `n` vertices. If `theta` is odd, the above
particular construction gives three cycles, not necessarily an optimum.

The odd-parity condition is **not** a Hamilton-decomposition obstruction.
For `p=5`, two affine factors of Section 2 with slopes 0,1 and levels
`0,1,2,3` have one exceptional square `(a,x)=(0,0)` in level order
`0,2,1,3`, and all other squares in order `0,1,2,3`. With `Z` the level-0
and level-1 incidences, `theta=1`. Nevertheless, label `(i,x)` by `5i+x`.
The following two Hamilton cycles partition all 40 edges:

```text
0 10 9 4 5 15 14 19 13 18 12 17 11 16 3 8 2 7 1 6
0 18 3 9 14 8 13 7 12 6 11 5 10 16 1 19 4 17 2 15
```

Each line is closed back to 0. The verifier checks the actual edges.

## 2. Sparse linear affine systems: an optimal global partition

Let `p>=5` be prime. Choose **any** four distinct levels
`b_0,b_1,b_2,b_3 in F_p`, and any `A subset F_p`, `t=|A|>=1`. Put

\[
 V=\{(i,y):0\le i<4,\ y\in\mathbb F_p\},\qquad
 Q_{a,x}=\{(i,x+b_i a):0\le i<4\}
\]

for `a in A`, `x in F_p`. Under `(i,y) -> (b_i,y)`, these are affine
lines `Y=aX+x` restricted to four vertical fibers, and hence also lie in
the projective plane. On every `Q_{a,x}` choose any of its three square
orders, **independently of all other choices**. Let `G` be the union.
There are `n=4p` vertices and `pt` input squares. For each `a` the `p`
squares are a spanning factor. Two different supports meet in at most one
point: two shared levels would imply `(b_i-b_j)(a-a')=0`, hence the slopes
and then intercepts coincide. Thus the system is linear, and `G` is simple
and `2t`-regular.

**Affine theorem.** For all choices above:

\[
 \boxed{\begin{aligned}
 t\text{ even}:&\quad \tau(G)=t,\quad\text{with }t\text{ Hamilton cycles};\\
 t\text{ odd}:&\quad \tau(G)\le t-1+p< n/2.
 \end{aligned}}                                                  \tag{2}
\]

Both constructions are cycle-only and the constants are independent of
`p,t` and of the chosen square orders. In particular take even `t -> infinity`
with `t=o(p)`: the input has `pt=omega(n)` squares and the graph has
unbounded degree `2t=o(n)`, yet its exact optimum is `t`.

**Proof.** Fix two distinct slopes `a,a'`. Their incidence graph has one
red node for each intercept `x`, one blue node for each intercept `y`, and
at level `i` the incidence matching

\[
 y=x+b_i(a-a').                                                  \tag{3}
\]

Any two of the four matchings form a Hamilton cycle on the `2p` incidence
nodes, since their nonzero offset difference generates the additive group
of `F_p`. Partition the four levels into two pairs in each of the three
ways. For each partition let `Z,W` be the corresponding unions of two
matchings. Both are incidence Hamilton cycles.

Every one of the `2p` input squares has a unique opposite-pair partition of
the four levels, one of these three possibilities. The sum of the three
opposite counts is therefore `2p`, which is even. At least one count is
even. The parity construction of Section 1 gives two actual Hamilton
cycles covering exactly the two factors. Pair the `t` factors arbitrarily.
For even `t` this gives `t` Hamilton cycles and the degree lower bound proves
optimality. For odd `t`, leave one factor as its `p` original squares; the
other factors give `t-1` Hamilton cycles. Since `t<=p`, (2) follows. ∎

For the special **coherent order** `0,1,2,3` on every square, there is an
additional direct construction, including odd `t>=2`. Choose any cyclic
derangement `pi` of `A`. For factor `a`, retain its matchings on the first
three level interfaces and use the last-interface matching of factor
`pi(a)`. The new factors still partition all edges. Starting at `(0,y)`,
one traversal of factor `a` returns to level 0 at

\[
 y+(b_3-b_0)(a-\pi(a)).                                        \tag{4}
\]

The increment is nonzero, so each new factor is a Hamilton cycle. Thus
`tau(G)=t` for all coherent-order `t>=2`, including singles in the lower
bound. For `t=1`, the graph is `p` disjoint squares and `tau=p`. The same
proofs also work over `Z_m` if every difference between two levels and
every difference between two slopes is a unit modulo `m`.

## 3. Explicit local traps and concentration

A Berge cycle of length `r>=2` in a set system consists of `r` distinct
blocks and `r` distinct points, each point in the two consecutive blocks.
A Berge 2-cycle is exactly a pair of blocks with two common points. If a
collection of square supports has no Berge cycle, its point-block incidence
graph is a forest. Every simple graph cycle in the union of the associated
square edges is then one of those original squares: otherwise, compressing
maximal same-square edge runs would give a nonbacktracking closed walk in
that forest.

Consequently, if every Berge cycle has length greater than `L`, then for
**any** subcollection of at most `L` original squares, a partition of its
exact edge union into at most that many cycles and singles is uniquely the
original partition. If an original square is not used as a cycle, its four
edges have to be four singles. This is a statement about moves with no
external helper edges; it does not forbid temporarily increasing the
number of pieces or changing more than `L` pieces at once.

### 3.1 A concrete affine Berge-girth-six family

Set the four levels to `(0,1,4,6)`. Their ten pair sums, allowing repeated
levels, are distinct: they are `0,1,2,4,5,6,7,8,10,12`. Choose even
`t>=2`, let

\[
 A=\{1,32,32^2,\ldots,32^{t-1}\},\qquad
 p>30\cdot32^{t-1}                                               \tag{5}
\]

be prime, and use arbitrary square orders. Bertrand's postulate allows
`p` below twice the displayed bound, so `t=Theta(log p)` along the family.

There is no Berge cycle of length `3,4,5`. To see this, let a supposed
cycle have square slopes `a_j` and connector levels `i_j`, cyclically.
Adjacent slopes are distinct, as are consecutive connector levels. Its
closure equation is

\[
 \sum_j (b_{i_j}-b_{i_{j-1}})a_j=0\pmod p.                     \tag{6}
\]

Group the coefficients of equal slopes. They are integers with total
absolute value at most `5*6=30`. They cannot all vanish. Otherwise every
slope occurs at least twice, so with at most five blocks there are exactly
two alternating slopes and four blocks. The vanishing coefficient of one
slope then says `b_{i_1}+b_{i_3}=b_{i_0}+b_{i_2}`. The pair-sum property
forces the two pairs of level indices to be equal as multisets, impossible
because every even-indexed connector is adjacent to both odd-indexed
connectors. With a nonzero coefficient, the largest power of 32 in (6)
dominates all smaller terms; the absolute integer value is also `<p`.
Therefore (6) cannot hold.

There is in fact a clean Berge 6-cycle for any two slopes `a!=b`. Put
`d=a-b` and use the six `(slope,intercept)` blocks

```text
(a,0), (b,0), (a,-d), (b,3d), (a,3d), (b,4d).
```

Their successive intersection levels are `0,1,2,0,1,2`; all six points
are distinct, and nonconsecutive supports are disjoint. Splitting each
square at its two connectors and concatenating one of the two arcs gives
two actual simple cycles in place of the six squares. Thus the Berge girth
is exactly six and the rigidity radius five is sharp for this family.

The system has `pt=omega(n)` initial squares and no nontrivial
nonworsening switch on at most five of them, yet (2) constructs the optimal
`t` Hamilton cycles. Each output Hamilton cycle meets at least `p` original
squares, by its `4p` edges, so the successful exchange is genuinely global.

### 3.2 Linear incidence does not control graph codegree

Use levels `(0,1,2,3)`, coherent order, and for `r>=2` let

\[
 A=\{16^j,16^j+1:0\le j<r\},\quad t=2r,\quad
 p>6(16^{r-1}+1)                                                \tag{7}
\]

be prime. The system is linear and has no Berge triangle. For a triangle,
the three slopes are distinct, and (6) has nonzero coefficients in
`{+/-1,+/-2,+/-3}` summing to zero, with absolute-value sum at most 6.
If the largest exponent occurring is `k`, the total coefficient of its one
or two selected slopes is nonzero; it dominates the lower powers and the
`+1` perturbations. The resulting nonzero integer has absolute value `<p`.

Nevertheless `(0,0)` and `(0,1)` have the `r` distinct common neighbors
`(1,16^j+1)`. Thus ordinary graph codegree, degree, and the ratio of input
squares to `n` are all unbounded. The coherent exchange gives exactly
`t=2r` Hamilton cycles, optimal including singles. In particular, neither
large graph codegree nor linear hypergraph incidence supplies a
superlinear lower bound here.

### 3.3 `K_{2,2k}`

Pair the `2k` leaves and take the `k` resulting squares. Every simple
cycle in `K_{2,2k}` has length four. Hence **every** cycle/singleton
partition has at least `4k/4=k` pieces, and the original `k` squares attain
it. The same holds for the union of any `s` original squares. Thus no
strict merging of any number of original squares is possible in this graph;
its optimum is still linear. Its two hubs have degree `2k` and occur
together in all `k` square supports.

### 3.4 A quadratic barrier to bounded-color batching

Let `V=F_4^d`, `n=4^d`, and take every affine `F_4`-line as a square
support, with arbitrary square order on each line. The supports are linear.
For every 1-dimensional direction `L`, its parallel affine lines are one
spanning square factor. There are

\[
       t=(n-1)/3,\qquad nt/4=n(n-1)/12                         \tag{8a}
\]

factors and input squares, respectively, and the graph is `2t`-regular.
Choose a fixed integer `h>=2`, group the original factor colors into blocks
of at most `h`, and repack each group's **own** edge union independently,
allowing arbitrary simple cycles and singles. A group with `k<=h` directions
has all its edges inside cosets of their `F_4`-span, of size at most `4^h`.
Its `kn` edges therefore require at least `kn/4^h` pieces, even with
singletons. Summing the groups gives

\[
       \boxed{\text{one-round bounded-color cost}\ge tn/4^h=\Omega(n^2)}.
                                                                        \tag{8b}
\]

This applies to completely unrestricted support inside a color group, not
just to local edge switches. In particular, each pair of directions spans a
16-point plane and costs at least `n/8` pieces, so even an *optimal*
independent repacking of every pair is quadratically expensive in total.

More generally, suppose every round refactors disjoint blocks of at most
`h` colors into the same number of **spanning 2-factors**, preserving their
edge union. After `r` rounds, any one factor has at most `h^r` ancestral
directions, so its cycles are confined to cosets of a space of size at
most `4^{min(d,h^r)}`. Thus the total number of factor components is at
least

\[
       t\,4^{d-\min(d,h^r)}.                                    \tag{8c}
\]

For fixed `h`, reaching `O(n)` in this restricted model needs
`Omega(log_h d)=Omega(log log n)` rounds. The spanning-factor and bounded
color-group requirements matter; (8c) is not a lower bound for unrestricted
decompositions.

The true unrestricted optimum is linear for all sufficiently large `d`:
`2t>=n/2`, so the published dense-regular Hamilton-decomposition theorem
of Csaba–Kühn–Lo–Osthus–Treglown
(`/corpus/src/1401.4159/1factrevision.tex:174-180`) partitions the graph
into `t` Hamilton cycles. The degree lower bound gives `tau=t`, including
singles. This is a proved theorem input, not an assertion about arbitrary
regular graphs. A finite algorithm can enumerate Hamilton cycles and
select the guaranteed disjoint family. The checker also gives five explicit
Hamilton cycles for the coherent 16-vertex example.

## 4. Arbitrarily deep local rigidity with a linear global partition

First, the following is the square opposite-matching switch of
`FactorSwitchGlobal184Research.md`, strengthened by its incidence-girth
count.

**Girth switch.** Let an edge partition of an `n`-vertex simple graph
consist of `t` spanning square factors. Suppose that for each pair in a
chosen pairing of factors their bipartite incidence multigraph has girth
at least `g`. Then a cycle-only partition is constructible with at most

\[
 \boxed{\frac{n}{g}\left\lfloor\frac t2\right\rfloor
              +\frac n4\,\mathbf 1_{t\text{ odd}}}.             \tag{8}
\]

**Proof.** For a pair of factors, pair opposite points in every square.
The two perfect matchings on `V` form an even-cycle multigraph; two-color
it and choose a shore `U`. In each original square the two `U` points are
adjacent, so select their square edge. The selected edges form disjoint
alternating cycles on `U`; there is one selected edge per square. Each
such cycle is a cycle of the factors' incidence graph, hence has length at
least `g`. There are at most `|U|/g=n/(2g)` of them.

Switch the selected edges between the two factors. On each alternating
cycle, the retained three-edge paths in the red squares join through the
selected blue edges to one simple red cycle; similarly there is one simple
blue cycle. The same-color original squares are vertex-disjoint, and the
interiors of their retained paths lie outside `U`, so these really are
simple cycles. Every edge is used once. The pair costs at most `n/g` cycles.
Do this independently for each disjoint pair of factors and, if necessary,
retain the unpaired factor's `n/4` squares. ∎

If the entire square-support hypergraph has no Berge cycle of length at
most `L>=2`, it is linear and every pair-incidence graph has girth at least
`L+1`. Thus for `L>=t`, (8) gives a **cycle-only partition of at most
`3n/4`**, uniformly in all parameters.

### An elementary construction for every `t,L`

We now show the last class has unbounded degree and unbounded local
rigidity. Fix `t,L>=2`. Let `Gamma` be the free product of `t` cyclic
groups of order 4, with generators `a_i`. A reduced word is a sequence of
nonzero powers of generators with consecutive indices different; the
normal-form theorem says that a nonempty reduced word is nonidentity.

There is a **finite** group `H` with order-4 generators `s_i` in which no
nonempty reduced word of syllable length at most `L` is the identity. For a
self-contained construction, let `S` be the finite ball of all reduced
words of length at most `L`. For each `i`, the right action of `a_i`
partitions `Gamma` into 4-element orbits. Intersect those orbits with `S`.
On a common set of `4|S|` points containing `S`, complete each partial
orbit to a 4-cycle with dummy points, and group the remaining dummies into
4-cycles. This can be done independently for each `i`: at most `3|S|`
dummies are needed, and the unused number is divisible by 4. The resulting
permutations `s_i` all have order 4. Applied successively to the identity
point of `S`, any reduced word of length at most `L` follows its prefixes
inside `S` and ends at that nonidentity word. Therefore its permutation is
nonidentity. Let `H` be the finite permutation group they generate.

Use `V=H`. For each `i`, the right cosets `h<s_i>` are a square factor;
choose any square order on each coset. Two distinct factors have supports
meeting in at most one point: two intersections would give a nontrivial
reduced relation `s_i^e=s_j^f` of length two. In any Berge cycle, two
successive blocks have different factor indices, and walking between their
successive intersection points yields a nonempty reduced relation whose
syllable length is the number of blocks. Hence there are no Berge cycles
of length at most `L`. The resulting simple graph is `2t`-regular, with
`t|H|/4` original squares.

Take `L=t -> infinity`. The identity and the `3t` nonidentity generator
powers are distinct, so `n=|H| -> infinity`. The input-square count divided
by `n` is `t/4 -> infinity`, while (8) gives at most `3n/4` actual cycles. Every
replacement of at most `t` original squares by at most as many pieces is
the identity, by Section 3. This refutes any fixed-radius local improving
or nontrivial nonworsening rule, but is emphatically not a lower bound on
`tau`. The algorithm is finite, although the group can be enormous.

## 5. Arbitrary overlap: cyclic offsets and two hubs

Let `h=2s`, with two copies `X,Y` of `Z_h`, and choose any
`A subset {0,...,s-1}` of size `t>=1`. For `a in A` and `x in {0,...,s-1}`
take the square

\[
 X_x\,Y_{x+a}\,X_{x+s}\,Y_{x+a+s}\,X_x.                      \tag{9}
\]

All subscripts are modulo `h`. The `ts` squares are edge-disjoint; every
vertex is in `t` squares, and every opposite pair `{X_x,X_{x+s}}` or
`{Y_y,Y_{y+s}}` lies in `t` supports. Pair overlap is therefore unbounded.
The graph has `n=4s` and degree `2t`.

Put `S=A union (A+s)`. The edges are the disjoint union of the translation
matchings `M_d={X_xY_{x+d}:x in Z_h}`, `d in S`. Sort `S` circularly and
pair consecutive offsets in each of the two alternating ways. For a pair
with positive gap `g`, the union of its matchings consists of
`gcd(h,g)<=g` actual cycles. The two alternating gap sums total `h`, so
one pairing constructs at most `h/2=s=n/4` cycles, for **every** `A`.

If `t` is even and `A={0,...,t-1}`, instead pair `M_{2j},M_{2j+1}` and
`M_{s+2j},M_{s+2j+1}`. Each pair is a Hamilton cycle, giving exactly `t`
cycles; the degree bound proves `tau=t`. Taking `t -> infinity`, `t=o(s)`,
gives sparse graphs with `omega(n)` input squares, unbounded two-point
incidence, and an exact global partition.

The conclusion also survives a nonregular concentrated gluing. Take any
number of edge-disjoint `K_{h_i,h_i}` cells, all `h_i` positive even, in
which two specified vertices `u,v` lie on the same shore of every cell and
all other vertices are private. Pair vertices on each shore to form the
original squares. In each cell, pair consecutive cyclic translation
matchings to obtain `h_i/2` Hamilton cycles. Their union has exactly
`sum h_i/2` cycles, and this is optimal because `deg(u)=sum h_i`. The
common pair `{u,v}` occurs together in `sum h_i/2` input squares, and
`sum h_i/2 <= (n-2)/2`. These are literal edge partitions, even when both
the number and sizes of cells grow.

## 6. Why a square-system reduction is not automatic

**Near-identity obstruction.** Let `G` be `C4`-free with `m` edges. Suppose
one retains at least `m-d` of its edges and adds `h` helper edges, possibly
using new vertices, to get a graph whose edges partition into squares.
Every such square contains a helper edge, so distinct squares consume
distinct helpers, and at most three retained edges lie in each square.
Therefore

\[
                 m-d\le 3h.                                      \tag{10}
\]

For a projective plane of odd prime-power order `q`, its point-line
incidence graph is `C4`-free and even, with

\[
 n=2(q^2+q+1),\quad m=(q+1)(q^2+q+1),\quad m/n=(q+1)/2.
\]

Thus no construction retaining all but `O(n)` edges and adding only
`O(n)` helpers can make all even graphs square-partitionable, even if it
may introduce arbitrarily many new vertices. This does **not** rule out a
different, proved reduction with a more sophisticated projection.

The natural two-clone blowup replaces every base edge by a `K_{2,2}`
square, but uses `3m` noncanonical edges. Its projection is not a free
partition conversion. For a path of `L>=2` edges, the blowup has a square
partition and also two actual simple cycles: one runs along clone 0 from
one end to the other and returns along clone 1 through all interior bags;
the other uses the complementary edges: on each interior interface its
two paths swap clone labels, so they remain disjoint until they reach the
second end. Each cycle projects to a closed walk using every base edge
twice, hence to zero mod 2. The base path has
`tau=L`, while the blowup has `tau=2`. Thus neither `tau` monotonicity nor
projection of individual cycles is valid. The verifier constructs both
cycles for every `2<=L<=30`.

A separate scope obstacle is *resolvability*. In projective space
`PG(2d,3)`, every line has four points, any two lines meet in at most one
point, and each point belongs to `(N-1)/3` lines, where
`N=(3^{2d+1}-1)/2` is odd. Choosing arbitrary squares on all lines gives an
even regular, linear square system of unbounded degree. Take four disjoint
copies: the total order is divisible by four, but no spanning square factor
exists, since every component has odd order. Its number of original squares
is quadratic in the total order. Hence the factor hypotheses in Sections 1,
2,4 cannot simply be assumed for general square systems. This is not a
counterexample: for sufficiently large `N`, the published dense regular
Hamilton-decomposition theorem of Csaba–Kühn–Lo–Osthus–Treglown
(`/corpus/src/1401.4159/1factrevision.tex:174-180`) gives a Hamilton
partition in each component.

## 7. Checks and precise remaining gap

Run:

```text
python Submission/SquareSystem184ResearchVerify.py
```

The checker verifies vertex-simple output cycles and **exact edge
multiplicities**, including 6,561 square-order assignments over `K_{4,4}`
incidence, 40 parallel-incidence cases, 168 random 4-regular incidence
graphs with multi-component factors, and all 59,049 square-order assignments
for the two affine factors at `p=5`. It checks the explicit odd-parity
certificate, the Berge-six witness, `F_4` incidence/span examples and the
16-vertex Hamilton certificate, cyclic overlaps and the nonregular two-hub
partition. It checks an explicit 20,160-element finite
group, all 9,840 reduced words of length at most four for its four chosen
order-4 generators, and the actual global-switch partition. It also
executes the free-product partial-action completion on 388 normal forms,
and checks finite projective incidence and twin-path examples. These
finite checks support, but do not replace, the proofs above.

**Open gap.** A general square system need not have spanning factors, and
an arbitrary incidence graph need not admit the long two-factor structure
used in Section 2. The `3n/4` high-girth theorem does not apply when short
Berge cycles are abundant; the affine theorem handles one special low-girth
geometry, not all such systems. The arbitrary-overlap families do not
cover arbitrary concentrated overlaps. No proved projection transfers a
universal square-system bound to all graphs. No superlinear lower bound
for `tau`, with singleton edges accounted for, is claimed.
