# Erdős 184: global Euler-tour switches, interlacement, and noncrossing obstructions

## Status and main conclusions

**The Erdős–Gallai conjecture is not proved or disproved here.** No
superlinear lower bound is claimed for the unrestricted minimum `tau(G)` of
cycles and single edges. `Submission/Spec.lean` has not been edited. The
results below are independent mathematical arguments, with finite tests in
`InterlaceGlobal184Verify.py` and a small Lean certificate in
`InterlaceGlobal184.lean`. Computation is not used as a proof of an infinite
statement.

The main findings are:

* A self-contained, **known-order** universal bound is
  `tau(G) <= n ln(max(1,|E|/n)) + 4n/3` for every nonempty vertex set.
  It is unconditional but is not linear uniformly in the density, and is
  weaker than the cited Conlon--Fox--Sudakov `O(n log log n)` bound.
* An arbitrary orientation-preserving change of an Euler tour has a compact
  binary matrix `M`. Its nullity gives the number of closed trails, and an
  augmented-rank formula detects **exactly** which vertices are repeated in
  those trails. For disjoint transition swaps, `M` is the usual chord
  interlacement matrix. This is a constructive version of the
  Cohn–Lempel/Beck–Moran circle of identities, not an asserted new resolution
  of their theory. Small nullity alone does **not** imply simple cycles.
* Every prescribed directed circuit partition is reachable in **two global
  layers** of disjoint same-vertex transpositions. One such layer need not
  suffice: even a three-petal flower requires more. The two-layer statement
  assumes a target partition; it does not find one with few simple cycles.
* A nine-vertex even simple graph has `tau=4`, but for **every** Euler tour,
  cyclically rotating the ordered occurrences independently at each vertex
  can never give a simple-cycle partition. The obstruction is parity, not a
  failure of the finite search. An infinite connected family has the same
  property and `tau=(n-1)/2`.
* For every odd `m>=3` and `4<=t<=m`, an explicit connected `2t`-regular
  graph `G_{m,t}` on `n=3m` vertices has an explicit Euler tour `W` for
  which **every** noncrossing cycle/single-edge partition has at least
  \[
      \left\lceil\frac{m(t-3)+2}{2}\right\rceil
  \]
  pieces. This includes every strategy that only splits closed trails of
  `W`, even if it reverses a trail for free. For `t=m` the lower bound is
  `n²/18-O(n)`.
* Nevertheless, the **unrestricted** optimum is exactly `tau(G_{m,t})=t`:
  `t` explicit directed Hamilton cycles partition its edges. In particular
  `G_{m,m}=K_{m,m,m}` has `tau=m=n/3`, and there is another Euler tour of the
  same orientation which splits into those `m` cycles. Thus the preceding
  quadratic lower bound is a tour/strategy obstruction, emphatically **not**
  a counterexample to Erdős–Gallai.
* Relative to the bad tour, any `O(t)`-piece partition of `G_{m,t}` must be
  highly interlaced: for `t>=6` it has `Omega(m²t²)` alternating quadruples
  of edge positions (with the constant depending on the `O(t)` constant).
  Any directed simple-cycle output also requires `Omega(mt)` elementary
  transition swaps and, if it has `O(t)` cycles, `Omega(mt)` **merges** of
  intermediate circuits. These are restrictions on a starting tour and a
  move set, not lower bounds on `tau`.

The slope-factor Hamilton switch used in the family is closely related to
`MatroidCutSwitchResearch.md` and `GlobalExchange184Research.md`. The
observation that a chosen Euler tour may require quadratically many changed
transitions also appears in `GlobalFractionalSwitchResearch.md`, Section 8.
The additional issues here are a quadratic lower bound for **all noncrossing
outputs**, a quantitative crossing requirement for unrestricted small
outputs, an exact two-layer switch representation, and an all-tour parity
obstruction to rotation-only switching. The noncrossing proof does not
assume the prior local-exchange statements.

For context, a spanning-forest parity correction removes at most `n-1`
single edges and leaves an even graph. Conversely, the singleton edges in a
cycle/edge partition of an even graph form an even subgraph and can be
replaced by cycles without increasing the number of pieces. Hence a linear
cycle-only bound for all even simple graphs is equivalent to the requested
linear cycle/edge bound, but none is established below.

### An unconditional universal baseline

For every simple graph with `n>=1` vertices and `m` edges, the following
classical-order bound holds, with natural logarithm:

\[
       \boxed{\tau(G)\le n\ln\!\bigl(\max\{1,m/n\}\bigr)+\frac{4n}{3}.}
                                                                  \tag{0.1}
\]

**Proof.** First remove at most `n-1` forest edges to obtain an even graph
with `m'<=m` edges. In any graph with `e>n` edges, repeatedly delete a
vertex of current degree at most `e/n`, holding the original `e` and `n`
fixed. This process cannot delete every vertex: charging each edge to its
first deleted endpoint would give at most `e` charged edges, with strict
inequality for the final vertex. Thus some nonempty subgraph has minimum
degree greater than `e/n` and at least two. Starting a path in this subgraph
and extending its last vertex until stuck yields a simple cycle of length
`L>e/n`: all neighbors of the final vertex lie on the path, and the earliest
such neighbor closes the cycle.

Now remove such cycles from the even remainder until at most `n` edges
remain; evenness is preserved. If `m'>n`, let `K` be the number of removed
cycles. For every removal except the final one, both the preceding and
following edge counts are above `n`, and

\[
  \ln\frac{e}{e-L}\ge \frac{L}{e}>\frac1n.
\]

Telescoping gives `K<1+n ln(m'/n)`. The remaining even graph decomposes
into at most `n/3` cycles, since every simple cycle has at least three edges.
If `m'<=n`, this last bound holds from the outset. Adding back the at most
`n-1` singleton edges proves (0.1); the empty graph is trivial. ∎

This argument is included only as a transparent unconditional baseline,
not as a new asymptotic result or an `O(n)` theorem. Conlon--Fox--Sudakov
prove the stronger `O(n(1+log log(2+d)))` bound in terms of average degree
`d` in `/corpus/src/1310.0632/1310.0632.tex:25-30`; the locally available
literature has a 2022 cutoff and is not asserted to contain all later work.

## 1. Exact binary compression of global transition changes

Orient a fixed Euler tour of a connected simple even graph with at least one
edge, obtaining a directed Euler circuit with edges `e_0,...,e_{ell-1}` in
cyclic order. Write `P(i)=i+1 mod ell`, and let `h_i` be the head of `e_i`.
A **transition permutation** `T` permutes the
indices only within the classes of equal `h_i`. The successor of edge `e_i`
in the new transition system is

\[
                  Q(i)=P(T(i)).                                \tag{1.1}
\]

Every orbit of `Q` is a directed closed trail, and these trails partition
all edges. Conversely every orientation-preserving closed-trail partition
is represented by a unique such `T`. It is a partition into **simple**
cycles iff no orbit contains two distinct indices with the same head.

We use column-vector permutation matrices over `F_2`, so `P e_i=e_{P(i)}`.
Let `s=ell-c(T)`, where `c(T)` includes fixed points. For each cycle
`(i_0 i_1 ... i_{r-1})` of `T`, take the following `r-1` columns, for
`j=1,...,r-1`:

\[
  U_j=e_{i_0}+e_{i_j},\qquad V_j=e_{i_{j-1}}+e_{i_j}.          \tag{1.2}
\]

Concatenate these columns into `ell` by `s` matrices `U,V`. Directly on the
basis columns,

\[
 I+T=UV^T,\qquad U\text{ has full column rank},\qquad V^T\mathbf1=0.
                                                                    \tag{1.3}
\]

Let `D=I+P^{-1}`. Its image is the even-sum subspace and its kernel is
`<1>`. Each column of `U` has even sum. Choose an `ell` by `s` matrix `R`
with `DR=U` and set

\[
                      M=I_s+V^T R.                              \tag{1.4}
\]

For a completely explicit choice, if a column of `U` is `e_a+e_b` with
`a<b`, take the corresponding column of `R` to be the characteristic
vector of positions `a+1,...,b`. Other solutions differ by `1` and leave
`M` unchanged because `V^T 1=0`.

### Theorem 1: trail count and exact simplicity test

For every such `T`, the number `q` of orbits of `Q=P T` is

\[
             \boxed{q=1+\operatorname{nullity}_{\!2}(M)
                      =1+s-\operatorname{rank}_{\!2}(M).}       \tag{1.5}
\]

For a vertex `v`, list its incoming occurrences as
`a_0,a_1,...,a_{r_v-1}`. Let `W_v` be the `(r_v-1)` by `s` matrix whose
`j`th row is `(e_{a_0}+e_{a_j})^T R`. If `h_v` is the number of **distinct
`Q`-orbits** that visit `v`, then

\[
 \boxed{h_v=1+\operatorname{rank}\!\begin{pmatrix}M\\W_v\end{pmatrix}
                    -\operatorname{rank}M.}                    \tag{1.6}
\]

In particular, the output is a simple-cycle partition exactly when, for
all nonisolated `v`,

\[
 \operatorname{rank}\!\begin{pmatrix}M\\W_v\end{pmatrix}
       -\operatorname{rank}M=r_v-1.                             \tag{1.7}
\]

All ranks here are over `F_2`. Equation (1.7) is an exact finite certificate,
not a proof that a low-nullity certificate exists in every graph.

**Proof.** The `Q`-fixed vectors are precisely the vectors constant on its
orbits, so their dimension is `q`. Multiplying `(I+PT)x=0` by `P^{-1}` gives

\[
              Dx=U V^T x.                                      \tag{1.8}
\]

Put `y=V^T x`. Since `DR=U`, every solution of `Dx=Uy` is
`x=Ry+c 1`. Conversely this vector has `V^T x=y` precisely when
`(I+V^TR)y=0`. The map `(c,y) -> Ry+c1` is injective: applying `D` and using
the independence of the columns of `U` forces `y=0`, then `c=0`. This proves
(1.5).

The differences `x_{a_0}+x_{a_j}` define a map from the `Q`-fixed space to
`F_2^{r_v-1}`. Its image has dimension `h_v-1`: the orbit containing `a_0`
is the reference and the `h_v-1` other visited orbits give independent
indicator differences. With `x=Ry+c1` this map is `W_v` restricted to
`ker M`; its rank is the rank increase in (1.6). Finally, `h_v=r_v` iff no
orbit visits `v` twice, proving (1.7). ∎

As a useful check, `rank(M)` is always even. Indeed
`sgn(P T)=(-1)^{ell-q}` and `sgn(P T)=(-1)^{ell-1+s}`, so
`q-1 == s (mod 2)`; use (1.5). For general `T`, the displayed `M` need not
be symmetric or have zero diagonal, despite this even-rank property.

### Disjoint chords and the Cohn–Lempel equality

If `T` is a product of `s` pairwise disjoint transpositions, draw a chord
between the two occurrences in each transposition. In (1.2), `U_j=V_j` for
that chord. The diagonal of `M` is zero and its off-diagonal `(i,j)` entry
is 1 exactly when the two chords alternate around the Euler circle. Thus
`M` is their ordinary interlacement adjacency matrix, and (1.5) becomes the
Cohn–Lempel equality. The original theorem and its extension to non-disjoint
transpositions are discussed in Traldi's exposition
`/corpus/src/0903.4405/0903.4405.tex:31-46,473-480`. The derivation above is
included to fix conventions and to supply the separate vertex-repetition
rank test.

### Two matching layers are universal as a representation

On any cycle `(i_0 ... i_{r-1})` of `T`, define involutions

\[
 A(i_j)=i_{-j},\qquad B(i_j)=i_{1-j}\quad (\text{indices mod }r).
\]

Then `T=B A`. Taking these involutions on every cycle of every local `T_v`
gives **two** global involutions, each a set of disjoint transpositions
between occurrences of the same graph vertex. Starting from `P`, switch all
pairs of `B`, then all pairs of `A`; the result is `PBA=PT`. Each pair
swaps two current successors. Intermediate closed trails can repeat
vertices, and individual transpositions in a layer may merge or split them.
Thus two layers can represent **any prescribed** directed circuit
partition, with no bound asserted on its number of simple cycles.

One layer is not enough, even allowing any Euler tour. Take `r>=3`
edge-disjoint triangles sharing only their common vertex. All other vertices
have one occurrence in the Euler tour. One matching layer has at most
`floor(r/2)` transpositions; from one tour it can create at most
`1+floor(r/2)<r` trails. Every simple cycle is one of the `r` petals, so a
simple-cycle partition needs exactly `r` trails. The two-layer result
circumvents this matching restriction but still presupposes a suitable
target.

### A low-nullity state need not be simple

In `K_5`, use the Euler word

```text
0 3 2 0 4 3 1 2 4 1 0.
```

Every vertex has two occurrences. Switching **all five** occurrence pairs
makes two closed trails, one of which has vertex sequence
`0,3,1,0,4,1,2,0` and repeats `0` and `1`; the other is a triangle. The
interlacement matrix has nullity one, so (1.5) correctly reports two trails,
but the state is invalid as a simple-cycle partition. By contrast, switching
only the two occurrences of vertex `2` gives the two directed Hamilton
cycles `0,3,2,4,1` and `2,0,4,3,1`. The checker exhausts all 32 states;
six are simple, and only one of those has two cycles.

## 2. A parity obstruction to cyclic rotations at every vertex

Suppose every nonisolated vertex has `r_v=d(v)/2` **odd**. At each vertex,
allow an arbitrary cyclic shift of its occurrences in their order on a fixed
Euler tour. Every such shift is an even permutation, because it is a power
of an odd-length cycle. Hence their product `T` is even. The sign identity
used above implies

\[
                    \#\text{orbits}(PT)\equiv1\pmod2.           \tag{2.1}
\]

This holds for **every** Euler tour and its induced orientation, not just a
particular choice of word. More generally, it holds whenever every local
permutation is even, whether or not it is a rotation.

### A nine-vertex example

Let `x,y` be joined by four internally disjoint paths: the edge `xy` and
three two-edge paths `x z_i y`, `i=1,2,3`. Add a private triangle at `x`
and a private triangle at `y`. This is a simple connected graph on nine
vertices with 13 edges. Vertices `x,y` have degree 6 and all other vertices
have degree 2, so every `r_v` is odd.

Every simple cycle is either one of the two private triangles or the union
of two of the four `x-y` paths. In a cycle partition the private triangles
are forced, and the four paths are paired into exactly two further cycles.
Thus **every** cycle-only partition has exactly four cycles. By the even
singleton reduction, `tau=4` also for cycle/edge partitions. Equation
(2.1) rules out all rotation-only simple-cycle partitions for every Euler
tour of this graph.

For a concrete directed tour set `x=0`, `y=1`, use private vertices
`2,3` and `4,5`, and take `z_1=6`, `z_2=7`, `z_3=8`:

```text
0 2 3 0 1 4 5 1 7 0 6 1 8 0.
```

Its nine choices of local shifts give four one-trail states and five
three-trail states; none is simple. The simple directed partition
`(0,2,3)`, `(1,4,5)`, `(0,1,7)`, `(0,6,1,8)` shows that non-rotation
permutations do work. The companion Lean file checks this word, its 13
edges, the degree table, the four displayed disjoint cycles, and all nine
shift states. The all-tour assertion is the parity proof above, not a
consequence of checking nine states.

For an infinite connected family, take an odd number `g` of copies and
identify their `x` vertices. There are `8g+1` vertices. Every simple cycle
lies in one copy, so `tau=4g=(n-1)/2`; the common vertex has `3g` visits
and all other vertices have one or three visits. Again (2.1) prohibits
rotation-only output for **every** Euler tour. This is a linear, not
superlinear, optimum.

### Fixing an orientation is an additional restriction

The Euler word

```text
0 1 2 5 0 2 4 1 3 4 0
```

orients a six-vertex even simple graph with 10 edges. Its seven directed
simple cycles are

```text
(0,2,4)   (0,2,5)   (1,2,4)   (1,3,4)
(0,1,2,4) (0,1,2,5) (0,1,3,4).
```

Each has length at most four, so at least three directed cycles are needed;
`(0,2,5)`, `(1,2,4)`, `(0,1,3,4)` attain three. Ignoring orientation, the
two cycles `(0,1,3,4,2)` and `(0,4,1,2,5)` partition the edges. Thus a
fixed-orientation theorem would be genuinely stronger than the graph
statement; the interlacement algebra above does not permit silently
reorienting individual graph edges. The stronger uniform-linear problem for
all Eulerian digraphs is itself the Bollobás--Scott conjecture. The locally
available paper `/corpus/src/1911.07778/introduction.tex` states that
conjecture and proves an `O(n log Delta)` directed bound. The six-vertex
example only separates exact optima; it does **not** disprove a uniform
linear bound for directed graphs.

## 3. A sparse-to-dense family with exact unrestricted optimum

Fix an odd integer `m>=3`, put `S={0,1,...,t-1}` with `2<=t<=m`, and use
three disjoint copies of `Z/mZ`, written `A_x,B_x,C_x`. Let `G_{m,t}` be
the union of all directed triangles

\[
          T_{x,a}=(A_x,B_{x+a},C_{x+2a},A_x),
          \qquad x\in\mathbb Z_m,\ a\in S.                     \tag{3.1}
\]

All arithmetic is modulo `m`. On the three bipartite layers these triangles
use matching offsets `a`, `a`, and `-2a`, respectively. Since `m` is odd,
these offsets distinguish all slopes in `S`. Thus the triangles are
edge-disjoint, the graph is simple and `2t`-regular, and

\[
              |V|=3m,\qquad |E|=3mt.                           \tag{3.2}
\]

The orientation is `A -> B -> C -> A` and is Eulerian.

### Explicit `t`-Hamilton-cycle partition, for composite moduli too

Choose a permutation `pi` of `S` as follows. If `t` is even, pair consecutive
slopes `(0 1)(2 3)...`. If `t` is odd, use `(0 1 2)` and pair the remaining
consecutive slopes. In both cases every difference `a-pi(a)` is `+/-1` or
`+/-2`, hence `2(a-pi(a))` is coprime to odd `m`.

For each `a`, use the `A-B` and `B-C` matchings of slope `a`, but the `C-A`
matching of slope `pi(a)`. One lap sends

\[
 A_x\to B_{x+a}\to C_{x+2a}
       \to A_{x+2(a-\pi(a))}.                                  \tag{3.3}
\]

The step generates `Z_m`, so this is one directed Hamilton cycle. As `pi`
is a permutation, the `t` Hamilton cycles partition all edges. At any
vertex, `2t` incident edges require at least `t` cycle/edge pieces, so

\[
                      \boxed{\tau(G_{m,t})=t.}                 \tag{3.4}
\]

The same lower bound proves optimality among directed cycle partitions.
The construction is valid for **all odd moduli**, not only primes. For
`t=m`, each pair of parts is complete, hence `G_{m,m}=K_{m,m,m}` and
`tau=m`.

### A deliberately bad Euler tour

First use only slope factors `0` and `1`. Exchanging their `C-A` matchings
as above gives two directed Hamilton cycles:

* `K_1`: `A_x B_{x+1} C_{x+2} A_{x+2}`, step `+2`;
* `K_0`: `A_x B_x C_x A_{x-2}`, step `-2`.

Both steps generate `Z_m`. Start at `A_0` and traverse `K_1`. At the first
and only `K_1` visit to each `A_x`, insert consecutively the `t-2` detours
`T_{x,2},...,T_{x,t-1}`. Then traverse `K_0` from `A_0`. This is one
directed Euler tour `W` of `G_{m,t}`. Its protected detours form `m`
pairwise disjoint contiguous intervals, one per `A_x`, each containing
`3(t-2)` edges and `2(t-2)` edges incident with `A_x`.

This is a chosen tour, not a property of every tour. In fact, the `t`
Hamilton cycles in (3.3) all contain `A_0`; concatenate them at `A_0` to get
another Euler tour of the **same directed graph** that splits directly into
`t` simple cycles.

## 4. Noncrossing partitions are forced to be superlinear

Place the edge positions of `W` on a circle. Two pieces **cross** if they
have four distinct positions in cyclic order `P,Q,P,Q`. A partition is
**noncrossing** if no pair of pieces crosses. It may contain undirected
simple cycles and singleton edges, and a cycle need not follow `W`'s
orientation or order.

Every partition obtained by repeatedly splitting a current closed trail at
two visits to the same vertex is noncrossing. Initially there is one block;
a split divides a block into two arcs of its current cyclic edge order.
By induction that order is the original order restricted to the block, up
to reversal. The two new blocks cannot alternate, and crossing an older
block would already have crossed the parent. Reversing any whole trail
before a split does not change this argument. Noncrossing is only a
**necessary** condition here; we do not claim every noncrossing partition
is obtainable by trail splits.

### A planar interval-incidence lemma

Let a noncrossing partition of a nonempty circularly ordered set have
`k>=1` blocks, and let `I_1,...,I_g`, with `g>=1`, be pairwise disjoint
nonempty intervals of the circular order. Let `d_i` be the number of blocks
meeting `I_i`. Then

\[
                    \boxed{\sum_i d_i\le 2k+g-2.}              \tag{4.1}
\]

**Proof.** Put the positions on a circle. Distinct blocks of a noncrossing
partition have disjoint convex hulls. Inside each hull connect its positions
to a block vertex; these stars can be drawn without crossings, perturbing
slightly inward if a block has only one position. Place one interval vertex
outside the circle for each `I_i` and connect it to its
positions in the corresponding disjoint annular sector. Suppress the
position vertices and delete parallel edges. This is a simple planar
bipartite graph with `k` block vertices, `g` interval vertices, and
`sum d_i` edges; all interval vertices are on its outer face.

For any connected nontrivial component with `k'` block vertices, `g'`
interval vertices and `e'` edges, every bounded facial walk has length at
least four, while the outer facial walk has length at least `2g'` because
it contains all interval vertices and alternates sides. Euler's formula
therefore gives `e'<=2k'+g'-2`, including a one-edge component. Sum over
components and ignore isolated block vertices to obtain (4.1). ∎

For `G_{m,t}`, use the `m` protected intervals. Any cycle or singleton
piece contains at most two of the `2(t-2)` protected edges incident to its
base `A_x`. Thus `d_x>=t-2` and (4.1) gives, for `t>=4`,

\[
 \boxed{k\ge\left\lceil\frac{m(t-3)+2}{2}\right\rceil
            \ge\frac{mt}{8}+1.}                               \tag{4.2}
\]

This holds for the broader noncrossing class, not merely split-only
outputs. Conversely, any Euler tour can be split repeatedly into simple
cycles, each with at least three edges, so there is a split-only partition
with at most `mt` cycles. Therefore the noncrossing minimum for this `W` is
`Theta(mt)` uniformly for `4<=t<=m`, while its unrestricted optimum is `t`.
For `t=m`, (4.2) gives `n²/18-O(n)` on `K_{m,m,m}`. Taking
`t=floor(m^alpha)` for any fixed `0<alpha<=1` gives a bad-tour bound
`Theta(n^{1+alpha})` with actual optimum `Theta(n^alpha)`.

For an independent elementary check of the same qualitative obstruction,
a noncrossing partition into `k` blocks has at most `2(k-1)` circular
boundaries between positions in different blocks: an interval block always
exists, and inserting it into a smaller noncrossing partition creates at
most two such boundaries. This formulation also covers the one-block case,
which has zero boundaries. Five consecutive edges in one protected interval
contain at least three edges incident with its base, so no simple cycle or
singleton can contain all five. The `m` intervals therefore yield at least
`3m(t-2)/4-m` boundaries and

\[
                 k\ge 1+\frac{m(3t-10)}8.                       \tag{4.3}
\]

This weaker bound already gives `Omega(mt)` without the planar incidence
lemma. Both arguments apply to actual edge partitions, not overlapping
covers.

## 5. Small outputs must be globally interlaced

For an arbitrary cycle/edge partition, let `q` be its number of pieces,
`N=binom(q,2)`, and let `d_i` count pieces meeting protected interval `i`.
For two pieces `P,Q`, let `h_{PQ}` count intervals they both meet. If a
pair is noncrossing, `h_{PQ}<=2`: in three common intervals choose the first
occurrence of each piece; two intervals give the same within-interval
order and hence an alternating `P,Q,P,Q` quadruple.

Let `X_pair` be the number of crossing pairs. Double-counting gives

\[
 \sum_{\{P,Q\}}h_{PQ}=\sum_i\binom{d_i}{2}
       \ge m\binom{t-2}{2},
\]

and each crossing pair contributes at most `m`, each noncrossing pair at
most two. For `m>2`,

\[
 \boxed{X_{\rm pair}\ge
 \left[\frac{m\binom{t-2}{2}-2\binom q2}{m-2}\right]_+.}       \tag{5.1}
\]

In particular, if `t=m` and `q=O(m)`, this is
`m²/2-O(m)` crossing pairs. It is a statement about interlacement **relative
to W**, not a lower bound on the number of pieces.

A stronger count uses alternating quadruples. In each common interval of
`P,Q`, select the first position of each. If their order is the same in two
intervals, the four selected positions alternate. Let `Z` be the number of
such selected quadruples, counted with the pair of pieces and intervals.
For `S_0=sum h_{PQ}` and `N>0`, Cauchy--Schwarz gives

\[
 Z\ge\frac14\left(\frac{S_0^2}{N}-2S_0\right).                \tag{5.2}
\]

Indeed, if `P,Q` share `h` intervals and `a` have one within-interval order,
the other `h-a` have the reverse order; the number of selected alternating
quadruples is `binom(a,2)+binom(h-a,2)>=(h²-2h)/4`.

For `t>=6`, `q<=C t`, and `m>=36 C^4`, the bounds
`S_0>=m t²/6` and `S_0<=mN<=m C²t²/2` imply the explicit estimate

\[
                    \boxed{Z\ge\frac{m²t²}{144C²}.}             \tag{5.3}
\]

Thus every constant-factor-optimal output has `Omega_C(m²t²)` alternating
quadruples. In the dense case this is `Omega(n^4)` for every `O(n)`-piece
output. Different chosen piece pairs or interval pairs give different
quadruples because the intervals and pieces are disjoint.

The explicit Hamilton output itself exhibits this behavior. On a protected
triangle `T_{x,a}`, its three edge colors are
`a,a,pi^{-1}(a)`, independent of `x`. Every `H_a` with `a>=2` meets every
protected interval in the same relative order. Hence those `t-2` Hamilton
cycles form a clique in the crossing-pair graph, and their first occurrences
already give `binom(t-2,2) binom(m,2)` alternating quadruples. For the
adjacent-pair/triple permutation in Section 3, the set of all colors meeting
a protected interval has size `b=t-2` for even `t` and `b=t-1` for odd
`t`; the checker counts exactly `binom(b,2) binom(m,2)` quadruples using
just those first occurrences. There can be additional alternating quadruples.

## 6. Transition distance, merges, and overlap budgets

Let `T_0=m(t-2)` be the number of protected triangle detours. A transition
of the original Euler tour is the unordered pair of consecutive incident
edges at a visit. For **every** simple-cycle partition, at least `T_0`
original transitions are absent, even if the final cycles need not respect
the original orientation.

To see this, either a protected triangle loses one of its two interior
transitions, or both remain; in the latter case its three edges occur in a
single simple cycle, necessarily that triangle. Then both transitions at
its base connecting it to the rest of the tour are lost. Interior losses
belong to distinct triangles. A lost base transition can be adjacent to at
most two protected triangles, and base and interior transitions occur in
different vertex parts. Thus each protected triangle is paid for once.
The same conclusion holds if singleton pieces are allowed, interpreting a
transition as retained only when its two edges are consecutive in an output
cycle.

An elementary undirected transition switch replaces two pairings at one
vertex by two other pairings. It can destroy at most two original
transitions, so any sequence of such switches ending in a simple-cycle
partition has at least `T_0/2` operations. This is a lower bound on the
specified elementary move set; a bulk change can handle many at once.

If all intermediate switches preserve the original orientation, each
transposition changes the current number of trails by exactly `+1` (split)
or `-1` (merge). Starting with one trail and finishing with `q` simple
cycles, if `N` is the number of switches and `M_merge` the number of merges,
then

\[
 N\ge T_0/2,\qquad
 M_{\rm merge}=\frac{N-(q-1)}2
       \ge\frac{T_0}{4}-\frac{q-1}{2}.                         \tag{6.1}
\]

For `t>=3` and `q=O(t)` this forces `Omega(mt)` intermediate merges as
`m` grows, uniformly over `3<=t<=m`. (The exceptional case `t=2` has no
protected triangles.) The undirected switch may also preserve the number of
trails by reversing a segment, so the merge conclusion is **not** claimed
for that larger move set. The two-involution construction in Section 1
applies to the explicit Hamilton target: two bulk layers suffice, but they
comprise many elementary switches.

There is also a useful telescoping identity for **split-only** algorithms.
At a split of one closed trail into `C_1,C_2`, let
`h=|V(C_1) intersect V(C_2)|`. The total number of distinct vertex
incidences across all current trails increases by exactly `h`. Initially
it is `3m`; when every trail is simple it is `|E|=3mt`. Therefore every
complete split-only run satisfies

\[
              \sum_{\rm splits} h=3m(t-1),\qquad
              \sum_{\rm splits} h/t=3m(t-1)/t<3m.               \tag{6.2}
\]

For any fixed `c>0`, at most `3m/c` splits have overlap weight `h/t>=c`.
By (4.2), when `t` grows, `Omega(mt)` splits have smaller overlap weight.
So no rule demanding a fixed positive normalized overlap at every split can
always finish from this tour. This does not rule out non-monotone global
switches; the explicit Hamilton partition demonstrates one.

## 7. Verification and the remaining gap

Run from the project root:

```sh
python3 -m py_compile Submission/InterlaceGlobal184Verify.py
python3 Submission/InterlaceGlobal184Verify.py
lake env lean Submission/InterlaceGlobal184.lean
sha256sum Submission/Spec.lean
```

The standard-library Python checker verifies, among other things:

* an edge-checked construction for the unconditional bound (0.1) on all
  33,867 labelled simple graphs on one through six vertices and 200 larger
  random graphs, including the parity correction and long-cycle inequality;
* all 46,233 permutations of at most eight indices in one occurrence
  class, plus 4,000 random arbitrary local permutations and 4,000
  disjoint-chord states, including the matrix factorization, nullities,
  augmented ranks, and two-involution factorization; all 7,376 local
  transition states on 1,084 connected-on-support even simple graphs
  through six vertices;
* all 32 `K_5` states, all nine rotation states and all 36 arbitrary local
  states of the nine-vertex graph, the six-vertex orientation gap, and
  3,732 single-matching flower states;
* all noncrossing set partitions through nine positions and 215,529
  interval-incidence instances through eight positions;
* actual edge-disjoint Hamilton partitions, bad tours, transition losses,
  and selected interlacements, including all 240 pairs `(m,t)` with odd
  `3<=m<=31` and `2<=t<=m`, as well as odd composite moduli through 81;
* 400 random split-only decompositions and the overlap identity. A separate
  exact split-only dynamic program with edge-checked witnesses gives
  optima `5,12,29` for `(m,t)=(3,3),(5,5),(7,7)`; an independent exhaustive
  recursion checks the first value. These finite values are not used to
  prove (4.2).

The Lean file checks only the stated finite nine-vertex certificate. Its
printed theorem axioms are among Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`; it contains no `sorry` or new axiom.
Neither the infinite slope family nor the general matrix theorem is
formalized there.

The remaining gap is the essential one: construct, for **every** even
simple graph, a target transition system whose trails are all simple and
whose number is `O(n)`, or prove an unrestricted superlinear minimum. The
matrix test is exact but supplies no such target; fixed tours, noncrossing
splits, local rotations, and charging elementary moves cannot fill that gap.
No claim is made that a superlinear obstruction to the unrestricted
Erdős–Gallai decomposition exists.

`Submission/Spec.lean` SHA-256:
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
