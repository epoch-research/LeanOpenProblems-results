# Erdős 184: product amplification, exact obstructions, and a former tensor candidate

> **Update — candidate resolved.** `SplitTensor184Research.md` gives an
> elementary edge partition proving `tau(F_p^{x k}) < 257 n` uniformly in
> odd `p` and `k`, and in fact `tau <= (3/2+o(1))n` uniformly. The seed
> shows the asymptotic leading constant `3/2` is sharp across the family.
> The same note certifies the new exact values `tau(F_3^{x3})=2101`,
> `tau(F_5^{x2})=1158`, and `tau(F_7^{x2})=4232`. The earlier `2551` cube
> construction remains valid as an upper bound but is no longer optimal.
> Remaining descriptions of a "surviving" candidate or missing linear upper
> bound should be read historically. The update is a paper proof, not a
> Lean formalization, and `Spec.lean` is unchanged.

## Status and conventions

**No disproof is obtained.**  In particular, none of the families below is
proved to have an unbounded ratio of cycle/edge partition number to its number
of vertices.  `Submission/Spec.lean` is unchanged.  Write `tau(G)` for the
least number of pieces in an **edge partition** of a finite simple graph `G`
into simple cycles and singleton edges.  This is the interpretation of the
specification.  All products and lifts below have the stated finite vertex
sets and are simple: an unordered pair is an edge or it is not, with no loops
or parallel edges.

The investigation gives the following results.

* Every iterated Cartesian product of factors with bounded edge-chromatic
  number has a linear partition, uniformly in the number of factors.  Thus
  any nonnegative lower invariant that is supermultiplicative for the
  Cartesian product is at most `|V|` **on every graph**, and cannot even
  detect a seed with `tau>|V|`.
* Ordinary graph lifts cannot increase `tau/|V|`.  A connected cyclic lift
  of `K_{3,12}` actually has the sharp value `12t+4`, not `16t`.
* All direct tensor powers of `K_{a,b}` have `tau<=3n/2`, for arbitrary
  `a,b` and exponent.  Tensoring the near-`3/2` seeds with a triangle
  **reduces** the exact optimum from `b+q(a-1)/2` to `b`.  A conditional
  theorem rules out any tensor-supermultiplicative lower invariant that both
  normalizes the triangle and is sharp on these seeds.
* For all nonempty prime-order circulants, their tensor powers have a linear
  bound; along powers-of-two exponents they have exact Hamilton
  decompositions.  The exact formula for the tensor product of two cycle
  graphs exhibits strong mixing of the two Cayley directions.
* An odd-degree/vertex-incidence lower invariant, stronger than bare parity,
  is exact on the complete and divisible complete-bipartite controls and on
  the new split seed.  It is nevertheless **universally at most `3n/2`**, so
  cannot supply a superlinear disproof by itself.
* The formerly unruled tensor candidate is
  `F_p=K_p join Kbar_{p^2}`, `p` odd. The new note proves a uniform linear
  upper bound and certifies

  ```text
  n=12,   tau(F_3)=13;
  n=144,  tau(F_3 tensor F_3)=164;
  n=1728, tau(F_3 tensor^3)=2101.
  ```

  These are finite ratio increases, not an unbounded family. The earlier
  incidence lower bound tends to `n` for fixed `p`, and the new upper
  bound rules out superlinear growth. The square also disproves
  `tau(G tensor H)>=tau(G)tau(H)`: `164<13^2`.

`Submission/Product184Verify.py` independently checks the historical finite
graphs and partitions; the new medium certificates are checked separately by
`Submission/SplitTensor184Verify.py`. The historical exact CP-SAT tests are
supplemented by mathematical lower bounds. The 20-cycle certificate for the
144-vertex square and small torus certificates are in
`Submission/Product184Certificates.py`.  No optimizer's failure to find a
partition is interpreted as a lower bound.  The infinite statements below
have proofs independent of finite computations.

## 1. A stronger-than-parity invariant, and its universal ceiling

Let `T` be the odd-degree vertex set, and let `j(G)` be the minimum number of
edges whose odd-degree set is `T` (a minimum `T`-join).  A spanning-forest
parity selection gives `j(G)<=n-c(G)`.  In any partition the singleton edges
form a `T`-join, so their number `s` is at least `j(G)`.

For nonempty `U subset V(G)`, put `u=|U|`,

\[
 v_U=\sum_{x\in U}\deg_G(x),\qquad q_U=|T\setminus U|,
\]

and define the **odd-incidence certificate**

\[
 B_U(G)=j(G)+\max\!\left\{0,\left\lceil
 \frac{v_U-2j(G)+q_U}{2u}\right\rceil\right\}.            \tag{1}
\]

Then `B_U(G)<=tau(G)`.  Indeed, in a partition with `s` singleton edges and
`c` cycles, every vertex of `T\U` has positive odd singleton degree.  Thus
those outside `U` contribute at least `q_U` of the `2s` singleton incidences,
so at most `2s-q_U` incidences lie in `U`.  Each simple cycle contributes at
most `2u` incidences in `U`.  Therefore

\[
 c\ge\max\!\left\{0,\left\lceil
 \frac{v_U-2s+q_U}{2u}\right\rceil\right\}.
\]

The right-hand side plus `s` is nondecreasing for integral `s` because
increasing `s` by one can decrease the ceiling by at most one.  Set
`s=j(G)` to obtain (1).  The associated scalar graph invariant is
`B(G)=max_{nonempty U} B_U(G)`, with `B=0` on the zero-vertex graph; it
also satisfies `B(G)<=tau(G)`.

Despite using both a minimum `T`-join and a weighted vertex constraint, this
entire certificate family cannot be superlinear.  Since `q_U<=|T|<=2j(G)`
and `v_U<=u(n-1)`,

\[
 \max_{\varnothing\ne U\subseteq V} B_U(G)
 \le j(G)+\left\lceil\frac{n-1}{2}\right\rceil
 \le \frac{3n}{2}.                                         \tag{2}
\]

Here `n=0` is trivial.  One can sum these bounds over genuine blocks, since
any simple cycle lies in one block and `tau` is additive over the blocks;
the block-cut forest identity `sum_B(|V(B)|-1)=n-c(G)` yields at most
`2(n-c(G))` in total.  This does **not** permit summing over arbitrary
vertex-overlapping edge-disjoint gadgets.

### Required controls

* If `b=qa` and `a` is even, `tau(K_{a,b})=b/2`: pair consecutive
  perfect matchings in each of `q` copies of `K_{a,a}`.  If `a` is odd,

  \[
  \tau(K_{a,qa})=qa+q(a-1)/2=q(3a-1)/2.                 \tag{3}
  \]
  The `b` vertices on the large side are independent and odd, so `j=b`;
  taking `U` to be the `a`-side makes (1) equal the displayed value.  The
  same matching construction attains it.  For odd `a` and `q=a`, its ratio
  tends to `3/2`.
* For `K_n`, take `U=V`.  Walecki's Hamilton decomposition, with one
  perfect matching if `n` is even, gives

  \[
  \tau(K_n)=\begin{cases}(n-1)/2,&n\text{ odd},\\
                            n-1,&n\text{ even}.\end{cases}
  \]
  Formula (1) is exact: `j=0` or `n/2`, respectively.
* Every 2-regular graph is a vertex-disjoint union of cycles and has `tau`
  equal to the number of components.  In particular, for the Cayley graph
  `Cay(Z_m,{d,-d})` with the order of `d` at least 3, the exact value is
  `gcd(m,d)`.  On each component (1) gives 1, not a quantity growing with
  its length.  Thus neither cycle length nor cycle-space dimension may be
  blindly used as an additive lower certificate.

A valid signed cycle-LP dual is also bounded linearly by the Pyber cover
argument in `LPGapResearch.md`.  The new incidence bound is an integral
one-resource constraint; neither it nor the existing fractional relaxations
bridges the known gap from local constraints to global integral partitions.

## 2. A Cartesian-power no-go theorem

Let `G_1,...,G_k` be finite simple graphs, each with a proper edge-coloring
using at most `D` colors, and put `N=product_i |V(G_i)|`.  Then

\[
 \boxed{\tau(G_1\square\cdots\square G_k)\le \tfrac34 D N.} \tag{4}
\]

For a fixed color, its edges in every factor form a matching.  The Cartesian
product restricted to this color splits into vertex-disjoint hypercubes
`Q_t`: a factor coordinate is either one chosen matching edge or a fixed
unmatched vertex.  The color classes partition the product's edges.  It
therefore suffices to partition every `Q_t` into at most `(3/4)2^t` pieces.

Here is an elementary proof of that bound.  `Q_1` is one edge.  For even
`t>=2` there is a partition containing a Hamilton cycle and
`F(t)=(2^t+8)/12<=2^t/4` cycles.  Start with `Q_2=C_4`.  Recursively take
one Hamilton cycle of the previous even cube, form its Cartesian product
with `C_4`, and partition that torus into two Hamilton cycles; copy every
other old cycle in the four layers.  Thus `F(t)=4F(t-2)-2`.  The two torus
cycles can be checked directly as follows.  In `Z_L x Z_4`, `L` even, color
the horizontal edge starting at `(i,j)` red if `i` is even for `j=0,1,2`,
and if `i` is odd for `j=3`.  Color the vertical edge starting at `(i,j)`
red exactly when `i,j` have the same parity; the remaining edges are blue.
Both colors have degree 2.  The red cycle starting at `(0,0)` returns to
row 0 at `(2,0)` after eight edges, and repeats this pattern until it has
traversed all `4L` vertices.  Translation by one in the first coordinate
exchanges red and blue, so blue is also Hamiltonian.
For odd `t>=3`, use the two partitions of `Q_{t-1}` and make the remaining
coordinate matching singleton edges; the cost is at most
`2^(t-2)+2^(t-1)=(3/4)2^t`.  `Product184Verify.py` implements these cycles
and checks all edges in `Q_1,...,Q_9`.

Consequently, for **any fixed** finite graph `F`,

\[
 \tau(F^{\square k})\le \tfrac34\chi'(F)|V(F)|^k.          \tag{5}
\]

For example, `tau(K_{3,12})=16>15`, but its Cartesian powers have at most
`9*15^k` pieces.  In particular `9*15^35<16^35`; multiplying seed optima is
false at some stage, even though no huge graph needs to be materialized.

More generally, suppose `I(G)>=0`, `I(G)<=tau(G)`, and
`I(G square H)>=I(G)I(H)` for **all** finite simple graphs.  From (5),
`I(F)^k<=3 chi'(F)|V(F)|^k/4`; taking `k`th roots proves

\[
 \boxed{I(F)\le |V(F)|\quad\text{for every }F.}            \tag{6}
\]

Thus no invariant with those properties can certify `tau/n>1` anywhere,
let alone a superlinear family.  This does not assert any universal linear
bound on `tau` itself.

## 3. Lifts do not amplify, and a sharp mixing family

A `t`-lift has vertex set `V(G) x [t]`; each base edge is replaced by a
perfect matching between its endpoint fibers.  The preimage of a base simple
cycle is a disjoint union of at most `t` simple cycles, one for each orbit of
its monodromy permutation.  A singleton edge has `t` singleton lifts.
Lifting an optimal partition gives

\[
 \boxed{\tau(\widetilde G)\le t\,\tau(G),\qquad
 |V(\widetilde G)|=t|V(G)|.}                              \tag{7}
\]

This holds for **every** lift, connected or not; iterating lifts cannot
increase the normalized ratio.

There is a sharp illustrative construction.  For odd `a>=3` and `b=qa`,
partition `K_{a,b}` into `c=q(a-1)/2` cycles and `b` singleton edges as in
(3).  In a cyclic `t`-lift, assign voltage `+1` to one oriented edge of each
chosen cycle and voltage 0 to every other edge.  The designated edges are
distinct.  Every chosen cycle lifts to **one** simple cycle, and the
singleton edges lift to `bt` edges.  The lift is connected, since a base
cycle has monodromy generating `Z_t`.

The `bt` vertices over the large side are independent and odd, and every
cycle has at most `2at` edges.  With `tab` total edges this yields the
matching lower bound.  Thus for this explicitly defined simple connected lift

\[
 \boxed{\tau(\widetilde K_{a,qa})=tqa+q(a-1)/2.}          \tag{8}
\]

For `a=3,q=4,t=3`, the 45-vertex lift has `tau=40`, whereas separately
copying the seed partition would use 48 pieces.  The verifier checks this
and four other sheet counts edge by edge.

## 4. Tensor products: the seed family collapses

The tensor/direct product `G x H` has vertex set `V(G) x V(H)` and an edge
when **both** coordinates are adjacent.  It has no loops or repeated edges
when its factors are simple.

### 4.1 Complete-bipartite tensor powers

For integers `a,b,k>=1`, in `K_{a,b}^{x k}` a vertex has an `A/B` type
word.  It can only be adjacent to the complementary type word, and between
complementary type classes every possible edge is present.  Consequently
the graph is the disjoint union of `2^(k-1)` complete bipartite graphs.  The
elementary Euclidean tiling of `K_{A,B}` into square bicliques gives
`tau(K_{A,B})<=3(A+B)/2`: the sum of their side lengths is
`A+B-gcd(A,B)`, and for each `K_{s,s}` pair consecutive matching offsets,
leaving one matching as singletons if `s` is odd.  Thus, uniformly in all
three parameters,

\[
 \boxed{\tau(K_{a,b}^{x k})\le \tfrac32(a+b)^k.}            \tag{9}
\]

For odd `a>=3`, the seed `K_{a,a^2}` gives more precise information.  In
each component let `A<=B` denote the type-class sizes.  Both are odd,
`A|B`, and by (3) the exact contribution is
`3B/2-B/(2A)`.  Here `A B=a^{3k}`, `A>=a^k`, and
`N=[a(a+1)]^k`.  Since there are `2^(k-1)` components,

\[
 0\le\frac32-\frac{\tau(K_{a,a^2}^{x k})}{N}
 \le \frac34\left(\frac{2\sqrt a}{a+1}\right)^k
       +\frac1{2a^k}.                                      \tag{10}
\]

Thus the ratios tend to `3/2` for each fixed odd `a>=3`, not to infinity.
The exact checks include `tau(K_{3,9}^{x2})=157` and
`tau(K_{3,9}^{x3})=2169`.  Another control has
`K_{3,12}^{x2}=K_{9,144} disjoint-union K_{36,36}`, giving

\[
 \tau(K_{3,12}^{x2})=208+18=226<16^2,\quad N=225.         \tag{11}
\]

### 4.2 Odd Cayley cycles destroy the parity contribution

For all integers `a,q>=1` and `ell>=3`, there is the exact identity

\[
 \boxed{\tau(K_{a,qa}\,x\,C_\ell)=qa\,\gcd(2,\ell).}     \tag{12}
\]

The quotient `K_2 x C_ell` is one even cycle of length `2ell` when `ell` is
odd, and two even cycles of length `ell` when `ell` is even.  In each
component the alternating bags have sizes `a,qa`.  If the quotient cycle
has length `L`, that component has `Lab` edges, with `b=qa`, and each of
its cycles uses at most `La` edges; thus it needs at least `b` pieces.

To attain this bound, split every large bag into `q` blocks of size `a`,
using the same block number around the quotient.  A uniform `a`-blow-up of
any even cycle has `a` Hamilton cycles: for each `r in Z_a`, take matching
offsets `r+1,-r,r,-r,...` around the cycle.  Each individual offset is a
permutation of the `a` choices of `r`, and the total offset is 1, so each
factor is one simple cycle.  These `qa` cycles cover all edges in each
component, including the harmless case `a=1`.  The verifier checks odd and
even cycles of several lengths and bag sizes.

For odd `a>=3`, compare (12) at `ell=3` with (3):
`qa<qa+q(a-1)/2`, even though `tau(C_3)=1`.  More generally, if a
nonnegative invariant `I` is a lower bound for `tau`, is supermultiplicative
under tensor product, and is normalized by `I(C_3)=1`, then (12) forces

\[
 I(K_{a,qa})\le qa.                                       \tag{13}
\]

It cannot reproduce the extra cycles in the near-`3/2` seed.  In
particular, `B` from (1), which is exact on both the seed and the triangle,
is not tensor-supermultiplicative.  Equation (12) is a statement about the **true**
optimum, not a gadget-sum inference.

### 4.3 Two 2-regular Cayley factors

For all `s,t>=3`,

\[
 \boxed{\tau(C_s x C_t)=2\gcd(2,s,t).}                    \tag{14}
\]

This graph is the Cayley graph of `Z_s x Z_t` with generating set
`{+/- (1,1), +/- (1,-1)}`.  The subgroup generated by these directions has
index `gcd(2,s,t)`: in the quotient the two coordinate generators are
opposites and have order dividing both `s,t` and 2.  Each connected
component is a 4-regular simple Cayley graph of a finite abelian group.
The theorem of Bermond--Favaron--Mahéo gives two Hamilton cycles per
component; the edge count forces at least two pieces per component.

The natural separate decomposition into the two 2-regular direction graphs
has `2 gcd(s,t)` cycles.  For `s=t` odd this is `2s`, although (14) gives
just 2.  This is an explicit, unbounded mixed-cycle collapse; summing
individual generator contributions is an upper bound, not a lower bound.
The cited theorem is explicitly stated in
`/corpus/src/1801.07638/1801.07638.tex:165-169`.  The verifier separately
checks `C_3 x C_3` and `C_4 x C_4` without assuming the theorem.  CP-SAT
also constructs two Hamilton cycles for `C_5 x C_5`, where separating the
directions would instead give ten cycles, and checks mixed odd/even cases.

### 4.4 Prime Cayley tensor powers

There is a broader independent obstruction.  Let `p` be an odd prime and
let `F=Cay(F_p,S)` be any nonempty simple undirected graph with
`S=-S subset F_p^*`, `d=|S|`.  For `k>=1`, put `m=d^k/2` and
`r=m mod k`.  Then

\[
 \boxed{m\le \tau(F^{x k})\le m-r+r p^{k-r}\le (5/6)p^k.}\tag{15}
\]

In particular, if `k|m`, the graph has exactly `m` Hamilton cycles.  This
always applies for `k` a power of 2.  For each fixed `p`, in fact
`tau(F^{x k})=o(p^k)` as `k->infinity`.

**Proof.** The generator set of the tensor power on `F_p^k` is `S^k`;
choose one representative of each global antipodal pair.  There are `m`.
If a rank-`h` subspace contains `X` representatives, some `h` coordinate
projections are injective on it.  Their coordinates lie in `S`, so
`|X|<=d^h/2`.  For `h>=1`, since `d^h/h` is nondecreasing,
`|X| <= (m/k)h`.  For `h=0`, the same inequality holds because no
representative is zero.

For capacities `c_i<=k` summing to `m`, the sum of ranks of the truncated
linear matroids is `sum_i min(c_i,h)>=(m/k)h`.  The matroid-union theorem
therefore partitions all generators into independent sets of exactly
these capacities.  A set of `h` independent generators gives `p^(k-h)`
disjoint copies of `C_p square ... square C_p`, each with `h` Hamilton
cycles.  The Hamilton decomposition of a product of cycles is the standard
Aubert--Schneider/Alspach--Godsil theorem, explicitly stated in
`/corpus/src/1905.10114/1905.10114.tex:103-109` and
`/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64`.
Using capacities `k,...,k,r` proves the upper bound in (15), while
`|E|/p^k=m` proves the lower bound.  Since `r/p^r<=1/p` for `r>=1` and
`d<=p-1`, the normalized upper bound is at most
`(1/2)(d/p)^k+1/p<=5/6`.

For the `o(p^k)` assertion choose `ell=ceil(m/k)` nearly equal capacities.
For `d>=2`, `m>=2^(k-1)`, which implies all these capacities are `k` or
`k-1` (check `k<=5`; for `k>=6`, `2^(k-1)>=k(k-1)`).  The resulting cost
is at most `p m=(p/2)d^k=o(p^k)` for fixed `p`.  If `k|m`, every group is
a basis and gives `k` Hamilton cycles, proving equality. ∎

This includes `C_p` and `K_p`, and works even though these tensor powers
have vanishing global density.  For example the verifier gives eight
edge-checked Hamilton cycles for `K_3^{x4}` on 81 vertices.  The statement
is for prime-order circulants; it is **not** a Hamilton-decomposition claim
for arbitrary abelian Cayley graphs.

## 5. Lexicographic substitution: two further no-go results

The lexicographic product `F compose H` has vertices `(v,x)`, an edge
between distinct first-coordinate fibers exactly when the first coordinates
are adjacent in `F`, and a copy of `H` inside each fiber.  We explicitly use
the following known **minimum-degree** result, not the open unrestricted
conjecture: for each fixed `epsilon>0` there is a constant `C_epsilon` such
that every simple `n`-vertex graph with `delta>=epsilon n` has a partition
into at most `C_epsilon n` cycles and edges.  It follows, for example, from
Girão--Granet--Kühn--Osthus, *Path and cycle decompositions of dense graphs*,
JLMS 104 (2021), theorem at
`/corpus/src/1911.05501/Introduction.tex:117-124`; finitely many orders below
the theorem's threshold are handled by all-singleton partitions.

### Fixed-seed powers

For any fixed finite `F`, **including isolated vertices**,

\[
 \tau(F^{\circ k})\le C_F |V(F)|^k.                       \tag{16}
\]

Indeed, expose the first coordinate.  If it lies in a nontrivial connected
component `C` of `F`, the corresponding `C compose F^{circ(k-1)}` has
minimum degree at least `|V(F)|^(k-1)`, at least `1/|V(F)|` of its order.
If it is an isolated vertex, expose the next coordinate instead.  These
subgraphs and the final isolated vertices are vertex-disjoint, so their
orders sum to at most `|V(F)|^k`.  The fixed-density theorem gives (16).
For an edgeless `F`, the power is edgeless.

Exactly the root argument in (6) now shows: any nonnegative lower invariant
supermultiplicative for **all** lexicographic products is at most `|V|` on
every graph.  The constant in (16) may depend on the fixed seed; no uniform
result for arbitrary varying first factors is claimed by this argument.

### A uniform result for the `3/2` seeds, even with arbitrary inside graphs

Suppose `F` has parts `A,B`, with `1<=|A|=a<=b=|B|`, all `A--B` edges
present, `B` independent, and arbitrary edges inside `A`.  For **any**
`t`-vertex graph `H`, including the empty graph,

\[
 \boxed{\tau(F\circ H)\le 2C_{1/3}(a+b)t.}                 \tag{17}
\]

This applies to every `K_{a,b}` and every `K_a join Kbar_b` with
`b>=a>=1`, uniformly in `a,b,t` and in `H`; so it also rules out their
lexicographic powers.

To prove (17), the case `t=0` is trivial.  Otherwise, group the `b` fibers
over `B` into `q=ceil(b/a)` groups of `r_j` fibers, where
`ceil(a/2)<=r_j<=a`.  For each
`j`, use all `a` fibers over `A`, all `r_j` fibers of group `j`, and **all**
cross edges between them.  Assign the internal edges in these `B` fibers to
this subgraph; assign all internal edges of the `A` fibers and all edges
between distinct `A` fibers only to subgraph 1.  These edge sets partition
`F compose H`.  Each has minimum degree at least `r_j t` and order
`(a+r_j)t`, hence minimum degree at least one third of its order.  The sum
of their orders is

\[
 (qa+b)t\le(a+2b)t\le2(a+b)t.
\]

Apply the stated minimum-degree theorem separately.  Here a dense theorem is
applied only to balanced subgraphs whose edge sets genuinely partition the
graph; no local optimum is summed as a lower bound.

## 6. The former split-graph tensor candidate

Let `p>=3` be odd and `k>=1`, let `A` have `p` vertices and `B` have
`p^2` vertices, and put

\[
 F_p=K_p\,\vee\,\overline K_{p^2},\qquad
 G_{p,k}=F_p^{x k},\qquad g=p(p+1),\quad N=g^k.             \tag{18}
\]

The seed has all degrees odd: an `A` vertex has degree `g-1`, and a `B`
vertex has degree `p`.  Formula (1) with `U=A` and `j=p^2`, together with
the separate upper partition of `K_{p,p^2}` and `K_p`, gives the **exact**
seed value

\[
 \boxed{\tau(F_p)=\frac{3p^2-1}{2}},\qquad
 \frac{\tau(F_p)}{|V(F_p)|}\longrightarrow\frac32.       \tag{19}
\]

The graph `G_{p,k}` is simple, has `N=g^k` vertices,

\[
 |E(G_{p,k})|=\tfrac12[g(2p-1)]^k,\quad
 \delta=p^k,\quad\Delta=(g-1)^k,                          \tag{20}
\]

and every degree is odd.  It is connected, even of diameter at most 2:
any two vertices of `F_p` have a common neighbor in `A`, and one may choose
such a neighbor independently in every coordinate.  Its average degree is
`(2p-1)^k`, while `delta/N=(p+1)^(-k)`.

### Exact independent-set and T-join structure

For `S subset [k]`, let `V_S` be the type class with a `B` coordinate
exactly in `S`; `|V_S|=p^(k+|S|)`.  Two complementary type classes are
joined by a complete bipartite graph.  Let `I` contain every `V_S` with
`|S|>k/2`, and, if `k` is even, the middle classes with `1 in S`.  All
chosen masks intersect, hence `I` is independent.  Write

\[
 \alpha_k=|I|=\sum_{j>k/2}\binom{k}{j}p^{k+j}
 +\frac{\mathbf1_{2\mid k}}2\binom{k}{k/2}p^{3k/2}.       \tag{21}
\]

In each complementary pair the larger class lies in `I`; at equality use
the stated tie rule.  Complete bipartite matchings saturate `V\I`, so no
independent set can be larger than `I`.  Moreover the larger/smaller class
size ratio is a power of odd `p`.  Assign each larger-class vertex to one
smaller-class neighbor, distributing them equally: every degree is odd and
the total number of selected edges is `|I|`.  Conversely every vertex of
`I` needs a distinct singleton edge.  Thus

\[
 \boxed{\alpha(G_{p,k})=j(G_{p,k})=\alpha_k.}             \tag{22}
\]

This is not a sum of local `tau` values: it is an explicit global `T`-join
and an independent-set lower bound.

Let `P=A^k`, `u=p^k`.  A refinement gives an optimal `T`-join in which every
vertex outside `P` has singleton degree 1 and every vertex in `P` has the
same odd singleton degree

\[
 d_S(P)=\frac{2\alpha_k-N+u}{u}.                           \tag{23}
\]

For completeness, map each vertex of a majority class to a neighbor in `P`
by sending an `A` coordinate `x` to `x+1 mod p` and a `B` coordinate
`(x,y)` to `x`.  Every `P` vertex has `p^|S|` preimages in `V_S`.  For each
non-full majority mask, select `p^(k-|S|)` preimages over each `P` vertex
and match them bijectively to the complementary type class; connect the
remaining preimages to their chosen `P` vertex.  For the full mask connect
all vertices directly to their chosen `P` vertex.  Complementary classes
are complete to each other, each non-full contribution to a `P` degree is
even, and the full mask contributes the odd number `p^k`.  Counting
incidences gives (23).  The verifier builds this `T`-join for `p=3,k<=4`.

### A proven finite ratio increase, but no superlinear bound

For `U=P`, (1) and (22) give

\[
 \boxed{\tau(G_{p,k})\ge L_{p,k}:=\alpha_k+
 \left\lceil\frac{u(g-1)^k-2\alpha_k+N-u}{2u}\right\rceil.}
                                                                  \tag{24}
\]

The numerator is in fact nonnegative and divisible by `2u`, as follows
also from the explicit `T`-join (23).  The finite exact and certified values
are

| graph | vertices | `j` | rigorous lower | verified upper |
|:---|---:|---:|---:|---:|
| `F_3` | 12 | 9 | 13 | 13 |
| `F_3 x F_3` | 144 | 108 | 164 | **164** |
| `F_3^{x3}` | 1,728 | 1,458 | 2,101 | **2,101** |
| `F_3^{x4}` | 20,736 | 17,496 | 24,728 | 27,096 |

For the square, the upper certificate has 108 singletons and 56 cycles.
There are 36 cycles in the `K_{9,81}` layer and 20 **mixed** residual
cycles, each visiting all nine vertices of `P`.  The residual cycles and
its prescribed 27-edge matching are listed in
`Product184Certificates.py`; the verifier checks that all 1,800 original
edges occur exactly once and every listed cycle is simple.  This proves
`tau=164`, not merely a solver status.  In particular

\[
 \frac{13}{12}<\frac{164}{144}<\frac{2101}{1728}.          \tag{25}
\]

Thus even the **actual** normalized optimum increases at the first two
steps.  However, the actual square `164<169=13^2` disproves the seductive
multiplicativity extrapolation.  Even the proven lower-bound ratios are not
monotone: `24728/20736 < 2101/1728`; this comparison says nothing about the
unknown actual optimum at the fourth power.

For the earlier cube's 2,551-piece upper bound, write the edge set of `F_3` as
`E(K_{3,9}) disjoint-union E(C_3)` and expand the tensor product into eight
edge-disjoint layers.  The all-bipartite layer costs exactly 2,169 pieces.
The three one-triangle layers cost 324 in total, the three two-triangle
layers 54, and the all-triangle layer 4.  These are explicit **upper**
partitions, not lower bounds.  The last layer uses the four checked
Hamilton cycles of `C_3^{x3}`.  Every one of the 108,000 cube edges is
checked in the accompanying script.

For fixed `p`, the lower certificate (24) cannot yield a disproof.  In each
complementary pair, the two class sizes multiply to `p^{3k}`; there are
`2^(k-1)` pairs.  Consequently

\[
 0\le1-\frac{\alpha_k}{N}\le
 \frac12\left(\frac{2\sqrt p}{p+1}\right)^k.              \tag{26}
\]

The second term of (24), divided by `N`, is at most
`(1/2)((g-1)/g)^k` plus a vanishing rounding term, because
`alpha_k>=N/2`.  Therefore

\[
             \boxed{L_{p,k}/N\longrightarrow1
                    \quad(k\to\infty,\ p\text{ fixed}).}  \tag{27}
\]

The lower-bound asymptotic alone says nothing comparable about the **actual**
`tau(G_{p,k})`. The new note supplies a uniform `O(N)` upper construction.
An exact partition into the number of cycles forced at `P` would make (24)
sharp; this is now certified for the seed, the `F_3` square and cube, and
the `F_5` and `F_7` squares, but is not claimed for all `p,k`.

### Why the earlier cited barriers alone did not eliminate the candidate

For fixed `p` and increasing `k`, the minimum-degree theorem cannot be
applied directly to the entire graph, and the graph is not Cayley: its
`k+1` degree classes are distinct.  Every free automorphism group action
has orbit size `m` dividing `|P|=p^k`, because `P` is precisely the invariant
maximum-degree class.  Thus the number of orbits is at least `(p+1)^k`, and
no nontrivial elementary-abelian 2-group action is free.  If `Q` is the
simple support graph on these orbits, then

\[
 (2p-1)^k\le(m-1)+m\,\overline d(Q),\qquad
 \overline d(Q)\ge\left(\frac{2p-1}{p}\right)^k-1.         \tag{28}
\]

So the prior bounded-orbit and sparse-cyclic-quotient hypotheses do not
apply to **any** free action.  This does not preclude a different symmetry or
global-exchange proof.

Nor does a uniform hereditary-sparsity criterion apply: for even `k`,
complementary middle type classes induce `K_{M,M}` with
`M=p^{3k/2}->infinity`.  The general Conlon--Fox--Sudakov partition bound
`O(N log log d)` for average degree `d` (see
`/corpus/src/1310.0632/1310.0632.tex:25-30`) gives `O_p(N log k)` here.
These particular earlier barriers do not themselves yield a linear bound.
The separate twin-class construction in `SplitTensor184Research.md` now
controls the mixed cycles linearly; exact values and fixed-`p` limiting
behavior remain open in general.

## 7. Reproducibility and dependencies

From `/workspace/leanproject`, run

```text
python3 Submission/Product184Verify.py
# or omit the optional OR-Tools tests:
python3 Submission/Product184Verify.py --no-solver
```

The script checks exact edge sets, not just piece counts.  Besides the square
and cube certificates, it checks complete graphs through `K_17`, divisible
and nondivisible complete-bipartite products, odd and even cycle factors,
cyclic lifts, the prime-Cayley tensor example, Cartesian matching cubes,
seeds `F_p` for `p=3,5,7,9,11`, and optimal `T`-joins of the candidate
through `k=4`.  CP-SAT independently optimizes small partitions of `K_{3,4}`,
`K_5`, several cycle products, `K_3 join Kbar_3`, and
`(K_2 join Kbar_2)^{x2}`.  The last has exact `tau=6`: four odd vertices
force two singletons, and five total pieces would force three Hamilton cycles,
impossible at its degree-4 vertices.  Its diamond seed has `tau=2` (a 4-cycle
plus its diagonal), so this small square has `6>2^2`; the separate examples
(11) and (25), not this one, refute tensor supermultiplicativity.  The
verification code rechecks every solver-returned piece and uses these
mathematical lower bounds; infeasible or unknown optimization runs are never
treated as proof.

External inputs include the proved minimum-degree theorem, the 4-regular
abelian Cayley Hamilton theorem, the matroid-union theorem, and the Hamilton
decomposition of products of cycles, as cited above.  The controls and
background also invoke Walecki's complete-graph decomposition, Pyber's
cycle/edge cover theorem (only for comparison with the LP relaxation), and
the Conlon--Fox--Sudakov general partition bound just cited.  No assertion
is made that a general abelian Cayley Hamilton-decomposition conjecture or
Erdős 184 is known.  `Spec.lean` is not edited.
