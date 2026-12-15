# Complete three-cuts and global detachment rounding

## Conclusions and scope

This note gives an exact signed comparison for a dense **three-cut**, then
an unrestricted rounding mechanism for a bounded number of whole-block
patterns. It proves a new concrete positive family, not the universal
small-`c` statement. All graphs are finite and simple; all output cycles
are actual **simple** cycles, and all reciprocal degrees are those in the
original host graph `G`. No literature-priority claim is made.
`Submission/Spec.lean` was not altered. Exact finite tests are in
`HeavyResolution184ResearchTripartiteVerify.py`.

1. Every complete tripartite graph `K_{a,b,c}` has `p_1<=2n` for
   `n=a+b+c`. It even has an exact fractional partition into cycles of
   mass greater than `1-2/(b+c)` when `a>=b>=c>=1`; in particular,
   `p_theta=0` whenever `b+c>=2/(1-theta)` and `0<theta<1`. This uses
   original degrees in the exact tripartite graph and holds without
   evenness. More generally, if every block of `G` is complete split,
   complete bipartite, complete tripartite, or a bridge, then for every
   fixed `0<theta<1` its original-degree fractional deficit is at most
   `8r(G)/(1-theta)`. The threshold range is sharp for this block class.
2. Suppose `V(G)=A disjoint-union B disjoint-union C`, every edge between
   different parts is present, and, after relabeling,
   \[
     a=|A|\ge b=|B|\ge c=|C|\ge1,\qquad a\le b+c.
   \]
   The complete tripartite cross-edge graph has an **exact fractional
   partition** into simple cycles of original mass at least `1/2`, even if
   arbitrary further edges are present inside the parts. Hence
   \[
     p_{1/2}(G)\le |E(G[A])|+|E(G[B])|+|E(G[C])|.             \tag{A}
   \]
   For every feasible signed dual, the sum of its entries on the entire
   three-cut is nonpositive, without using `y_e<=1` or any lower bound on
   negative entries. In particular **every complete tripartite graph** has
   `p_{1/2}=0`; the unbalanced case uses the arbitrary-core join theorem in
   `HeavyResolution184ResearchJoin.md`.
3. A general detachment lemma rounds a fractional packing represented by
   `K` whole-block templates to an integral packing with additive loss at
   most `K n`. It does so by a simultaneous global refactorization; it does
   not select cycles from a prescribed fractional support. The hypothesis
   that a suitable bounded-template representation exists is essential and
   is **not proved for arbitrary graphs or arbitrary fractional packings**.
4. For all `a>=c>=1`, the exact tripartite host has the stronger fractional
   conclusion `p_1(K_{a,a,c})=0`. An explicit, unrestricted cyclic switch
   gives the following **integral** results:
   \[
     p^{\rm int}_1(K_{a,a,c})=0 \quad\text{if }a+c\text{ is even},\qquad
     p^{\rm int}_1(K_{a,a,c})=a \quad\text{if }a+c\text{ is odd and }c\ge2.
                                                                    \tag{B}
   \]
   When `c=1` and `a` is even, it instead gives
   `a+1<=p^{int}_1(K_{a,a,1})<=3a/2`. The evenness condition in (B) is
   exactly the evenness of the original graph. The full even-graph partition
   has `a` cycles, all of length `a+2c` and mass `1+c/(2a)`. These are
   actual edge-disjoint cycles, not a fixed-support selection.
5. The detachment lemma gives a different result robust to arbitrary added
   inside edges. If the host has parts of sizes `a,a,c` with all cross edges
   present and `a,c` even, then
   \[
      p^{\rm int}_{1/2}(G)\le |E_{\rm inside}|+4n,               \tag{C}
   \]
   with the `4n` term absent when `4|a,c`. Here `n=2a+c`. The stronger
   1-heavy assertions in item 4 use the original degrees of the **exact**
   tripartite host, not those of a host with arbitrary inside edges.

None of these results proves `p_c(G)=O(n)` for all even `G` at any fixed
small positive `c`, and none is a small-`c` counterexample. The known
unrestricted quadratic deficit for every `c>=1` and the exact `c=1`
formula are in `HeavyResolution184Research.md`.

## 1. Exact fractional comparison across three complete cuts

### Theorem 1.1

Let `G` and `A,B,C` be as in item 2 above. The cross-edge graph `F` has an
exact fractional partition into cycles of length at least `(n-1)/2`, where
`n=a+b+c`. Consequently every support cycle has original mass at least
`|C|/(n-1)>=1/2`, regardless of the inside edges of `G`.

**Proof.** If `b=1`, then `(a,b,c)` is either `(1,1,1)` or `(2,1,1)`.
For `(1,1,1)` use the triangle. For `(2,1,1)`, use the two triangles
through the two `A` vertices and the one alternating four-cycle, each
with coefficient `1/2`. Every cross edge has load 1, and all these cycles
have length at least `(n-1)/2`.

Assume `b>=2`, and put
\[
 t=\max\{2,\lceil(n-1)/4\rceil\},\quad
 r=\min\{c,t\},\quad s=t-r.                                    \tag{1}
\]
Since `a<=b+c` and `c<=b`, we have `n<=4b`; hence
`2<=t<=b<=a`, and `1<=r<=c`. Construct and average the following two
simple cycle patterns under independent uniform permutations within each
part.

* **A-pattern:** choose `t` vertices of `A`, `r` of `C`, and `s` of `B`;
  alternate the `A` vertices with the `r+s=t` other vertices. Such a cycle
  has `2r` edges of type `AC`, `2s` of type `AB`, and no `BC` edge.
  Give its orbit total coefficient `ac/(2r)`. Every `AC` edge then has
  load 1, while every `AB` edge has load `cs/(rb)`.
* **B-pattern:** exchange `A` and `B`. Give its orbit total coefficient
  `bc/(2r)`. Every `BC` edge has load 1, while every `AB` edge has load
  `cs/(ra)`.

All orbit cycles have length `2t`. Their combined common `AB` load is
\[
 \beta=\frac{cs(a+b)}{rab}.                                    \tag{2}
\]
We claim `beta<=1`. If `c>=t`, then `r=t,s=0`. If `c<t`, then `r=c`,
and it is enough to prove `(a+b)s<=ab`. When `t=2`, `s<=1`, so this is
immediate from `a,b>=2`. When `t>2`,
\[
 4s=4(t-c)\le a+b-3c+2,
\]
and therefore
\[
 \begin{aligned}
 4\bigl(ab-(a+b)s\bigr)
 &\ge (3c-2)(a+b)-(a-b)^2\\
 &\ge \left(\frac{5c}{2}-2\right)(a+b)>0.                      \tag{3}
 \end{aligned}
\]
Here `a-b<=c`, `a+b>=2c`, and `c>=1`. Thus the claim holds.

Fill the `AB` residual `1-beta` by averaging alternating cycles on `t`
vertices of each of `A,B`, with total coefficient `(1-beta)ab/(2t)`.
Each such cycle is simple and has length `2t`. Each cross edge now has
load exactly 1, and every used cycle has length at least `(n-1)/2`. ∎

The averaging is over **actual** cycles; no coarse generator sum is used
as a lower-bound certificate. Summing the heavy-cycle inequalities against
this exact partition gives
\[
 \boxed{\sum_{e\in E(F)}y_e\le0}                                \tag{4}
\]
for any signed `y` obeying the heavy-cycle inequalities. In particular,
negative entries may be arbitrarily weak. Since the inside edges satisfy
`y_e<=1`, (4) also gives (A) by the actual signed dual.

### Corollary 1.2: all complete tripartite graphs

Let `a>=b>=c>=1`. If `a<=b+c`, Theorem 1.1 applies with no inside edges.
Otherwise `K_{a,b,c}=I_a join K_{b,c}`, and `a>=b+c-1`; the balanced
arbitrary-core join theorem in `HeavyResolution184ResearchJoin.md` gives
an exact `1/2`-heavy partition. Thus
\[
 \boxed{p_{1/2}(K_{a,b,c})=0\quad\text{for all positive }a,b,c.} \tag{5}
\]
No graph-evenness hypothesis is needed. This statement is fractional;
it does not follow from the fact that each edge is individually supported.

The same three-cut comparison can be used on edge-disjoint overlapping
cells. If a balanced cell has `N` vertices and the maximum **original host**
degree on those vertices is `D`, its support cycles have mass at least
`(N-1)/(2D)`. Thus any collection of such edge-disjoint cells meeting this
bound at threshold `c` is fractionally covered simultaneously; arbitrary
vertex overlap is allowed, and only exceptional edges remain. This is a
sufficient original-degree hypothesis, not a guarantee for arbitrary
cells.

### 1.3. Almost-1 comparison for every complete tripartite graph

We now use the actual degrees of the **exact** tripartite graph; this
stronger result is not claimed for a host with additional inside edges.
Let `a>=b>=c>=1`, write `n=a+b+c`, and distinguish the small part size
`c` from a weight threshold `theta`.

**Theorem 1.3.** `K_{a,b,c}` has an exact fractional partition into simple
cycles of original mass strictly greater than `1-2/(b+c)`. Consequently
\[
 p_\theta(K_{a,b,c})=0\quad\text{if}\quad
 0<\theta<1,\quad b+c\ge\frac2{1-\theta}.                     \tag{5a}
\]
Moreover, irrespective of the part sizes,
\[
 \boxed{\quad p_1(K_{a,b,c})\le2n.\quad}                      \tag{5b}
\]
No evenness is needed. The upper bound at 1 does not claim zero residual:
for every `a>=4`, `p_1(K_{a,1,1})=1`. Its sole `BC` edge lies only on
triangles of mass `1/2+2/(a+1)<1`, while the bipartite cross edges have
an exact 1-heavy partition by the construction below. For odd `a` this
example is even.

**Proof.** Put
\[
 X=\frac{a(b+c)}{a+b},\qquad
 Y=\frac{b(a+c)}{a+b},\qquad T=\frac{a+b}{2}.                 \tag{5c}
\]
For a common uniform `U in [0,1]`, round each of `X,Y` upward with
probability equal to its fractional part, using the *same* threshold `U`.
Call the resulting integers `x,y`. This rounding has expectations
`E x=X`, `E y=Y`. It is monotone and commutes with adding an integer.
Since
\[
 X\ge Y\ge1,\quad X\ge c,\quad X-Y=\frac{c(a-b)}{a+b}<c,
 \quad X\le a,\quad Y\le b,
\]
every rounded pair obeys
\[
 a\ge x\ge y\ge1,\qquad x\ge c,\qquad x\le y+c.             \tag{5d}
\]
For such a pair make a cycle with `x` vertices of `A`, `y` of `B`, and
**all** `c` vertices of `C`. A direct construction uses `x` cyclic slots
after the `A` vertices. Put one `B` and one `C` in each of
`h=y+c-x` slots, a single `B` in `y-h` slots, and a single `C` in
`c-h` slots. Conditions (5d) give `0<=h<=min(y,c)`; hence all adjacent
vertices have different parts and the cycle is simple, including the
three-vertex case. Its edge counts are necessarily
\[
 e_{AB}=x+y-c,\quad e_{AC}=x+c-y,\quad e_{BC}=y+c-x.          \tag{5e}
\]
Average each such cycle over within-part permutations and average over
`U`. The resulting actual cycle distribution has expected edge counts
\[
 E(e_{AB})=\frac{2ab}{a+b},\quad
 E(e_{AC})=\frac{2ac}{a+b},\quad
 E(e_{BC})=\frac{2bc}{a+b}.                                  \tag{5f}
\]
Giving it total coefficient `T` makes the load exactly 1 on each of the
three edge types.

Each rounded count exceeds its real counterpart minus 1, so every cycle
has original mass
\[
 \begin{aligned}
 W(C)&=\frac{x}{b+c}+\frac{y}{a+c}+\frac{c}{a+b}\\
 &>1+\frac{c}{a+b}-\frac1{b+c}-\frac1{a+c}
 \ge1+\frac{c}{a+b}-\frac2{b+c}.
                                                                    \tag{5g}
 \end{aligned}
\]
This proves the exact near-1 partition and (5a). It is 1-heavy in particular
when `c(b+c)>=2(a+b)`.

If `c(b+c)<2(a+b)`, then `bc<2(a+b)`. Cover instead every edge between
`A` and `B union C` by the uniform orbit of alternating cycles in the
complete bipartite graph `K_{a,b+c}`, using
`t=min(a,b+c)` vertices on each side. If `a>=2`, then `t>=2` and these
are actual simple cycles. When `a>=b+c`, the `A` vertices alone have mass
1. Otherwise `t=a`, and every cycle has original mass at least
\[
 \frac a{b+c}+\frac a{a+b}\ge\frac12+\frac12=1,              \tag{5h}
\]
since `b+c<=2a` and `b<=a`. Averaging on the bipartite cross graph is
legitimate even though `B` and `C` may have different original degrees:
all resulting cycles remain in the original graph and satisfy (5h). The
uncovered edges are precisely the `bc<2(a+b)` edges of `BC`. The sole
case `a=1` is the triangle, which has zero deficit. This proves (5b). ∎

When `a>=2`, summing the bipartite-cycle inequalities shows the full
signed-dual comparison `sum_{e in AB union AC}y_e<=0`; the negative entries
need not have any fixed magnitude. This comparison is **not** asserted for
`K_{1,1,1}`, where that two-cut is a tree. Under the numerical condition in
the proof, the stronger comparison `sum_{e in E}y_e<=0` holds at threshold 1.

### 1.4. Transfer through split and multipartite block cuts

Let every nonbridge block of `G` be a complete split graph, a complete
bipartite graph, or a complete tripartite graph. For every fixed
`0<theta<1`, original degrees in `G` satisfy
\[
 \boxed{\quad p_\theta(G)\le\frac{8r(G)}{1-\theta}.\quad}     \tag{5i}
\]
There is no evenness assumption. The class contains the even clique with
one private triangle per vertex, whose `p_1` is quadratic, so the threshold
range is sharp for this class.

**Proof.** For a nonbridge block `B`, put `k=delta(B)`. The constructions
above and in `HeavyResolution184ResearchJoin.md`, §5, give an exact local
fractional partition into cycles with local mass greater than or equal to
`1-2/k`, and with `|C|<=2d_B(v)` for every `v in C`. For tripartite
blocks this length bound follows because any cycle uses at most `b+c=k`
vertices in the largest part and at most `b+c` outside it. For split
blocks it is (16) in the join note. For complete bipartite blocks use
alternating cycles spanning the smaller side; their mass is greater than 1
and their length is twice the minimum degree.

Let `eta=(1-theta)/2`. For `k>=2/eta`, the local cycles have mass at
least `theta+eta`. Discard only those whose original-host mass is below
`theta`. The block charge (21)--(23) in the join note, which explicitly uses
original degrees and the length bound, gives total discarded edge mass at
most `2r(G)/eta` over all such blocks. For `k<2/eta`, simply discard the
whole block. In each of the three block types,
`|E(B)|<=k(|V(B)|-1)`: for tripartite blocks this is
`a(b+c)+bc<=(b+c)(a+b+c-1)`, and the other two are immediate. Bridges
also cost at most `2(|V(B)|-1)/eta`. Since
`sum_B(|V(B)|-1)=r(G)`, the small blocks and bridges cost at most
`2r(G)/eta`. Summing yields (5i). ∎

## 2. A bounded-pattern global detachment rounding lemma

The proof uses the following **external input** of Bahmanian and Rodger,
*Multiply Balanced Edge Colorings of Multigraphs*, Theorem 2, stated in
`/corpus/src/1710.03836/Multiply_Balanced_Edge_Colorings_of_Multigraphs.tex`,
lines 75--89. In a finite edge-colored multigraph `H`, each vertex `i` can
be detached into `s_i` vertices so that every total multiplicity between
clones is floor or ceiling of `m_H(ij)/(s_i s_j)`, every color degree at a
clone is floor or ceiling of `d_{H(j)}(i)/s_i`, and a color remains
connected on its edge support when all these degree ratios are even
integers and its original edge support is connected. We use only the
loopless special case. In particular, when total multiplicity is exactly
`s_i s_j` or zero, the detached uncolored graph has exactly one edge or no
edge between each corresponding pair of clones.

### Lemma 2.1

Let an edge subgraph `F` of a simple host `G` be a blow-up of a simple
graph on nonempty, disjoint vertex blocks `U_1,...,U_k`: within blocks
`F` has no edges, and between two blocks it has either all or no possible
edges. Put `s_i=|U_i|`. Its amalgamated loopless multigraph `H` has
multiplicity `s_i s_j` on every allowed block pair and zero otherwise.

Suppose `P_1,...,P_K` are loopless multigraphs on the block indices with:

* `m_{P_j}(uv)<=m_H(uv)` for every pair;
* nonisolated `P_j` connected, and `d_{P_j}(i)` equal to `0` or `2s_i`;
* for the active block set `I_j`, the **original host** harmonic mass
  `sum_{i in I_j} sum_{v in U_i} 1/d_G(v)` is at least `c`.

For nonnegative coefficients `alpha_j`, assume
\[
 \sum_j\alpha_j m_{P_j}(uv)\le m_H(uv)\quad\text{for every pair},
 \qquad
 R=\sum_{uv}\left(m_H(uv)-\sum_j\alpha_jm_{P_j}(uv)\right).     \tag{6}
\]
Then the templates give a genuine fractional original-`c`-heavy packing
with residual `|E(G)\setminus E(F)|+R`, and an unrestricted integral
packing with
\[
 \boxed{p_c^{\rm int}(G)\le |E(G)\setminus E(F)|+R+
       \sum_{j=1}^K\{\alpha_j\}\,|E(P_j)|
       \le |E(G)\setminus E(F)|+R+Kn.}                         \tag{7}
\]
Here `{x}=x-floor(x)` and `n=|V(G)|`. In particular, if these templates
realize a fractional optimum, this is an `O(Kn)` additive rounding of that
optimum, with no restriction to its original cycle support.

**Proof.** For a single `P_j`, color its edges in `H` with a distinguished
color and color the remaining edges arbitrarily. The componentwise
capacity assumption allows this. Apply the detachment theorem. Every clone
of an active block has color degree 2, every clone of an inactive block
has color degree 0, and the distinguished color is connected on its edge
support. The detached uncolored graph is the simple blow-up `F`, so the
color is one actual simple cycle spanning **all** vertices of the active
blocks. Its original mass is the stated block sum.

Average this cycle over independent permutations within the blocks. Since
`F` is complete or empty on every block pair, every resulting cycle exists
in `F`; since it spans the same whole active blocks, its original mass is
unchanged even if original degrees vary inside a block. Every edge between
`U_u,U_v` has inclusion probability `m_{P_j}(uv)/(s_u s_v)`. Weighting
these orbits by `alpha_j` proves the fractional packing and its residual
`R` on `F`.

For the integral packing, allocate `floor(alpha_j)` **separate colors**
in `H`, each inducing a copy of `P_j`; put every unallocated edge in one
residual color. The pairwise capacities in (6) ensure this is possible.
Apply the detachment theorem **once to all colors together**. It returns
the same simple uncolored blow-up `F`; every selected color has degree 0
or 2 at each actual vertex and is connected on its edge support, hence is
one simple original-`c`-heavy cycle. Colors are edge-disjoint. The residual
has exactly the number of edges in (7). Finally,
`|E(P_j)|=sum_{i in I_j}s_i<=n`, because the degree of each active block is
`2s_i`. This proves the lemma. ∎

This is an **aggregate-template** hypothesis, not a theorem that every
fractional heavy-cycle solution has `K=O(1)` such templates. The detachment
may choose new cycles globally, so (7) is not a support-only selection
claim. If templates are used in many overlapping cells, their additive
losses sum; one must separately control that sum.

## 3. A symmetric three-cut refactorization

First take `a=2q`, `c=2r`, `1<=r<=q`, and let `G` have parts of sizes
`a,a,c`, all cross edges, and arbitrary inside edges. Split each large part
into two blocks `A_0,A_1` and `B_0,B_1` of size `q`, and the small part
into `C_0,C_1` of size `r`. The target multigraph `H` has multiplicity
`q^2` between any `A_i,B_j`, multiplicity `qr` between any `A_i,C_l` or
`B_j,C_l`, and zero otherwise.

Use the following 12 connected whole-block patterns. A missing edge type
has multiplicity zero.

* **Type I**, for each `i,j,l in {0,1}`: active blocks `A_i,B_j,C_l`, with
  \[
   m(A_iB_j)=2q-r,\quad m(A_iC_l)=m(B_jC_l)=r.                \tag{8}
  \]
  Each large block has degree `2q` and the small block degree `2r`; the
  detached cycle has `2q+r=n/2` vertices.
* **Type II**, for each `i,j in {0,1}`: active blocks
  `A_i,B_j,C_0,C_1`, with
  \[
   m(A_iB_j)=2(q-r),\quad
   m(A_iC_l)=m(B_jC_l)=r\quad(l=0,1).                         \tag{9}
  \]
  Again every active clone degree is 2; the cycle has `2q+2r` vertices.
  The pattern is connected even when `q=r`, when the `AB` multiplicity
  vanishes.

Each pattern individually fits `H`: for instance
`q^2-(2q-r)=(q-1)^2+(r-1)>=0`, and the other inequalities are immediate.
Give each Type I pattern coefficient `lambda=r/2` and each Type II pattern
coefficient `mu=(q-r)/2`. On a fixed `A_iB_j` block pair, the resulting
multiplicity is
\[
 2\lambda(2q-r)+2\mu(q-r)=q^2;                                 \tag{10}
\]
on a fixed `A_iC_l` or `B_jC_l` pair it is
\[
 2\lambda r+2\mu r=qr.                                         \tag{11}
\]
Thus this is an exact fractional template partition. The ordinary
`n-1` degree bound shows that all Type I and Type II cycles have original
mass at least `1/2`, including when all inside host edges are present.

Floor the two coefficients for **all 12** patterns and apply Lemma 2.1.
The exact number of uncovered cross edges is
\[
 R_{q,r}=8\{r/2\}(2q+r)+4\{(q-r)/2\}(2q+2r)
 \le 12q+8r<4n.                                                 \tag{12}
\]
This proves (C). If `q,r` are even, i.e. `4|a,c`, both coefficients are
integers and (12) is zero. The resulting cycles are a genuine full
integral partition of all cross edges; arbitrary inside edges are not used.

### 3.1. Odd sizes in the exact tripartite host

Now let `G=K_{a,a,c}` with arbitrary `a>=c>=1`. Discard at most one vertex
from each part, setting
\[
 a'=2\lfloor a/2\rfloor,\quad c'=2\lfloor c/2\rfloor,
 \quad q=a'/2,\ r=c'/2.                                        \tag{13}
\]
The discarded edges number at most `3(n-1)`. If `r>=1`, apply the 12
patterns to the remaining complete three-cut. The original degrees of the
large-part vertices are `a+c`, and those of the small-part vertices are
`2a`. A Type I cycle has original mass
\[
 W_{\rm I}=\frac{a'}{a+c}+\frac{c'}{4a};                        \tag{14}
\]
Type II has at least as much. If `a` is even, the first term is at least
`1/2`. If `a` is odd and `c<=a-2`, then
`(a-1)/(a+c)>=1/2`. If instead `c>=a-1`, then `c'=a-1`, and
\[
 W_{\rm I}\ge\frac{a-1}{2a}+\frac{a-1}{4a}
 =\frac{3(a-1)}{4a}\ge\frac12                                  \tag{15}
\]
for `a>=3`. The remaining template residual is less than `4n`, giving
`p^{int}_{1/2}<=7n` in these cases. The separate cyclic construction in
§3.2 below is much stronger for the exact tripartite host.

If `c=1`, delete the small vertex and, when necessary, one vertex from
each large part. For `a>=2` the remaining `K_{a',a'}` has both sides even
and decomposes into Hamilton cycles of length `2a'`. For example, with
`a'=2q` and indices modulo `2q`, use
\[
 (A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{2q-1},B_{2j+2q-1}),
 \quad 0\le j<q.                                                \tag{16}
\]
These cycles are original-`1/2`-heavy: their mass is `2a'/(a+1)>=1/2`.
The case `a=c=1` is a triangle. Thus the detachment approach independently
proves `p^{int}_{1/2}<=7n` for all `a>=c>=1`. ∎

The floor operation in (12) is **not** selection from the original
fractional cycle support: all selected colors are detached simultaneously
and may become different cycles. Conversely, this is a bounded-template
argument for a special graph family, not universal `O(n)` rounding.

### 3.2. A stronger cyclic refactorization of the exact host

The following elementary difference construction does not use detachment.
It makes every even `K_{a,a,c}` fully integrally packable at threshold 1,
and handles odd parity with a linear, sometimes optimal, remainder.

**Theorem 3.2.** Let `a>=c>=1` and `G=K_{a,a,c}`. Then
\[
 p_1(G)=0.                                                      \tag{17}
\]
If `a+c` is even, `G` has a full integral partition into `a` cycles,
each of length `a+2c` and original mass `1+c/(2a)`. If `a+c` is odd and
`c>=2`, then `p^{int}_1(G)=a`. If `a+c` is odd and `c=1`, then `a` is
even and
\[
 a+1\le p^{int}_1(G)\le 3a/2.                                  \tag{18}
\]
Thus the even graphs in this family have zero fractional **and** integral
1-heavy deficit. The 1-threshold conclusions are for the exact tripartite
host: arbitrary inside edges can increase original degrees and destroy the
calculated masses.

**Integral construction.** Name the large parts `A={A_i:i in Z_a}` and
`B={B_i:i in Z_a}`, and the small part `C={C_0,...,C_{c-1}}`. Set
\[
 t=\left\lfloor\frac{a+c}{2}\right\rfloor.
\]
Since `a>=c`, we have `c<=t<=a`. Consider the alternating simple path
\[
 P=(A_0,B_{t-1},A_1,B_{t-2},\ldots,A_{t-1},B_0).                \tag{19}
\]
For an `A_iB_j` edge define its difference to be `j-i mod a`. Along `P`
the ordinary integer differences are
\[
 t-1,t-2,\ldots,-(t-1).                                         \tag{20}
\]
Insert `C_0,...,C_{c-2}` into the first `c-1` path edges, one per edge,
and use `C_{c-1}` to join the two endpoints. This forms one simple cycle;
every `C` vertex has one `A` and one `B` neighbor. Translate both large
subscripts simultaneously by `j mod a`, for `j=0,...,a-1`, keeping all
`C` vertices fixed. The remaining `AB` differences in the base cycle are
consecutive, running from `t-c` down to `-(t-1)`, and their number is
`2t-c`. Each such difference gives all `a` edges of its matching exactly
once across the translations. Likewise the two neighbors of any fixed
`C_i` range over all of `A` and all of `B` exactly once. Consequently the
translated cycles are edge-disjoint and cover all `AC,BC` edges.

If `a+c` is even, `2t-c=a`, so the `AB` differences are all residues and
the cycles partition **all** edges. They have `a+c` large vertices and
`c` small vertices, hence length `a+2c` and mass
\[
 \frac{a+c}{a+c}+\frac{c}{2a}=1+\frac{c}{2a}>1.              \tag{21}
\]
If `a+c` is odd, `2t-c=a-1`; the only uncovered edges form the missing
`AB` difference matching, of size `a`. Their cycle mass is
\[
 \frac{a+c-1}{a+c}+\frac{c}{2a}\ge1                         \tag{22}
\]
whenever `c>=2`, because `c(a+c)>=2a`. The lower bound `a` is parity:
every one of the `2a` large-part vertices has odd original degree, and
a residual edge can meet at most two of them. This proves the exact
integral values in (B).

For `c=1` and `a=2q`, (22) is below 1, so those `a` cycles cannot be
used at threshold 1. Instead use the `a` translated copies of the path
(19), whose large vertices form the cyclic intervals
`{j,...,j+q-1}` in both parts. For `j=0,...,q-1`, concatenate `P+j` and
`P+(j+q)` via the previously uncovered matching edge `B_j A_{j+q}`, and
close the resulting path through `C_0`. The two paths have disjoint large
vertex sets, so this is a simple Hamilton cycle. The `q` resulting cycles
are pairwise edge-disjoint: the original path edges partition `AB` apart
from the difference-`q` matching, the joining edges are distinct, and the
used `C` spokes are distinct. They leave `q` matching edges and `a`
spokes, hence `3a/2` edges. Each has original mass
`2a/(a+1)+1/(2a)>1`.

For the lower bound in (18), parity gives at least `a` residual edges.
If exactly `a` remained they would form a matching on all large-part
vertices and no `C` edge could remain. Covering all `2a` `C` edges would
require at least `a` packed cycles through `C`. Any 1-heavy cycle through
`C` contains at least `a+1` large vertices: with at most `a`, its mass
is at most `a/(a+1)+1/(2a)<1`. Such a cycle has at least `a` `AB` edges.
The packed cycles would therefore use all `a^2` `AB` edges, contradicting
the assumed residual matching. This proves (18). ∎

**Fractional conclusion (17) in odd parity.** The even case already follows
from the integral partition. If `a+c` is odd, then `c<=a-1` and
`t=(a+c-1)/2`. Use the alternating path
\[
 (A_0,B_0,A_1,B_1,\ldots,A_{t-1},B_{t-1},A_t).
\]
Insert the first `c-1` small vertices into distinct path edges, and close
the endpoints through the last small vertex. The resulting simple cycle
has `a+c` large vertices, all `c` small vertices, and edge counts
\[
 e_{AB}=a,\qquad e_{AC}=c+1,\qquad e_{BC}=c-1.                 \tag{23}
\]
Its original mass is again `1+c/(2a)`. Average over permutations within
the three parts and also over swapping `A,B`; each cycle remains heavy.
The average has `a` edges of type `AB` and `c` of each other type, so any
edge has inclusion probability `1/a`. Giving the distribution total
coefficient `a` gives exact load 1 on every actual edge, proving (17).
This exact orbit is an unrestricted fractional partition, not merely a
coarse generator-class check. ∎

## 4. Tests and the remaining gap

From `/workspace/leanproject` run:

```text
python3 -B Submission/HeavyResolution184ResearchTripartiteVerify.py
sha256sum Submission/Spec.lean
```

The optimizer-free verifier checks 86 balanced triples using 24,609 actual
rational cycle occurrences, including original weights in the worst host
`K_n`; all 165 complete tripartite graphs with largest part at most 9;
48,142 actual cycles in their near-1 exact partitions, including 73 direct
1-heavy cases and 91 full-cut fallback cases; 171,700 exact coupled-rounding
parameter triples; the integer budget for 295,373 balanced triples through
largest part 150; and all 5,050 aggregate template pairs `1<=r<=q<=100`.
It exhaustively confirms the even `K_{5,1,1}` has `p_1=1`. It also materializes
an eight-cycle full partition of `K_{4,4,4}`, four Type-II cycles in
`K_{6,6,2}` with the exact predicted residual, and checks 20,099 original-
degree parity cases. It independently materializes 28,358 rational cycle
occurrences in 55 exact 1-heavy fractional partitions of `K_{a,a,c}`, and
the cyclic integral construction in 820 instances up to `a=40`: 420 even
hosts have no residual, 380 odd hosts have exactly the matching deficit `a`,
and the 20 odd `c=1` instances leave `3a/2` edges. Every asserted load,
original weight, and residual is checked on actual cycles. The general
detachment theorem is an explicitly cited external input, not a conclusion
inferred from the finite tests.

A fixed support may still have a superlinear rounding loss, and an
arbitrary graph need not have a bounded-block template representation. The
universal small-`c` fractional bound, a small-`c` unrestricted superlinear
deficit, and a general additive-`O(n)` rounding theorem remain open here.
The unchanged `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.
