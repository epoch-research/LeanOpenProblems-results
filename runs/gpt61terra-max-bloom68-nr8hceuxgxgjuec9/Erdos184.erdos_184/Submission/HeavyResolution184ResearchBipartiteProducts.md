# Exact fractional cancellation in biregular bipartite products

## Results and scope

This note proves an exact fractional result for a broad nonregular, globally
switchable product class. It also exhibits a superlinear **restricted-support**
deficit on some of the same even graphs and removes it by unrestricted
cycles. All graphs are finite and simple, every displayed cycle is simple,
and reciprocal degrees refer to the **original product graph**. The proofs
use no optimizer and no external Hamilton-decomposition theorem. No claim of
literature priority is made. `Submission/Spec.lean` was not altered.

**Biregular-product theorem.** Let `1<=a<=b`, and let `F_1,...,F_h` be
finite simple bipartite graphs, `h>=2`, each with specified high and low
sides such that every high-side vertex has degree `b` and every low-side
vertex has degree `a`. Thus there are no isolates. The factors may be
nonisomorphic, disconnected, nonregular, and not edge-transitive. Put
\(G=F_1\square\cdots\square F_h\). Then `G` has an exact fractional edge
partition into actual original-2-heavy simple cycles. Equivalently,
\[
 \boxed{p_2(G)=0.}                                             \tag{1}
\]
Indeed every signed assignment satisfying the 2-heavy cycle inequalities
has `sum_e y_e<=0`, without *any* individual upper or lower bound. This
includes all complete-bipartite powers and star powers, but requires neither
completeness nor any graph automorphism. The constant 2 cannot be increased
in this general exact-partition statement: `K_2 square K_2` is one 4-cycle of
mass 2. No evenness assumption is required in (1).

The local cycles have an additional harmonic-degree property. Consequently,
if `E(G)` is partitioned into exceptional edges `E_0` and edge-disjoint
biregular-product cells `F_j`, with arbitrary vertex overlap, put
\[
 I=\sum_v\left(D_v-\max_j d_{F_j}(v)\right),
\]
where the maximum is zero if no cell meets `v`. For every `0<c<2`,
\[
 \boxed{p_c(G)\le |E_0|+\frac{2I}{1-c/2}.}                  \tag{1a}
\]
If every cell is `K_{1,b_j}^{square 2}` with odd `b_j`, the same bound
holds **integrally** by an explicit unrestricted packing. There is an
additional `sum_{b_j even}2b_j` term for arbitrary star-square cells. In
particular, even block trees of such product cells have an `O_c(n)`
fractional deficit with no bound on `b/a`, and odd-star-square block
classes have an `O_c(n)` integral remainder. These statements require the
stated cell or block hypotheses; they are not universal rounding.

For even `h`, let
\[
 b=2^{h/2}-1,\qquad G_h=K_{1,b}^{\square h},\qquad
 n=(b+1)^h=2^{h^2/2}.
\]
Every `G_h` is even. For any fixed `0<c<=2`, let `p_c^{cube}(G_h)` be the
fractional deficit with support restricted to **all** original-`c`-heavy
Hamilton cycles of **all** binary Cartesian subcubes. We prove
\[
 \boxed{p_c(G_h)=0,\qquad
 p_c^{cube}(G_h)\ge(1/2-o(1))|E(G_h)|
   =\Omega\!\bigl(n\sqrt{\log n}\bigr).}                     \tag{2}
\]
The support dual can even have all nonzero entries tending to zero. An
explicit unrestricted heavy cycle violates it. Moreover an unrestricted
integral packing on this family leaves `o(n)` edges for every fixed `c>0`.
Thus (2) is **not** an unrestricted counterexample; it is a precise
obstruction to using this entire subcube support as a rounding framework.

There is also a separate unrestricted integral theorem for all sufficiently
high-degree star powers: if `h>=2`, `b>=h^2`, and `n=(b+1)^h`, then
\[
 \boxed{p^{\rm int}_4(K_{1,b}^{\square h})\le 2n,
 \quad\text{and }p^{\rm int}_4(K_{1,b}^{\square h})\le n
       \text{ when }h\text{ is even}.}                       \tag{3}
\]
The construction gives an exact residual formula. More generally it works
at any specified threshold `c>0` when `b>=max(h^2,ch/2)`. The same bounds
hold for a product of `h` possibly different `(b,1)`-biregular factors,
since its components are star powers. This is unrestricted global
repacking, not selection from a prescribed fractional support. For two
star factors there is even an exact integral answer:
\[
 \boxed{p^{\rm int}_2(K_{1,b}\square K_{1,b})=
   \begin{cases}0,&b\text{ odd},\\ 2b,&b\text{ even}.\end{cases}} \tag{3a}
\]
Odd `b` gives an even host and a full unrestricted 2-heavy cycle partition;
even `b` is not an even host, and parity proves its positive remainder.

The universal small-`c` fractional question and unrestricted rounding for
arbitrary even graphs remain open in this investigation. This note proves
neither `p_c=O(n)` for all even graphs nor a small-`c` unrestricted
superlinear deficit. The checker is
`HeavyResolution184ResearchBipartiteProductsVerify.py`.

## 1. Degrees, layers, and local symmetrization without automorphisms

Write \(\mathcal H_i,\mathcal L_i\) for the high and low sides of factor
`F_i`, with
\[
 u_i=|\mathcal H_i|,\quad v_i=|\mathcal L_i|,\quad
 u_i b=v_i a=|E(F_i)|.
\]
Let `V_r` consist of product vertices with exactly `r` high coordinates,
and let `E_r` be the product edges between `V_r` and `V_{r+1}`. Their
original degree and cardinality are
\[
 D_r=rb+(h-r)a,\qquad
 m_r:=|E_r|=h\binom{h-1}{r}\,a\left(\frac ab\right)^r
                     \prod_{i=1}^h v_i.                      \tag{4}
\]
To check (4), for a varying coordinate `i` and a set `S` of `r` high
coordinates among the others, the number of edges of that type is
\[
 |E(F_i)|\prod_{j\in S}u_j\prod_{j\notin S\cup\{i\}}v_j
 =a\left(\frac ab\right)^r\prod_jv_j,                        \tag{5}
\]
independent of `i` and `S`. In particular
\[
 \frac{m_{h-2}}{m_{h-1}}=\frac{(h-1)b}{a}.                  \tag{6}
\]

Let `T=T_{a,b}` be the bipartite double-star with distinct high symbols
`H_0,...,H_{a-1}`, low symbols `L_0,...,L_{b-1}`, and only the edges
`H_i L_0` and `H_0 L_j`. In each factor independently, choose a root edge
`H_0 L_0` uniformly from its edges; label the other high neighbors of `L_0`
uniformly as `H_1,...,H_{a-1}`, and the other low neighbors of `H_0`
uniformly as `L_1,...,L_{b-1}`. These labelings are independent after the
root is chosen. Every symbol is uniform on its corresponding factor side,
and **every edge of `T`** maps uniformly onto the factor's edge set. For
example, conditional on `L_0`, each `H_i` is a uniform neighbor of it;
conditional on `H_0`, each `L_j` is a uniform neighbor of it. Biregularity
makes `H_0` and `L_0` uniform on their sides. This is true even if the
factor is non-transitive or disconnected.

Independently choose a uniform permutation of the `h` abstract coordinates,
then embed each copy of `T` using the labeling of its assigned actual
factor. The coordinatewise map `T^{square h}->G` is injective and preserves
edges. Therefore every simple template cycle maps to an actual simple cycle;
its original mass is unchanged because every level still has degree `D_r`.
For a fixed template edge in layer `r`, the varying actual coordinate and
its `r` high fixed-coordinate positions are uniformly distributed over the
`h binom(h-1,r)` types, and the edge is uniform within its type by the
independent one-coordinate marginals. Equation (5) shows it is consequently
uniform over all of `E_r`.

Thus if a template cycle `C` has `l_r` edges in layer `r`, its image
distribution gives every edge of `E_r` expected load exactly `l_r/m_r`.
This *local-embedding averaging*, not a graph automorphism, is the key
signed-credit cancellation. In particular, one 2-heavy template cycle
contained in `E_r`, scaled by `m_r/|C|`, exactly fills that whole layer.
The top two layers may have to be filled together, using (6).

## 2. A 2-heavy simple template cycle in every lower layer

Assume `b>=2` and `0<=r<=h-3`. All template constructions here use only
`H_0` and its low neighbors, so they lie in `T^{square h}`.

### 2.1. A multipartite cycle and its doubled switch

Choose `r+2` active coordinates and fix all other coordinates at `L_0`.
Among the active coordinates use only the high symbol `H_0` and all `b`
low symbols. The vertices with one low active coordinate are hubs in
`r+2` parts of size `b`, and the vertices with two low active coordinates
subdivide the edges of the complete multipartite graph
`K_{b x (r+2)}`. That graph has a Hamilton cycle: list the vertices by low
label and then by part; consecutive parts, including the wrap, differ.
Its subdivision is a cycle `A` in `E_r` of length
\[
 L_A=2b(r+2).                                                \tag{7}
\]
There is at least one more coordinate, fixed low. Take copies of `A` with
that coordinate respectively `L_0` and `L_1`; remove the same `V_{r+1}`
hub from both. This leaves two paths whose corresponding endpoints lie in
`V_r`. At each pair of corresponding endpoints insert the vertex obtained
by changing the extra coordinate to `H_0`. The two connectors are distinct,
the paths have different fixed coordinate values, and all new edges lie in
`E_r`. This gives one simple cycle `A'` of length
\[
 L_{A'}=2L_A=4b(r+2).                                       \tag{8}
\]

### 2.2. A recursively spliced star-layer cycle

For `q>=2`, let `Z(q,b)` be the part of the `q`-fold star product whose
vertices have zero or one center coordinate, with all edges between those
levels. It contains a simple cycle of length `4b^{q-1}`. For `q=2`, it is
the once-subdivision of `K_{b,b}`, whose Hamilton cycle suffices. For the
induction, choose a hub of the previous cycle and its two distinct leaf-only
neighbors. Automorphisms of the star product are transitive on such ordered
configurations. Choose distinct leaf-only vertices `p_0,...,p_{b-1}` on one
coordinate line. In slice `j` of the new coordinate, map the old cycle so
that it passes `p_{j-1}`--hub--`p_j`; delete that hub. Join `p_j` in slice
`j` to `p_j` in slice `j+1` by the new-coordinate center hub. Indices are
modulo `b`. The slice paths and connector hubs are disjoint, even for
`b=2`, and the new cycle has `b` times the old length.

Fix `r` coordinates at `H_0` and embed `Z(h-r,b)` in the other coordinates.
This gives a cycle `B` in `E_r` with
\[
 L_B=4b^{h-r-1}.                                             \tag{9}
\]
Put `s=h-r-2>=1`. Every original degree is at most `hb`, so
\[
 W_G(A')\ge\frac{4(r+2)}h,\qquad
 W_G(B)\ge\frac{4b^s}{h}.                                    \tag{10}
\]
If `r+2>=h/2`, use `A'`. Otherwise `s>h/2`, and `2^s>=2s` gives
`W_G(B)>=8s/h>4`. Hence one of the two is 2-heavy in every lower layer.
When `h=2` there are no lower layers.

## 3. Exact balancing of the top two layers

Write `N=(h-1)b`. We first treat cases where a **single** template cycle
has `2a` edges in `E_{h-1}` and `2N` edges in `E_{h-2}`. Such a cycle has
`a`, `N+a`, and `N` vertices in levels `h`, `h-1`, and `h-2`, respectively,
so its original mass is
\[
 \begin{aligned}
 W_{\rm top}
 &=\frac{a}{hb}+\frac{N+a}{N+a}
       +\frac{N}{(h-2)b+2a}\\
 &=2+\frac{(b-a)(hb-2a)}{hb((h-2)b+2a)}\ge2.               \tag{11}
 \end{aligned}
\]
By (6), its image distribution, scaled to fill `E_{h-1}`, fills
`E_{h-2}` exactly as well.

### 3.1. Star factors (`a=1`)

The top vertex of the template is `x=(H_0,...,H_0)`. Its one-low hubs
form the parts of `K_{b x h}`, and each two-low vertex subdivides an edge
between hubs in different parts. Take `N=(h-1)b` consecutive edges of a
Hamilton cycle of this multipartite graph; its endpoints are distinct since
`N<hb`. Subdivide the path and join both endpoints to `x`. This gives the
required cycle for every `h>=2` and `b>=2`.

### 3.2. At least three factors (`h>=3`, `a>=2`)

Use tags `x_j=(H_j,H_0,...,H_0)`, `j in Z/aZ`. At tag `j`, the hubs
having their single low coordinate among positions `2,...,h` form the parts
of `K_{b x (h-1)}`. Write `v_t^{(j)}` for the hub in position 2 with low
label `L_t`. Choose `k_j` equal to `floor(N/a)` or `ceil(N/a)`, summing to
`N`. Put `q=h-1`. Order the multipartite vertices by label and then by
part, taking the label order in part 2 to begin with `L_j,L_{j-1}`. The
backward segment of `k_j` vertices ending at `v_j^{(j)}` avoids
`v_{j-1}^{(j)}`: the latter is at backward distance `N-q`, whereas
\[
 k_j\le\lceil N/a\rceil\le\lceil N/2\rceil\le N-q.
\]
Call this segment `P_j` and subdivide its edges.

Join `x_j` to the first hub of `P_j`. At its last hub `v_j^{(j)}`, insert
the two-low vertex `(L_0,L_j,H_0,...,H_0)` to reach the hub
`v_j^{(j+1)}`, and then go to `x_{j+1}`. Continue cyclically. Different
segments have different high tags, the switch vertices have distinct second
low labels, and `v_j^{(j+1)}` is avoided by `P_{j+1}`. Therefore the result
is simple. Every edge is in the double-star: the first-coordinate switches
use the common neighbor `L_0` of all `H_j`, and the other low labels are
neighbors of `H_0`. The cycle has the claimed `2a:2N` layer counts.

### 3.3. Two factors (`h=2`, `a>=2`): a two-template mixture

Use only the double-star, without assuming `H_i` is adjacent to `L_j` for
`i,j>0`. The top layer contains the once-subdivision of `K_{a,a}` with
hubs `U_i=(H_i,L_0)`, `V_j=(L_0,H_j)` and subdividers `(H_i,H_j)`. The
bottom layer contains the once-subdivision of `K_{b,b}` with hubs
`U'_i=(H_0,L_i)`, `V'_j=(L_j,H_0)` and subdividers `(L_j,L_i)`. These hub
sets intersect exactly at `U_0=U'_0` and `V_0=V'_0`.

For odd `K<=2a-1` and odd `L<=2b-1`, take simple paths of lengths `K` and
`L` in the two underlying complete bipartite graphs from their shared
`U_0` to `V_0`, subdivide them, and join one to the reverse of the other.
For example, the path of length `2m+1` can be
`U_0,V_1,U_1,...,V_m,U_m,V_0`. The result is a simple cycle with `2K` top
edges, `2L` bottom edges, and original mass
\[
 W(K,L)=\frac{K}{2b}+\frac{K+L}{a+b}+\frac{L}{2a}.           \tag{12}
\]
Use these two choices:

* `K_+=1`, `L_+=2b-1`. Its mass is at least 2 because
  `2b/(a+b)>=1` and
  \(1/(2b)+(2b-1)/(2a)=1+(b-a)(2b-1)/(2ab)\ge1\). Also
  `L_+/K_+>=b/a`.
* `K_-=2a-1`; let `L_-` be the largest odd integer at most `bK_-/a`.
  Since `b>=a>=2`, `b<=L_-<=2b-1`. Indeed the upper endpoint lies between
  `b+1` and `2b-1`, and `[b,b+1]` contains an odd integer. Thus
  `K_- >= a`, `L_- >= b`, and (12) gives
  `W(K_-,L_-)>=1+(a/b+b/a)/2>=2`. Its ratio obeys `L_-/K_-<=b/a`.

Average each cycle as in §1 and scale it to give load 1 on the top layer.
Its bottom-layer load is `rho=(a/b)(L/K)`. The two loads satisfy
`rho_-<=1<rho_+`; hence their convex mixture with coefficient
`theta=(rho_+-1)/(rho_+-rho_-)` on the first distribution has load 1 on
**both** layers. If `rho_-=1`, the first distribution alone suffices.
This two-cycle comparison is used in the present proof; it does not assume
that a single template with exact `2b:2a` counts exists in a non-complete
factor.

### 3.4. Conclusion and degree-one case

For `b>=2`, use §2 independently on every layer below the top two, and use
§3.1--§3.3 for the top two. Every distribution is supported on actual
2-heavy simple cycles and the resulting edge load is exactly 1. Summing
the cycle inequalities against these coefficients gives `sum_e y_e<=0` for
every signed feasible assignment; `y=0` then proves (1).

When `b=1`, also `a=1`, so every factor is a matching and every product
component is a hypercube `Q_h`. A Gray Hamilton cycle has mass `2^h/h>=2`;
averaging it over translations and coordinate permutations gives an exact
fractional partition of each component. This completes the proof of (1). ∎

### 3.5. Original-degree transfer across arbitrary vertex overlap

The fractional partition just constructed has a property stronger than
2-heaviness. For every cycle in its support, write
\(\delta_C=\min_{v\in C}d_F(v)\), using its local product cell `F`. Then
\[
 \boxed{\frac{|C|}{W_F(C)}\le 2\delta_C.}                     \tag{12a}
\]
For a lower-layer cycle this follows because exactly half its vertices have
each of the two adjacent local degrees. For a balanced top cycle,
`|C|=2(N+a)`, `delta_C=D_{h-2}>=2a`, and
`W_F(C)>=1+N/D_{h-2}`, giving (12a). For a two-factor mixed cycle,
`delta_C=2a`, and both chosen pairs satisfy `2a L>=bK`: for the lower
choice, `L>=b` and `K=2a-1`; for the upper choice it is immediate. Thus
\[
 2aW(K,L)\ge\frac{aK}{b}+\frac{2aL}{a+b}+L
 \ge K\left(\frac ab+\frac b{a+b}\right)+L\ge K+L,
\]
which is exactly (12a). The matching/hypercube case is regular. These
bounds survive every local embedding and coordinate permutation.

Now let `G` be any finite simple graph and partition its edges into
`E_0` and edge-disjoint cells `F_j`, each satisfying the biregular-product
hypothesis of (1); cells may overlap at vertices arbitrarily. Let
`D_v=d_G(v)`, `d_j(v)=d_{F_j}(v)` (zero off the cell), and
\[
 M_v=\max_jd_j(v),\quad I=\sum_v(D_v-M_v),\quad
 \lambda=1-c/2>0.
\]
Set `M_v=0` when no cell meets `v`. The exact local partitions, after
retaining only cycles of original mass at least `c`, give (1a). To prove
it, put `p_j(v)=1-d_j(v)/D_v` on vertices of a cell. If a local supported
cycle `C` is discarded, `W_{F_j}(C)>=2` and `W_G(C)<c`, so
\[
 \sum_{v\in C}\frac{p_j(v)}{d_j(v)}
 =W_{F_j}(C)-W_G(C)>\lambda W_{F_j}(C).
\]
By (12a), `|C|<(2/lambda) sum_{v in C} p_j(v)`. With the local partition
coefficients `x_C`, every vertex is visited with total coefficient
`d_j(v)/2`; hence discarded edge mass in cell `j` is at most
\[
 \frac1\lambda P_j,\qquad
 P_j=\sum_{v\in V(F_j)}d_j(v)\left(1-\frac{d_j(v)}{D_v}\right).
\]
At a vertex choose a cell of maximum local degree `M_v`. The summand for
that cell is at most `D_v-M_v`, and the sum of all the other cell
summands is at most their total local degree, also at most `D_v-M_v`.
Thus `sum_j P_j<=2I`. Add `|E_0|`, proving (1a). Equivalently, the same
local certificates give the signed comparison
\[
 \sum_{e\in E(F_j)}y_e
 =\sum_C x_Cy(C)
 \le\sum_{W_G(C)<c}x_C|C|\le P_j/\lambda.                  \tag{12d}
\]
Here heavy-cycle terms are nonpositive, and light-cycle terms use only
`y_e<=1`; individual negative values can be arbitrarily weak or large in
magnitude. If `E_0` is empty, the fractional residual is a nonnegative sum
of the discarded actual cycles, so it also lies in the cycle cone. The
argument uses original host degrees throughout.

If each cell is `K_{1,b_j}^{square 2}`, the explicit integral packing in
§6 has the same local 2-heavy and harmonic properties. Its local uncovered
count is 0 for odd `b_j` and `2b_j` for even `b_j`. Since its vertex
incidence is *at most* `d_j(v)/2`, the same calculation gives
\[
 \boxed{p_c^{\rm int}(G)\le |E_0|+\sum_{b_j\ {\rm even}}2b_j+
                           \frac{2I}{1-c/2}.}                \tag{12b}
\]
This is an unrestricted integral construction under explicit cell and
incidence hypotheses; it is not a rounding of an arbitrary fractional
support. An even host has even integral residual.

For an even graph whose blocks are product cells, there are no bridges.
Root each block--vertex incidence forest. Each block `B` has a parent vertex
`p(B)` and `d_B(p(B))<=|V(B)|-1`; moreover `sum_B(|V(B)|-1)=r(G)`. At a
vertex, the total block degree outside a largest incident block is at most
the total degree in its child blocks. Thus
\[
 I\le\sum_B d_B(p(B))\le r(G),\qquad
 p_c(G)\le\frac{2r(G)}{1-c/2}.                              \tag{12c}
\]
The same integral bound holds when all blocks are odd-star squares. No
bound on the local side-degree ratio is needed. Isolated vertices are
included in `r(G)=|V(G)|-cc(G)`.

As a literal overlap check, take two copies of `K_{1,3}^{square 2}` on
the same 16 vertices, with the second copy relabeled by
`[0,7,6,11,15,8,14,4,13,9,5,2,10,12,3,1]` in lexicographic vertex order.
The copies are edge-disjoint and their union is even and 2-connected, with
48 edges and `I=36`. The six displayed local integral cycles are all
original-1-heavy: their minimum mass is `5/4`, so they partition the entire
host. At threshold `4/3` exactly eight edges remain under this construction,
which checks the discard-and-charge step as well.

This cell method cannot cover every even graph with `|E_0|=O(n)`. For an
odd prime `q`, take the point--line incidence graph of the projective plane
over `F_q`. It has
\[
 n=2(q^2+q+1),\qquad m=(q+1)(q^2+q+1)=\Theta(n^{3/2}),
\]
is `(q+1)`-regular and even, and has no 4-cycle because two points lie on
exactly one common line. Every product cell of the form in (1) contains a
4-cycle: choose one edge in each of two coordinates and fix all others.
Thus this graph has no such cell at all and the present method must take
`E_0=E(G)`.

This is a **method obstruction, not a deficit counterexample**. The
incidence graph is edge-transitive under invertible linear maps acting on
point--line flags. Any graph of minimum degree `d>=2` has a simple cycle of
length at least `d+1`: in a longest path, the first endpoint has a neighbor
at distance at least `d`, giving such a cycle. Here `d=q+1`, so the cycle is
original-1-heavy; averaging it over the transitive automorphism group gives
an exact fractional 1-heavy partition. Hence `p_1=0` even though no product
cell is present. The universal weak-credit gap remains. ∎

## 4. All Hamilton-subcube cycles can still be the wrong support

Take even `h` and `b=2^{h/2}-1`. At a vertex with `r` star centers,
\[
 D_r=h+(b-1)r,
\]
which is even because both `h` and `b-1` are even. Also
\[
 n=(b+1)^h=2^{h^2/2},\qquad
 |E(G_h)|=hb(b+1)^{h-1}=(1-o(1))hn.                            \tag{13}
\]
Fix `0<c<=2` and let
\[
 t=h/2-\lceil\log_2(4/c)\rceil.
\]
For all sufficiently large even `h`, `2<=t<h`. A binary `q`-subcube is
obtained by choosing one star edge in each of `q` coordinates and fixing
all other coordinates. If `q<=t`, its Hamilton cycle is light: even when
all frozen coordinates are leaves,
\[
 W_G(Q)\le \frac1h+\frac{2^q-1}{b}
 \le\frac1h+\frac{2^t-1}{b}<c.                               \tag{14}
\]
The last inequality uses `1/h<=c/4` and
`2^t<=(c/4)(b+1)`. Freezing a center only decreases the mass.

Let `J` be any fixed set of `t` coordinates and put
\[
 \phi(v)=(-1)^{r(v)},\quad
 g(v)=\mathbf1\{\text{some coordinate in $J$ is a center}\},\quad
 f(v)=\phi(v)g(v),\quad y_{uv}=-f(u)-f(v).                   \tag{15}
\]
Every edge flips `phi`, and `g` is 0 or 1, so `y_e in {-1,0,1}`.
If a Hamilton subcube cycle is heavy, (14) forces `q>t`; some varying
coordinate lies outside `J`. Pairing vertices by flipping that coordinate
shows `sum_{v in Q}f(v)=0`, whence `y(C)=-2 sum_{v in Q}f(v)=0` for
**every** Hamilton cycle of `Q`. Therefore (15) is a feasible signed dual
for the support consisting of all heavy Hamilton-subcube cycles.

The objective is exact. A nonzero edge changes one coordinate of `J`, with
all other coordinates of `J` at leaves. Summing over the varied coordinate,
its leaf labels, and the remaining coordinates gives
\[
 \boxed{\sum_e y_e=t\,b^t(b-1)^{h-t}.}                       \tag{16}
\]
Indeed an outside center contributes a minus sign and an outside leaf a plus
sign, producing `(b-1)^{h-t}`. Since `t=h/2-O_c(1)` and `b` is exponential
in `h`, the right side is `(1/2-o(1))hn`, proving (2). The support is
nonempty for large `h`: a Hamilton cycle of a full `h`-cube has mass at
least `2^h/(hb)>c`.

Scaling (15) by `1/ceil(sqrt(h))` gives another valid support dual with
all nonzero entries tending to zero and objective `Omega(n sqrt(h))`.
This does **not** make it feasible for unrestricted heavy cycles. For
example, take two coordinates of `J`, freeze all others at leaves, and use
the subdivided Hamilton cycle of their `K_{b,b}` from §2.1. It has length
`4b`, original mass at least `2b/h>c`, and every one of its edges has
`y=1`; hence `y(C)=4b>0`. It is an actual heavy cycle outside the
Hamilton-subcube support. Equation (1) independently proves `p_c(G_h)=0`.

## 5. An unrestricted integral switch with `o(n)` remainder

The same even family has a concrete integral repacking, for **every fixed**
`c>0`. Pair the `h` coordinates. For a given pair, fix all other
coordinates at leaves. In that two-coordinate cell, let `x` be the
all-center vertex. Its one-center vertices are hubs `U_i,V_j`,
`i,j in Z/bZ`; each all-leaf vertex subdivides one edge `U_iV_j` of
`K_{b,b}`, and `x` is adjacent to every hub.

Write `b=2r+1`. For each `t in Z/bZ` take the path
\[
 P_t=(U_t,V_t,U_{t+1},V_{t-1},\ldots,U_{t+r},V_{t-r}).      \tag{17}
\]
It is simple and has `b` edges. The differences `j-i` of its `U_iV_j`
edges are `0,-1,...,-(b-1)`, each once. Translating `t` therefore makes
the `b` paths partition all of `K_{b,b}`. Their endpoints run once through
all `U` hubs and all `V` hubs. Subdivide each path and close it through
`x`. The resulting `b` simple cycles partition the entire two-star cell.
Each has `2b+2` edges and contains `b` vertices of original degree `h`, so
its original mass is at least `b/h>c` for large `h`.

Different coordinate-pair cells are edge-disjoint, even though they can
share all-leaf vertices. The cycles cover exactly
\[
 \frac h2 b^{h-2}\cdot b(2b+2)=h b^{h-1}(b+1)
\]
edges. All remaining edges are left, so
\[
 \begin{aligned}
 p_c^{\rm int}(G_h)
 &\le R_h:=hb\bigl((b+1)^{h-1}-b^{h-1}\bigr)-hb^{h-1}\\
 &\le\frac{h(h-1)}{b+1}\,n=o(n).                             \tag{18}
 \end{aligned}
\]
The inequality uses `1-(b/(b+1))^{h-1}<=(h-1)/(b+1)`; the omitted
`-hb^{h-1}` term only improves it. The residual is even because the original
host is even and only edge-disjoint cycles were removed. This proves the
claimed `o(n)` remainder. It is a new unrestricted repacking, not a selection
from the support in §4.

## 6. A 4-heavy linear-remainder switch for all high-degree star powers

We now prove (3), without requiring `h` or `b` to have either parity. Pair
`h'=2 floor(h/2)` of the coordinates. For each pair fix every other
coordinate at an arbitrary leaf, obtaining `b^{h-2}` two-star cells per
pair. Different cells belonging to the same pair are vertex-disjoint;
different pairs use disjoint edge directions, though their vertices may
intersect.

As in §5, the two-star cell's one-center hubs `U_i,V_j`, `i,j in Z/bZ`,
have a once-subdivided `K_{b,b}` between them. For `s in Z/bZ` let
\[
 M_s=\{U_iV_{i+s}:i\in\mathbb Z/b\mathbb Z\}.
\]
The matchings partition `K_{b,b}`. For each
`0<=t<floor(b/2)`, the union `M_{2t} union M_{2t+1}` is a Hamilton cycle:
a two-edge step changes the `U` index by `-1`. These cycles are edge-
disjoint. Subdivide them in the cell. Every output is a simple cycle of
length `4b`; exactly `2b` of its vertices have all coordinates at leaves
and therefore original degree `h`. Hence
\[
 W_G(C)\ge\frac{2b}{h}\ge 2h\ge4                              \tag{19}
\]
when `b>=h^2` and `h>=2`. In particular it remains heavy for any specified
`c>0` if `b>=ch/2`.

Let `epsilon=b mod 2`. The output covers
\[
 \left\lfloor\frac h2\right\rfloor b^{h-2}
   \left\lfloor\frac b2\right\rfloor 4b
 =h'b^{h-1}(b-\epsilon)
\]
edges, all distinct. With `n=(b+1)^h`, the exact uncovered count is
\[
 \begin{aligned}
 R&=hb(b+1)^{h-1}-h'b^{h-1}(b-\epsilon)\\
  &=(h-h')b(b+1)^{h-1}
    +h'b\big((b+1)^{h-1}-b^{h-1}\big)
    +h'\epsilon b^{h-1}\\
  &\le\left((h-h')+\frac{h'h}{b+1}\right)n.                  \tag{20}
 \end{aligned}
\]
For the inequality use `1-(b/(b+1))^{h-1}<=(h-1)/(b+1)` and
`b^{h-1}<=(b+1)^{h-1}`. If `b>=h^2`, the bound is at most `2n`, and it
is at most `n` when `h` is even. This proves (3). If the host is even, the
remainder is even because only edge-disjoint cycles were removed.

### Exact integral optimum for two star factors

If `b` is odd, the path decomposition of §5 (which uses only the oddness
of `b`) partitions the entire `K_{1,b} square K_{1,b}` into `b` simple
cycles. Each contains one root of degree `2b`, `b+1` hubs of degree
`b+1`, and `b` leaf--leaf vertices of degree 2. Its mass is
`1+b/2+1/(2b)>=2`, including `b=1`, so the integral remainder is zero.

If `b` is even, the Hamilton-cycle construction above with `h=2` partitions
all subdivided `K_{b,b}` edges into `b/2` cycles of mass
`b+2b/(b+1)>2`, leaving only the `2b` root edges. Conversely, every one of
the `2b` hubs has odd original degree `b+1` and must retain odd, hence
positive, residual degree after any cycle packing. Every edge is incident
to exactly one hub, so at least `2b` edges must remain. This proves (3a)
for both parities, with no support restriction.

A `(b,1)`-biregular factor is a disjoint union of `K_{1,b}` stars. Thus a
product of such factors decomposes into vertex-disjoint `h`-star powers,
and the same bounds sum over its components. For the exponential even-star
family in §4, (20) itself gives `o(n)`, since `h` is even and `b` is
exponential. The more tailored path switch in §5 additionally covers all
edges of each chosen two-star cell and gives its sharper displayed exact
remainder. ∎

### A superlinear-edge, globally overlapping even family

The overlap hypothesis can be nontrivial even in one 2-connected block.
Let `h>=4` be even, `b=h^2+1` (odd), and `n_0=(b+1)^h`. Take two
copies of `K_{1,b}^{square h}` and identify, one-to-one, any
`k=floor(n_0/h)` all-leaf vertices. There are enough: the all-leaf set has
size `b^h`, and
\[
 \left(\frac b{b+1}\right)^h\ge1-\frac h{b+1}\ge\frac12\ge\frac1h.
\]
The overlap set is independent in each cell, so their edge sets remain
disjoint and the host is simple. Each cell is even, and the shared vertices
have original degree `2h`; all other original degrees are unchanged. The
host has
\[
 n=2n_0-k,\qquad m=2hb(b+1)^{h-1}
   =\Theta\!\left(n\frac{\log n}{\log\log n}\right),\qquad
 I=hk\le n_0.                                                \tag{21}
\]
It is 2-connected: the Cartesian product of two connected nontrivial
factors remains connected after any one vertex is removed (all intact rows
and columns cover and connect the remaining vertices); and two 2-connected
cells sharing at least two vertices have a 2-connected union.

Every original degree is at most twice its degree in either cell. The exact
fractional 2-heavy partitions from (1) therefore combine into an original-
1-heavy partition of the host:
\[
 p_1(G)=0.
\]
For the integral construction above, every cycle has `2b` all-leaf
vertices. In the host each such vertex has degree at most `2h`, so each
cycle has original mass at least `b/h>=4`. Use these edge-disjoint cycles
in both cells. Each cell leaves at most `n_0` edges by (3), and hence
\[
 \boxed{p^{\rm int}_4(G)\le2n_0=O(n).}                       \tag{22}
\]
This is a genuinely unrestricted integral repacking on an even,
2-connected, superlinear-edge host whose two globally switchable product
cells share `Theta(n/h)` vertices. It is an example, not a universal
rounding theorem. In the checked instance `h=4,b=17`, the host has 183,708
vertices and 793,152 edges; 9,248 actual cycles of minimum original mass
`119/20` leave 164,288 edges. ∎

## 7. Verification and remaining gap

Run from `/workspace/leanproject`:

```text
python3 -B Submission/HeavyResolution184ResearchBipartiteProductsVerify.py
sha256sum Submission/Spec.lean
```

The checker constructs literal simple cycles and counts exact rational loads,
using original product degrees. In particular, the subdivision of the
triangular prism is biregular but not edge-transitive: an incidence above a
triangle edge cannot be taken to one above a rung. For its product with the
subdivided `K_4`, the checker enumerates all 1,728 local-embedding images of
each two-factor template and verifies bottom loads `2/3,10/3`, combined with
weights `7/8,1/8` to get load 1 on every edge. The factors have 10 and 15
vertices. For three distinct factors of orders 10, 15, and 20, including
that non-transitive factor and a disconnected one, it counts 248,832
embeddings of each template and checks all 10,800 product edges; the minimum
template mass is `131/63>2`. It separately checks unequal regular factors,
disconnected star factors, non-complete edge-transitive factors, and
disconnected matchings. All one-coordinate symbol and corner-edge marginals
are checked directly; the non-transitive cases do not use a factor group.

The checker also tests 11,025 two-factor degree pairs arithmetically,
including 10,585 genuinely nontrivial mixtures, and constructs 168 literal
mixed cycles. It checks 126 lower-layer representative cases and 42 top-cycle
families, including the harmonic-degree ratio (12a). An older, weaker
`128/67` harmonic bound is checked independently but is superseded by (1).
The 16-vertex full-overlap example checks all six actual cycles, the excess
incidence `I=36`, original masses, and exact kept-edge counts at four
thresholds. Another 320 seeded comparisons check actual mixed-parity,
overlapping star cells with exceptional edges and all local discard charges.
For projective planes over `F_3,F_5,F_7`, it checks even degrees, the
absence of 4-cycles, transitivity of explicit linear shears on all flags,
and a literal 1-heavy cycle. The large two-cell example checks all
793,152 edges and the original masses, edge-disjointness, and even residual
of all 9,248 packed cycles.

For the even test host `K_{1,3}^{square 4}`, it checks all 1,377 binary
cubes, both at `c=1` and at `c=2`. The support dual has objective 72 on 768
edges, while an actual unrestricted 12-cycle of mass `5/2` has dual sum 12.
At `c=1`, a separate literal integral switch uses 54 cycles, covers 432
edges, and leaves an even 336-edge remainder. The exact two-star integral
construction is checked for `1<=b<=20`. The high-degree construction is
checked literally for `(h,b)=(2,4),(3,9),(4,17)`. In the last, even,
example `n=104,976`, the `4`-heavy packing uses 4,624 cycles of minimum
mass `51/5` and leaves 82,144 edges. It also checks 747 exact-arithmetic
high-degree remainder instances and 22 instances of the growing even-star
family.

Finite checks are falsification aids, not proofs of the general statements.
The theorem is an exact fractional result and the repackings are unrestricted
integral constructions for special product graphs. No universal
small-threshold bound, additive-`O(n)` rounding theorem, or small-threshold
unrestricted counterexample follows.
