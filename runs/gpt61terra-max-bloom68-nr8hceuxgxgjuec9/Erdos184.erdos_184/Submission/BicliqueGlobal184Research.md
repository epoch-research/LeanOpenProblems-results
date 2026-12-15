# A biclique-packing condition for Erdős 184

## Status

This is an unconditional partial result, not a proof or disproof of the
universal conjecture. All partitions below are *edge* partitions and all
cycles are simple. `Submission/Spec.lean` has not been edited. The only
non-elementary input is the Pósa rotation-extension lemma in the precise form
stated in Conlon--Fox--Sudakov (CFS), `/corpus/src/1310.0632/1310.0632.tex`,
Lemma `Posa`: if a graph has no cycle longer than `3t`, then it has a
**nonempty** set `S` with `|S|<=t` and `|N(S)|<=2|S|`. The proof is a
parameter-quantified version of CFS's sparsity/long-cycle method; no
literature priority is claimed.

Write `tau(G)` for the minimum number of cycle and singleton-edge pieces,
and `nu_s(G)` for the maximum number of **edge-disjoint**, not necessarily
vertex-disjoint, subgraphs isomorphic to `K_{s,s}`. Put

    a_s = s/2                 if s is even,
          (3s-1)/2            if s is odd.

For every finite simple n-vertex graph and every integer s>=2,

    tau(G) <= 150 s n + a_s nu_s(G).                         (1)

Thus, if `tau(G_i)/|V(G_i)| -> infinity`, then `nu_s(G_i)/|V(G_i)| ->
infinity` for every fixed `s>=2`. More quantitatively, with
`R_i=tau(G_i)/|V(G_i)|`, for large enough `R_i` the side size
`s_i=floor(sqrt(R_i))` tends to infinity and

    nu_{s_i}(G_i) >= (sqrt(R_i)/3) |V(G_i)|.                 (2)

Even deleting any `O(n)` edges leaves superlinearly many edge-disjoint
`K_{s,s}` for every fixed s. However, biclique abundance is not sufficient
for a counterexample; Section 4 gives a family with quadratically many
packed bicliques and a linear *optimal* partition. The open gap is global
repacking when the maximum biclique packing is already superlinear.

## 1. Quantitative biclique-free theorem

More generally let `s,t>=2`, `alpha=(t-1)^(1/s)`, and
`D=6 max(s-1, alpha, 2)`. If G contains no `K_{s,t}` even as a non-induced
subgraph, then

    tau(G) <= [D + 24 alpha/(1-2^(-1/(s-1)))] n.            (3)

For `t=s`, we have `alpha<=2` and `D<=6s`. Since
`1-2^(-1/(s-1)) >= 1/[3(s-1)]`, (3) implies

    tau(G) <= 150 s n.                                       (4)

For the denominator, set `x=ln(2)/(s-1)<=1` and use
`1-e^(-x)>=x/2` and `ln(2)>2/3`.

The underlying fixed-s linear result also follows from CFS's local-sparsity
theorem together with Kővári--Sós--Turán; (3)--(4) explicitly keep the
forbidden biclique parameters. We give the proof to check the constants and
to avoid confusing covers with partitions.

### 1a. Local extremal bound

For a `K_{s,t}`-free graph on `u` vertices, let the degrees be `d_v` and
put `bar d = sum_v d_v/u`. Counting pairs `(v,S)` with `|S|=s` and every
vertex in S adjacent to v gives

    sum_v binom(d_v,s) <= (t-1) binom(u,s).                  (5)

The common neighbors of S are disjoint from S in a simple graph; t of them
would give a `K_{s,t}`. For integers d>=0,

    binom(d,s) >= max(d-s+1,0)^s / s!.

Jensen's inequality applied to the convex positive-part power yields

    bar d <= s-1 + alpha u^(1-1/s),                           (6)
    e(U) <= ((s-1)u + alpha u^(2-1/s))/2                     (7)

for every vertex set U in a `K_{s,t}`-free graph. Equation (6) also covers
u<s. Every edge-deleted subgraph obeys the same bound.

### 1b. Long cycles

Assume n>0, the empty graph being trivial. Let H be any edge-deleted
subgraph of G on the original n vertices, with m edges and `d=m/n>=D`. Delete vertices of current degree strictly less
than d. A nonempty subgraph H' remains: otherwise each edge is counted once
when its first endpoint is deleted, giving the contradiction `m<nd=m`.
H' has minimum degree at least d, and, since d>=12, has a cycle. Let T be
its longest cycle length. Pósa with `t0=ceil(T/3)` supplies nonempty S, and
`U=S union N_H'(S)` satisfies

    |U| <= 3|S| <= T+2 <= 2T.

All H'-edges incident to S lie within U, so (7) gives

    d|U|/3 <= d|S| <= 2 e_G(U)
             <= (s-1)|U| + alpha |U|^(2-1/s).

Since `d>=6(s-1)`, this implies

    |U| >= (d/(6 alpha))^(s/(s-1)),
    T >= d/(12 alpha) * (d/(6 alpha))^(1/(s-1)).             (8)

The edge sets and vertices of H' need not be induced in G; (7) is applied
to G[U], which only makes the upper bound larger.

### 1c. Dyadic accounting is an actual partition

Repeatedly remove a longest simple cycle while the residual has at least
Dn edges; finish with the remaining edges as singletons. For j>=0, assign a
removed cycle to stage j when its residual has density
`d in [D 2^j, D 2^(j+1))`. Because `D>=6alpha`, (8) says each such cycle
has at least

    D 2^j/(12 alpha) * 2^(j/(s-1))

edges. The edge-disjoint cycles assigned to stage j contain fewer than
`D 2^(j+1)n` edges altogether, even when one deletion skips some stages.
Hence there are fewer than `24 alpha n 2^(-j/(s-1))` of them. Summing the
geometric series and adding fewer than Dn final singleton edges proves (3).
The fact that each removed cycle is edge-disjoint from the entire remaining
graph is essential; no covering-to-partition conversion is used.

## 2. Packing and global necessary condition

The exact optimum for `K_{s,s}` is `a_s`. For the upper bound, label each
side by `Z_s`, and put `M_j={ L_i R_(i+j) : i in Z_s }`. The union of
consecutive matchings `M_j union M_(j+1)` is a Hamilton cycle. When s is
even, pair all s matchings consecutively. When s is odd, pair the first
s-1 and take the last matching's s edges as singletons.

For the lower bound when s is even, the s edges at one vertex require at
least s/2 pieces. When s is odd, all 2s vertices have odd degree, so the
singleton edges number z>=s. A simple cycle has at most 2s edges. If there
are c cycles then `c >= (s^2-z)/(2s)`, and `z+c >= (3s-1)/2`. Thus the
upper bounds are sharp even allowing cycles and singles to mix arbitrarily.

Choose a maximum-size edge-disjoint `K_{s,s}` packing. Delete its edge sets;
the residual is `K_{s,s}`-free, otherwise the packing can be extended.
Partition each packed biclique in `a_s` pieces and the residual by (4).
All their edge sets are disjoint, so this proves (1). This works equally
with an inclusion-maximal packing, with its own size substituted for nu_s.
For even G, the singleton-edge subgraph of the resulting partition is even;
replace it by simple cycles without increasing the number of pieces.

For (2), take `R=tau(G)/n >= 90000` and `s=floor(sqrt(R))`. Then
`150s<=R/2` and `a_s<=3s/2`, so (1) gives

    nu_s >= (R-150s)n/a_s >= Rn/(3s) >= sqrt(R)n/3.

If F contains at most An edges, each edge of F meets at most one member of
an edge-disjoint biclique packing. Thus
`nu_s(G-F)>=nu_s(G)-|F|`, proving the robust fixed-s condition. A related
stability statement, again without assuming tau is monotone under deletion,
is `tau(G)<=150 s n+|F|` whenever `G-F` is `K_{s,s}`-free: decompose the
actual residual and make edges of F singletons.

## 3. Relation to known local sparsity

For a family of graphs, excluding some fixed `K_{s,s}` is equivalent to
having fixed constants A,epsilon>0 with `e(U)<=A|U|^(2-epsilon)` for every
vertex set of every family member. The forward implication is (7). For the
reverse choose s large enough that `s^2 > A(2s)^(2-epsilon)`; an embedded
`K_{s,s}` would violate the hypothesis on its 2s vertices. Consequently,
a condition saying the density of every large induced subgraph tends to zero
uniformly across a class does not automatically go beyond the existing CFS
local-sparsity class. The O(s) constant and packing-stability formulation are
the useful quantitative observations here, not a new qualitative universal
result.

## 4. A dense global-repacking escape

Take even N divisible by s and `G=K_{N,N}`, with `n=2N`. Partition both
sides into N/s blocks of s vertices; the `(N/s)^2` cross-block bicliques
partition all edges and are a maximum packing, since each uses s^2 edges.
Resolving each of these fixed bicliques separately costs exactly

    a_s (N/s)^2 = Theta_s(N^2)

pieces, even if each is optimized internally. In contrast, the cyclic
matching construction applied to the entire `K_{N,N}` gives exactly N/2
Hamilton cycles, and degree N at one vertex proves this is optimal even
among mixed cycle/singleton partitions. Thus

    tau(K_{N,N}) = N/2 = n/4,
    nu_s(K_{N,N}) = (N/s)^2.

For every fixed s, this is an explicit family with superlinear biclique
packing but linear unrestricted optimum. It demonstrates why charging each
biclique independently is not a universal global compression argument.

## 5. Verification and gap

`python3 Submission/BicliqueGlobal184Verify.py` checks (5)--(7) on every
labelled graph with at most five vertices for selected rectangular forbidden
bicliques and every vertex subset. It checks the exact cyclic matchings and
literal global edge partitions for many `K_{N,N}` and block sizes, including
both parity cases. These tests are finite falsification aids; the proofs
above establish the general statements. `Spec.lean` is untouched.

No argument above bounds the cost of globally repacking the bicliques when
`nu_s(G)` is superlinear for every fixed s. Conversely, the demonstrated
biclique abundance supplies no unrestricted lower bound on tau. A universal
O(n) proof or a genuine unrestricted superlinear counterfamily remains
missing.
