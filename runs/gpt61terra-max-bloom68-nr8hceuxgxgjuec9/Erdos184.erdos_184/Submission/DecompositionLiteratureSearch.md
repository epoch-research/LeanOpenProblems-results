# Local search: universal cycle-and-edge decompositions

## Bottom line and scope

No already-proved universal `O(n)` edge-partition theorem, and no general theorem converting Pyber's cover into such a partition, was found in the local resources. This is a statement about the search, not a proof that no later theorem exists. The local arXiv corpus has **476,636** metadata records, and its latest metadata update is **2022-07-15**. The specification cites Bucić–Montgomery, *Towards the Erdős–Gallai Cycle Decomposition Conjecture*, arXiv:2211.07689 (November 2022); neither that article nor its abstract is present locally. Therefore the results below do not establish the present-day global state of the art, and the 2014 `O(n log log n)` result is not asserted to be the best result after the corpus cutoff.

The search covered the entire `/corpus/metadata.jsonl`, targeted case-insensitive and multiline searches of all `/corpus/src` text sources (including authors, alternate names, cycle/edge/decomposition/partition/cover phrases, and 1985 Pyber), `/opt/lean-pool`, `/opt/tauceti`, `/opt/pristine/packages/mathlib`, and text documents and Lean files across `/opt` and `/workspace`. A filesystem inventory found 594,847 source files, all `.tex`; the searches also covered all extensions, but no bibliography files were present for the main papers. The main positive results and candidate references were read in context.

## Exact Lean content

* `/workspace/leanproject/Submission/Spec.lean:22-40` asks for edge-disjoint subgraphs each either connected 2-regular or one-edge, with one uniform big-O-linear bound for **every** finite simple graph.
* `/workspace/leanproject/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean:33-39` defines `IsDecomposition` by pairwise disjoint edge sets whose union is `G.edgeSet`. In mathlib's `Combinatorics/SimpleGraph/Subgraph.lean:135-140`, `H.coe` is a graph on `H.verts`, not necessarily all ambient vertices. Thus the cycle pieces need not be spanning. The one-edge case can have isolated vertices, but they can be trimmed.
* The pre-existing `/workspace/leanproject/Submission/Independent184.lean:690-753` proves that the proposition is equivalent to the classical fixed-constant cycle/edge partition formulation. Both that file and `Counterexample.lean` compile; their printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` dependency in those checks. This proves the equivalence, **not** the conjecture. `Spec.lean` was not edited.

Write `tau(G)` for the minimum number of cycles and singleton edges in an edge partition, and `kappa(G)` for the analogous covering minimum, where overlaps are allowed. The specification is `tau(G) <= C|V(G)|` for some absolute `C`.

## Primary-source quotations and precise hypotheses

1. **Pyber's cover and its dependency.** Simonovits–Szemerédi's survey, `/corpus/src/1912.02068/SimSze9.tex:3349-3359`, states (Pyber 1985):

   > "Every graph on $n$ vertices can be edge-covered by $n-1$ cycles and edges."

   The same passage says the crucial tool in Pyber's proof was Lovász's path-and-cycle result. The survey explicitly distinguishes overlapping covers from disjoint coverings in lines 3328–3331. The original Pyber paper itself was not located.

2. **Cover is not decomposition.** Conlon–Fox–Sudakov (CFS), *Cycle packing*, `/corpus/src/1310.0632/1310.0632.tex:18-22`, states the desired `O(n)` decomposition as an Erdős–Gallai conjecture and says:

   > "More progress has been made on the corresponding covering problems, where we no longer insist that the edges of the paths and cycles have to be disjoint."

   It attributes the `n-1` cover to Pyber. Independently, Korándi–Krivelevich–Sudakov, `/corpus/src/1404.3306/1404.3306.tex:14`, says: "The covering part was proved by Pyber ... in the 1980s, but the partitioning part is still open." The ellipsis omits only the citation.

3. **Lovász gives paths, not just cycles and single edges.** CFS `:10-14` states:

   > "Every graph on $n$ vertices can be decomposed into at most $\frac{n}{2}$ paths and cycles."

   Decomposing the paths into their individual edges can cost quadratic many pieces. E.g. Walecki gives `n/2` Hamilton paths that partition `K_n` for even `n`; splitting them individually produces `n(n-1)/2` singletons. The path theorem thus does not prove the specification.

4. **General upper bound actually proved in the available source.** CFS `:25-30` proves `O(n log log d)` cycles and singleton edges for average degree `d`, hence `O(n log log n)` for simple graphs (use the usual harmless adjustment at small `d`). The proof at `:53-108` uses a Pósa-type small-neighborhood lemma, an edge partition of circumference-`t` graphs into pieces with total order at most `3n-6`, and an `O(n)`-cycle packing that leaves at most `n^{1.9}` edges; iteration lowers average degree from `d` to `d^{9/10}` in `O(n)` cycles per round. The residual edge bound is superlinear and the number of rounds is `O(log log d)`.

5. **Positive restricted linear theorems.** CFS `:43-45` proves `O(alpha^{-12} n)` when `alpha>0` and `delta(G) >= alpha n`; `:282-286,319-323` proves `O(n/d)` for `d>0` and `d`-cut-dense graphs, meaning `e(A,B)>=d|A||B|` for every vertex partition `A,B`. At `:212-216,232-234` it proves `O(n)` for fixed constants `0<epsilon<1<=gamma` when each `v`-vertex induced subgraph has at most `gamma v^{2-epsilon}` edges; the implied constant depends on `epsilon,gamma`. CFS `:37-39` proves a uniform `O(n)` theorem **asymptotically almost surely** for `G(n,p)`, not every graph.

   Girão–Granet–Kühn–Osthus, *Path and cycle decompositions of dense graphs*, J. London Math. Soc. 104 (2021), 1085–1134, doi:10.1112/jlms.12455, `/corpus/src/1911.05501/Introduction.tex:117-124`, improves the minimum-degree case: for every fixed `alpha,eta>0`, all sufficiently large graphs with `delta(G) >= alpha n` have at most `(3/2+eta)n` cycles and edges. The proof uses Szemerédi regularity, sparse random edge reservoirs and a robust-expander Hamilton-decomposition result (`Introduction.tex:178`, `Proof_of_Main_Theorems.tex:14-53`); a bounded-congestion parity correction retains linear minimum degree (`Concluding_Remarks.tex:14-32`). Its `:61-83` explicitly distinguishes the general conjecture from the Pyber cover. This local source explicitly states that the general problem was open; its metadata update is 2022-02-09, and it says nothing about later work.

   The same paper states another precise special case in `/corpus/src/1911.05501/Concluding_Remarks.tex:105-109`: for every fixed `eta,p>0` there are `epsilon,n0>0` such that an Eulerian `n>=n0` graph weakly-`(epsilon/log log n,p)`-quasirandom has a partition into at most `Delta(G)/2+eta*n` cycles. Here weak quasirandomness means `e(A,B)>=p|A||B|` for every vertex partition `A,B` with both sides at least the stated fraction of `n` (`Introduction.tex:126`). The paper says this follows from CFS and its other arguments; the local TeX contains only a commented proof sketch. Replacing `epsilon/log log n` with a fixed `epsilon` is explicitly a conjecture, and the paper proves that this apparently restricted fixed-scale statement is **equivalent** to the full Erdős–Gallai problem (`Introduction.tex:158-166`, `Concluding_Remarks.tex:74-103`).

6. **Hajós is a conjectural dependency, not an available universal theorem.** `/corpus/src/1911.05501/Introduction.tex:44-48,61-68` states the conjecture that every `n`-vertex Eulerian graph has at most `floor((n-1)/2)` cycles. It proves/explains that linear cycle decomposability of Eulerian graphs is equivalent to the Erdős–Gallai problem, and the sharp Hajós conjecture would imply about `3n/2` cycles and edges. Among the located sources, Hajós is proved only for restricted cases: `/corpus/src/1706.04334/partial-3-trees.tex:5-24,92-95` includes treewidth at most 3, maximum degree 4, and planar Eulerian graphs.

7. **Other look-alikes.** The 1997 Erdős–Pyber theorem in `/corpus/src/1311.5027/epd9.tex` concerns edge partitions into *complete bipartite subgraphs*, not cycles/edges. Independently converting each biclique cannot prove the desired bound: if bicliques `(A_i,B_i)` cover `K_n`, then `sum_i (|A_i|+|B_i|) >= n log_2 n`. Indeed, independently delete a random side of each biclique; at most one vertex survives, and the expected survivor count is `sum_v 2^{-d(v)}` where `d(v)` counts incidences. AM–GM yields the inequality. Each `K_{a,b}` needs at least `max(a,b)/2 >= (a+b)/4` cycle/edge pieces, so any strategy decomposing an edge-partition of `K_n` biclique by biclique costs `Omega(n log n)`, although `K_n` itself has a linear decomposition.

   A paper at `/corpus/src/1811.08719/1811.08719.tex:5-20` claims a proof of the different cycle-double-cover conjecture; its stated result does not provide an O(n) cycle-count bound or an edge-disjoint partition, and its proof has not been independently verified here. Later `/corpus/src/2107.09756/5cuts.tex:25` still calls that separate conjecture widely open. Even a cycle double cover means every edge appears twice, not once.

No theorem with the requested universal bound was found in `/opt/lean-pool`, `/opt/tauceti`, or mathlib. The graph APIs have walks, subgraphs, degree, cycle and decomposition definitions; source-name/theorem-text searches found no CFS, Pyber or universal graph cycle/edge decomposition formalization.

## A positive strengthening of Pyber: exact fractional partitions

Pyber's cover **does** imply an exact *fractional* partition with a linear total weight. More precisely, for every graph `G`, there are nonnegative rational weights `x_P` on its simple cycles and single edges such that

```
sum_{P contains e} x_P = 1  for every edge e,
sum_P x_P <= n - c(G).
```

Here `c(G)` counts components including isolates. This is an exact weighted edge partition, but the weights need not be integers, so it is not the Lean specification.

There is a direct finite algorithm. Every subgraph `H` on the same vertex set has a Pyber cover of at most `n-c(H) <= n-c(G)` pieces, by applying the theorem separately to components. Give every edge capacity 1. For the current positive-capacity subgraph, take such a cover, write `m_e>=1` for the number of its pieces containing `e`, and put `delta = min_e capacity(e)/m_e`. Add weight `delta` to every piece of this cover and subtract `delta*m_e` from each corresponding capacity. No capacity becomes negative and at least one vanishes, so the algorithm terminates. Consider an edge saturated in the final round: it was present in every cover and therefore lost at least `delta` in each round. The sum of all round values of `delta` is at most 1. Consequently the final total weight is at most `(n-c(G))*sum(delta) <= n-c(G)`, while every edge has total weight exactly 1. This also follows by finite linear-programming duality, as observed in `/workspace/leanproject/Submission/LPGapResearch.md:12-44`.

The rounding gap is real. In a theta graph with three `u-v` paths of length `L>=2`, give each of its three cycles weight `1/2`: every edge is used exactly once fractionally, and the cost is `3/2`. The edge-count lower bound shows this is optimal, whereas any integral partition requires `L+1` pieces. Thus no universal multiplicative rounding bound `tau <= A*phi` can work, where `phi` is this fractional optimum. An additive `B*n` allowance is not ruled out, but by Pyber it would already imply the full conjecture.

There is also a parity-aware fractional bound: remove a spanning-forest `T`-join of at most `n-c(G)` edges to make all degrees even, fractionally partition the even remainder by the algorithm, and put weight 1 on each removed edge. The cost is at most `2(n-c(G))`, and the singleton weights satisfy every odd-cut/T-join inequality. The pre-existing note `LPGapResearch.md` gives a 4-regular family with `phi=phi_odd=2` but integral optimum `k+2`; see its Sections 1–2 and verifier. Even all singleton parity inequalities therefore do not supply a constant-factor integral rounding theorem.


## Why a generic cover-to-partition theorem would itself resolve the question

Any universal inequality `tau(G) <= A*kappa(G) + B*n`, with absolute nonnegative constants, combined with the componentwise Pyber bound `kappa(G) <= n-c(G)` would prove the specification. Conversely, a universal `C*n` decomposition theorem implies such an inequality (take `A=0, B=C`). Thus an existential `O(k+n)` rounding theorem is **equivalent in strength** to the target, given Pyber (an algorithmic claim may be stronger). No such proved theorem was found. A bound `tau <= A*kappa` or a bound depending only on the number of cover cycles and repeated edges is false, as follows.

* **A 6-cycle cover but no 11-piece partition.** In `K_{3,9}`, `n=12`. Its nine vertices on the 9-side have odd degree, so each needs a distinct singleton edge; every cycle has length at most 6. Since there are 27 edges, `s+c >= s+ceil((27-s)/6) >= 12` for all `s>=9`. Partition the 9-side into three groups of 3. In each `K_{3,3}`, use two 6-cycles (formed by matching offsets 0,1 and 1,2) as a cover, giving 6 cycles overall; or use one 6-cycle plus three singleton matching edges, giving an exact 12-piece partition. Hence Pyber's `n-1=11` cover bound cannot simply be promoted to the same partition bound.
* **Two cycles, one common edge, unbounded partition number.** For `k>=2`, take a chain of `k` triangles, adjacent triangles meeting at a single port, and add a shortcut between its two end ports. One cycle follows the direct side of every triangle and the shortcut, and another follows the two-edge side of every triangle and the shortcut. They cover the graph and share only that shortcut. If the shortcut is a singleton, each triangle requires at least one more piece. If it lies in a cycle, that cycle traverses every triangle by one of the two routes, leaving at least one edge per triangle; no residual cycle can cross a cut vertex or use the already-used shortcut. Thus `tau=k+1`, achieved by the `k` triangles plus the shortcut. Here the graph has `2k+1` vertices, so this is **not** a superlinear counterexample to the conjecture.
* A theta graph with three internally disjoint `u-v` paths of length `L>=2` has a double cover of only three cycles, but `tau=L+1`. Thus even a bounded-size exact two-fold cycle cover does not give a bounded-size partition without an additive vertex allowance.
* More generally, for odd `a`, the complete bipartite graph `K_{a,a^2}` has `n=a+a^2` and `tau=(3a^2-a)/2`: the `a^2` odd-degree vertices on the large side force `a^2` singleton pieces, and cycles have length at most `2a`; splitting the large side into `a` blocks of size `a`, and each `K_{a,a}` into one matching of singletons plus `(a-1)/2` Hamilton cycles, attains the lower bound. Therefore any uniform constant `C` must be at least `3/2`. The lower bound is also kernel-checked in `Independent184.lean:624-667`.

## A stronger obstruction to repairing covers independently

The following amplification was derived and finite instances independently checked during this search. It shows that even a very sparse and simple overlap pattern does not justify per-conflict repair.

Let `p=2k+1` be prime and `S={floor(p/8)+1,...,floor(p/4)}`. For `r in S` use the vertex set `Z/pZ` and define

* `A_r = (0,r,2r,...,2kr,0)`, a Hamilton cycle;
* `B_r = (0,2r,4r,...,2kr,0)`.

The two cycles share exactly the edge `{0,-r}`. Their union `H_r` is the preceding chain of `k` triangles plus its shortcut, hence `tau(H_r)=k+1`. For different `r`, the sets of cyclic edge-differences `{r,2r}` are disjoint up to sign: `r` lies in `(p/8,p/4]` and `2r` lies in `(p/4,p/2)`. Consequently the graphs `H_r` have pairwise disjoint edge sets even though all use the same `p` vertices.

Let `G` be their union, and put `t=|S|=Theta(p)`. The `2t` displayed cycles cover `G`; exactly `t` edges are repeated, each with multiplicity two, and the graph of edge-conflicts among the covering cycles is a matching of `t` edges. However, insisting on repairing each pair `H_r` separately costs exactly `t(k+1)=Theta(p^2)` pieces. Global repair can do much better: the edge-disjoint Hamilton cycles `A_r` give `delta(G)>=2t>=p/5` for prime `p>=41`, so the cited CFS minimum-degree theorem proves `tau(G)=O(p)`. This construction is not a counterexample to Erdős–Gallai; it proves that conversions must allow cycles to combine edges from distinct conflict groups.

`python3 /workspace/leanproject/Submission/CoverConversionSearchVerify.py` runs the rational saturation algorithm using an exhaustive exact cover oracle on all 1,100 labelled graphs with at most 5 vertices (397 runs used multiple rounds with that oracle). It also checks the `K_{3,9}` cover/partition and saturation, and the theta graphs of path lengths 2, 3, 5, 8; it enumerates all cycles and solves the exact partition DP for those theta graphs and for the chain blocks at `p=5,7,11,13`. It checks pairwise edge-disjoint groups, duplication, degree, and local quadratic costs for `p=17,31,41,53,79,101`. The infinite proofs are the arguments above, not the numerical checks. The verifier's cover oracles are exponential or example-specific, not a general efficient implementation of Pyber's theorem.

## Concrete routes that remain open

* **Fixed-fraction clearing target.** As proved in `/workspace/leanproject/Submission/CycleDecompositionPeelingResearch.md:13-25`, it would suffice to find absolute constants `C,B` and `rho<1` such that every `n`-vertex graph has at most `Cn` edge-disjoint cycles whose removal leaves at most `rho*n` vertices of degree greater than `B`. Make edges incident to the other vertices singletons, recurse on the at-most-`rho*n` remaining vertices, and the cost is at most `(B+C/(1-rho))*n`. This target is in fact equivalent to the conjecture. CFS's `n^{1.9}` residual-edge bound alone does not imply the bounded-degree/fixed-fraction condition.
* **Reservoir-routing route.** CFS `:301-316` proves a precise sufficient condition: a spanning subgraph `G'` of maximum degree `Delta`, every subgraph of which admits a `b*n` cycle/edge decomposition, and in which every pair of vertices `u,v` has at least `12*sqrt(ell*n)*Delta+2*ell*n` edge-disjoint paths of length at most `ell` from `N_{G'}(u)` to `N_{G'}(v)`, gives a `(2+ell/2+b)*n` decomposition. Its proof applies Lovász to the remaining edges, closes the few paths using the reservoir, and then decomposes the residual reservoir. A possible attack is to construct such reservoirs on suitably chosen residual pieces and charge their total order to deleted vertices. The missing universal structural/charging lemma is the hard unproved part; it cannot be assumed merely from global density.
* **Additional warning.** Every graph of fixed positive global edge density being linearly decomposable would already imply the full conjecture: adjoin a large disjoint clique to an arbitrary graph and restrict any decomposition back to its component. This does not follow from the existing minimum-degree theorem. The independently derived amplified example above also rules out an approach that repairs Pyber-style overlap components in isolation.
