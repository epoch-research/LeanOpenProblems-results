import Submission.QuadMixed2
import Submission.QuadMixed3

/-!
# The finite mixed packet rows in rank four

The interface is `Erdos1020.Blocks.row4_2_5`, `row4_2_81`, `row4_3_27`, and
`row4_3_28`, in the same namespace. Build with `lake build Submission.QuadMixed`.

A catalogue entry is a sorted quadruple, with a virtual last point for a link.
`lower_present` lifts the two shiftedness assumptions and the core-extension
assumption to downward closure in this one catalogue. In a matching record
(`legal`) the link and all the core rows cannot all be present. For each row
not already dominated by a required generator, take the complement of its
upward cone; the **union** of those complements is a valid upper envelope.
In particular, explicit disjoint rows from a residual diagonal of the finite
replay can certify a cone deletion, without running the diagonal search in Lean.

The source search is the independently replayed `r4finite` mixed packet search.
For two blocks, packet choices and splits from `mixed2.cert.gz` are interleaved;
852 distinct matching witnesses suffice. For three blocks, rather than copying
the per-placement search in `mixed3.cert.gz`, we use its candidate splits to
construct a shared family-decision forest *before* any ordinary block is named.
The forest has 2557 records and uses 949 distinct matching witnesses.
`Mixed.reduce3` reduces the problem to 751 numerical upper envelopes. Each
must work for every packet placement under that envelope.

Here is the identity used to avoid expanding those placements. In a fixed
class of rows let `t` be its size, `h` the number inside `W`, `u_i` the number
avoiding ordinary block `i`, and `v_i` the number inside `W ∪ i`. Then

* `width3 + ∑ u_i + h = t + ∑ v_i`, and
* `width2 + 2 ∑ v_i = ∑ u_i + 3 h`.

Apply this once to the allowed links and once to the certainly missing quads.
Thus each endpoint's surplus is a constant plus a sum of three block costs.
A table of integer vertex prices lower-bounds a block cost by the sum of its
four prices. Summing for three disjoint blocks uses every price outside `W`
exactly once. A block failing either price test is **not** assumed paid: the
checker anchors it and checks every possible remaining pair. Only 535 of the
249648 block entries across the terminal envelopes need that fallback.
Correctness does not require the prices to solve an LP, or the external search
to have made optimal (or even useful) splits.

All numeric witnesses are in the modules. Table expansion only produces data;
the geometry, matching records, case coverage, budgets and comparison checks
are proved in the kernel.
-/
