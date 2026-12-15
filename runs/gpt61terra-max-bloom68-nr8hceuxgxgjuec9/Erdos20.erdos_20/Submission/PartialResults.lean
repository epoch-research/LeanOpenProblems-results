import Submission.LowerBound
import Submission.ExactTwoThree
import Submission.RankTwo.Sharp.SharpWitness

/-!
# Erdős 20: partial results

This entry point imports the following results:

* `Erdos20Analysis.finite_threshold_iff` reduces positive-rank,
  positive-threshold assertions to finite ground types.
* `Erdos20FiniteLemma.target_iff_finite_sunflower_conjecture` gives an
  unconditional exact equivalence for the exponential statement;
  `Erdos20LowerBound.target_iff_hard_finite_cases` restricts it to `k ≥ 3`.
* `Erdos20FiniteLemma.f_le_factorial_mul_pow` and `Erdos20LowerBound.k_le_f`
  give the classical factorial upper bound and a lower bound for positive rank.
* `Erdos20Analysis.f_eq_k_of_le_two` and `Erdos20Analysis.f_rank_one` give
  exact values.  `Erdos20ExactTwoThree.f_two_three_eq_seven` proves `f 2 3 = 7`;
  `Erdos20TriangleCounterexample.six_edge_counterexample` supplies the sharp
  lower-bound example (the six edges of two disjoint triangles).
* The rank-zero results explain a `Set.ncard` pathology that makes the
  positive-rank assumption in the reduction necessary.

## All-petal rank-two bounds

Let `d = k - 1` and `CH(d) = d^2 + (d / 2) * (d / ((d + 1) / 2))`, with
natural-number subtraction and division (including division by zero).  For
`k ≥ 1`, `Erdos20RankTwoAll.f_two_bounds_all_positive` proves

```
CH(d) + 1 ≤ Erdos20.f 2 k ≤ d * (2 * d + max 2 (k - 2)) / 2 + 1.
```

For every `k`, `f_two_le_both_quadratics` also bounds `Erdos20.f 2 k` by the
minimum of that upper endpoint and `d * (2 * (k - 2) + 1) + 1`.  For `k ≥ 4`,
`f_two_le_three_halves` simplifies the first endpoint to
`d * (3 * d - 1) / 2 + 1`.  The case `k = 0` is exact by `f_zero_petal`.
The sharp Chvátal–Hanson upper graph theorem is proved as
`Erdos20SharpRankTwo.graph_card_le_chvatal_explicit`.  Together with the
lower examples, `Erdos20SharpRankTwo.f_two_eq_explicit` proves the exact
value `f 2 k = CH(k - 1) + 1` for `k ≥ 1`; for `k = 0`, `f 2 0 = 0`.
In particular, `f 2 3 = 7`, `f 2 4 = 11`, and `f 2 5 = 21`.

The general Erdős 20 conjecture remains unproved in this submission.  These
results neither prove nor disprove it; the declarations in `Submission.Spec`
are left unchanged.
-/
