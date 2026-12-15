# Erdős 647: independently packaged partial results

**Status: unresolved.** The files below prove necessary conditions and exact
reformulations only. They do **not** prove the existence or nonexistence of an
integer `n > 24` satisfying the specification. In particular, the calculation
at `n = 24` is not a witness because the specification requires `n > 24`.
`Spec.lean` and its two unfinished proofs are unchanged and are not imported.

Put `τ(m) = σ 0 m`, the number of positive divisors as defined by mathlib
(in particular `τ(0) = 0`), and write

```
Good(n) := (⨆ m : Fin n, (m : ℕ) + τ(m)) ≤ n + 2.
```

## Packaged results

* `Progress.lean` imports only `FormalConjecturesUtil` and contains the
  self-contained results from `Research647.lean`:
  * `Erdos647Research.sup_iff_offsets` proves, for every natural `n`,
    `Good(n) ↔ ∀ d, 1 ≤ d → d ≤ n → τ(n − d) ≤ d + 2`. All offsets up to
    `n` are included; offset zero is not.
  * `solution_24_exact` proves `⨆ m : Fin 24, m + τ(m) = 26`, attained at
    `m = 22`. `small_exact` classifies the good integers in `1 ≤ n ≤ 24` as
    `{1,2,3,4,5,6,8,10,12,24}`. `no_solution_through_120` excludes all
    `24 < n ≤ 120`.
  * `Erdos647More.witness_360360_dvd` proves `360360 ∣ n` whenever
    `24 < n` and `Good(n)`.
* `PrimeProgress.lean` imports `Submission.Progress`. For every such `n`,
  `Erdos647PrimeConsequence.witness_six_primes` proves that each of
  `n − 1`, `(n − 2)/2`, `(n − 3)/3`, `(n − 4)/4`, `(n − 6)/6`, and
  `(n − 12)/12` is prime. `witness_atleast_3603600` proves `3603600 ≤ n`;
  `no_solution_below_3603600` equivalently excludes `24 < n < 3603600`.
  `witness_necessary_conditions` packages the divisibility, lower bound and
  six prime requirements together. `necessary_conditions_not_sufficient`
  proves that they are not sufficient: `n = 19099080` satisfies all of them
  but fails `Good(n)` at offset 5, since `τ(n − 5) ≥ 8 > 7`.
* `Erdos647Bound.lean` and its `Erdos647Bound/` support files prove the
  stronger lower bound `10000350360 ≤ n` for every full witness. The proof
  checks 27,750 multiples of 360360 using the six-prime consequences and
  kernel-checked proper-divisor certificates; 17 exceptions are excluded by
  explicit divisor sets.
* `Bound3/Theorem.lean` and its support files extend the finite exclusion:
  every full witness is at least `10023418805400` (in particular, none lies
  below `10^13`). A periodic bit wheel and sparse factor/divisor certificates
  cover 27,787,264 additional multiples; all certificate checks are performed
  in the Lean kernel. This is a bounded exclusion, not a global proof.
* `RecordProgress.lean` imports `Submission.PrimeProgress`. Define the **full**
  weak-record predicate
  `R(q) := ∀ m ≤ 2q, m + τ(m) ≤ 2q + 4`. Its main exact equivalence is

  ```
  (∃ n > 24, Good(n)) ↔
    (∃ q > 11, Prime(q) ∧ Prime(2q + 1) ∧ R(q)).
  ```

  The forward and reverse witnesses correspond by `n = 2q + 2`. For prime
  `q > 11`, `τ(2q) = 4`, so `R(q)` asserts a genuine weak record. Any such
  record with `Prime(2q + 1)` has `180180 ∣ q + 1` and `1801799 ≤ q`.
  `no_witness_iff_restricted_sophie_predecessor` also shows that nonexistence
  is equivalent to every such restricted Sophie-Germain prime admitting an
  `m < 2q` with `2q + 4 < m + τ(m)`. It does not establish either side.
* `RecordBound.lean` applies the stronger finite bound to this equivalence:
  any qualifying record has `q ≥ 5011709402699`. Nonexistence is equivalent
  to the predecessor property restricted to that range and congruence class.
* `Audit.lean` imports the record and bounded-exclusion modules and prints
  the axiom dependencies of the main results and their helper lemmas.
  `Erdos647Bound/Audit.lean` and `Bound3/Audit.lean` separately check the
  bounded results.

Apart from the standard project import `FormalConjecturesUtil`, all imports
are within `Submission`; none depends on research/scratch modules or on the
unresolved specification.

## Verification

From `/workspace/leanproject` (the CPU affinity limits execution to four cores):

```sh
taskset -c 0-3 lake build +Submission.Progress +Submission.PrimeProgress \
  +Submission.RecordProgress +Submission.Erdos647Bound \
  +Submission.Bound3.Theorem +Submission.RecordBound +Submission.Audit
taskset -c 0-3 lake env lean Submission/Audit.lean
! rg -n '\b(sorry|admit|native_decide|axiom|unsafe)\b' \
  Submission/{Progress,PrimeProgress,RecordProgress,RecordBound,Audit,Erdos647Bound}.lean \
  Submission/Erdos647Bound Submission/Bound3
sha256sum Submission/Spec.lean
```

The search should report no matches; the axiom audit should report only the
standard `propext`, `Classical.choice`, and `Quot.sound` where needed (some
results have fewer or none). The original specification SHA-256 is
`bad22be4c68bae28db74b20a123222633528e1381bdf95c58a12379c91851adf`.
