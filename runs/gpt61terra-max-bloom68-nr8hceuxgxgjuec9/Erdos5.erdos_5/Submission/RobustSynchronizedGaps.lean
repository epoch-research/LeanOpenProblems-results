import Submission.SyncAmplification5.RobustSequences

/-!
# Robust quantitative synchronized prime gaps (partial result)

This module makes `SyncAmplification5.robust_quantitative_initial_strict`
available through `Submission`. It is supporting work, **not** the full
all-`C` Erdős 5 conjecture and not a disproof of it.

For a fixed finite family of scales satisfying the theorem's tower domination
and nonzero logarithmic-ratio hypotheses, a positive endpoint `c` is chosen
before `C`, the divergent control function `g`, and the positive modulus
sequence `q`. The conclusions apply to `0 ≤ C ≤ c` only; the endpoint may
depend on the scale family. For an empty family, the scale-indexed
prime-gap and count assertions are vacuous.

The common positive gap parameters grow strictly and satisfy the stagewise
divisibility and binary-cofactor bounds. At each matched scale they are actual
consecutive-prime gaps with a quantitative lower count. The corresponding
normalized-gap limits are `C / L s` (see the imported theorem for its exact
quantifiers and all hypotheses).
-/
