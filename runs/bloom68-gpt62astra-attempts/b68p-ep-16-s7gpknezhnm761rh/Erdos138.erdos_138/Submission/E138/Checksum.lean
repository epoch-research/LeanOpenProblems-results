import Submission.E138.ChecksumReturn
import Submission.E138.ChecksumSchedules

/-! # Return checksums: public interface

All declarations below are imported under `E138.Checksum`.

* `value B` is the weighted sum; `word z` uses `B = base k = 10*k^2+10`.
* `triple` gives integer cross-multiplied collinearity on any three slots at
  the same level. `return_pairs` also compares displacements between distinct
  pairs of equal checksums. Only canonical, mod-affine digits and ordered
  periods are needed. `exists_normalized_affine_on_level` gives a real line
  for the normalized points on an entire level.
* `aggregate_bounds`, `radius_le_poly`, `word_mem_slowWords` and
  `card_slowWords` cover the slow words given a signed lift and its
  single-wrap quotient statement. The cost is `2*200^m * Q^2 * (k+1)^(5*m)`
  for any positive common upper bound `Q` of the periods.
* Alternatively `word_mem_slowCover` / `card_slowCover` take an existing
  finite family of wrap words, e.g. the one provided by modular motion.

There are no assumptions of primality, coprimality, or analytic regularity,
and no dependency on a choice of modular path construction.
-/
