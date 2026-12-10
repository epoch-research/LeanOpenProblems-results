import Submission.SparseStep
import Submission.SparseElementary

/-! # Sparse step and elementary cleanup for cycle partitions

* `EG.sparseStep` gives the large-order step at density `n² / log(2n)⁶`.
* `EG.Sparse.balanced_separator` is the underlying finite separator theorem.
* `EG.elementaryParts` and `EG.elementaryParts_log2n` give the all-orders
  cleanup bound with absolute constant `4`.
-/
