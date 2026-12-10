import Submission.Radial.MeansInvariant
import Submission.Radial.MeansGram
import Submission.Radial.MeansHilbert

/-! # Invariant means, scalar Gram feature maps, and orthogonal coefficients

* `Radial.existsIM` supplies an invariant scalar mean for any additive abelian group.
* `Radial.exists_gram_feature` realizes a symmetric positive semidefinite scalar kernel.
* `Radial.exists_rep_of_cross` realizes bounded stationary cross coefficients; the
  underlying `Radial.MeanHilbert` API preserves all simultaneous Gram entries.
-/
