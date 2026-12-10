import Submission.EG.SimFamilyDense
import Submission.EG.SimFamilyLow

/-! # Multi-core compression and lifting

* `EG.SimFamily.compose` handles arbitrary intercore contacts, assuming a
  simulation on each possible current input. `compose_with` permits a custom
  forward invariant. `compose_separated` needs just the original simulations
  when all contact sides lie in a common exterior set.
* `EG.SimFamily.Compression` bounds the surviving vertices of each core and
  the whole edge count, and preserves the exterior. `.order` adds the vertex
  allowances; `.lift` lifts a `Cover` at the sum of the fees. `.liftWith` also
  admits additional exterior edges. All residual rates hold for the *same*
  spent set.
* `EG.SimFamily.sparseIntercore` applies `HasCompression` on a sparse part
  of the remainder when cores cover the vertex set.
* `EG.lowCompression_of_coreCompress` instantiates the simultaneous shell
  contract with the constants of the single-core contract.
-/
