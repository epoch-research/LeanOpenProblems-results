import Submission.PathInsert
import Submission.ForestWords
import Submission.ExactPaths

/-! # A bounded-endpoint-load partition into simple paths -/

namespace EGApprox
universe u
/-- All edges induced on an `n`-element client set partition into at most `n` vertex-simple
paths, with every vertex used at most twice as an endpoint. -/
theorem fewPaths : FewPaths.{u} :=
  EGPath.fewPaths_of_insertAt_and_forest (fun m ↦ EGPath.canInsertAt (Fin m) _) EGPath.forest_words
end EGApprox
