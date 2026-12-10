/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/

/- Ported to Lean 4.33.1 for Submission: local imports reuse SevenColoring;
metric distance names are qualified where needed. See README.md for provenance. -/


import Submission.LowerBound.PartsGadgetHardVerification
import Submission.LowerBound.PartsGadgetMiddleData

/-! Kernel verification of the two normalized second-stage coloring trees. -/

namespace HadwigerNelsonBounds

/-- The middle-color normalized second-stage certificate checks by reduction. -/
theorem partsGadgetMiddleCertificate_verifies :
    partsGadgetMiddleCertificate.Verifies := by
  decide

end HadwigerNelsonBounds
