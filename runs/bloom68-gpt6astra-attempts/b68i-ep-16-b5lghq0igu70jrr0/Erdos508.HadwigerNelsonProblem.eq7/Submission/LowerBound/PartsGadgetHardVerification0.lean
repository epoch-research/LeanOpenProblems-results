/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/

/- Ported to Lean 4.33.1 for Submission: local imports reuse SevenColoring;
metric distance names are qualified where needed. See README.md for provenance. -/


import Submission.LowerBound.PartsGadgetHardCasesData

/-! Kernel checks for hard-case certificate group 0. -/

namespace HadwigerNelsonBounds

theorem partsGadgetHardCertificate0_verifies :
    partsGadgetHardCertificate0.Verifies := by
  decide

theorem partsGadgetHardCertificate1_verifies :
    partsGadgetHardCertificate1.Verifies := by
  decide

theorem partsGadgetHardCertificate2_verifies :
    partsGadgetHardCertificate2.Verifies := by
  decide

theorem partsGadgetHardCertificate3_verifies :
    partsGadgetHardCertificate3.Verifies := by
  decide

end HadwigerNelsonBounds
