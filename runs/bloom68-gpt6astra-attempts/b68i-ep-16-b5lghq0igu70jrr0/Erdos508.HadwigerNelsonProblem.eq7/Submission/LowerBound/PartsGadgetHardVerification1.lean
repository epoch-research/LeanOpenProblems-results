/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/

/- Ported to Lean 4.33.1 for Submission: local imports reuse SevenColoring;
metric distance names are qualified where needed. See README.md for provenance. -/


import Submission.LowerBound.PartsGadgetHardCasesData

/-! Kernel checks for hard-case certificate group 1. -/

namespace HadwigerNelsonBounds

theorem partsGadgetHardCertificate4_verifies :
    partsGadgetHardCertificate4.Verifies := by
  decide

theorem partsGadgetHardCertificate5_verifies :
    partsGadgetHardCertificate5.Verifies := by
  decide

theorem partsGadgetHardCertificate6_verifies :
    partsGadgetHardCertificate6.Verifies := by
  decide

theorem partsGadgetHardCertificate7_verifies :
    partsGadgetHardCertificate7.Verifies := by
  decide

end HadwigerNelsonBounds
