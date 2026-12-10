import Submission.ColorPatch
import Submission.Certificates

/-! Numerical thresholds for the multiscale coloring argument. -/

namespace Erdos74Proof

/-- The finite-spine bound for the neighborhood at the next dyadic stage. -/
def profileThreshold (j : ℕ) : ℕ :=
  (4 * colorRadius (j + 1) + 4) * (2 ^ (j + 3) + 1) ^ 2

/-- The finite certificate size at a dyadic stage. -/
def certificateThreshold (j : ℕ) : ℕ :=
  CertBound (profileThreshold j) (2 ^ j)

end Erdos74Proof
