import Submission.Erdos68FixedPointBatch05

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 31 through 35 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 31: exact state transition 75000 to 77500. -/
theorem chunk31 : roundedAdvance weight modulus 75000 2500 state30 = state31 := by
  decide +kernel

/-- Chunk 32: exact state transition 77500 to 80000. -/
theorem chunk32 : roundedAdvance weight modulus 77500 2500 state31 = state32 := by
  decide +kernel

/-- Chunk 33: exact state transition 80000 to 82500. -/
theorem chunk33 : roundedAdvance weight modulus 80000 2500 state32 = state33 := by
  decide +kernel

/-- Chunk 34: exact state transition 82500 to 85000. -/
theorem chunk34 : roundedAdvance weight modulus 82500 2500 state33 = state34 := by
  decide +kernel

/-- Chunk 35: exact state transition 85000 to 87500. -/
theorem chunk35 : roundedAdvance weight modulus 85000 2500 state34 = state35 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
