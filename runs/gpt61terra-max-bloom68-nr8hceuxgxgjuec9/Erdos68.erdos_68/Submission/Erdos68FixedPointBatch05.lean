import Submission.Erdos68FixedPointBatch03

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 21 through 25 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 21: exact state transition 50000 to 52500. -/
theorem chunk21 : roundedAdvance weight modulus 50000 2500 state20 = state21 := by
  decide +kernel

/-- Chunk 22: exact state transition 52500 to 55000. -/
theorem chunk22 : roundedAdvance weight modulus 52500 2500 state21 = state22 := by
  decide +kernel

/-- Chunk 23: exact state transition 55000 to 57500. -/
theorem chunk23 : roundedAdvance weight modulus 55000 2500 state22 = state23 := by
  decide +kernel

/-- Chunk 24: exact state transition 57500 to 60000. -/
theorem chunk24 : roundedAdvance weight modulus 57500 2500 state23 = state24 := by
  decide +kernel

/-- Chunk 25: exact state transition 60000 to 62500. -/
theorem chunk25 : roundedAdvance weight modulus 60000 2500 state24 = state25 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
