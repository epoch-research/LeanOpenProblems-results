import Submission.Erdos68FixedPointBatch04

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 26 through 30 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 26: exact state transition 62500 to 65000. -/
theorem chunk26 : roundedAdvance weight modulus 62500 2500 state25 = state26 := by
  decide +kernel

/-- Chunk 27: exact state transition 65000 to 67500. -/
theorem chunk27 : roundedAdvance weight modulus 65000 2500 state26 = state27 := by
  decide +kernel

/-- Chunk 28: exact state transition 67500 to 70000. -/
theorem chunk28 : roundedAdvance weight modulus 67500 2500 state27 = state28 := by
  decide +kernel

/-- Chunk 29: exact state transition 70000 to 72500. -/
theorem chunk29 : roundedAdvance weight modulus 70000 2500 state28 = state29 := by
  decide +kernel

/-- Chunk 30: exact state transition 72500 to 75000. -/
theorem chunk30 : roundedAdvance weight modulus 72500 2500 state29 = state30 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
