import Submission.Erdos68FixedPointBatch01

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 11 through 15 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 11: exact state transition 25000 to 27500. -/
theorem chunk11 : roundedAdvance weight modulus 25000 2500 state10 = state11 := by
  decide +kernel

/-- Chunk 12: exact state transition 27500 to 30000. -/
theorem chunk12 : roundedAdvance weight modulus 27500 2500 state11 = state12 := by
  decide +kernel

/-- Chunk 13: exact state transition 30000 to 32500. -/
theorem chunk13 : roundedAdvance weight modulus 30000 2500 state12 = state13 := by
  decide +kernel

/-- Chunk 14: exact state transition 32500 to 35000. -/
theorem chunk14 : roundedAdvance weight modulus 32500 2500 state13 = state14 := by
  decide +kernel

/-- Chunk 15: exact state transition 35000 to 37500. -/
theorem chunk15 : roundedAdvance weight modulus 35000 2500 state14 = state15 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
