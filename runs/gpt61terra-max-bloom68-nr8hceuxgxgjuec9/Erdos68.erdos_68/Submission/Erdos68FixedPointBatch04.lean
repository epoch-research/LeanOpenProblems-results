import Submission.Erdos68FixedPointBatch02

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 16 through 20 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 16: exact state transition 37500 to 40000. -/
theorem chunk16 : roundedAdvance weight modulus 37500 2500 state15 = state16 := by
  decide +kernel

/-- Chunk 17: exact state transition 40000 to 42500. -/
theorem chunk17 : roundedAdvance weight modulus 40000 2500 state16 = state17 := by
  decide +kernel

/-- Chunk 18: exact state transition 42500 to 45000. -/
theorem chunk18 : roundedAdvance weight modulus 42500 2500 state17 = state18 := by
  decide +kernel

/-- Chunk 19: exact state transition 45000 to 47500. -/
theorem chunk19 : roundedAdvance weight modulus 45000 2500 state18 = state19 := by
  decide +kernel

/-- Chunk 20: exact state transition 47500 to 50000. -/
theorem chunk20 : roundedAdvance weight modulus 47500 2500 state19 = state20 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
