import Submission.Erdos68FixedPointBatch06

/-! The two interleaved import chains cap peak memory for a clean build.

Kernel-checked chunks 36 through 40 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 36: exact state transition 87500 to 90000. -/
theorem chunk36 : roundedAdvance weight modulus 87500 2500 state35 = state36 := by
  decide +kernel

/-- Chunk 37: exact state transition 90000 to 92500. -/
theorem chunk37 : roundedAdvance weight modulus 90000 2500 state36 = state37 := by
  decide +kernel

/-- Chunk 38: exact state transition 92500 to 95000. -/
theorem chunk38 : roundedAdvance weight modulus 92500 2500 state37 = state38 := by
  decide +kernel

/-- Chunk 39: exact state transition 95000 to 97500. -/
theorem chunk39 : roundedAdvance weight modulus 95000 2500 state38 = state39 := by
  decide +kernel

/-- Chunk 40: exact state transition 97500 to 99999. -/
theorem chunk40 : roundedAdvance weight modulus 97500 2499 state39 = state40 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
