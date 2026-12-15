import Submission.Erdos68FixedPointData

/-! Kernel-checked chunks 1 through 5 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 1: exact state transition 0 to 2500. -/
theorem chunk1 : roundedAdvance weight modulus 0 2500 state0 = state1 := by
  decide +kernel

/-- Chunk 2: exact state transition 2500 to 5000. -/
theorem chunk2 : roundedAdvance weight modulus 2500 2500 state1 = state2 := by
  decide +kernel

/-- Chunk 3: exact state transition 5000 to 7500. -/
theorem chunk3 : roundedAdvance weight modulus 5000 2500 state2 = state3 := by
  decide +kernel

/-- Chunk 4: exact state transition 7500 to 10000. -/
theorem chunk4 : roundedAdvance weight modulus 7500 2500 state3 = state4 := by
  decide +kernel

/-- Chunk 5: exact state transition 10000 to 12500. -/
theorem chunk5 : roundedAdvance weight modulus 10000 2500 state4 = state5 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
