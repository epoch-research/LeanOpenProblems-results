import Submission.Erdos68FixedPointData

/-! Kernel-checked chunks 6 through 10 of the finite fixed-point computation. -/

namespace Erdos68FixedPoint.Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Chunk 6: exact state transition 12500 to 15000. -/
theorem chunk6 : roundedAdvance weight modulus 12500 2500 state5 = state6 := by
  decide +kernel

/-- Chunk 7: exact state transition 15000 to 17500. -/
theorem chunk7 : roundedAdvance weight modulus 15000 2500 state6 = state7 := by
  decide +kernel

/-- Chunk 8: exact state transition 17500 to 20000. -/
theorem chunk8 : roundedAdvance weight modulus 17500 2500 state7 = state8 := by
  decide +kernel

/-- Chunk 9: exact state transition 20000 to 22500. -/
theorem chunk9 : roundedAdvance weight modulus 20000 2500 state8 = state9 := by
  decide +kernel

/-- Chunk 10: exact state transition 22500 to 25000. -/
theorem chunk10 : roundedAdvance weight modulus 22500 2500 state9 = state10 := by
  decide +kernel

end Erdos68FixedPoint.Cert100001
