import Submission.SupportChecks

/-! Kernel-checked certificate for packet 1. Each reduction covers 32 rows. -/

namespace E97.Packet

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem packet1 (j : Fin 32) : ∀ k : Fin 32, chk 1 (slot j k) := by
  fin_cases j <;> decide +kernel

end E97.Packet
