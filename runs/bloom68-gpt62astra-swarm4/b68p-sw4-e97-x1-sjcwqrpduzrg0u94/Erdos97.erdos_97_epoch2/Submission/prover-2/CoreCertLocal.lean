import Submission.CoreCertBlocks

/-! # Exact bounds for the polynomial residual and centre coordinates -/

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
set_option Elab.async false
namespace E97Core

theorem centerI_bound : ∀ r : Row, |centerI r| < K := by
  apply Cert.byBlocks
  intro q
  fin_cases q <;> decide +kernel

theorem fI_bound : ∀ e : Row, |fI e| * 2^500 ≤ D*K^2 := by
  apply Cert.byBlocks
  intro q
  fin_cases q <;> decide +kernel

end E97Core
