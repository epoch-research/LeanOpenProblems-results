import Submission.CoreCertLoop

/-! # Exact numerator and coordinate bounds at the centre -/

namespace E97Core
open Cert
set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option Elab.async false

private def centreOK (e : Row) : Bool := decide (|centerI e| < K ∧ |fI e| * 2^500 ≤ D*K^2)

private theorem centreChecks (b : Fin 22) : block centreOK b = true := by
  fin_cases b <;> decide +kernel

private theorem centre_ok (e : Row) : |centerI e| < K ∧ |fI e| * 2^500 ≤ D*K^2 :=
  of_decide_eq_true (blocks_sound _ centreChecks e)

theorem fI_bound (e : Row) : |fI e| * 2^500 ≤ D*K^2 := (centre_ok e).2

theorem centerI_bound (i : Row) : |centerI i| < K := (centre_ok i).1

end E97Core
