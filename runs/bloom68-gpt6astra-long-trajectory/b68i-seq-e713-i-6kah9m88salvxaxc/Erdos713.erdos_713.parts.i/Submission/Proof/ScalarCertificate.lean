import Submission.Proof.ScalarCert0
import Submission.Proof.ScalarCert1
import Submission.Proof.ScalarCert2
import Submission.Proof.ScalarCert3
import Submission.Proof.ScalarCert4
import Submission.Proof.ScalarCert5
import Submission.Proof.ScalarCert6
import Submission.Proof.ScalarCert7
import Submission.Proof.ScalarCert8
import Submission.Proof.ScalarCert9
import Submission.Proof.ScalarCert10
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem all_checked : (histograms 10 10).all (fun t => decide (Valid t)) = true := by
  have hh := all_cons 9 10 [] (by
    intro a ha
    interval_cases a
    · simpa only [List.nil_append] using check_0
    · simpa only [List.nil_append] using check_1
    · simpa only [List.nil_append] using check_2
    · simpa only [List.nil_append] using check_3
    · simpa only [List.nil_append] using check_4
    · simpa only [List.nil_append] using check_5
    · simpa only [List.nil_append] using check_6
    · simpa only [List.nil_append] using check_7
    · simpa only [List.nil_append] using check_8
    · simpa only [List.nil_append] using check_9
    · simpa only [List.nil_append] using check_10
  )
  simpa only [List.nil_append] using hh
/-- Universal scalar integer certificate for every ten-bin histogram of total ≤10.
The full-support K3,3 case is included in the same table, not an assumed exception. -/
theorem valid_histogram (h : List ℕ) (hl : h.length = 10) (hs : h.sum ≤ 10) : Valid h := by
  exact of_decide_eq_true (List.all_eq_true.mp all_checked h (mem_histograms.mpr ⟨hl,hs⟩))
end Density160.Scalar
