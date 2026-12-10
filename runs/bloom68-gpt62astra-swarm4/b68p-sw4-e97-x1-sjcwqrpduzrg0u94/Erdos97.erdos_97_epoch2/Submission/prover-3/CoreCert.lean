import Submission.CoreCertB07
import Submission.CoreCertB08
import Submission.CoreCertLocal
import Submission.CoreCertSupport

/-! # An integer preconditioner with its exact norm and defect bounds -/

namespace E97Core
namespace Cert

private def bRows : List CheckedRow :=
  bRows00 ++ bRows01 ++ bRows02 ++ bRows03 ++ bRows04 ++ bRows05 ++ bRows06 ++ bRows07 ++ bRows08

def rowAt (r : Row) := bRows.getD r.val witness000

private def indexOK (r : Row) := decide ((rowAt r).idx = r.val)

set_option maxRecDepth 8000 in
private theorem indexChecks (b : Fin 22) : block indexOK b = true := by
  fin_cases b <;> decide +kernel

theorem rowAt_idx (r : Row) : (rowAt r).idx = r.val :=
  of_decide_eq_true (blocks_sound _ indexChecks r)

end Cert

/-- Integer entries of the preconditioner, scaled by `U`. -/
def bI (r e : Row) : ℤ := Cert.unpack (Cert.rowAt r).words e

theorem bI_bound (r e : Row) : |bI r e| ≤ 2^198 * U := Cert.unpack_bound _ e

theorem bjI_bound (r a : Row) :
    |(∑ e : Row, bI r e * jI e a) - (if r = a then U*D*K else 0)| * 2^200 ≤ U*D*K := by
  unfold bI
  rw [Cert.sum_eq_dot]
  have h := (Cert.rowAt r).bound a
  simpa only [Cert.rowAt_idx, Fin.val_inj] using h

end E97Core
