import Submission.CoreCertSparse
import Submission.CoreCertLocal
import Submission.CoreCertB000
import Submission.CoreCertB040
import Submission.CoreCertB080
import Submission.CoreCertB120
import Submission.CoreCertB160
import Submission.CoreCertB200
import Submission.CoreCertB240
import Submission.CoreCertB280
import Submission.CoreCertB320

/-! # Kernel-checked bounds for the 337-dimensional integer witness

The inverse is checked row by row against validated sparse Jacobian columns.
Rebuilding this certificate requires only the Lean source files, not the
approximation library used to generate the candidate integers.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
set_option linter.style.longLine false
set_option Elab.async false

namespace E97Core
namespace Cert

private def allBlocks : Array (Array CheckedRow) := ⟨[rows000, rows040, rows080, rows120, rows160, rows200, rows240, rows280, rows320]⟩

/-- Select one of the certified rows. -/
def checked (r : Row) : CheckedRow :=
  (allBlocks.getD (r.val / 40) #[]).getD (r.val % 40) defaultRow

private theorem checked_index : ∀ r : Row, (checked r).index = r := by decide +kernel

end Cert

/-- Integer approximate left inverse, with scale `U`. -/
def bI (r : Row) : Row → ℤ := Cert.entry (Cert.checked r).entries

theorem bI_bound (r e : Row) : |bI r e| ≤ 2^198 * U :=
  (Cert.checked r).size_check e

theorem bjI_bound (r a : Row) :
    |(∑ e : Row, bI r e * jI e a) - (if r = a then U*D*K else 0)| * 2^200 ≤ U*D*K := by
  rw [Cert.sum_eq_dot]
  simpa only [bI, Cert.checked_index] using (Cert.checked r).product_check a

end E97Core
