import Submission.Proof.Work27.MicroForcing
import Submission.Proof.W31.ExtendedMain
import Submission.Proof.W31.Compact

/-! Direct caller with the actual analytic declarations. The lightweight forcing
module itself needs only W31.Paths and W18.Charge18. -/
namespace Pass31.Inner27

theorem actual_micro_forcing (A : ℝ) : MicroForcing A :=
  micro_forcing_of_parameters (select_parameters (m := Budget18.main)
    (Pass31.ordinaryMain_extended_gain 4 (by norm_num))
    (Pass31.compact_F_lower 4 (by norm_num)) Pass31.ordinary_path_support_bound A)

theorem actual_row_forcing (A : ℝ) : RowForcing A := (actual_micro_forcing A).rows

end Pass31.Inner27
