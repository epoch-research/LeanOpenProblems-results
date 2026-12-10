import Submission.Peel713
import Submission.Hereditary713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The one-sided detector's rough cap is already a theorem. For this
specialisation only W and the D9 covered-pair estimate remain inputs. -/
namespace Erdos713.Peel
open SimpleGraph
open scoped Classical

theorem near_peak_oneSide (hW : UniformW OneSide.F) (hc : UniformCoverage) : NearPeak OneSide.F := by
  obtain ⟨C,hC,hcap⟩ := OneSide.hereditary_cap
  exact near_peak OneSide.F hC.le hcap hW hc

end Erdos713.Peel
