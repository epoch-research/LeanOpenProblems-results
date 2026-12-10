import Submission.WOptions713
import Submission.Peel713Eventually

set_option autoImplicit true
set_option relaxedAutoImplicit true
/-! The concrete single-packing estimate supplies the uniform W hypothesis in the peeling argument. -/

namespace Erdos713.Peel

/-- The uniform W estimate for the concrete one-sided detector. -/
theorem actual_uniformW : UniformW OneSide.F :=
  uniformW_of_eventually_options (@Route713.eventually_repeated_le_options)

end Erdos713.Peel
