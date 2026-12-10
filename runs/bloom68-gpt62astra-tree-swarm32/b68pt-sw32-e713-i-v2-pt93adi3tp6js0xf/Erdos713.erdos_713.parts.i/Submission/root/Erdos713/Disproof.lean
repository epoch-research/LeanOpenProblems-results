import Submission.Erdos713.Endgame
import Submission.Erdos713.NativeContain
import Submission.Erdos713.PathSamples

/-! # A bipartite forbidden graph without a pure power equivalent

The high-density examples are blowups of the polarity graphs in characteristic two.
If every decorated forbidden graph had a power equivalent, their extremal numbers
would stay high also at intermediate orders. Cleaning a dense host and recovering the
quotient order from its incidence structure rules this out.
-/
namespace Erdos713.BoolNet
open E713

/-- Failure of the asserted asymptotic for at least one finite bipartite graph. -/
theorem not_all_pure : ¬ AllPure :=
  no_pure_of_rich (k := 2000) (by decide) (force_of_samples test 2000 (samples_from_graph test 2000 (by decide))
    fun _ _ _ data => data.contained)

end Erdos713.BoolNet
