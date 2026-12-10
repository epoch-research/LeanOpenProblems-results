import Submission.Peel713BookCount
import Submission.Book713.Energy
import Submission.Book713.Consequences

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Actual book control at the ambient peeling scale and at the base extraction
scale. No finite control, counting, or stability hypotheses remain. -/
namespace Erdos713.Peel
open Filter Finset SimpleGraph
open scoped Classical

/-- Uniform over all remainder orders, including order zero. -/
theorem actual_uniformCoverage : UniformCoverage :=
  uniformCoverage_of_book fun r hr => eventually_atTop.mp
    (Book713.eventually_coverage_of_finiteControl (@Book713.finiteControl) r hr)

end Erdos713.Peel
