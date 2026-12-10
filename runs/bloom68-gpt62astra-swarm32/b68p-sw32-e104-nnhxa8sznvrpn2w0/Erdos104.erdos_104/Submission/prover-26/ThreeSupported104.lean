import Submission.ThreeSupportExtract104
import Submission.ThreeSupportJoin8
import Submission.NoAbel15

/-! # Three supported primary roles: uniform subquadratic estimate -/

namespace Erdos104.ESCapture.ThreeSupport

/-- For each support degree and each prescribed saving, all sufficiently large marked
arrays with genuine unit-circle incidences and the three unary supports satisfy the saving.
The supports, their irreducible components and real coefficients may vary with the array. -/
theorem three_supported : SupportedSampling.UniformEstimate :=
  uniform initial8 extract (terminal8_of_noAbelLaw @Erdos104.Section.noAbelLaw)

end Erdos104.ESCapture.ThreeSupport
