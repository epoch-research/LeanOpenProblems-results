import Submission.PhysicalDictionary
open Filter Polynomial Erdos104.ScalarAxis
namespace Erdos104.FoldReadout
noncomputable section
variable {K E L : Type*} [Field K] [Algebra ℂ K] [Field E] [Algebra ℂ E] [Field L] [Algebra ℂ L]
def readSeries (t : ℝ) (z w : PowerSeries K) : PowerSeries K :=
  PowerSeries.C (algebraMap ℂ K (a t))*z+PowerSeries.C (algebraMap ℂ K (b t))*w
end
end Erdos104.FoldReadout
