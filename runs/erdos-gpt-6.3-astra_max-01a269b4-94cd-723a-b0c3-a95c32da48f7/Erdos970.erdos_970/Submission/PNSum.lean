import Submission.PNDef
import Submission.PNSumSW
import Submission.PNSumShift

/-! Application of the smoothed Perron and L-function bounds to the two
summatory estimates needed by the sieve. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Filter Finset

theorem lio_of_bounds (hh : RampBound) (hz : ZeroBound) (hr : RegBound) : Lio := by
  intro A
  obtain ⟨k,_,hb⟩ := sharp hh A 0
  filter_upwards [hb, sharpT_atTop.eventually (nice_lio hz hr k)] with x h hn
  have hsum : Complex.ofReal (∑ n ∈ seg x, (ArithmeticFunction.liouville n : ℝ)) =
      ∑ n ∈ seg x, lioSeq n := by simp [lioSeq]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum]
  exact h lioSeq small_lio hn

/-- Both quantitative summatory results follow from the analytic interfaces. -/
theorem summatory (hh : RampBound) (hz : ZeroBound) (hr : RegBound) : SW ∧ Lio :=
  ⟨sw_of_bounds hh hz hr, lio_of_bounds hh hz hr⟩

end E970.PN
