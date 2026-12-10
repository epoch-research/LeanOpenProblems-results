import Submission.CircleChart
import Submission.RadiusIncidence

/-!
# Real charts for radius incidence

The circle chart takes the site polynomials of bidegree at most four to real
polynomials of bidegree at most eight, as required by `Erdos104.RadiusPair.Chart`.
-/

namespace Erdos104.RadiusPair

/-- A finite set on a circle of positive radius admits a single chart for all site pairs. -/
theorem chart_of_norm (r : ℝ) (hr : 0 < r) (A : Finset ℂ) (hA : ∀ a ∈ A, ‖a‖ = r) :
    Chart A := by
  obtain ⟨e, he, transfer⟩ := CircleChart.chart_transfer r hr A hA
  refine ⟨e, he, ?_⟩
  intro s q
  have hH : s.H q ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [s.deg_H q]; decide)
  obtain ⟨W, hW, hdeg, hswap, _, hzero⟩ :=
    transfer 4 (s.H q) hH (s.deg_H q).le (s.coeffdeg_H q)
  exact ⟨W, hW, hdeg, hswap, fun x hx y hy => (hzero x hx y hy).mpr⟩

end Erdos104.RadiusPair
