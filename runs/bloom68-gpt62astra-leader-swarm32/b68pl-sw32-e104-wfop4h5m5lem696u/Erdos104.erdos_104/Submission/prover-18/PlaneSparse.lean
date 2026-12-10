import Submission.ChartProjection
import Submission.PlaneTwoForms
import Submission.PlaneQuartic

/-! # Sparsity of classified plane rows

The two-form and quartic bounds have thresholds independent of the plane.
Taking their maximum lets us classify the actual plane of each row afterwards.
-/

namespace Erdos104.PlaneRows
universe u

/-- Every plane row obeys the same eventual bound, in either chart or on two forms. -/
theorem classified_sparse (cap : ∀ m, ∃ N, PairFrame.Law.{0,u} m N)
    (qc : ∀ d : ℕ, ∃ N, ∀ n ≥ N, ∀ (I : Type u) [Fintype I],
      QuarticRows.Row I n 8 → d * Fintype.card I < n^2) (d : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ (I : Type u) [Fintype I], Row I n → d * Fintype.card I < n^2 := by
  obtain ⟨NF, hF⟩ := two_forms cap d
  obtain ⟨NQ, hQ⟩ := qc d
  refine ⟨max NF NQ, ?_⟩
  intro n hn I _ R
  rcases ChartProjection.classify R.r R.s R.d R.nonzero with
    ⟨c, c', hc, hc', hcover⟩ | ⟨p, j, hirred, hdeg, hbounded, htop, hon⟩
  · apply hF n ((le_max_left NF NQ).trans hn) I R
    exact ⟨c, c', hc, hc', fun r e ↦ hcover _ (R.plane false r e)⟩
  · apply hQ n ((le_max_right NF NQ).trans hn) I
    refine R.quartic (j := j) p hirred hdeg hbounded htop ?_
    intro z hz
    simpa only [ord, ChartProjection.ordinate, LiftedQuartic.height, ChartProjection.height,
      starRingEnd_apply, star_pow] using hon z hz

end Erdos104.PlaneRows
