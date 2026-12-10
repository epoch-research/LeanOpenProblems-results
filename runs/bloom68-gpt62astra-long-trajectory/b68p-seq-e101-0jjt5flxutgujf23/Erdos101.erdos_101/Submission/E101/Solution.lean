import Submission.E101.Model.Descent
import Submission.E101.Camera.ChartHandoff
import Submission.E101.Bridge.Direction

/-! # Exclusion of quadratically dense capped four-diagrams

The finite source supplies an active, patch-liftable ergodic drawing. Gauge
descent forces algebraic periods on another active drawing. Its finite-rank
public ray chart is impossible: both the broad and the hyperplane cases give
dense additive tables contradicted by the finite capped redraws.
-/
namespace E101

theorem not_denseFailure : ¬ DenseFailure := by
  intro bad
  obtain ⟨gap,hg,t,periods⟩ := Model.Descent.periods_of_denseFailure bad
  obtain ⟨_,_,_,_,_,_,L,_⟩ := Camera.postCritical_chart t.D hg periods
  exact Bridge.Direction.no_public_camera L hg

end E101
