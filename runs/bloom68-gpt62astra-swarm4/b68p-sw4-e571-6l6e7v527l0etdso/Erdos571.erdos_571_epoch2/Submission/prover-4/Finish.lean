import Submission.LiftPattern
import Submission.Realized
import Submission.UpperConcrete

/-!
# Upper and lower bounds for the anchored construction

A template has `a` nonroots and `b` edges and realizes excess `x = 1 - a/b`.
The lift subdivides each edge into `k` edges, and attaches an anchor to each
old nonroot. The new counts give excess `1 / (k + 1 - x)`. On positive powers
of the template the upper estimate at that exponent follows from packed path
routing in the host. The polynomial construction gives the lower estimate for
one sufficiently large power. The induction on rationals uses the decrease
of the numerator on taking a predecessor for this transformation.
-/

namespace Erdos571.Anchor

theorem realized_step (x : ℚ) (hx : 0 ≤ x) (h1 : x < 1) (ih : Realized x)
    (k : ℕ) (hk : 0 < k) : Realized (1 / ((k : ℚ) + 1 - x)) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply stepFromCounts ih h
  intro R A B _ _ _ _ D γ old
  refine ⟨liftPattern D γ h, liftPattern_good D γ h, ?_⟩
  intro t ht
  apply (powerUpper_iff_uniform _ _).mpr
  have H := upper_transform (D.power t) ((liftPattern D γ h).power t) (h+1) (x : ℝ)
    (Nat.succ_pos h) (by exact_mod_cast hx) (by exact_mod_cast h1) (γ.power_isBipartite t)
    ((powerUpper_iff_uniform _ _).mp (old t ht))
    (fun G _ _ _ hp hc => liftPattern_contained D γ h t G (packed_model γ h t ht hp hc))
  simpa using H

end Erdos571.Anchor
