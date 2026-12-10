import Submission.EG.Stage
import Submission.EG.Fringe
import Submission.EG.Price
import Submission.EG.Induction
import Submission.EG.Separator

/-!
# A uniform linear bound for cycle and edge partitions

For sparse graphs the separator step also works hereditarily, so it pays for all
unused edges of the routing reservoir. For dense graphs, the local jobs and the
lift of an arbitrary partition of the smaller quotient share this reservoir.
Their additional cost is linear in the number of vertices removed, as required
by the order induction.
-/
namespace EG
open Filter

theorem sparse_step : SparseStep := sparseStep_of_sep balanced_separator

theorem dense_step : DenseStep := by
  obtain ⟨c, hc⟩ := sparse_cleanup sparse_step 640000
  let C : ℝ := max 0 c
  refine ⟨2 * (C + 30), ?_⟩
  filter_upwards [stage_dense, fringe_jobs, price_staged C (le_max_left 0 c)] with N stage fringe price
  intro S E hN hOn hDense
  obtain ⟨U, H, Z, col, R, I, G, O, st⟩ := stage S E hN hOn hDense
  obtain ⟨B, Q, M, hj⟩ := fringe hN st
  apply price hN hOn st hj
  intro F hF
  have hOnF : On F U := fun x y hxy => st.reservoir x y (hF hxy)
  obtain ⟨k, hd, hcost⟩ := hc U F hOnF (st.sparse.mono hF Finset.Subset.rfl)
  exact ⟨k, hd, hcost.trans (mul_le_mul_of_nonneg_right (le_max_right 0 c) U.card.cast_nonneg)⟩

theorem complete : CompleteBound := complete_of_steps sparse_step dense_step

end EG
