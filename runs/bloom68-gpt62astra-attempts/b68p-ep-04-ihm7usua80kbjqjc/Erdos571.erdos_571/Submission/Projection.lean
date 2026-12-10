import Submission.PolySpec
import Submission.ProjChart

/-! # Projection of the polynomial incidence constraints

Use the product of the relations for all pivot charts. Injectivity of the points
ensures that at least one chart applies, so at least one factor vanishes.
-/

namespace E571.Poly

open Fintype Finset MvPolynomial ProjectionProof

/-- The incidence constraints project into a proper polynomial hypersurface. -/
theorem projection : Projection := by
  classical
  intro A X Z J S _ _ _ _ _ hc pt key
  choose P hn hv using fun e : Z ↪ Mon X Z => chart_relation hc pt key e
  refine ⟨∏ e, P e, Finset.prod_ne_zero_iff.mpr (fun e _ => hn e), ?_⟩
  intro L _ _ c y hx ht
  obtain ⟨e, he⟩ := exists_pivot (fun z i => y (pt z i)) hx
  change aeval (Sum.elim c (fun s => y (key s))) (∏ e, P e) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (mem_univ e) (hv e c y he ht)

end E571.Poly
