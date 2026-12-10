import Submission.QuarticCutoff
import Submission.QuarticGerms

/-! # Sparsity of coherent two-snapshot configurations on plane quartics -/

namespace Erdos104.QuarticRows
universe u

/-- Uniformly in the quartic, its actual positions and both proper snapshots,
only subquadratically many three-collinear marked records admit a common stationary
point and a genuinely moving designated endpoint. -/
theorem sparse (κ d : ℕ) : Sparse.{u} κ d := by
  apply cutoff _ κ d
  intro J V P hir hy hb ht
  obtain ⟨p,hp,dy,B,top,ev⟩ := QuarticGerms.quartic V P hir hy hb ht
  obtain ⟨j,hj,hc⟩ := top
  exact ⟨p,hp,dy,B,GenericSecant.slope_nonzero hj hc,ev⟩

end Erdos104.QuarticRows
