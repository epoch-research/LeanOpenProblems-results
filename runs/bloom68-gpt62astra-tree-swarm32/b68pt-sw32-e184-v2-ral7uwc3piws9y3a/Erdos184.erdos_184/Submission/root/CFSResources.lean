import Submission.CFSResourceGlue
import Submission.CutIndex
import Submission.CFSCore
import Submission.CFSPortalBad
import Submission.CFSBalance
import Submission.CFSPortalPick

/-! # Dense graphs admit all routing resources simultaneously -/

namespace Erdos184.CFS
open SimpleGraph EG184 Filter

open scoped Classical in
theorem eventually_dense_resources.{u} : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → (∀ v, (n : ℝ) ^ (999 / 1000 : ℝ) ≤ G.degree v) → DenseResources G n := by
  have hp := exists_portal_space.{u}
  obtain ⟨N,hp⟩ := hp
  exact resources_of_primitives exists_indexed_cut_clusters eventually_exists_coreRoute
    exists_portal_bad exists_portal_coloring
    ⟨N, by
      intro V _ _ G k cl hsize hk bad col hclean hbounds
      exact hp G cl hsize hk bad col hclean hbounds.1 hbounds.2⟩

end Erdos184.CFS
