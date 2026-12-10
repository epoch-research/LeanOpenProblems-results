import Submission.Fits
import Submission.BipartiteRaw

/-! # Bipartite graph decompositions, in the `Fits` API -/

namespace EG

open scoped Classical in
theorem bipartiteFits {V : Type*} [Fintype V] (G : SimpleGraph V) (colour : V → Bool)
    (hc : ∀ u v, G.Adj u v → colour u ≠ colour v) : Fits G (2 * Fintype.card V) :=
  bipartite_decomposition G colour hc

end EG
