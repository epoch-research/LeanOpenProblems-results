import Submission.NearDense
import Submission.PosaLocal
import Submission.WPFinish
import Submission.Conclusion

/-!
# Linear cycle decomposition

The two bounds used by the reduction are uniform over finite vertex types:

* `bip_bound_two` pairs edges in the incidence orders of a bipartite graph.
  It controls the number of permutation orbits remaining after splitting all repeated vertices
  by counting descents on the two ordered shores. A sparse parity correction deals with odd
  degrees.
* `eventual_dense_bound` uses cut-dense vertex clusters and a reservoir in each cluster.
  A bounded-endpoint path packing of the ordinary monochromatic edges is closed to cycles
  using distinct inter-cluster edges and reservoir paths. Bichromatic edges are covered by
  the bipartite bound, and the exceptional vertex set is small enough for `covered_log`.

The final reduction uses a summable potential in the degrees. When the potential does not pay
for deleting a cycle, a set of endpoints reachable by Pósa rotations has small neighborhood.
Reduction inside this neighborhood either deletes low-degree edges or uses the two bounds above,
retiring vertices so the aggregate cost is linear.
-/

namespace EG184
universe u
open Filter SimpleGraph
open scoped Classical

theorem final_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (EG184.cost G : ℝ) ≤ C * Fintype.card V := by
  classical
  obtain ⟨D, hD⟩ := dense_uniform eventual_dense_bound.{u}
  apply cost_linear_of_bipartite_dense (@EG184.cost) 2 D
  · exact fun {_} _ _ G ↦ Erdos184.posa_local G
  · exact fun {_} _ ↦ cost_bot
  · exact fun {_} _ {_ _} h ↦ cost_sup_le h
  · exact fun {_} _ {_ _} p hp ↦ cost_walk_cycle_le hp
  · exact fun {_} _ _ s hs ↦ cost_of_support_finset s hs
  · exact fun {V} _ G s hs ↦ cost_le.mpr (bip_bound_two V G s hs)
  · exact fun {_} _ G hg ↦ cost_le.mpr (hD G hg)

end EG184
