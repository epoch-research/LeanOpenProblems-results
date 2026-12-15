import Submission.Erdos548BipartiteGeneral
import Submission.Erdos548RadiusTwoSource
import Submission.Erdos548LocalDegreeBounds
import Submission.Erdos548TransitivePacking

/-!
Kernel-checked partial results for Erdős 548. These establish the desired
conclusion for bipartite hosts or for target trees of radius at most two.
They do not prove the unrestricted conjecture.
-/

open SimpleGraph

namespace Erdos548

/-- The Erdős–Sós edge bound for bipartite host graphs. -/
theorem erdos_548_bipartite (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hbip : G.IsBipartite) : T.IsContained G := by
  classical
  exact Erdos548BipartiteGeneral.source_bipartite n k hk G hbip H T hT

/-- The Erdős–Sós edge bound for target trees of radius at most two. -/
theorem erdos_548_radius_two (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (root : Fin (k + 1)) (hradius : ∀ v, T.dist root v ≤ 2) :
    T.IsContained G := by
  exact Erdos548RadiusTwoSource.source_radius_two n k hk G H T hT root hradius

/-- The Erdős–Sós edge bound for `k ≤ 5`. -/
theorem erdos_548_small (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hk5 : k ≤ 5) :
    T.IsContained G := by
  exact Erdos548LocalDegreeBounds.source_k_le_five n k hk hk5 G T hT H

/-- The Erdős–Sós edge bound when the tree is spanning. -/
theorem erdos_548_spanning (k : ℕ)
    (G : SimpleGraph (Fin (k + 1)))
    (H : ((k : ℚ) - 1) / 2 * (k + 1 : ℕ) + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  apply Erdos548TransitivePacking.spanning_tree_strict k G T hT
  push_cast at H ⊢
  linarith

#print axioms erdos_548_spanning

#print axioms erdos_548_bipartite
#print axioms erdos_548_radius_two
#print axioms erdos_548_small

end Erdos548
