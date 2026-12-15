import Submission.TreeCountTree
import Submission.TransferGraphHeavy

/-!
# The initial simple-path lower bound for the transfer

This applies the existing finite tree-copy counting theorem to the literal
`pathGraph` used by the transfer modules.  It is the greedy-exposure count
before heavy-path deletion, not a light-path or shadow-density estimate.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571TransferPathCount

open E571ThetaFamily E571TreeCount E571TransferGraphHeavy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `j`-edge path on positional labels is a tree for `j ≥ 2`. -/
theorem positional_path_isTree (j : ℕ) (hj : 2 ≤ j) :
    (pathGraph (j+1)).IsTree :=
  (pathIso j hj).isTree_iff.mp (path_isTree j hj)

/-- The literal positional path has exactly `j` edges. -/
theorem positional_path_edge_count (j : ℕ) (hj : 2 ≤ j) :
    (pathGraph (j+1)).edgeFinset.card = j := by
  have h := (positional_path_isTree j hj).card_edgeFinset
  simp only [Fintype.card_fin] at h
  omega

/-- All ordered simple `j`-paths in a finite host of minimum degree `d`.
This is a labelled-copy count with no quotient by path reversal. -/
theorem allPaths_card_lower (G : SimpleGraph V) (j : ℕ) (hj : 2 ≤ j)
    (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * (d-j)^j ≤ (allPaths G j).card := by
  classical
  have h := card_copies_ge_with_slack G d j hmin (Fin (j+1)) (pathGraph (j+1))
    (positional_path_isTree j hj) (by simp)
  simpa only [positional_path_edge_count j hj, allPaths] using h

/-- A convenient fixed-length form of the preceding estimate: when
`d ≥ 2j`, greedy exposure yields at least `n*(d/2)^j` ordered simple paths. -/
theorem allPaths_card_lower_half_degree (G : SimpleGraph V) (j : ℕ) (hj : 2 ≤ j)
    (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hd : 2*j ≤ d) :
    Fintype.card V * (d/2)^j ≤ (allPaths G j).card := by
  have hm : d/2 ≤ d-j := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm j)).trans
    (allPaths_card_lower G j hj d hmin)

end E571TransferPathCount

#print axioms E571TransferPathCount.allPaths_card_lower
