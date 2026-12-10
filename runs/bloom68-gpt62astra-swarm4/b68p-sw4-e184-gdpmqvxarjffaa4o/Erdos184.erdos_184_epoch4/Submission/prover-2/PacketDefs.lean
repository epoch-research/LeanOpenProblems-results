import Submission.WeightedPosa
import Submission.Retirement

/-! # Nonadjacent packet families in an active set -/

namespace Erdos184
open SimpleGraph

/-- A family of disjoint nonempty packets, with no graph edge between different packets. -/
structure IsPackets {V : Type*} (G : SimpleGraph V) (A : Finset V) (T : Finset (Finset V)) : Prop where
  nonempty : ∀ Q ∈ T, Q.Nonempty
  contained : ∀ Q ∈ T, Q ⊆ A
  disjoint : (T : Set (Finset V)).PairwiseDisjoint id
  separated : ∀ Q ∈ T, ∀ R ∈ T, Q ≠ R → ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y

end Erdos184
