import FormalConjecturesUtil
/-! # Edge-disjoint path families. -/
namespace Erdos184
open SimpleGraph Finset
variable {V : Type*} (G : SimpleGraph V)
/-- A nontrivial simple path with dependent endpoints. -/
structure Piece where
  src : V
  dst : V
  walk : G.Walk src dst
  path : walk.IsPath
  pos : 0 < walk.length

open scoped Classical in
/-- `p` is an edge partition; endpoints are vertices, not darts. -/
def PathPartition {n : ℕ} (p : Fin n → Piece G) : Prop :=
  (Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet) ∧
  (⋃ i, (p i).walk.edgeSet) = G.edgeSet

open scoped Classical in
noncomputable def EndLoad {n : ℕ} (p : Fin n → Piece G) (v : V) : ℕ :=
  (univ.filter fun i ↦ (p i).src = v).card + (univ.filter fun i ↦ (p i).dst = v).card
end Erdos184
