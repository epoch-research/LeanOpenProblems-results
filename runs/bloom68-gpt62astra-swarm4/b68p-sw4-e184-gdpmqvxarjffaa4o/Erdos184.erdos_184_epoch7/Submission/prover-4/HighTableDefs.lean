import Submission.HighStageDefs

/-! # Output of the simultaneous within-label requests for a main phase -/

namespace EG.High
open Finset SimpleGraph
open scoped Classical
universe u v w

/-- Routes joining all equal-label terminals, grouped by primary path. -/
structure TermTable {V : Type u} [DecidableEq V] {I : Type w} [Fintype I] {K : Type v}
    (G : SimpleGraph V) (p : I → OpPath V) (lab : V → K) (R T : Finset V) (ter : I → Finset V)
    (U : Finset (Sym2 V)) (t : ℕ) (St : ℕ → Finset (Sym2 V) → Prop) where
  routes : I → Finset (Sym2 V)
  state : St (t+1) (U ∪ univ.biUnion routes)
  reach : ∀ i x, x ∈ ter i → ∀ y, y ∈ ter i → lab x = lab y →
    (fromEdgeSet (↑(routes i) : Set (Sym2 V))).Reachable x y
  graph : ∀ i, (↑(routes i) : Set (Sym2 V)) ⊆ G.edgeSet
  localEdge : ∀ i e, e ∈ routes i → LocalEdge lab R T e
  clear : ∀ i, Disjoint (routes i) U
  pairwise : ∀ i j, i ≠ j → Disjoint (routes i) (routes j)
  interior : ∀ i, Disjoint (EG.High.interior (p i)) (feet (routes i))

end EG.High
