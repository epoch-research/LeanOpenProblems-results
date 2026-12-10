import FormalConjecturesUtil

/-! Ordered simple path covers and certificates by nested edge transitions. -/

namespace Erdos184
open SimpleGraph Finset

open scoped Classical in
/-- Edge-disjoint nontrivial simple paths in `G`, with bounded endpoint multiplicities.
The edges missed by the paths are bounded separately. -/
structure PackedPaths {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  k : ℕ
  src : Fin k → V
  dst : Fin k → V
  path : ∀ i, G.Walk (src i) (dst i)
  simple : ∀ i, (path i).IsPath
  positive : ∀ i, 0 < (path i).length
  disjoint : Pairwise (fun i j ↦ Disjoint (path i).edgeSet (path j).edgeSet)
  missing_le : (G.edgeFinset \ (univ.biUnion fun i ↦ (path i).edges.toFinset)).card ≤ 2 * Fintype.card V
  endpoints : ∀ v, (univ.filter fun i ↦ src i = v).card + (univ.filter fun i ↦ dst i = v).card ≤ 8
  size_le : k ≤ 8 * Fintype.card V

open scoped Classical in
/-- A partial directed transition system with compatible interval-nesting turns away from a
small set of breaks. Edge labels of `E` inject into the edges of `G`. -/
structure NestedTurns {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V)
    (E : Type*) [Fintype E] where
  tail : E → V
  head : E → V
  adj : ∀ e, G.Adj (tail e) (head e)
  inj : Function.Injective (fun e ↦ s(tail e, head e))
  missing : (G.edgeFinset \ (univ.image fun e ↦ s(tail e, head e))).card ≤ 2 * Fintype.card V
  perm : Equiv.Perm E
  cut : Finset E
  consistent : ∀ e ∉ cut, head e = tail (perm e)
  narrow : ∀ e ∉ cut, (tail e < head (perm e) ∧ head (perm e) < head e) ∨
                         (head e < head (perm e) ∧ head (perm e) < tail e)
  few_at : ∀ v, (cut.filter fun e ↦ head e = v).card +
                   (cut.filter fun e ↦ tail (perm e) = v).card ≤ 8

end Erdos184
