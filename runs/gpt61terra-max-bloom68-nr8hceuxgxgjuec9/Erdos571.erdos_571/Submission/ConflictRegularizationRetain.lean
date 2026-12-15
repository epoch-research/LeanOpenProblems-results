import Submission.ConflictRegularizationDensity

/-!
# At least half the edges survive high-degree deletion

In a subgraph of maximum normalized density, delete the vertices whose
degree exceeds `2*K` times the edge density.  At least half of its edges
remain, for the explicit constant `K = 4^k * 2^(k+1)`.  Otherwise the
bounded-block cover produces a smaller induced patch of higher density.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem restrictGraph_eq_of_support_subset (G : SimpleGraph V) (S : Finset V)
    (hs : G.support ⊆ (S : Set V)) : restrictGraph G S = G := by
  apply le_antisymm (restrictGraph_le G S)
  intro u v huv
  exact ⟨huv,hs huv.mem_support_left,hs huv.mem_support_right⟩

/-- Deleting the exceptional vertices in a normalized-density maximizer
retains at least half its edges. -/
theorem half_edges_after_high_deletion (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (he : 0 < edgeCount G)
    (hmax : ∀ J : SimpleGraph V, J ≤ G →
      edgeCount J^k * supportCount G^(k+1) ≤ edgeCount G^k * supportCount J^(k+1)) :
    edgeCount G ≤ 2 * edgeCount (restrictGraph G
      (G.support.toFinset \ highVertices G (regularizationFactor k))) := by
  classical
  by_contra hno
  have hloss : 2 * edgeCount (restrictGraph G
      (G.support.toFinset \ highVertices G (regularizationFactor k))) < edgeCount G := by omega
  let A := highVertices G (regularizationFactor k)
  by_cases hA0 : A.card = 0
  · have hA : A = ∅ := Finset.card_eq_zero.mp hA0
    have heq : restrictGraph G (G.support.toFinset \ A) = G := by
      rw [hA, Finset.sdiff_empty]
      apply restrictGraph_eq_of_support_subset
      intro v hv
      change v ∈ G.support.toFinset
      exact Set.mem_toFinset.mpr hv
    change 2 * edgeCount (restrictGraph G (G.support.toFinset \ A)) < edgeCount G at hloss
    rw [heq] at hloss
    omega
  · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
    have hAin : A ⊆ G.support.toFinset := highVertices_subset G _
    change 2 * edgeCount (restrictGraph G (G.support.toFinset \ A)) < edgeCount G at hloss
    obtain ⟨T,hT,hlarge⟩ := exists_dense_patch G A hAin hApos hloss
    have hsmall : regularizationFactor k * A.card ≤ supportCount G :=
      highVertices_card_mul_le G _ he
    have hJmax := hmax (restrictGraph G T) (restrictGraph_le G T)
    have hJsize : supportCount (restrictGraph G T) ≤ 2*A.card :=
      (supportCount_restrict_le G T).trans hT
    have hmax' : edgeCount (restrictGraph G T)^k * supportCount G^(k+1) ≤
        edgeCount G^k * (2*A.card)^(k+1) :=
      hJmax.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJsize _))
    exact no_small_dense_patch k (edgeCount G) (supportCount G) A.card
      (edgeCount (restrictGraph G T)) hk hApos hsmall hlarge hmax'

end E571ConflictRegularization
