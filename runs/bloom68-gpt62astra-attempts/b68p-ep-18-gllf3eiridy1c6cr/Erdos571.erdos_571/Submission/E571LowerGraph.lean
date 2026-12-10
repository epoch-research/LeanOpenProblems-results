import Mathlib

/-! The graph-of-a-map host has the desired number of edges for every map `f`.
No randomness or degree assumption is used in the edge count. -/

namespace E571Lower
open SimpleGraph Finset Fintype

variable {X S Y : Type*}

def mapGraph (f : X → S → Y) : SimpleGraph (X ⊕ (S × Y)) where
  Adj
    | .inl x, .inr (s,y) | .inr (s,y), .inl x => f x s = y
    | _, _ => False
  symm := ⟨by rintro (a|⟨s,y⟩) (b|⟨s',y'⟩) <;> exact id⟩
  loopless := ⟨by rintro (a|⟨s,y⟩) <;> exact id⟩

theorem mapGraph_le (f : X → S → Y) : mapGraph f ≤ completeBipartiteGraph X (S × Y) := by
  rintro (x|r) (x'|r') h <;> simp_all [mapGraph]

theorem mapGraph_isBipartite (f : X → S → Y) : (mapGraph f).IsBipartite :=
  Colorable.mono_left (mapGraph_le f) (by
    simpa using (CompleteBipartiteGraph.bicoloring X (S × Y)).colorable)

private def leftNeighbors (f : X → S → Y) (x : X) : S ≃ (mapGraph f).neighborSet (.inl x) where
  toFun s := ⟨.inr (s, f x s), rfl⟩
  invFun
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr (s,_), _⟩ => s
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr (s,y), h⟩ => by
      change f x s = y at h
      cases h
      rfl

open scoped Classical in
theorem mapGraph_edges (f : X → S → Y) [Fintype X] [Fintype S] [Fintype Y] :
    (mapGraph f).edgeFinset.card = Fintype.card X * Fintype.card S := by
  classical
  let L : Finset (X ⊕ (S × Y)) := univ.map Function.Embedding.inl
  let R : Finset (X ⊕ (S × Y)) := univ.map Function.Embedding.inr
  have hpart : (mapGraph f).IsBipartiteWith (L : Set _) (R : Set _) := by
    constructor
    · exact Set.disjoint_left.mpr (by rintro (v|v) <;> simp [L,R])
    · rintro (v|v) (w|w) h <;> simp_all [mapGraph, L, R]
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hpart, Finset.sum_map]
  have hd (x : X) : (mapGraph f).degree (.inl x) = Fintype.card S := by
    rw [← card_neighborSet_eq_degree]
    exact Fintype.card_congr (leftNeighbors f x).symm
  change (∑ x : X, (mapGraph f).degree (.inl x)) = Fintype.card X * Fintype.card S
  simp [hd]

/-- Sizes of the two-part host used in the polynomial construction. -/
theorem algebraic_host_vertices {a b : ℕ} (hab : a ≤ b) (K : Type*) [Fintype K] :
    Fintype.card ((Fin b → K) ⊕ ((Fin (b-a) → K) × (Fin a → K))) = 2 * (Fintype.card K)^b := by
  simp [← pow_add, Nat.sub_add_cancel hab, two_mul]

open scoped Classical in
theorem algebraic_host_edges {a b : ℕ} (hab : a ≤ b) {K : Type*} [Fintype K]
    (f : (Fin b → K) → (Fin (b-a) → K) → (Fin a → K)) :
    (mapGraph f).edgeFinset.card = (Fintype.card K)^(2*b-a) := by
  rw [mapGraph_edges, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1
  omega

end E571Lower
