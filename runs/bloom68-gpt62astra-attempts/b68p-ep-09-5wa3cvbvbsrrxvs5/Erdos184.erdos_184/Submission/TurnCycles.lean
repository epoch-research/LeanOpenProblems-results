import Submission.SortedPorts

/-! ## Directed simple cycles and edge partitions
An oriented cycle is a cyclic sequence of at least three *distinct* physical
vertices. The partition is on unordered edges, not on directed traversals.
We keep the traversal explicitly: reversing it can change the descent count.
-/
namespace SortedTurn
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

-- Keep finset operations on ambient edges transparent across the ordered and
-- order-free lemmas (a linear order supplies another decidable equality).
scoped instance (priority := 2000) edgeDecEq (G : SimpleGraph V) : DecidableEq G.edgeSet :=
  Classical.decEq _

structure Cycle (G : SimpleGraph V) where
  extra : ℕ
  vertex : Fin (extra + 3) ↪ V
  step : ∀ j, G.Adj (vertex j) (vertex (j + 1))

namespace Cycle
variable (C : Cycle G)

abbrev Index := Fin (C.extra + 3)

def edgeAt (j : C.Index) : G.edgeSet := ⟨s(C.vertex j, C.vertex (j+1)), C.step j⟩

def edges := univ.image C.edgeAt

theorem edges_nonempty : C.edges.Nonempty := image_nonempty.mpr univ_nonempty

/-- Count `x_i > x_{i+2}` with indices cyclic (the turn is at `x_{i+1}`). -/
def descents [LinearOrder V] : ℕ := ∑ j, fall (C.vertex j) (C.vertex (j + 1 + 1))

theorem descents_eq_card [LinearOrder V] : C.descents =
    (univ.filter fun j ↦ C.vertex (j+1+1) < C.vertex j).card := by
  simp [descents, fall]

theorem twoStep_ne (j : C.Index) : C.vertex (j+1+1) ≠ C.vertex j := by
  rw [C.vertex.injective.ne_iff, add_assoc, ne_eq, add_eq_left]
  exact of_decide_eq_false rfl

/-- On any nonempty set of positions closed under jumping two places, a
maximal physical label gives a two-step descent. -/
theorem exists_descent [LinearOrder V] {s : Finset C.Index} (hs : s.Nonempty)
    (hc : ∀ j ∈ s, j+1+1 ∈ s) : ∃ j ∈ s, C.vertex (j+1+1) < C.vertex j := by
  obtain ⟨j,hj,hm⟩ := s.exists_max_image C.vertex hs
  exact ⟨j, hj, lt_of_le_of_ne (hm _ (hc j hj)) (C.twoStep_ne j)⟩

theorem descents_pos [LinearOrder V] : 0 < C.descents := by
  obtain ⟨j,_,hj⟩ := C.exists_descent univ_nonempty (by simp)
  rw [C.descents_eq_card, card_pos]
  exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

end Cycle

/-- `D` covers `S` exactly, with no undirected edge used by two different cycles. -/
structure Partitions (D : Finset (Cycle G)) (S : Finset G.edgeSet) : Prop where
  disjoint : (D : Set (Cycle G)).PairwiseDisjoint Cycle.edges
  cover : D.biUnion Cycle.edges = S

theorem Partitions.subset {D : Finset (Cycle G)} {S : Finset G.edgeSet} (h : Partitions D S)
    {C} (hC : C ∈ D) : C.edges ⊆ S := by
  rw [← h.cover]
  exact fun _ he ↦ mem_biUnion.mpr ⟨_, hC, he⟩

theorem Partitions.insert {D : Finset (Cycle G)} {S : Finset G.edgeSet} {C : Cycle G}
    (h : Partitions D (S \ C.edges)) (hc : C.edges ⊆ S) : Partitions (insert C D) S := by
  classical
  constructor
  · rw [coe_insert]; apply h.disjoint.insert
    intro T hT _; exact disjoint_sdiff_self_right.mono_right (h.subset hT)
  · rw [biUnion_insert, h.cover, union_sdiff_of_subset hc]

end
end SortedTurn
