import Submission.Graph

/-! # Minimum size of an edge partition into cycles and single edges -/

namespace EG

/-- Every edge set has a partition: take one singleton per edge. -/
theorem part_singletons (E : Edges) : Part E (E.image (fun e => {e})) := by
  classical
  constructor
  · intro P hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    exact Or.inl ⟨e, rfl⟩
  constructor
  · intro P hP Q hQ hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint ({e} : Edges) {f}
    simpa using hne
  · ext e
    simp

/-- A member of a partition uses only edges of the original set. -/
theorem Part.subset_of_mem {E P : Edges} {D : Finset Edges} (h : Part E D) (hP : P ∈ D) :
    P ⊆ E :=
  h.2.2 ▸ Finset.subset_biUnion_of_mem id hP

theorem cost_le {E : Edges} {D : Finset Edges} (h : Part E D) : cost E ≤ D.card :=
  Nat.sInf_le (s := {k | ∃ D, Part E D ∧ D.card = k}) ⟨D, h, rfl⟩

theorem cost_le_card (E : Edges) : cost E ≤ E.card :=
  (cost_le (part_singletons E)).trans Finset.card_image_le

@[simp] theorem cost_empty : cost ∅ = 0 := Nat.le_zero.mp (cost_le_card ∅)

theorem exists_part_cost (E : Edges) : ∃ D, Part E D ∧ D.card = cost E :=
  Nat.sInf_mem (s := {k | ∃ D, Part E D ∧ D.card = k}) ⟨_, _, part_singletons E, rfl⟩

theorem cost_piece_le_one {P : Edges} (h : Piece P) : cost P ≤ 1 := by
  have hp : Part P {P} := by simpa [Part] using h
  simpa using cost_le hp

/-- Partitions of two disjoint sets of edges may be joined. -/
theorem Part.union {E F : Edges} {D T : Finset Edges} (hD : Part E D) (hT : Part F T)
    (hEF : Disjoint E F) : Part (E ∪ F) (D ∪ T) := by
  refine ⟨fun P hP => (Finset.mem_union.mp hP).elim (hD.1 P) (hT.1 P), ?_, ?_⟩
  · rw [Finset.coe_union]
    exact hD.2.1.union hT.2.1 fun _ hP _ hQ _ =>
      hEF.mono (hD.subset_of_mem hP) (hT.subset_of_mem hQ)
  · rw [Finset.union_biUnion, hD.2.2, hT.2.2]

theorem cost_union_le {E F : Edges} (h : Disjoint E F) : cost (E ∪ F) ≤ cost E + cost F := by
  obtain ⟨D, hD, cD⟩ := exists_part_cost E
  obtain ⟨T, hT, cT⟩ := exists_part_cost F
  calc
    cost (E ∪ F) ≤ (D ∪ T).card := cost_le (hD.union hT h)
    _ ≤ D.card + T.card := Finset.card_union_le D T
    _ = cost E + cost F := by rw [cD, cT]

theorem cost_biUnion_le {ι : Type*} (s : Finset ι) (E : ι → Edges)
    (h : (s : Set ι).PairwiseDisjoint E) : cost (s.biUnion E) ≤ ∑ i ∈ s, cost (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at h
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (cost_union_le ((Finset.disjoint_biUnion_right ..).2 h.2)).trans
      (Nat.add_le_add_left (ih h.1) _)

end EG
