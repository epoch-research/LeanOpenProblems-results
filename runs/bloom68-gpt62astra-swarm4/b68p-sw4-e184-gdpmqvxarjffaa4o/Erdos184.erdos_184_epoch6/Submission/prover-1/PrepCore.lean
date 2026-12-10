import Submission.BatchDefs

/-! # Combining finished pieces and demand batches in a preprocessing certificate -/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V J : Type*} {G : SimpleGraph V}

/-- A partition of `S` into immediately usable pieces and ordered batches of paths awaiting a
connector. Each batch's paths have disjoint vertex supports; edge disjointness is global. -/
structure PrepPack [DecidableEq V] (lab : V → J) (S : Finset (Sym2 V))
    (D : List (List (Demand G))) (L : List (Piece G)) : Prop where
  pack : DemandPack D.flatten
  disjointBatch : ∀ b ∈ D, DisjointBatch b
  cycleLabel : ∀ b ∈ D, LabelCycle lab b
  paid : IsPack L
  separate : Disjoint (covered L) (demandCover D.flatten)
  total : covered L ∪ demandCover D.flatten = S

/-- Combining two preprocessing certificates for an edge partition. -/
theorem PrepPack.append [DecidableEq V] {lab : V → J} {S T : Finset (Sym2 V)}
    {D E : List (List (Demand G))} {L M : List (Piece G)}
    (h : PrepPack lab S D L) (g : PrepPack lab T E M) (he : Disjoint S T) :
    PrepPack lab (S ∪ T) (D++E) (L++M) := by
  rw [← h.total, ← g.total, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right] at he
  constructor
  · rw [List.flatten_append]; exact demandPack_append.mpr ⟨h.pack,g.pack,he.2.2⟩
  · intro b hb; exact (List.mem_append.mp hb).elim (h.disjointBatch b) (g.disjointBatch b)
  · intro b hb; exact (List.mem_append.mp hb).elim (h.cycleLabel b) (g.cycleLabel b)
  · exact isPack_append.mpr ⟨h.paid,g.paid,he.1.1⟩
  · simp only [List.flatten_append, covered_append, demandCover_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right]
    exact ⟨⟨h.separate,he.2.1.symm⟩,⟨he.1.2,g.separate⟩⟩
  · simp only [List.flatten_append, covered_append, demandCover_append, ← h.total, ← g.total]
    ext e; simp only [Finset.mem_union]; tauto

/-- The same-label portion of a prescribed collection of edges. -/
noncomputable def monoEdges (S : Finset (Sym2 V)) (lab : V → J) : Finset (Sym2 V) :=
  S.filter (fun e => ∀ a ∈ e, ∀ b ∈ e, lab a = lab b)

@[simp] theorem mem_monoEdges {S : Finset (Sym2 V)} {lab : V → J} {u v : V} :
    s(u,v) ∈ monoEdges S lab ↔ s(u,v) ∈ S ∧ lab u = lab v := by
  simp only [monoEdges, Finset.mem_filter, Sym2.mem_iff]; grind

end EG184
