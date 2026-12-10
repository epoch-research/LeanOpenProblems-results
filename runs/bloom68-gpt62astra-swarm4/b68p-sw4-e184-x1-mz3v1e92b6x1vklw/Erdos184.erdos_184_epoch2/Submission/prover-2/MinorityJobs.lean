import Submission.PathLoads

/-! # Bounded-load jobs in the ambient graph on the edges induced by a minority -/

namespace Erdos184.Retire

open SimpleGraph NestedPaths PathLoads

variable {V : Type*} {G : SimpleGraph V}

/-- The discarded singles, like the edges of the jobs, are ordinary edges of `G` with
both endpoints in the induced vertex set. -/
theorem mem_induced_edgeSet_iff {A : Set V} {e : Sym2 V} :
    e ∈ (G.induce A).spanningCoe.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ z ∈ e, z ∈ A := by
  obtain ⟨x, y⟩ := e
  change (G.induce A).spanningCoe.Adj x y ↔ G.Adj x y ∧ ∀ z ∈ s(x,y), z ∈ A
  rw [spanningCoe, map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    refine ⟨hab, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact a.property
    · exact b.property
  · rintro ⟨h, hA⟩
    exact ⟨⟨x, hA _ (Sym2.mem_mk_left _ _)⟩, ⟨y, hA _ (Sym2.mem_mk_right _ _)⟩, h, rfl, rfl⟩

/-- Discard at most `2 * card V` singleton edges of the graph induced by `A` and
partition the rest into at most `2 * card V` nonempty simple paths **in `G`**. Every
vertex visited is in `A`. The start and end loads count paths, not discarded singles. -/
theorem minority_jobs [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    ∃ F : Set (Sym2 V), F ⊆ (G.induce (A : Set V)).spanningCoe.edgeSet ∧
      F.ncard ≤ 2 * Fintype.card V ∧ ∃ k ≤ 2 * Fintype.card V, ∃ p : Fin k → PackedPath G,
        IsPathPartition ((G.induce (A : Set V)).spanningCoe.edgeSet \ F) p ∧
        (∀ i z, z ∈ (p i).2.2.val.support → z ∈ A) ∧ ∀ u,
          startLoad p u ≤ 2 ∧ endLoad p u ≤ 2 ∧ startLoad p u + endLoad p u ≤ 4 := by
  let H := (G.induce (A : Set V)).spanningCoe
  have hHG : H ≤ G := G.spanningCoe_induce_le _
  obtain ⟨F, hFH, hF, k, hk, q, hq, hload⟩ := PathLoads.path_partition H
  let p (i : Fin k) : PackedPath G :=
    ⟨(q i).1, (q i).2.1, (q i).2.2.val.mapLe hHG, (q i).2.2.property.mapLe hHG⟩
  refine ⟨F, hFH, hF, k, hk, p, ?_, ?_, hload⟩
  · simpa only [IsPathPartition, p, Walk.length_mapLe, Walk.edgeSet_mapLe_eq_edgeSet] using hq
  · intro i z hz
    have hz' : z ∈ (q i).2.2.val.support := by
      simpa only [p, Walk.support_mapLe_eq_support] using hz
    have hs := mem_support_of_mem_walk_support _ (Walk.not_nil_iff_lt_length.mpr (hq.1 i)) hz'
    simp only [H, support_spanningCoe] at hs
    obtain ⟨a, _, rfl⟩ := hs
    exact a.property

/-- For nonempty simple paths a job never starts and ends at the same vertex, so
counting jobs with either endpoint at `u` gives exactly the sum of the two loads. -/
theorem endpoint_ncard_eq {I : Type*} [Finite I] {p : I → PackedPath G}
    {S : Set (Sym2 V)} (hp : IsPathPartition S p) (u : V) :
    {i | (p i).1 = u ∨ (p i).2.1 = u}.ncard = startLoad p u + endLoad p u := by
  apply Set.ncard_union_eq (s := {i | (p i).1 = u}) (t := {i | (p i).2.1 = u})
  apply Set.disjoint_left.mpr
  intro i (hs : (p i).1 = u) (ht : (p i).2.1 = u)
  exact Walk.not_nil_iff_lt_length.mpr (hp.1 i) ((p i).2.2.property.nil_iff_eq.mpr (hs.trans ht.symm))

end Erdos184.Retire
