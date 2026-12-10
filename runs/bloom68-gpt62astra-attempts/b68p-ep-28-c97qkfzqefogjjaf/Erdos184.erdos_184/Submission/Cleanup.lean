import Submission.AssemblyTypes

/-! # Partitioning the leftover edges incident to the retired vertices -/

namespace EG.Route

private theorem mem_inside_pair {V : Type*} [DecidableEq V] {E : ES V} {S : Finset V} {a b : V} :
    s(a,b) ∈ inside E S ↔ s(a,b) ∈ E ∧ a ∈ S ∧ b ∈ S := by
  simp [inside, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- If `S` meets every edge, the edges not internal to `S` all cross its cut. -/
private theorem part_of_vertex_cover {V : Type*} [DecidableEq V] {U S : Finset V} {E : ES V} {k : ℕ}
    (solve : Batches.BipartiteSolver V) (hG : Good U E) (hS : S ⊆ U)
    (hmeets : ∀ a b : V, s(a,b) ∈ E → a ∈ S ∨ b ∈ S) (hp : Part (inside E S) k) :
    Part E (k + 2*U.card) := by
  apply Potential.part_glue (Potential.inside_subset E S) hp
  apply solve U _ (Potential.good_sdiff hG _)
  refine ⟨S, hS, fun a b hab => ?_⟩
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hab
  exact ⟨fun ha hb => hn (mem_inside_pair.mpr ⟨he, ha, hb⟩), (hmeets a b he).resolve_right⟩

/-- Extend the given partition to cover all incidences at `X`. -/
theorem cleanup {V : Type*} [DecidableEq V] : CleanupLemma V := by
  intro solve U X R E F c hG hX hR hF hW pF
  let H := (E \ F).filter fun e => ¬ Disjoint e.toFinset X
  have hH : H ⊆ E \ F := Finset.filter_subset ..
  have gH := Potential.good_subset (Potential.good_sdiff hG F) hH
  have memH {a b : V} : s(a,b) ∈ H ↔ s(a,b) ∈ E \ F ∧ (a ∈ X ∨ b ∈ X) := by
    simp only [H, Finset.mem_filter, Sym2.toFinset_mk_eq, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left]
    tauto
  -- Within X, any leftover edge that misses R would already be in F.
  let I := inside H X
  have gI : Good U I := Potential.good_subset gH (Potential.inside_subset H X)
  have meetsR (a b : V) (hab : s(a,b) ∈ I) : a ∈ R ∨ b ∈ R := by
    obtain ⟨hh, ha, hb⟩ := mem_inside_pair.mp hab
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp (hH hh)
    by_contra! h
    exact hn (hW (mem_inside_pair.mpr ⟨he, Finset.mem_sdiff.mpr ⟨ha, h.1⟩,
      Finset.mem_sdiff.mpr ⟨hb, h.2⟩⟩))
  have pR := Batches.part_bit_bound solve R (inside I R) (Potential.good_inside gI R)
  have pI := part_of_vertex_cover solve gI hR meetsR pR
  have pH := part_of_vertex_cover solve gH hX (fun a b he => (memH.mp he).2) pI
  refine ⟨F ∪ H, Finset.union_subset hF (hH.trans Finset.sdiff_subset), ?_, ?_⟩
  · exact (Part.union (Finset.disjoint_sdiff.mono_right hH) pF pH).weaken (by omega)
  · intro a b hab
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hab
    rw [Finset.mem_union, not_or] at hn
    exact not_or.mp fun hm => hn.2 (memH.mpr ⟨Finset.mem_sdiff.mpr ⟨he, hn.1⟩, hm⟩)

end EG.Route
