import Submission.Rotation

/-! Apply the rotation theorem on the support. Isolated vertices in the
ambient graph do not affect either the cycle or the neighborhood bound. -/

noncomputable section
open scoped Classical
open SimpleGraph

namespace EG.Global

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma rotation_region (hn : G.support.Nonempty) (hd : ∀ b ∈ G.support, 2 ≤ G.degree b) :
    ∃ B U : Finset V, B.Nonempty ∧ B ⊆ U ∧ (∀ b ∈ B, b ∈ G.support) ∧
      (∀ b ∈ B, G.neighborSet b ⊆ (U : Set V)) ∧ U.card ≤ 3 * B.card ∧
      ∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ B ⊆ c.support.toFinset := by
  classical
  letI : Nonempty G.support := hn.to_subtype
  let J := G.induce G.support
  have hdeg (x : G.support) : 2 ≤ J.degree x := by
    rw [show J.degree x = G.degree x from degree_induce_support x]
    exact hd x x.property
  obtain ⟨B, hB, ⟨z,c,hc,hs⟩, hcard⟩ := ErdosGallaiRotation.exists_cycle_small_neighborhood_of_degree J hdeg
  let U := B ∪ B.biUnion (fun b ↦ J.neighborFinset b)
  let i := Function.Embedding.subtype (· ∈ G.support)
  let f : J →g G := ⟨Subtype.val, fun h ↦ h⟩
  refine ⟨B.map i, U.map i, Finset.map_nonempty.mpr hB,
    Finset.map_subset_map.mpr Finset.subset_union_left, ?_, ?_, ?_, z.val, c.map f,
    hc.map (show Function.Injective f from Subtype.val_injective), ?_⟩
  · intro b hb
    obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb
    exact b'.property
  · intro b hb y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
    have hxy : G.Adj x y := hy
    let y' : G.support := ⟨y, (G.mem_support).mpr ⟨_, hxy.symm⟩⟩
    apply Finset.mem_map_of_mem (a := y')
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (J.mem_neighborFinset x y').mpr hxy⟩)
  · simpa only [Finset.card_map] using hcard
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    rw [List.mem_toFinset, Walk.support_map]
    exact List.mem_map_of_mem (f := f) (List.mem_toFinset.mp (hs hx))

end EG.Global
