import Submission.GraphCore

/-! Local edge-deletion bounds are hereditary, and finite-subgraph colorability is compact. -/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- Every finite subgraph can be made bipartite by deleting at most `f` of its vertex count
many edges. The deleted pairs are required to be edges of that subgraph. -/
def LocalBound {V : Type u} (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite →
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard

/-- A local bipartization bound passes to every subgraph, including infinite ones. -/
theorem LocalBound.subgraph {V : Type u} {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : LocalBound G f) (A : G.Subgraph) : LocalBound A.coe f := by
  intro B hB
  let C : G.Subgraph := B.map A.hom
  have hC : C.verts.Finite := hB.image A.hom
  obtain ⟨E, hE, hbi, hcard⟩ := h C hC
  let p : Sym2 A.verts → Sym2 V := Sym2.map A.hom
  have hp : Function.Injective p := Sym2.map.injective Subgraph.hom_injective
  have hEimage : E ⊆ p '' B.edgeSet := by
    simpa only [C, Subgraph.edgeSet_map] using hE
  refine ⟨p ⁻¹' E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', heq⟩ := hEimage he
    exact hp heq ▸ he'
  · let φ : (B.deleteEdges (p ⁻¹' E)).coe →g (C.deleteEdges E).coe :=
      { toFun := fun v => ⟨A.hom v.1, ⟨v.1, v.2, rfl⟩⟩
        map_rel' := by
          intro v w hvw
          exact ⟨⟨v.1, w.1, hvw.1, rfl, rfl⟩, hvw.2⟩ }
    exact Colorable.of_hom φ hbi
  · have hErange : E ⊆ Set.range p := by
      rintro e he
      obtain ⟨e', _, heq⟩ := hEimage he
      exact ⟨e', heq⟩
    have hverts : C.verts.ncard = B.verts.ncard :=
      Set.ncard_image_of_injective B.verts Subgraph.hom_injective
    rw [Set.ncard_preimage_of_injective_subset_range hp hErange, ← hverts]
    exact hcard

/-- Increasing the allowed number of deleted edges preserves a local bound. -/
theorem LocalBound.mono {V : Type u} {G : SimpleGraph V} {f g : ℕ → ℕ}
    (h : LocalBound G f) (hfg : ∀ n, f n ≤ g n) : LocalBound G g := by
  intro A hA
  obtain ⟨E, hE, hbi, hcard⟩ := h A hA
  exact ⟨E, hE, hbi, hcard.trans (hfg _)⟩

/-- Three-colorability follows from three-colorability of all finite subgraphs. -/
theorem colorable_of_finite_subgraphs {V : Type u} {G : SimpleGraph V}
    (h : ∀ A : G.Subgraph, A.verts.Finite → A.coe.Colorable 3) : G.Colorable 3 := by
  classical
  exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (fun A hA => (h A hA).some)

end Erdos74Proof
