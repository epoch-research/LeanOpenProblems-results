import Submission.Graph.ConstructionsIncidence

/-! Root/nonroot relabelling preserves the incidence-density definition of
balance, and induces isomorphisms on every power. -/
namespace Erdos571Proof
namespace RootedGraph

open Function SimpleGraph Finset
attribute [local instance] Classical.propDecidable

 theorem nonrootSelected_relabel (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots)
    (s : Finset (Fin a)) (v : F.Vertex) :
    (F.relabel er eu).nonrootSelected s ((Equiv.sumCongr er eu).symm v) ↔
      F.nonrootSelected (s.image eu) v := by
  cases v with
  | inl v => rfl
  | inr v =>
    change eu.symm v ∈ s ↔ v ∈ s.image eu
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨eu.symm v, h, eu.apply_symm_apply v⟩
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      simpa using hu

 theorem relabel_incidentEdges_card (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots) (s : Finset (Fin a)) :
    ((F.relabel er eu).incidentEdges s).card = (F.incidentEdges (s.image eu)).card := by
  let M := (ColoredEdge.model F.graph F.coloring).relabel (Equiv.sumCongr er eu)
  have hM : M.graph = (F.relabel er eu).graph := by
    change ((ColoredEdge.model F.graph F.coloring).relabel (Equiv.sumCongr er eu)).graph = _
    rw [EdgeModel.relabel_graph, ColoredEdge.graph_eq]
    rfl
  erw [(F.relabel er eu).incidentEdges_card_model M hM, F.incidentEdges_card_colored]
  congr 1
  apply Finset.filter_congr
  intro e _
  exact or_congr (F.nonrootSelected_relabel er eu s e.1.1)
    (F.nonrootSelected_relabel er eu s e.1.2)

 theorem relabel_balanced (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots)
    (hF : F.Balanced) : (F.relabel er eu).Balanced := by
  intro s
  have ha : a = F.nonroots := by simpa using Fintype.card_congr eu
  have hc : (s.image eu).card = s.card := Finset.card_image_of_injective _ eu.injective
  have hi := F.relabel_incidentEdges_card er eu s
  calc
    (F.relabel er eu).edges * s.card = F.edges * (s.image eu).card := by
      rw [F.relabel_edges, hc]
    _ ≤ F.nonroots * (F.incidentEdges (s.image eu)).card := hF _
    _ = (F.relabel er eu).nonroots * ((F.relabel er eu).incidentEdges s).card :=
      (congrArg₂ Nat.mul ha hi).symm

 theorem relabel_connected (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots)
    (hF : F.graph.Connected) : (F.relabel er eu).graph.Connected :=
  (F.relabelIso er eu).connected_iff.2 hF

end RootedGraph
end Erdos571Proof
