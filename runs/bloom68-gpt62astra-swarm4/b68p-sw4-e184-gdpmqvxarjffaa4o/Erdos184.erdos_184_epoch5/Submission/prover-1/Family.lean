import FormalConjecturesUtil

/-! A finite edge-set version of graph decompositions. -/

open SimpleGraph
namespace Erdos184
namespace Core

variable {V : Type*} [Fintype V]

open scoped Classical in
abbrev Shape {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

open scoped Classical in
theorem card_piece_eq_ncard {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.coe_injective), ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

open scoped Classical in
theorem cycle_shape {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (h : p.IsCycle) : Shape p.toSubgraph := by
  left
  refine ⟨p.toSubgraph_connected.coe, fun x ↦ ?_⟩
  rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree,
    ← Set.ncard_eq_toFinset_card']
  exact h.ncard_neighborSet_toSubgraph_eq_two ((p.mem_verts_toSubgraph).mp x.property)

/- The family of possible edge sets of pieces, presented without proof-irrelevant subgraphs. -/
open scoped Classical in
def Good (G : SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  (∃ e ∈ G.edgeFinset, s = {e}) ∨
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ s = p.edges.toFinset

open scoped Classical in
theorem good_realize {G : SimpleGraph V} {s : Finset (Sym2 V)} (h : Good G s) :
    ∃ H : G.Subgraph, H.edgeSet = s ∧ Shape H := by
  rcases h with ⟨e, he, rfl⟩ | ⟨u, p, hp, rfl⟩
  · induction e using Sym2.ind with
    | h v w =>
      have ha : G.Adj v w := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
      refine ⟨G.subgraphOfAdj ha, ?_, Or.inr ?_⟩
      · simp [edgeSet_subgraphOfAdj]
      · rw [card_piece_eq_ncard, edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · refine ⟨p.toSubgraph, ?_, cycle_shape hp⟩
    ext e
    simp

/- Convert a partition of the finite edge set into the exact subgraphs wanted in the conjecture. -/
open scoped Classical in
theorem build {G : SimpleGraph V} (T : Finset (Finset (Sym2 V)))
    (ht : ∀ t ∈ T, Good G t)
    (hdis : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t)
    (hunion : T.biUnion id = G.edgeFinset) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧ IsDecomposition G D ∧ D.card ≤ T.card := by
  classical
  choose mk hmk using (fun t : T ↦ good_realize (ht _ t.property))
  refine ⟨T.attach.image mk, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro H hH
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hH
    exact (hmk t).2
  · intro H hH K hK hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (mk s).edgeSet (mk t).edgeSet
    rw [(hmk s).1, (hmk t).1, Finset.disjoint_coe]
    exact hdis _ s.property _ t.property (fun h ↦ hne (congrArg mk (Subtype.ext h)))
  · ext e
    constructor
    · intro he
      simp only [Set.mem_iUnion, exists_prop] at he
      obtain ⟨H, hH, he⟩ := he
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
      exact (mk s).edgeSet_subset he
    · intro he
      have h' : e ∈ T.biUnion id := by rw [hunion]; exact SimpleGraph.mem_edgeFinset.mpr he
      obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp h'
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨mk ⟨s, hs⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
      rw [(hmk ⟨s, hs⟩).1]
      exact he

/- The universal (nonlinear) bound supplied by using the single-edge subgraphs. -/
open scoped Classical in
theorem singles (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧ IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card := by
  classical
  let T := G.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V)))
  obtain ⟨D, h1, h2, h3⟩ := build (G := G) T (by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
    exact Or.inl ⟨e, he, rfl⟩) (by
    intro s hs t ht hne
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨f, _, rfl⟩
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using
      (show e ≠ f from fun h ↦ hne (h ▸ rfl))) (by ext; simp [T])
  exact ⟨D, h1, h2, h3.trans Finset.card_image_le⟩

end Core
end Erdos184
