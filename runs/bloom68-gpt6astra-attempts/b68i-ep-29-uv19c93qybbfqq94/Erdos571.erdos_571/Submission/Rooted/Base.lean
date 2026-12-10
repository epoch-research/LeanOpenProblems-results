import Submission.Rooted.Balance

/-! # The rooted-edge base and its linear upper bound -/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Rooted

open Finset Function SimpleGraph

/-- A single edge, rooted at exactly one endpoint. -/
def rootedEdge : Graph where
  Root := Unit
  Nonroot := Unit
  Edge := Unit
  rootFintype := inferInstance
  nonrootFintype := inferInstance
  edgeFintype := inferInstance
  ends := {
    left := fun _ => .inl ()
    right := fun _ => .inr ()
    ne := by simp
    unique := fun _ _ _ => Subsingleton.elim _ _ }
  independent := fun _ => Or.inr ⟨(), rfl⟩

@[simp] theorem rootedEdge_a : rootedEdge.a = 1 := rfl
@[simp] theorem rootedEdge_b : rootedEdge.b = 1 := rfl
@[simp] theorem rootedEdge_r : rootedEdge.r = 1 := rfl

def rootedEdgeColoring : rootedEdge.Bicoloring where
  side
    | .inl _ => false
    | .inr _ => true
  proper _ := by change false ≠ true; decide

theorem rootedEdge_connected : rootedEdge.toSimpleGraph.Connected := by
  have h := rootedEdge.ends.left_adj_right ()
  have reach (v : rootedEdge.Vertex) : rootedEdge.toSimpleGraph.Reachable (.inl ()) v := by
    rcases v with ⟨⟩ | ⟨⟩
    · exact .rfl
    · exact h.reachable
  exact { preconnected := fun u v => (reach u).symm.trans (reach v)
          nonempty := ⟨.inl ()⟩ }

theorem rootedEdge_admissible : rootedEdge.Admissible where
  roots_nonempty := ⟨()⟩
  nonroots_nonempty := ⟨()⟩
  connected := rootedEdge_connected
  bipartite := rootedEdgeColoring.isBipartite

theorem rootedEdge_balanced : rootedEdge.Balanced := by
  intro S
  have he : rootedEdge.incidentEdges S = S := by
    ext e
    rw [rootedEdge.mem_incidentEdges]
    cases e
    change (False ∨ () ∈ S) ↔ () ∈ S
    simp
  rw [rootedEdge_a, rootedEdge_b, he]

/-- The clean powers of the rooted edge are exactly stars, on their own vertex type. -/
theorem rootedEdge_power_eq_star (t : ℕ) :
    (rootedEdge.power t).toSimpleGraph = SimpleGraph.starGraph (Sum.inl ()) := by
  ext u v
  rcases u with r | ⟨i, n⟩ <;> rcases v with s | ⟨j, k⟩
  · cases r; cases s; simp [Graph.toSimpleGraph, Incidence.graph, Graph.power, Graph.powerEnds,
      Graph.copyVertex, rootedEdge]
  · cases r; cases k; simp [Graph.toSimpleGraph, Incidence.graph, Graph.power, Graph.powerEnds,
      Graph.copyVertex, rootedEdge]
  · cases n; cases s; simp [Graph.toSimpleGraph, Incidence.graph, Graph.power, Graph.powerEnds,
      Graph.copyVertex, rootedEdge]
  · cases n; cases k; simp [Graph.toSimpleGraph, Incidence.graph, Graph.power, Graph.powerEnds,
      Graph.copyVertex, rootedEdge]

/-- A vertex with at least `t` neighbors contains the `t`th clean rooted-edge power. -/
theorem rootedEdge_power_contained_of_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (v : V) (h : t ≤ G.degree v) :
    (rootedEdge.power t).toSimpleGraph ⊑ G := by
  classical
  have hc : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : (rootedEdge.power t).Vertex → V
    | .inl _ => v
    | .inr (i, _) => (f i).val
  have hg : Injective g := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
    · rfl
    · exact (G.ne_of_adj (f j).prop h).elim
    · exact (G.ne_of_adj (f i).prop h.symm).elim
    · have hij : i = j := f.injective (Subtype.ext h)
      subst j
      rfl
  refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
  intro u w hadj
  obtain ⟨⟨i, e⟩, hadj | hadj⟩ := hadj
  · rcases hadj with ⟨rfl, rfl⟩
    exact (f i).prop
  · rcases hadj with ⟨rfl, rfl⟩
    exact SimpleGraph.Adj.symm (f i).prop

/-- Star-free graphs have bounded degree. -/
theorem degree_lt_of_rootedEdge_power_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (h : (rootedEdge.power t).toSimpleGraph.Free G) (v : V) : G.degree v < t := by
  by_contra hn
  exact h (rootedEdge_power_contained_of_degree G t v (by omega))

/-- A simple explicit linear upper bound for every fixed star power.  The slightly
weaker constant avoids any parity or floor conventions in the handshake bound. -/
theorem rootedEdge_power_free_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (h : (rootedEdge.power t).toSimpleGraph.Free G) :
    G.edgeFinset.card ≤ (t - 1) * Fintype.card V := by
  have hdeg (v : V) : G.degree v ≤ t - 1 := by
    have := degree_lt_of_rootedEdge_power_free G t h v
    omega
  have hs := Finset.sum_le_sum (s := univ) (fun v _ => hdeg v)
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  nlinarith

namespace Graph

/-- A connected rooted graph with a nonempty root set has `a ≤ b`. -/
theorem nonroots_le_edges (F : Graph) (h : F.toSimpleGraph.Connected) (hr : Nonempty F.Root) :
    F.a ≤ F.b := by
  classical
  let _ : Nonempty F.Root := hr
  have hcard := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, F.card_vertex,
    F.ends.card_edgeSet] at hcard
  change F.r + F.a ≤ F.b + 1 at hcard
  have hroot : 0 < F.r := Fintype.card_pos
  omega

end Graph
end Erdos571.Rooted
