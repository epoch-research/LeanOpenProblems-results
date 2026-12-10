import Submission.Rooted.Basic

/-! # Every finite simple rooted graph admits an edge-label presentation

The packed representation does not restrict the class of simple graphs.  A graph
on `R ⊕ N` with independent `R` can be packaged by `Graph.ofSimpleGraph`, with
literally the same underlying `SimpleGraph`.  An arbitrary vertex type with a root
predicate can first be transported along `Equiv.sumCompl`.
-/

namespace Erdos571.Rooted

namespace Incidence

variable {V : Type*}

private theorem out_pair (uv : Sym2 V) : s(uv.out.1, uv.out.2) = uv := uv.out_eq

/-- Choose an orientation of each actual simple edge, without duplicating edges. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : Incidence V G.edgeSet where
  left e := e.val.out.1
  right e := e.val.out.2
  ne e := by
    have h : G.Adj e.val.out.1 e.val.out.2 := by
      rw [← G.mem_edgeSet, out_pair]
      exact e.prop
    exact h.ne
  unique e f h := by
    apply Subtype.ext
    rw [← out_pair e.val, ← out_pair f.val]
    exact Sym2.eq_iff.mpr h

@[simp] theorem ofSimpleGraph_graph (G : SimpleGraph V) : (ofSimpleGraph G).graph = G := by
  ext u v
  constructor
  · rintro ⟨e, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · rw [← G.mem_edgeSet]
      simpa only [ofSimpleGraph, out_pair] using e.prop
    · apply SimpleGraph.Adj.symm
      rw [← G.mem_edgeSet]
      simpa only [ofSimpleGraph, out_pair] using e.prop
  · intro h
    let e : G.edgeSet := ⟨s(u, v), h⟩
    have he : s((ofSimpleGraph G).left e, (ofSimpleGraph G).right e) = s(u, v) := out_pair e.val
    refine ⟨e, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩

end Incidence

namespace Graph

/-- Package any finite simple graph on a root/nonroot sum, provided its roots are
independent.  Connectedness and bipartiteness can subsequently be transferred by
`ofSimpleGraph_toSimpleGraph`. -/
noncomputable def ofSimpleGraph {R N : Type} [Fintype R] [Fintype N]
    (G : SimpleGraph (R ⊕ N)) (hR : ∀ r s : R, ¬ G.Adj (.inl r) (.inl s)) : Graph := by
  classical
  exact {
    Root := R
    Nonroot := N
    Edge := G.edgeSet
    rootFintype := inferInstance
    nonrootFintype := inferInstance
    edgeFintype := inferInstance
    ends := Incidence.ofSimpleGraph G
    independent := by
      intro e
      cases h₁ : (Incidence.ofSimpleGraph G).left e with
      | inr n => exact Or.inl ⟨n, rfl⟩
      | inl r =>
        cases h₂ : (Incidence.ofSimpleGraph G).right e with
        | inr n => exact Or.inr ⟨n, rfl⟩
        | inl s =>
          have ha := (Incidence.ofSimpleGraph G).left_adj_right e
          rw [Incidence.ofSimpleGraph_graph, h₁, h₂] at ha
          exact (hR r s ha).elim }

@[simp] theorem ofSimpleGraph_toSimpleGraph {R N : Type} [Fintype R] [Fintype N]
    (G : SimpleGraph (R ⊕ N)) (hR : ∀ r s : R, ¬ G.Adj (.inl r) (.inl s)) :
    (ofSimpleGraph G hR).toSimpleGraph = G := Incidence.ofSimpleGraph_graph G

end Graph
end Erdos571.Rooted
