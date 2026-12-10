import Submission.FiniteColoring
import Submission.PortConsistency28
import Submission.PortPotential

/-! The finite obstruction theorem for slowly growing edge-bipartization bounds. -/

open SimpleGraph

namespace Erdos74

/-- Sparse signatures with no short negative cycle admit the required
approximately integral gradient. -/
theorem sparsePotentialProperty {V : Type*} (G : SimpleGraph V) :
    SparsePotentialProperty G := by
  classical
  intro F M hM hF hcycles
  have hbalanced (a : V) (q : G.Walk a a) (hq : q.length ≤ 2 * F.card * M) :
      Erdos74Signed.walkParity (Erdos74Signed.finsetSignature F) q = 0 := by
    apply Erdos74Signed.walkParity_eq_zero_of_short_cycles
      (Erdos74Signed.finsetSignature F) (2 * F.card * M) ?_ q hq
    intro v c hc hcl
    exact hcycles v c hc hcl
  obtain ⟨p, hflip, hshort⟩ :=
    Erdos74Signed.exists_sparse_port_bits G F M hM hbalanced
  obtain ⟨h, z, _, happrox, hparity⟩ :=
    G.exists_approx_integer_potential_of_subtype_ports (↑F : Set (Sym2 V))
      (↑(Erdos74Signed.edgeSupport F) : Set V) p
      (by
        intro v w hvw he
        exact Erdos74Signed.endpoints_mem_edgeSupport he)
      hflip M hM hshort
  refine ⟨h, z, happrox, ?_⟩
  intro v w hvw
  simpa [edgeIndicator] using hparity hvw

lemma finite_edgeSet_of_finite_verts {V : Type*} {G : SimpleGraph V}
    (A : G.Subgraph) (hfin : A.verts.Finite) : A.edgeSet.Finite := by
  apply ((hfin.prod hfin).image (fun p : V × V ↦ s(p.1, p.2))).subset
  intro e he
  obtain ⟨v, w⟩ := e
  exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

/-- Every finite graph that needs more than four colors has an actual finite
subgraph requiring `d` deletions, on a number of vertices bounded solely by `d`. -/
theorem finite_witness_of_not_colorable_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hnot : ¬ G.Colorable 4) :
    ∃ (A : G.Subgraph) (d : ℕ), 0 < d ∧ A.verts.Finite ∧
      A.verts.ncard ≤ parityWitnessBound d ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → (A.deleteEdges E).coe.IsBipartite → d ≤ E.ncard := by
  classical
  by_contra h
  push Not at h
  apply hnot
  apply colorable_four_of_small_parity_signatures G (sparsePotentialProperty G)
  intro i
  obtain ⟨D, hDedges, hDcard, hDparity⟩ :=
    exists_short_parity_signature (G := G) (L := parityLength i) (d := parityBudget i) (by
      intro A hAfin hAsize
      obtain ⟨E, hEA, hEbip, hEcard⟩ :=
        h A (parityBudget i) (parityBudget_pos i) hAfin
          (hAsize.trans (twice_parity_branching_size_le i))
      exact ⟨E, (finite_edgeSet_of_finite_verts A hAfin).subset hEA, hEbip, hEcard⟩)
  exact ⟨D, hDcard, hDedges, hDparity⟩

end Erdos74

