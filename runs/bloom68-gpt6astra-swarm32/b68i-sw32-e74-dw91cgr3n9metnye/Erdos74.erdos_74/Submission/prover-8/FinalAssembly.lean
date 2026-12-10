import Submission.SparsePotential

/-! Bounded finite bipartization obstructions in every non-four-colorable
finite graph, supplying the exact original-statement hook.

The published assembler's final use of `Hook32.finite_edges` is replaced by
`Set.toFinite`: the ambient vertex type is already finite. This removes the
unnecessary `Spec` dependency and permits the original definitions to remain
inline in `Spec` without an import cycle.
-/

open SimpleGraph

namespace Erdos74

universe u

/-- Failure of four-colorability forces an actual finite subgraph with a
bounded number of vertices and a positive lower bound on every bipartizing deletion. -/
theorem finite_witness_of_not_colorable_four (V : Type u) [Fintype V]
    (G : SimpleGraph V) (hnot : ¬ G.Colorable 4) :
    ∃ (A : G.Subgraph) (d : ℕ), 0 < d ∧ A.verts.Finite ∧
      A.verts.ncard ≤ parityWitnessBound d ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → (A.deleteEdges E).coe.IsBipartite →
        d ≤ E.ncard := by
  classical
  obtain ⟨i, hi⟩ :=
    exists_scale_without_small_parity_signature G (sparsePotentialProperty G) hnot
  have h_no : ∀ D : Finset (Sym2 V), D.card < parityBudget i →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ parityLength i ∧
        signedWalkSum (edgeIndicator D) p ≠ (p.length : ZMod 2) := by
    intro D hD
    let D' := D.filter (fun e => e ∈ G.edgeSet)
    have hnot' : ¬ ShortParitySignature G (parityLength i) D' :=
      hi D' ((Finset.card_filter_le _ _).trans_lt hD)
    have h_edges : ∀ e ∈ D', e ∈ G.edgeSet := by
      intro e he
      exact (Finset.mem_filter.mp he).2
    have hbad : ¬ (∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ parityLength i →
        signedWalkSum (edgeIndicator D') p = (p.length : ZMod 2)) :=
      fun hp => hnot' ⟨h_edges, hp⟩
    push Not at hbad
    obtain ⟨v, p, hp, hpL, hne⟩ := hbad
    refine ⟨v, p, hp, hpL, ?_⟩
    have heq : signedWalkSum (edgeIndicator D') p = signedWalkSum (edgeIndicator D) p := by
      unfold signedWalkSum
      congr 1
      apply List.map_congr_left
      intro e he
      have heG := p.edges_subset_edgeSet he
      simp [edgeIndicator, D', heG]
    exact fun he => hne (heq.trans he)
  obtain ⟨A, hAfin, hAsize, hAdefect⟩ := exists_finite_parity_kernel h_no
  refine ⟨A, parityBudget i, parityBudget_pos i, hAfin,
    hAsize.trans (twice_parity_branching_size_le i), ?_⟩
  intro E _hEA hEbip
  exact hAdefect E (Set.toFinite E) hEbip

end Erdos74
