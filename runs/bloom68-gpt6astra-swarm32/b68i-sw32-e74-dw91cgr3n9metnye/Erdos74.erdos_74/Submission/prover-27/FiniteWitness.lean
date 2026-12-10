import Submission.FiniteColoring
import Submission.PortConsistency28
import Submission.PortPotential
import Submission.GraphParityKernel27

/-! # Finite obstruction witnesses via the closed-walk parity kernel

The port-consistency construction is joined to the truncated-distance potential,
and the resulting finite multiscale coloring theorem is combined with the
independent closed-walk kernel `GraphParityKernel27`. This module does not
import or depend on either theorem in `Submission.Spec`.
-/

open SimpleGraph

namespace Erdos74.Witness27

universe u
variable {V : Type u}

/-- Balanced short simple cycles suffice for the sparse near-gradient property.
Cycle extraction first gives all short closed walks; consistent port bits then
extend by capped distance on the graph with the signature edges deleted. -/
theorem sparsePotentialProperty (G : SimpleGraph V) : SparsePotentialProperty G := by
  classical
  intro F M hM _hF hcycles
  have hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ 2 * F.card * M →
      Erdos74Signed.walkParity (Erdos74Signed.finsetSignature F) q = 0 := by
    intro a q hq
    exact Erdos74Signed.walkParity_eq_zero_of_short_cycles
      (Erdos74Signed.finsetSignature F) (2 * F.card * M)
      (fun v c hc hcl => hcycles v c hc hcl) q hq
  obtain ⟨p, hflip, hshort⟩ :=
    Erdos74Signed.exists_sparse_port_bits G F M hM hbalanced
  obtain ⟨h, z, _, happrox, hparity⟩ :=
    G.exists_approx_integer_potential_of_subtype_ports
      (↑F : Set (Sym2 V)) (↑(Erdos74Signed.edgeSupport F) : Set V) p
      (by
        intro v w _hvw he
        exact Erdos74Signed.endpoints_mem_edgeSupport he)
      hflip M hM hshort
  refine ⟨h, z, happrox, ?_⟩
  intro v w hvw
  simpa only [edgeIndicator, Finset.mem_coe] using hparity hvw

/-- Every finite graph which is not four-colorable contains an actual finite
subgraph with edge-bipartization number at least a positive `d` and at most
`(2^21 * d^2)^(d+1)` vertices. The branching constraints are all short closed
walks, independently of the simple-cycle graph specialization. -/
theorem finite_witness (V : Type u) [Fintype V] (G : SimpleGraph V)
    (hnot : ¬ G.Colorable 4) :
    ∃ (A : G.Subgraph) (d : ℕ), 0 < d ∧ A.verts.Finite ∧
      A.verts.ncard ≤ parityWitnessBound d ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → (A.deleteEdges E).coe.IsBipartite →
        d ≤ E.ncard := by
  obtain ⟨i, hi⟩ := exists_scale_without_small_parity_signature G
    (sparsePotentialProperty G) hnot
  have hno : ∀ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet →
      D.card < parityBudget i → ¬ GraphParityKernel27.ShortSignature G (parityLength i) D := by
    intro D hDG hD hsig
    apply hi D hD
    refine ⟨fun e he => hDG he, ?_⟩
    intro v c _hc hcl
    exact hsig v c hcl
  obtain ⟨A, hAfin, hAcard, hAdefect⟩ :=
    GraphParityKernel27.exists_subgraph_obstruction G hno
  exact ⟨A, parityBudget i, parityBudget_pos i, hAfin,
    hAcard.trans (twice_parity_branching_size_le i), hAdefect⟩

end Erdos74.Witness27
