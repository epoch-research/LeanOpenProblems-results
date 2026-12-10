import Submission.FiniteColoring
import Submission.PortConsistency28
import Submission.PortPotential

/-! The sparse signed-potential property from finite port consistency and
capped-distance interpolation. -/

open SimpleGraph

namespace Erdos74

/-- Every graph has the sparse signed-potential property used by the dyadic argument. -/
theorem sparsePotentialProperty {V : Type*} (G : SimpleGraph V) :
    SparsePotentialProperty G := by
  classical
  intro F M hM _hF hcycles
  have hsig : Erdos74Signed.finsetSignature F = edgeIndicator F := by
    funext e
    by_cases he : e ∈ F <;> simp [Erdos74Signed.finsetSignature, edgeIndicator, he]
  have hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ 2 * F.card * M →
      Erdos74Signed.walkParity (Erdos74Signed.finsetSignature F) q = 0 := by
    intro a q hq
    rw [hsig]
    exact Erdos74Signed.walkParity_eq_zero_of_short_cycles (edgeIndicator F)
      (2 * F.card * M) hcycles q hq
  obtain ⟨p, hflip, hshort⟩ :=
    Erdos74Signed.exists_sparse_port_bits G F M hM hbalanced
  obtain ⟨h, z, _, happrox, hparity⟩ :=
    G.exists_approx_integer_potential_of_subtype_ports
      (↑F : Set (Sym2 V)) (↑(Erdos74Signed.edgeSupport F) : Set V) p
      (fun _ _ _ he => Erdos74Signed.endpoints_mem_edgeSupport he)
      hflip M hM hshort
  refine ⟨h, z, happrox, ?_⟩
  intro v w hvw
  by_cases he : s(v, w) ∈ F <;> simpa [edgeIndicator, he] using hparity hvw

end Erdos74

