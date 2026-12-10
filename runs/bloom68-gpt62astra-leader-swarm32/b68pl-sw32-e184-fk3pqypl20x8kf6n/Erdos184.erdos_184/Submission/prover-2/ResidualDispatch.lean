import Submission.ResidualFinal
import Submission.DispatchJoin

/-! # Dispatcher-to-residual-core adapter -/
namespace Erdos184.ResidualCore

/-- Exact residual packing for a concrete pair of edge-disjoint dispatch families. The routed
vertex region `B` may be the core minus heavy vertices; the final residual graph itself always
retains the whole core. -/
theorem residualPack_dispatch {V I J K : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype I] [Fintype J] {M D : ℕ}
    {B : Finset V} {s t : I → V} {a b : J → V} {bin : I → K} {avoid : I → Finset V}
    (w : DenseSeed.Witness G M 100 2002 64)
    (W : Dispatch.Combined G B s t a b bin avoid D
      (2 * ((Fintype.card V / w.A^10) + ((Fintype.card V / w.A^20) + (Fintype.card V / w.A^20))))) :
    DenseAssembly.Pack G ((G.between w.core w.core).edgeSet \
      ((⋃ j, (W.spoke j).edgeSet) ∪ (⋃ i, (W.bulk i).edgeSet))) (7 * w.core.card) := by
  apply residualPack_routes w W.bulk W.spoke
  intro v
  convert! W.incidence_le v using 2
  ext e
  simp [Dispatch.uses]

end Erdos184.ResidualCore
