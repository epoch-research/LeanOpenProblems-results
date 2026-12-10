import Submission.Tight7
import Submission.EnergyBound

/-! The pure packet energy bound, in the interface consumed by the tight-dyad geometry. -/
namespace Erdos101.Tight7

universe ve vv

/-- `Packet.energy_bound` gives the hereditary bound on the same marked pairs.
Its additional guarantee `0 < K` is not needed here. -/
theorem energyBound : EnergyBound.{ve,vv} := by
  intro d hd
  obtain ⟨K, N, _, H⟩ := Packet.energy_bound.{ve,vv} d hd
  exact ⟨K, N, fun B u hn hp hc => H B (fun e i => u i e) hn hp hc⟩

/-- Tight-dyad sparsity for honest drawings, with no energy or disk-sparsity assumption. -/
theorem sparse_of_energy : TightSparse.{ve,vv} :=
  tight_sparse_of_energy energyBound

end Erdos101.Tight7

#print axioms Erdos101.Packet.energy_bound
#print axioms Erdos101.Tight7.energyBound
#print axioms Erdos101.Tight7.sparse_of_energy
