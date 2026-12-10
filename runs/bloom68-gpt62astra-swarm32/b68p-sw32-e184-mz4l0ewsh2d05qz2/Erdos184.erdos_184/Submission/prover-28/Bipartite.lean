import Submission.Cost
import Submission.WindingInit
import Submission.BipCount
import Submission.Orbit

/-! # A linear cycle-and-edge decomposition in the bipartite case -/
namespace Erdos184Aux
open Equiv SimpleGraph
open scoped Classical

set_option maxHeartbeats 1000000 in
/-- A graph with an alternating Boolean coloring and even degrees partitions into at
    most `n` simple cycles. -/
theorem cost_even_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (hb : ∀ {v w}, G.Adj v w → c v ≠ c w) (he : ∀ v, Even (G.degree v)) :
    cost G ≤ Fintype.card V := by
  classical
  let r : V → ℕ := fun v ↦ (Fintype.equivFin V v).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  obtain ⟨a,b,σ,hE,hσ,hcount⟩ := winding_init G he (fun _ => r) (fun _ => hr)
  obtain ⟨τ,hτ,hs,hbound⟩ := bipartite_refine_bound a b r σ hσ c (fun e => hb (G.mem_edgeSet.mp (hE e ▸ e.property)))
  obtain ⟨D,hg,hd,hcard⟩ := decomposition_of_simple_circuits a b τ hE hτ hs
  apply (cost_le_of_decomp D ?_ hd).trans ((hcard.trans hbound).trans hcount)
  intro H hH
  left
  obtain ⟨hconn,hreg⟩ := hg H hH
  exact ⟨hconn, by convert! hreg⟩

set_option maxHeartbeats 1000000 in
/-- Every bipartite graph has a decomposition into at most `2n` cycles or single edges. -/
theorem cost_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (hb : ∀ {v w}, G.Adj v w → c v ≠ c w) : cost G ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨B,_,hB,hev⟩ := exists_even_deletion G
  obtain ⟨D,hg,hd,hD⟩ := cost_spec (G.deleteEdges B)
  obtain ⟨E,hg',hd',hE⟩ := extend_decomposition G B D hg hd
  have hK := cost_even_bipartite (G.deleteEdges B) c (fun h => hb ((G.deleteEdges_le B) h)) (by
    intro v
    convert! hev v using 2)
  exact (cost_le_of_decomp E hg' hd').trans (by omega)

end Erdos184Aux
