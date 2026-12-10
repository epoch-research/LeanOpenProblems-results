import Submission.BipHeavy
import Submission.WindInitial
import Submission.Preparation

/-!
# Linear cycle and edge decompositions of bipartite graphs

`cycles_of_even` partitions the edges of an even-degree bipartite graph into at most one
cycle per vertex in total. `cycles_or_edges` allows arbitrary vertex degrees and gives at
most twice as many pieces as vertices. Neither theorem requires connectivity.
-/

namespace Erdos184.BipBound

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- An even-degree bipartite graph admits a decomposition into at most `|V|` cycles,
where connectivity and 2-regularity are tested on each piece's own vertex set. -/
theorem cycles_of_even (G : SimpleGraph V) (hb : G.IsBipartite)
    (heven : Erdos184Preparation.EvenDegrees G) :
    ∃ D : Finset G.Subgraph, (∀ S ∈ D, Erdos184Preparation.IsCycleGraph S.coe) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card V := by
  let rank : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨O, σ, _, hσ, hw⟩ := WindInitial.exists_initial_keySum G heven rank
  let tail (e : O.DirectedEdge) := e.val.fst
  let head (e : O.DirectedEdge) := e.val.snd
  have hweight : Circuit.weight (BipHeavy.key tail head rank) σ ≤ Fintype.card V := hw
  obtain ⟨D, hD, hc, hcard⟩ := BipHeavy.bipartite_circuit_decomposition G hb tail head
    O.edgeEquiv (fun _ ↦ rfl) rank σ hσ
  refine ⟨D, ?_, hD, hcard.trans ((Nat.sub_le _ _).trans hweight)⟩
  intro S hS
  exact ⟨(hc S hS).1, OrbitDecomp.regular_changeInstance (hc S hS).2⟩

/-- Any bipartite graph on `V` admits an edge partition into at most `2 * |V|` pieces,
each a cycle or a single edge. The even spanning subgraph and its forest complement
are both charged against the original vertex type. -/
theorem cycles_or_edges (G : SimpleGraph V) (hb : G.IsBipartite) :
    ∃ A : Finset G.Subgraph, (∀ S ∈ A, Erdos184Preparation.IsCycleOrEdge S.coe) ∧
      IsDecomposition G A ∧ A.card ≤ 2 * Fintype.card V := by
  obtain ⟨H, hmax, _, hforest⟩ := Erdos184Preparation.exists_maximal_even_with_forest G
  have hbH : H.IsBipartite := Colorable.mono_left hmax.1.1 hb
  obtain ⟨D, hc, hD, hn⟩ := cycles_of_even H hbH hmax.1.2
  obtain ⟨A, ha, hA, hsize⟩ := Erdos184Preparation.extend_cycle_decomposition hmax.1.1 hc hD
  exact ⟨A, ha, hA, hsize.trans ((Nat.add_le_add hn hforest).trans_eq (two_mul _).symm)⟩

end Erdos184.BipBound
