import Submission.TurnSubgraphs
import Submission.BipartiteTurns
import Submission.Reduction

/-! ## Quantitative bipartite consequences, in the literal project formulation -/
namespace SortedTurn
open SimpleGraph E184Research E184Base Audit184 Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- No given vertex order is needed in the unweighted consequence. An edge-bearing
even bipartite graph takes strictly fewer cycles than its number of nonisolates. -/
theorem even_bipartite_partition (G : SimpleGraph V) (he : EvenDegrees G) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, WalkPiece H) ∧ IsDecomposition G D ∧
      D.card + occupied (univ : Finset G.edgeSet) ≤ G.support.ncard := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨P,hP,hbudget⟩ := sorted_turn_partition G he
  refine ⟨P.image Cycle.part, ?_, hP.decomposition, ?_⟩
  · intro H hH; obtain ⟨C,_,rfl⟩ := mem_image.mp hH; exact C.walkPiece
  · have hpay : P.card ≤ ∑ C ∈ P, (C.descents-1) := calc
      _ = ∑ _ ∈ P, 1 := by simp
      _ ≤ _ := sum_le_sum fun C _ ↦ by have := C.two_le_of_bipartite hb; omega
    exact (Nat.add_le_add_right (card_image_le.trans hpay) _).trans hbudget

theorem even_bipartite_cycles_le (G : SimpleGraph V) (he : EvenDegrees G) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, WalkPiece H) ∧ IsDecomposition G D ∧
      D.card ≤ Fintype.card V := by
  obtain ⟨D,hD,hd,hn⟩ := even_bipartite_partition G he hb
  have hcard := Set.ncard_le_card G.support
  rw [Nat.card_eq_fintype_card] at hcard
  exact ⟨D,hD,hd,by omega⟩

theorem even_bipartite_fits [DecidableEq V] (he : EvenDegrees G) (hb : G.IsBipartite) :
    Fits G (Fintype.card V : ℝ) := by
  obtain ⟨D,hD,hd,hn⟩ := even_bipartite_cycles_le G he hb
  exact ⟨D, fun H hH ↦ (piece_iff_ambient_cycle_or_edge H).mpr (Or.inl (hD H hH)),
    hd, by exact_mod_cast hn⟩

/-- For arbitrary bipartite input, spend at most `n` singleton edges on the
forest outside an even core. `Fits` uses the original subgraph-coercion predicate,
edge-disjoint union predicate, and a real budget. -/
theorem bipartite_fits [DecidableEq V] (G : SimpleGraph V) (hb : G.IsBipartite) :
    Fits G (2 * (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨K,hKG,he,_,hforest⟩ := even_core G
  obtain ⟨A,hA,ha,hcard⟩ := single_edge_decomposition (G \ K)
  have hsize : A.card ≤ Fintype.card V := by
    have hsub : A.card ≤ Fintype.card V - 1 := by
      rw [hcard]; convert hforest using 1; simp only [edgeFinset_card, ← Nat.card_eq_fintype_card]
    omega
  rw [two_mul]
  exact join_fits hKG (even_bipartite_fits he (hb.mono_left hKG))
    ⟨A, fun H hH ↦ Or.inr (hA H hH), ha, by exact_mod_cast hsize⟩

end
end SortedTurn
