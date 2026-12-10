import Submission.SortedBipartite

open SimpleGraph Finset
open scoped Classical

namespace EG
noncomputable section
universe u
variable {V : Type u} [Fintype V]

private theorem ex_cost (G : SimpleGraph V) : ∃ k : ℕ, Audit184.Fits G (k : ℝ) := by
  obtain ⟨D,hD,hd,hc⟩ := Audit184.single_edge_decomposition G
  exact ⟨D.card, D, fun H hH ↦ Or.inr (hD H hH), hd, le_rfl⟩

/-- Minimum size of a cycle/edge partition. -/
def q (G : SimpleGraph V) : ℕ := Nat.find (ex_cost G)

theorem fits_q (G : SimpleGraph V) : Audit184.Fits G (q G : ℝ) := Nat.find_spec (ex_cost G)

theorem q_le_of_fits {G : SimpleGraph V} {k : ℕ} (h : Audit184.Fits G (k : ℝ)) : q G ≤ k := Nat.find_min' _ h

theorem q_le_edges (G : SimpleGraph V) : q G ≤ G.edgeFinset.card := by
  obtain ⟨D,hD,hd,hc⟩ := Audit184.single_edge_decomposition G
  exact q_le_of_fits ⟨D, fun H hH ↦ Or.inr (hD H hH), hd, by exact_mod_cast hc.le⟩

theorem q_split {K G : SimpleGraph V} (h : K ≤ G) : q G ≤ q K + q (G \ K) :=
  q_le_of_fits (by simpa using E184Research.join_fits h (fits_q K) (fits_q (G \ K)))

theorem q_bip {G : SimpleGraph V} (h : G.IsBipartite) : q G ≤ 2 * Fintype.card V :=
  q_le_of_fits (by simpa using SortedTurn.bipartite_fits G h)

structure Model where
  n : ℕ
  graph : SimpleGraph (Fin n)

abbrev Model.m (X : Model) : ℕ := X.graph.edgeFinset.card
abbrev Model.val (X : Model) : ℕ := q X.graph
end
end EG
