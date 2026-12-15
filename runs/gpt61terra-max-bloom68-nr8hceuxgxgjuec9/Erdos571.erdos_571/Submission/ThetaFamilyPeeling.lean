import Submission.TreeCountPeel

/-!
# Support-sensitive low-degree peeling

The standard degeneracy bound can be stated using the number of vertices
incident to an edge, rather than all vertices in the ambient graph.  This
form is useful for sparse subgraphs between BFS layers.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamilyPeeling

set_option maxHeartbeats 1000000 in
/-- If every nonempty subgraph has a support vertex of degree at most `d`,
then the number of edges is at most `d` times the size of the support. -/
theorem edges_le_support_of_hereditary_low_degree {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ d) :
    G.edgeFinset.card ≤ d * Fintype.card G.support := by
  classical
  have haux : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      H.edgeFinset.card = m → H.edgeFinset.card ≤ d * Fintype.card H.support := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H inst hle he
      by_cases hs : H.support.Nonempty
      · obtain ⟨v, hv, hd⟩ := hlow H hle hs
        let J := H.deleteIncidenceSet v
        have hJle : J ≤ G := (H.deleteIncidenceSet_le v).trans hle
        have hedges : J.edgeFinset.card = H.edgeFinset.card - H.degree v :=
          H.card_edgeFinset_deleteIncidenceSet v
        have hdpos : 0 < H.degree v := (H.degree_pos_iff_mem_support v).mpr hv
        have hdle : H.degree v ≤ H.edgeFinset.card := H.degree_le_card_edgeFinset v
        have hJlt : J.edgeFinset.card < m := by omega
        have hrec := ih J.edgeFinset.card hJlt J hJle rfl
        have hdrop : Fintype.card J.support ≤ Fintype.card H.support - 1 :=
          H.card_support_deleteIncidenceSet hv
        have hpos : 0 < Fintype.card H.support := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
        have hdrop' : Fintype.card J.support + 1 ≤ Fintype.card H.support := by omega
        calc
          H.edgeFinset.card = J.edgeFinset.card + H.degree v := by omega
          _ ≤ d * Fintype.card J.support + d := Nat.add_le_add hrec hd
          _ = d * (Fintype.card J.support + 1) := by ring
          _ ≤ d * Fintype.card H.support := Nat.mul_le_mul_left d hdrop'
      · have hempty : H.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
        have hH : H = ⊥ := H.support_eq_bot_iff.mp hempty
        subst H
        simp
  exact haux G.edgeFinset.card G le_rfl rfl

end E571ThetaFamilyPeeling
