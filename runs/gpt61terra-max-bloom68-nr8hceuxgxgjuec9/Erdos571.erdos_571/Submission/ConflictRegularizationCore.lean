import Submission.ThetaFamilyPeeling

/-!
# A quantitative finite graph core

Repeatedly delete the edges incident to a support vertex of degree at
most `t`.  This leaves a subgraph of minimum support degree greater than
`t`, while losing at most `t` times the original support size in edges.
The result is independent of any conflict relation and works on the same
ambient vertex type, which is convenient for later local-conflict pullback.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem card_fintype_irrel {α : Type*} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ :=
  @Fintype.card_congr α α i₁ i₂ (Equiv.refl α)

set_option maxHeartbeats 1000000 in
/-- Quantitative low-degree peeling on a finite simple graph. -/
theorem exists_high_degree_core (G : SimpleGraph V) (t : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v ∈ H.support, t < H.degree v) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + t * Fintype.card G.support := by
  classical
  have haux : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeFinset.card = m →
      ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ v ∈ H.support, t < H.degree v) ∧
        G.edgeFinset.card ≤ H.edgeFinset.card + t * Fintype.card G.support := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G hcard
      by_cases hlow : ∃ v ∈ G.support, G.degree v ≤ t
      · obtain ⟨v, hv, hd⟩ := hlow
        let J := G.deleteIncidenceSet v
        have hJle : J ≤ G := G.deleteIncidenceSet_le v
        have heJ : J.edgeFinset.card = G.edgeFinset.card - G.degree v :=
          G.card_edgeFinset_deleteIncidenceSet v
        have hdpos : 0 < G.degree v := (G.degree_pos_iff_mem_support v).mpr hv
        have hdle : G.degree v ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v
        have hlt : J.edgeFinset.card < m := by omega
        obtain ⟨H, hHJ, hmin, hret⟩ := ih J.edgeFinset.card hlt J (by
          congr 1
          ext e
          simp)
        refine ⟨H, hHJ.trans hJle, hmin, ?_⟩
        have hret' : J.edgeFinset.card ≤ H.edgeFinset.card + t * Fintype.card J.support := by
          convert! hret using 1
          · congr 1
            ext e
            simp
          · congr 1
            congr 1
            apply card_fintype_irrel
        have hdrop : Fintype.card J.support + 1 ≤ Fintype.card G.support := by
          have h : Fintype.card J.support ≤ Fintype.card G.support - 1 :=
            G.card_support_deleteIncidenceSet hv
          have hpos : 0 < Fintype.card G.support := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
          omega
        calc
          G.edgeFinset.card = J.edgeFinset.card + G.degree v := by omega
          _ ≤ H.edgeFinset.card + t * Fintype.card J.support + t := by omega
          _ = H.edgeFinset.card + t * (Fintype.card J.support + 1) := by ring
          _ ≤ H.edgeFinset.card + t * Fintype.card G.support :=
            Nat.add_le_add_left (Nat.mul_le_mul_left t hdrop) _
      · refine ⟨G, le_rfl, ?_, ?_⟩
        · intro v hv
          exact Nat.lt_of_not_ge (fun hd => hlow ⟨v,hv,hd⟩)
        · simp
  exact haux G.edgeFinset.card G rfl

end E571ConflictRegularization
