import Mathlib

/-! # Peeling low-degree vertices, keeping track of actual vertex counts -/
namespace Family571
open SimpleGraph Fintype Finset
noncomputable section
open Classical

/-- The usual deletion argument in hereditary form. It suffices to find one
vertex of degree at most `d` in each nonempty subgraph. -/
theorem edges_le_of_low_vertex {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (h : ∀ (W : Type) [Fintype W] [Nonempty W] (K : SimpleGraph W), K ⊑ G → ∃ v, K.degree v ≤ d) :
    G.edgeFinset.card ≤ Fintype.card V * d := by
  cases isEmpty_or_nonempty V with
  | inl hempty => simp [Subsingleton.elim G ⊥]
  | inr hn =>
    obtain ⟨v,hv⟩ := h V G (.refl G)
    let S : Set V := {v}ᶜ
    have hsize : Fintype.card S + 1 = Fintype.card V := by
      rw [Fintype.card_compl_set, @Fintype.card_unique (↥({v} : Set V))]; have := Fintype.card_pos (α := V); omega
    have hsmall := edges_le_of_low_vertex (G.induce S) d
      (fun W _ _ K he ↦ h W K (he.trans ⟨Copy.induce G S⟩))
    have hE : (G.induce S).edgeFinset.card = G.edgeFinset.card - G.degree v := by
      rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
    have hs : G.edgeFinset.card - G.degree v ≤ Fintype.card S * d := by
      rw [← hE]; convert! hsmall
    calc
      G.edgeFinset.card ≤ Fintype.card S * d + d := by omega
      _ = Fintype.card V * d := by rw [← hsize,Nat.succ_mul]
termination_by Fintype.card V
decreasing_by
  rw [Fintype.card_compl_set, @Fintype.card_unique (↥({v} : Set V))]; have := Fintype.card_pos (α := V); omega

end
end Family571
