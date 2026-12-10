import FormalConjecturesUtil

/-! # Nonempty induced subgraphs of large minimum degree -/

namespace E184Aux

open scoped Classical in
/-- A finite graph with more than `d` edges per vertex contains a nonempty induced
subgraph in which every vertex has degree at least `d`. -/
theorem exists_induce_high_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d : ℕ} (hdense : d * Fintype.card V < G.edgeFinset.card) :
    ∃ s : Set V, s.Nonempty ∧ ∀ v : s, d ≤ (G.induce s).degree v := by
  by_cases hall : ∀ v : V, d ≤ G.degree v
  · have he : G.edgeFinset.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hdense)
    obtain ⟨u, _, _⟩ := G.ne_bot_iff_exists_adj.mp (SimpleGraph.edgeFinset_nonempty.mp he)
    refine ⟨Set.univ, ⟨u, Set.mem_univ _⟩, fun v ↦ ?_⟩
    refine (hall (G.induceUnivIso v)).trans_eq ?_
    apply -synthAssignedInstances SimpleGraph.Iso.degree_eq
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    -- Deleting `x` costs one vertex and fewer than `d` edges.
    let t : Set V := {x}ᶜ
    have hcard : Fintype.card t + 1 = Fintype.card V := by
      dsimp only [t]
      rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V)]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x⟩)
    have hdense' : d * Fintype.card t < (G.induce t).edgeFinset.card := by
      rw [G.card_edgeFinset_induce_compl_singleton x, G.card_edgeFinset_deleteIncidenceSet x]
      rw [← hcard, Nat.mul_add, Nat.mul_one] at hdense
      omega
    obtain ⟨s, hs, hdeg⟩ := exists_induce_high_degree (G.induce t) hdense'
    -- The recursively obtained core embeds as an induced subgraph of `G`.
    let e : (G.induce t).induce s ↪g G := (SimpleGraph.Embedding.induce t).comp (.induce s)
    have := hs.to_subtype
    refine ⟨Set.range e, Set.range_nonempty e, fun v ↦ ?_⟩
    obtain ⟨w, rfl⟩ := e.isoInduceRange.surjective v
    refine (hdeg w).trans_eq (.symm ?_)
    apply -synthAssignedInstances SimpleGraph.Iso.degree_eq
termination_by Fintype.card V
decreasing_by exact Nat.lt_of_succ_le hcard.le

end E184Aux
