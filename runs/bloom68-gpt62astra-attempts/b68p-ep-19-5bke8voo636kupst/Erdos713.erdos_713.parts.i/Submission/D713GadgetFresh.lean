import Submission.D713GadgetDefs

/-! Extending a finite list of reserved, nonisolated groups by distinct fresh neighbors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph Function Finset
open scoped Classical

/-- Reserve the old image, then choose a distinct representative among the
remaining neighbors for each request. The returned list is again all live. -/
theorem extend_groups {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    {Q : SimpleGraph V} {D : ℕ} (hd : ∀ x, Q.degree x = 0 ∨ D ≤ Q.degree x)
    (e : A ↪ V) (live : ∀ a, 0 < Q.degree (e a)) (parent : I → A)
    (room : Fintype.card A + Fintype.card I ≤ D) :
    ∃ t : A ⊕ I ↪ V, (∀ a, t (.inl a) = e a) ∧
      (∀ i, Q.Adj (e (parent i)) (t (.inr i))) ∧ (∀ a, 0 < Q.degree (t a)) := by
  classical
  let old := univ.map e
  let pool (i : I) := Q.neighborFinset (e (parent i)) \ old
  have enough (i : I) : Fintype.card I ≤ (pool i).card := by
    have deg := (hd (e (parent i))).resolve_left (live (parent i)).ne'
    apply le_trans _ (le_card_sdiff old _)
    simp only [card_neighborFinset_eq_degree,old,card_map,card_univ]; omega
  have hall (s : Finset I) : s.card ≤ (s.biUnion pool).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact s.card_le_univ.trans ((enough i).trans (card_le_card (subset_biUnion_of_mem pool hi)))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  have adj (i : I) := (Q.mem_neighborFinset ..).mp (mem_sdiff.mp (mem i)).1
  have sep (a : A) (i : I) : e a ≠ f i := fun h ↦ (mem_sdiff.mp (mem i)).2
    (mem_map.mpr ⟨a, mem_univ _, h⟩)
  exact ⟨⟨Sum.elim e f, e.injective.sumElim inj sep⟩, fun _ ↦ rfl, adj,
    fun a ↦ Sum.recOn a live fun i ↦ (adj i).degree_pos_right⟩

end D713.Gadget
