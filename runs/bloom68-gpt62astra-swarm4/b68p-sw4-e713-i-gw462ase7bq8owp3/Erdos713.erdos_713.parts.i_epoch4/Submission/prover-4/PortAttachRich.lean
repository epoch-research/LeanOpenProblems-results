import Submission.PortAssembly

/-! # Attaching disjoint books to a two-witness placement on rich lines -/

namespace E713.Ports

open Finset SimpleGraph

/-- The first witness (index 0) gets the book; the second witness is left bare. -/
private def richTag : CoreSlot → PortLabel 2
  | .port p a => portLabel 2 p a
  | .root r => rootLabel 0 r
  | .second e => rootLabel 1 (.inr e)

private theorem richTag_injective : Function.Injective richTag := by
  have other (r e) : rootLabel (0 : Fin 2) r ≠ rootLabel 1 (.inr e) := by
    cases r <;> simp [rootLabel]
  rintro (⟨p,a⟩|r|e) (⟨q,b⟩|s|e') he
  · have h : (p,a) = (q,b) := portLabel_injective 2 he
    cases h; rfl
  · exact False.elim (portLabel_ne_rootLabel p a 0 s he)
  · exact False.elim (portLabel_ne_rootLabel p a 1 (.inr e') he)
  · exact False.elim (portLabel_ne_rootLabel q b 0 r he.symm)
  · exact congrArg CoreSlot.root (rootLabel_injective (0 : Fin 2) he)
  · exact False.elim (other r e' he)
  · exact False.elim (portLabel_ne_rootLabel q b 1 (.inr e) he.symm)
  · exact False.elim (other s e he.symm)
  · exact congrArg CoreSlot.second (Sum.inr.inj (rootLabel_injective (1 : Fin 2) he))

variable {V : Type*} {G : SimpleGraph V}

private def richCore (h : Placement portLayout 2 (richRel G)) : CorePlacement G where
  label := ⟨fun i => h.label (richTag i), h.label.injective.comp richTag_injective⟩
  old_inc p l hi := (h.port_old_inc p l hi).1
  first_inc e p a hi := (h.port_link_inc e p a hi 0).1
  second_inc e p a hi := (h.port_link_inc e p a hi 1).1

/-- The forbidden set starts with the entire core, not just the roots. After
before the next attachment its size is at most `162 + 56 * 29 < 1815`. -/
private theorem attach_rich (c : CorePlacement G) (hr : ∀ r, Rich G (c.label (.root r))) :
    J ⊑ G := by
  classical
  let base := univ.map c.label
  have hcore : Fintype.card CoreSlot = 162 := by
    simpa [Rt, Link] using (Fintype.card_congr CoreSlot.proxyTypeEquiv).symm
  have hbase : base.card = 162 := by simp [base, hcore]
  let Family := (r : Rt) → RootBook G (c.label (.root r))
  have pack (s : Finset Rt) : ∃ b : Family,
      (∀ r ∈ s, Disjoint (b r).foot base) ∧
      (s : Set Rt).PairwiseDisjoint (fun r => (b r).foot) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun r => (hr r ∅ (by simp)).choose, by simp, by simp⟩
    | @insert r s hrs ih =>
      obtain ⟨b, hb, hs⟩ := ih
      let used := s.biUnion (fun i => (b i).foot)
      have hu : used.card ≤ s.card * 29 := card_biUnion_le_card_mul _ _ _ (by simp)
      have hne : s ≠ univ := by intro he; exact hrs (he.symm ▸ mem_univ r)
      have hsize : s.card < 57 := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq (by simp [show Fintype.card Rt = 57 by decide])
      obtain ⟨p, hp⟩ := hr r (base ∪ used) (by
        have := card_union_le base used
        omega)
      obtain ⟨hpbase, hpused⟩ := disjoint_union_right.mp hp
      have hpold := (disjoint_biUnion_right ..).mp hpused
      let b' : Family := Function.update b r p
      have hnew : b' r = p := Function.update_self ..
      have keep (j) (hj : j ∈ s) : b' j = b j :=
        Function.update_of_ne (fun (he : j = r) => hrs (he ▸ hj)) ..
      refine ⟨b', ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rwa [hnew]
        · rw [keep j hj]; exact hb j hj
      · have hrest : (s : Set Rt).PairwiseDisjoint (fun i => (b' i).foot) := by
          intro i hi j hj hij
          change Disjoint (b' i).foot (b' j).foot
          rw [keep i hi, keep j hj]; exact hs hi hj hij
        rw [coe_insert]
        apply hrest.insert_of_notMem hrs
        intro j hj
        rw [hnew, keep j hj]; exact hpold j hj
  obtain ⟨b, hb, hs⟩ := pack univ
  exact c.contains b (fun r i hi => disjoint_left.mp (hb r (mem_univ _)) hi
    (mem_map_of_mem _ (mem_univ i))) (fun i j hij => hs (mem_univ i) (mem_univ j) hij)

/-- A two-witness placement on rich lines contains the concrete graph `J`. -/
theorem rich_plant_contains (h : Placement portLayout 2 (richRel G)) : J ⊑ G := by
  apply attach_rich (richCore h)
  intro r
  obtain ⟨x, hx⟩ := h.root_used 0 r
  exact hx.2

end E713.Ports
