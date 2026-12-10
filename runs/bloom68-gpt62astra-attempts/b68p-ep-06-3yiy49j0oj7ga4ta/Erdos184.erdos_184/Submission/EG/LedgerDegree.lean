import Submission.EG.LedgerIndex

/-! # Degree charged to vertex incidences

A simple path contributes at most two neighbors at a vertex it visits, and
none elsewhere. We charge an endpoint occurrence even if it is a singleton.
-/
namespace EG.Ledger

private theorem cons_degree (U : Finset ℕ) (x a : ℕ) (l : List ℕ) (hn : (a :: l).Nodup) :
    (adjIn (pathEdges (a :: l)) x U).card ≤ if x = a then 1 else if x ∈ l then 2 else 0 := by
  induction l generalizing a with
  | nil => simp [pathEdges, adjIn]
  | cons b l ih =>
    have htail := ih b hn.of_cons
    have he : pathEdges (a :: b :: l) = insert s(a,b) (pathEdges (b :: l)) := by simp [pathEdges]
    let T := adjIn (pathEdges (b :: l)) x U
    let H := adjIn (pathEdges (a :: b :: l)) x U
    have step {y : ℕ} (hy : y ∈ H) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ y ∈ T := by
      obtain ⟨hyU, hyE⟩ := Finset.mem_filter.mp hy
      rw [he] at hyE
      rcases Finset.mem_insert.mp hyE with h | h
      · exact (Sym2.eq_iff.mp h).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hyU, h⟩))
    change T.card ≤ _ at htail
    change H.card ≤ _
    by_cases ha : x = a
    · have hnot : x ∉ b :: l := ha ▸ (List.nodup_cons.mp hn).1
      have hb : x ≠ b := fun h => hnot (List.mem_cons.mpr (Or.inl h))
      have hl : x ∉ l := fun h => hnot (List.mem_cons_of_mem _ h)
      have hsub : H ⊆ insert b T := by
        intro y hy
        rcases step hy with h | h | h
        · exact Finset.mem_insert.mpr (Or.inl h.2)
        · exact (hb h.1).elim
        · exact Finset.mem_insert_of_mem h
      simp only [hb, hl, if_false] at htail
      simp only [ha, if_true]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans (by omega))
    · by_cases hb : x = b
      · have hsub : H ⊆ insert a T := by
          intro y hy
          rcases step hy with h | h | h
          · exact (ha h.1).elim
          · exact Finset.mem_insert.mpr (Or.inl h.2)
          · exact Finset.mem_insert_of_mem h
        simp only [hb, if_true] at htail
        have hmem : x ∈ b :: l := List.mem_cons.mpr (Or.inl hb)
        simp only [ha, if_false, hmem, if_true]
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans (by omega))
      · have hsub : H ⊆ T := fun _ hy => ((step hy).resolve_left (fun h => ha h.1)).resolve_left (fun h => hb h.1)
        simpa [ha, hb] using (Finset.card_le_card hsub).trans htail

private theorem path_degree (U : Finset ℕ) (x : ℕ) (l : List ℕ) (hn : l.Nodup) :
    (adjIn (pathEdges l) x U).card ≤ if x ∈ l then 2 else 0 := by
  cases l with
  | nil => simp [pathEdges, adjIn]
  | cons a l =>
    apply (cons_degree U x a l hn).trans
    by_cases h : x = a <;> simp [h]

/-- Neighbors in the union are covered by the per-path neighborhoods. -/
theorem spent_degree (U : Finset ℕ) (S : Finset Key) (p : Paths)
    (hn : ∀ j ∈ S, (p j).Nodup) (x : ℕ) :
    (adjIn (spent S p) x U).card ≤ 2 * (uses S p x + hits S x) := by
  have hsub : adjIn (spent S p) x U ⊆ S.biUnion (fun j => adjIn (pathEdges (p j)) x U) := by
    intro y hy
    obtain ⟨hyU, he⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hyU, hyj⟩⟩
  apply ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
  unfold uses hits
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply (path_degree U x (p j) (hn j hj)).trans
  by_cases hs : (ask j).src = x ∨ (ask j).dst = x
  · simp only [hs, if_true]; split_ifs <;> decide
  · have h1 : x ≠ (ask j).src := fun h => hs (Or.inl h.symm)
    have h2 : x ≠ (ask j).dst := fun h => hs (Or.inr h.symm)
    by_cases hx : x ∈ p j
    · have hi : x ∈ inner j (p j) := mem_inner.mpr ⟨hx, h1, h2⟩
      rw [if_pos hx, if_pos hi, if_neg hs]; decide
    · simp only [hx, if_false, Nat.zero_le]

end EG.Ledger
