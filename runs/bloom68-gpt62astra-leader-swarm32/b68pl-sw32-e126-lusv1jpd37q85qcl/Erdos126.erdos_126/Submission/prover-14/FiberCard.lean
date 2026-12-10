import FormalConjecturesUtil

namespace Erdos126

theorem card_le_witness_fibers {α ι : Type*} {A : Finset α} {I : Finset ι}
    {P : ι → α → Prop} {m : ℕ}
    (hcover : ∀ a ∈ A, ∃ i ∈ I, P i a)
    (hbound : ∀ i ∈ I, ∀ B ⊆ A, B.Nonempty → (∀ b ∈ B, P i b) → B.card ≤ m) :
    A.card ≤ I.card * m := by
  classical
  let F (i : ι) := A.filter (P i)
  have hF (i : ι) (hi : i ∈ I) : (F i).card ≤ m := by
    by_cases h : (F i).Nonempty
    · exact hbound i hi _ (Finset.filter_subset ..) h (by
        intro b hb
        exact (Finset.mem_filter.mp hb).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
  calc
    A.card ≤ (I.biUnion F).card := by
      apply Finset.card_le_card; intro a ha
      obtain ⟨i, hi, hia⟩ := hcover _ ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ha, hia⟩⟩
    _ ≤ ∑ i ∈ I, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, m := Finset.sum_le_sum hF
    _ = I.card * m := by simp

theorem card_le_two_endpoint_fibers {α ι : Type*} {A : Finset α} (u v : α)
    {S : Finset ι} {P : α → ι → α → Prop} {m : ℕ}
    (hcover : ∀ a ∈ A, (∃ p ∈ S, P u p a) ∨ (∃ p ∈ S, P v p a))
    (hbound : ∀ b, b = u ∨ b = v → ∀ p ∈ S, ∀ B ⊆ A,
      B.Nonempty → (∀ a ∈ B, P b p a) → B.card ≤ m) :
    A.card ≤ 2 * S.card * m := by
  classical
  let I : Finset (α × ι) := ({u, v} : Finset α) ×ˢ S
  have hcov : ∀ a ∈ A, ∃ i ∈ I, P i.1 i.2 a := by
    intro a ha
    rcases hcover a ha with ⟨p, hp, hp'⟩ | ⟨p, hp, hp'⟩
    · exact ⟨(u, p), by simpa [I] using hp, hp'⟩
    · exact ⟨(v, p), by simpa [I] using hp, hp'⟩
  refine (card_le_witness_fibers (m:=m) hcov ?_).trans ?_
  · intro i hi
    have h' := Finset.mem_product.mp hi
    exact hbound i.1 (by simpa using h'.1) i.2 h'.2
  · dsimp [I]; rw [Finset.card_product]
    gcongr; exact (Finset.card_insert_le u {v}).trans (by simp)

end Erdos126
