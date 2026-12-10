import FormalConjecturesUtil

/-! # Covering sums by weighted residue buckets -/

namespace Erdos126

theorem scaled_card_le_of_cover24 {α ι : Type*} {A E : Finset α} {I : Finset ι}
    {C : ι → Finset α} {T U : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ b ∈ A, b ∈ E ∨ ∃ i ∈ I, b ∈ C i)
    (hcell : ∀ i ∈ I, ((C i).card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ (E.card : ℝ) * T + (I.card : ℝ) * U := by
  classical
  have hsub : A ⊆ E ∪ I.biUnion C := by
    intro b hb
    simpa only [Finset.mem_union, Finset.mem_biUnion] using hcov b hb
  have hcard : A.card ≤ E.card + ∑ i ∈ I, (C i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcast : (A.card : ℝ) ≤ E.card + ∑ i ∈ I, ((C i).card : ℝ) := by
    exact_mod_cast hcard
  calc
    (A.card : ℝ) * T ≤ ((E.card : ℝ) + ∑ i ∈ I, ((C i).card : ℝ)) * T :=
      mul_le_mul_of_nonneg_right hcast hT
    _ = (E.card : ℝ) * T + ∑ i ∈ I, (C i).card * T := by rw [add_mul, Finset.sum_mul]
    _ ≤ (E.card : ℝ) * T + ∑ _i ∈ I, U := add_le_add_right (Finset.sum_le_sum hcell) _
    _ = _ := by simp

theorem weighted_pivot_cover24 {α β γ : Type*} {A E : Finset α} {P : Finset β} {S : Finset γ}
    {T U : ℝ} (hT : 0 ≤ T) (B : β → γ → Finset α)
    (hcov : ∀ b ∈ A, b ∈ E ∨ ∃ a ∈ P, ∃ p ∈ S, b ∈ B a p)
    (hcell : ∀ a ∈ P, ∀ p ∈ S, ((B a p).card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ E.card * T + P.card * S.card * U := by
  have h := scaled_card_le_of_cover24 (A := A) (E := E) (U := U) (I := P ×ˢ S)
    (C := fun i => B i.1 i.2) hT (fun b hb => ?_) (fun i hi => ?_)
  · simpa using h
  · rcases hcov b hb with he | ⟨a, ha, p, hp, hc⟩
    · exact Or.inl he
    · exact Or.inr ⟨(a, p), Finset.mem_product.mpr ⟨ha, hp⟩, hc⟩
  · exact hcell _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2

theorem raw_star_cover24 {A E P S : Finset ℕ} {U T : ℝ} (hT : 0 ≤ T)
    {w : ℕ → ℕ → ℕ → ℝ}
    (hcov : ∀ b ∈ A, b ∉ E → ∃ a ∈ P, ∃ p ∈ S, T ≤ w p a b)
    (hcell : ∀ a ∈ P, ∀ p ∈ S, ∀ B ⊆ A, (∀ b ∈ B, T ≤ w p a b) →
      (B.card : ℝ) * T ≤ U) :
    (A.card : ℝ) * T ≤ E.card * T + P.card * S.card * U := by
  classical
  let B : ℕ → ℕ → Finset ℕ := fun a p => A.filter (T ≤ w p a ·)
  apply weighted_pivot_cover24 hT B
  · intro b hb
    by_cases he : b ∈ E
    · exact Or.inl he
    · obtain ⟨a, ha, p, hp, hw⟩ := hcov b hb he
      exact Or.inr ⟨a, ha, p, hp, Finset.mem_filter.mpr ⟨hb, hw⟩⟩
  · intro a ha p hp
    exact hcell a ha p hp (B a p) (Finset.filter_subset ..)
      (fun b hb => (Finset.mem_filter.mp hb).2)

end Erdos126
