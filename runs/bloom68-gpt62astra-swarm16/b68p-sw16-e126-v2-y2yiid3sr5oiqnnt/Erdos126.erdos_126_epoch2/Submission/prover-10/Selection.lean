import FormalConjecturesUtil

/-! Selection of a common good partner for finitely many divisibility witnesses. -/

namespace Erdos126.Poly

/-- A common good partner: there are only `#S+1` witnesses, and each rules out at most
`#S * L + 1` elements. The extra singleton rules out pairing a witness with itself. -/
theorem select_partner (A S : Finset ℕ) {M L : ℕ} (hM : M ∈ A)
    (hA : ∀ p ∈ S, ∃ x ∈ A, ¬ p ∣ x) (Bad : ℕ → ℕ → ℕ → Prop)
    [∀ x p, DecidablePred (Bad x p)]
    (hBad : ∀ x ∈ A, ∀ p ∈ S, (A.filter (Bad x p)).card ≤ L)
    (hcard : (S.card + 1) * (S.card * L + 1) < A.card) :
    ∃ c ∈ A, (M ≠ c ∧ ∀ p ∈ S, ¬ Bad M p c) ∧
      ∀ p ∈ S, ∃ x ∈ A, ¬ p ∣ x ∧ x ≠ c ∧ ∀ q ∈ S, ¬ Bad x q c := by
  classical
  choose u hu hnu using fun p : S => hA (p : ℕ) p.property
  let W := insert M (Finset.univ.image u)
  have hWS : W.card ≤ S.card + 1 := by
    calc
      _ ≤ (Finset.univ.image u).card + 1 := Finset.card_insert_le ..
      _ ≤ (Finset.univ : Finset S).card + 1 := by gcongr; exact Finset.card_image_le
      _ = _ := by simp
  have hWA : W ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hM
    · rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact hu p
  let ban := fun x => insert x (S.biUnion fun p => A.filter (Bad x p))
  have hban (x) (hx : x ∈ W) : (ban x).card ≤ S.card * L + 1 := by
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul _ _ _ (hBad x (hWA hx))) _)
  have hU : (W.biUnion ban).card < A.card :=
    lt_of_le_of_lt ((Finset.card_biUnion_le_card_mul _ _ _ hban).trans
      (Nat.mul_le_mul_right _ hWS)) hcard
  obtain ⟨c, hc, hcg⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  have good (x) (hx : x ∈ W) : x ≠ c ∧ ∀ p ∈ S, ¬ Bad x p c := by
    have he : c ∉ ban x := fun h => hcg (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
    refine ⟨fun h => he (Finset.mem_insert.mpr (.inl h.symm)), ?_⟩
    intro p hp h
    exact he <| Finset.mem_insert.mpr <| .inr <| Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨hc, h⟩⟩
  refine ⟨c, hc, good M (Finset.mem_insert_self ..), ?_⟩
  intro p hp
  let q : S := ⟨p, hp⟩
  exact ⟨u q, hu q, hnu q, good _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))⟩

end Erdos126.Poly
