import Submission.PrimeSupport

/-! Passing to a positive primitive set without adding supporting primes. -/

namespace Erdos126

lemma offDiag_sum_prod_primeFactors_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors ⊆
      (∏ ⟨x, y⟩ ∈ B.offDiag, (x + y)).primeFactors := by
  rw [offDiag_sum_prod_primeFactors]
  intro p hp
  obtain ⟨⟨a, b⟩, hab, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  exact add_primeFactors_subset_offDiag_sum_prod (hAB ha) (hAB hb) hne hp

/-- Dividing a positive finite set by its common gcd preserves its cardinality,
gives gcd one, and does not introduce any prime in its pair-sum support. -/
lemma exists_primitive_normalization {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) :
    ∃ B : Finset ℕ, B.card = A.card ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∏ ⟨x, y⟩ ∈ B.offDiag, (x + y)).primeFactors ⊆
        (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors := by
  classical
  let g := A.gcd id
  let B := A.image (fun a => a / g)
  have hgdvd : ∀ a ∈ A, g ∣ a := fun _ ha => Finset.gcd_dvd ha
  obtain ⟨a₀, ha₀⟩ := hne
  have hgpos : 0 < g := by
    have hgnz : g ≠ 0 := by
      intro hz
      have : 0 ∣ a₀ := hz ▸ hgdvd a₀ ha₀
      exact (hpos a₀ ha₀).ne' (Nat.zero_dvd.mp this)
    omega
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) (hgdvd a ha)) hgpos
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    have heq' := congrArg (fun z => z * g) heq
    simpa only [Nat.div_mul_cancel (hgdvd a ha), Nat.div_mul_cancel (hgdvd b hb)]
      using heq'
  have hgB : B.gcd id = 1 := by
    rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one ha₀ (hpos a₀ ha₀).ne'
  refine ⟨B, hcard, hBpos, hgB, ?_⟩
  rw [offDiag_sum_prod_primeFactors]
  intro p hp
  obtain ⟨⟨x, y⟩, hxy, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := fun h => hne (congrArg (fun z => z / g) h)
  apply add_primeFactors_subset_offDiag_sum_prod ha hb hab
  apply Nat.primeFactors_mono (n := a + b) _ (by have := hpos a ha; omega) hp
  refine ⟨g, ?_⟩
  rw [Nat.add_mul, Nat.div_mul_cancel (hgdvd a ha), Nat.div_mul_cancel (hgdvd b hb)]

/-- Delete zero and normalize. At most one vertex is lost, and the remaining
positive set is primitive with no larger pair-sum support. -/
lemma exists_positive_primitive_subset_model {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧ B.card ≤ A.card ∧
      (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∏ ⟨x, y⟩ ∈ B.offDiag, (x + y)).primeFactors ⊆
        (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors := by
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    have := (Finset.mem_erase.mp ha).1
    omega
  have hle : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).ge
    · simp only [Finset.erase_eq_of_notMem h0]
      omega
  have hne : (A.erase 0).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hBc, hBp, hBg, hBs⟩ := exists_primitive_normalization hne hpos
  refine ⟨B, by omega, hBc.trans_le Finset.card_erase_le, hBp, hBg, ?_⟩
  exact hBs.trans (offDiag_sum_prod_primeFactors_mono (Finset.erase_subset 0 A))

end Erdos126
