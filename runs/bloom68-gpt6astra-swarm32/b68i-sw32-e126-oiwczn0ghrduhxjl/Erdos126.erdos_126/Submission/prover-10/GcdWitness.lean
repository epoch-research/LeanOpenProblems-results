import Submission.PrimeSupport

/-! Small sets of witnesses for a primitive finite set. -/

namespace Erdos126

lemma exists_not_dvd_of_gcd_eq_one {A : Finset ℕ} (hA : A.gcd id = 1)
    {p : ℕ} (hp : p.Prime) : ∃ a ∈ A, ¬ p ∣ a := by
  by_contra! h
  have : p ∣ A.gcd id := Finset.dvd_gcd h
  rw [hA] at this
  exact hp.not_dvd_one this

lemma exists_small_gcd_one_subset_of_pair {A : Finset ℕ} (hA : A.gcd id = 1)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hpos : 0 < a) (hab : a ≠ b) :
    ∃ B : Finset ℕ, B ⊆ A ∧ a ∈ B ∧ b ∈ B ∧ B.gcd id = 1 ∧
      B.card ≤ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors.card + 2 := by
  classical
  let P := (Nat.gcd a b).primeFactors
  have hP : ∀ p ∈ P, ∃ v ∈ A, ¬ p ∣ v := by
    intro p hp
    exact exists_not_dvd_of_gcd_eq_one hA (Nat.prime_of_mem_primeFactors hp)
  choose w hwA hwp using hP
  let B := insert a (insert b (P.attach.image fun p => w p.1 p.2))
  have haB : a ∈ B := by simp [B]
  have hbB : b ∈ B := by simp [B]
  have hBA : B ⊆ A := by
    intro v hv
    simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hv
    rcases hv with rfl | rfl | ⟨p, hp, rfl⟩
    · exact ha
    · exact hb
    · exact hwA p hp
  have hgB : B.gcd id = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := hpd.trans (Finset.gcd_dvd haB)
    have hpb : p ∣ b := hpd.trans (Finset.gcd_dvd hbB)
    have hgpos : Nat.gcd a b ≠ 0 := by
      intro hzero
      have : a = 0 := (Nat.gcd_eq_zero_iff.mp hzero).1
      omega
    have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpa hpb, hgpos⟩
    apply hwp p hpP
    apply hpd.trans
    apply Finset.gcd_dvd
    simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
    exact Or.inr (Or.inr ⟨⟨p, hpP⟩, rfl⟩)
  have hPs : P ⊆ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors := by
    intro p hpP
    have hp := Nat.mem_primeFactors.mp hpP
    apply add_primeFactors_subset_offDiag_sum_prod ha hb hab
    exact Nat.mem_primeFactors.mpr ⟨hp.1,
      dvd_add (hp.2.1.trans (Nat.gcd_dvd_left a b))
        (hp.2.1.trans (Nat.gcd_dvd_right a b)), by omega⟩
  refine ⟨B, hBA, haB, hbB, hgB, ?_⟩
  calc
    B.card ≤ (P.attach.image fun p => w p.1 p.2).card + 2 := by
      dsimp [B]
      have h1 := Finset.card_insert_le a (insert b (P.attach.image fun p => w p.1 p.2))
      have h2 := Finset.card_insert_le b (P.attach.image fun p => w p.1 p.2)
      omega
    _ ≤ P.card + 2 := by
      have h := Finset.card_image_le (s := P.attach) (f := fun p => w p.1 p.2)
      simpa only [Finset.card_attach] using Nat.add_le_add_right h 2
    _ ≤ _ := Nat.add_le_add_right (Finset.card_le_card hPs) 2

/-- A primitive set admits a small gcd witness containing any prescribed positive
member. Its size is at most the full pair-sum support cardinality plus two. -/
lemma exists_small_gcd_one_subset_containing {A : Finset ℕ} (hA : A.gcd id = 1)
    (hcard : 2 ≤ A.card) {a : ℕ} (ha : a ∈ A) (hpos : 0 < a) :
    ∃ B : Finset ℕ, B ⊆ A ∧ a ∈ B ∧ B.gcd id = 1 ∧
      B.card ≤ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors.card + 2 := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
  obtain ⟨B, hBA, haB, _, hgB, hsize⟩ :=
    exists_small_gcd_one_subset_of_pair hA ha hb hpos hba.symm
  exact ⟨B, hBA, haB, hgB, hsize⟩

/-- A primitive positive set has a gcd-one subset of controlled cardinality. -/
lemma exists_small_gcd_one_subset {A : Finset ℕ} (hA : A.gcd id = 1)
    (hcard : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.gcd id = 1 ∧
      B.card ≤ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors.card + 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨B, hBA, _, hgB, hsize⟩ :=
    exists_small_gcd_one_subset_containing hA hcard ha (hpos a ha)
  exact ⟨B, hBA, hgB, hsize⟩

end Erdos126
