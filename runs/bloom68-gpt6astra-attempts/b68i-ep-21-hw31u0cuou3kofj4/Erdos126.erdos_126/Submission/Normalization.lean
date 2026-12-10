import Submission.Basic

/-!
# Gcd normalization and the off-diagonal-product bridge

Division by the gcd preserves the cardinality and prime support of a positive finite set.
The product of all ordered off-diagonal pair sums provides the prime support needed to
transfer a bound for primitive positive sets to arbitrary finite sets of natural numbers.
-/

namespace Erdos126

/-- Divide every element of `A` by the gcd of all elements of `A`. -/
def gcdNormalize (A : Finset ℕ) : Finset ℕ :=
  A.image fun a => a / A.gcd id

/-- Multiplication by the gcd recovers every member of the original set. -/
lemma gcd_mul_div_eq_of_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    A.gcd id * (a / A.gcd id) = a :=
  Nat.mul_div_cancel' (Finset.gcd_dvd (f := id) ha)

lemma gcd_pos_of_nonempty_pos {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) : 0 < A.gcd id := by
  obtain ⟨a, ha⟩ := hne
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨a, ha, (hpos a ha).ne'⟩)

/-- Gcd normalization is injective on the original set, even if it contains zero. -/
lemma gcdNormalize_injOn (A : Finset ℕ) :
    Set.InjOn (fun a => a / A.gcd id) (A : Set ℕ) := by
  intro a ha b hb hab
  calc
    a = A.gcd id * (a / A.gcd id) := (gcd_mul_div_eq_of_mem ha).symm
    _ = A.gcd id * (b / A.gcd id) := congrArg (A.gcd id * ·) hab
    _ = b := gcd_mul_div_eq_of_mem hb

@[simp]
lemma gcdNormalize_card (A : Finset ℕ) : (gcdNormalize A).card = A.card :=
  Finset.card_image_of_injOn (gcdNormalize_injOn A)

lemma gcdNormalize_pos {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    ∀ b ∈ gcdNormalize A, 0 < b := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) (Finset.gcd_dvd (f := id) ha))
    (gcd_pos_of_nonempty_pos ⟨a, ha⟩ hpos)

/-- A nonempty positive set becomes primitive after gcd normalization. -/
lemma gcdNormalize_gcd {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) : (gcdNormalize A).gcd id = 1 := by
  rw [gcdNormalize, Finset.gcd_image]
  change (A.gcd fun a => a / A.gcd id) = 1
  apply Nat.eq_of_mul_eq_mul_left (gcd_pos_of_nonempty_pos hne hpos)
  calc
    A.gcd id * (A.gcd fun a => a / A.gcd id) =
        A.gcd (fun a => A.gcd id * (a / A.gcd id)) := by
      simpa only [normalize_eq] using
        (Finset.gcd_mul_left (s := A) (f := fun a => a / A.gcd id)
          (a := A.gcd id)).symm
    _ = A.gcd id := Finset.gcd_congr rfl fun a ha => gcd_mul_div_eq_of_mem ha
    _ = A.gcd id * 1 := (mul_one _).symm

/-- Normalization can only remove prime divisors from pair sums. -/
lemma SumSupported.gcdNormalize {A S : Finset ℕ} (hs : SumSupported A S) :
    SumSupported (gcdNormalize A) S := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (congrArg (fun z => z / A.gcd id) h)
  apply (hs x hx y hy hxy).of_dvd
  refine ⟨A.gcd id, ?_⟩
  rw [mul_comm, mul_add, gcd_mul_div_eq_of_mem hx, gcd_mul_div_eq_of_mem hy]

/-- Every nonempty positive supported set has a primitive supported normalization of
exactly the same cardinality. No primality hypothesis on the supporting set is needed. -/
theorem exists_primitive_normalization {A S : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) (hs : SumSupported A S) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧ B.card = A.card ∧
      B.gcd id = 1 ∧ SumSupported B S := by
  exact ⟨gcdNormalize A, gcdNormalize_pos hpos, gcdNormalize_card A,
    gcdNormalize_gcd hne hpos, hs.gcdNormalize⟩

/-- The exact ordered off-diagonal product occurring in Erdős problem 126. -/
def offDiagSumProduct (A : Finset ℕ) : ℕ :=
  ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

/-- Distinct natural numbers cannot both be zero, so this product is always positive. -/
lemma offDiagSumProduct_pos (A : Finset ℕ) : 0 < offDiagSumProduct A := by
  unfold offDiagSumProduct
  refine Finset.prod_pos fun ⟨a, b⟩ hab => ?_
  have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
  change 0 < a + b
  omega

lemma add_dvd_offDiagSumProduct {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : a + b ∣ offDiagSumProduct A := by
  exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2) (a := (a, b))
    (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

lemma primeFactors_offDiagSumProduct_prime (A : Finset ℕ) :
    ∀ p ∈ (offDiagSumProduct A).primeFactors, p.Prime := by
  intro p hp
  exact (Nat.mem_primeFactors.mp hp).1

/-- The prime factors of the full product support each of its pair-sum factors. -/
lemma sumSupported_primeFactors_offDiagSumProduct (A : Finset ℕ) :
    SumSupported A (offDiagSumProduct A).primeFactors := by
  intro a ha b hb hab p hp hpd
  exact Nat.mem_primeFactors.mpr
    ⟨hp, hpd.trans (add_dvd_offDiagSumProduct ha hb hab), (offDiagSumProduct_pos A).ne'⟩

/-- A bound for primitive positive sets also bounds all positive sets, with no loss. -/
theorem positive_card_le_of_primitive_bound
    (hbound : ∀ (A S : Finset ℕ), (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
      SumSupported A S → A.gcd id = 1 → A.card ≤ 256 * S.card ^ 9 + 1)
    {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) : A.card ≤ 256 * S.card ^ 9 + 1 := by
  by_cases hne : A.Nonempty
  · obtain ⟨B, hBpos, hBcard, hBgcd, hBs⟩ := exists_primitive_normalization hne hpos hs
    rw [← hBcard]
    exact hbound B S hBpos hS hBs hBgcd
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Transfer a primitive positive-clique bound to the exact off-diagonal product for
an arbitrary finite set of natural numbers. Erasing zero accounts for the extra `1`. -/
theorem card_le_of_primitive_bound
    (hbound : ∀ (A S : Finset ℕ), (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
      SumSupported A S → A.gcd id = 1 → A.card ≤ 256 * S.card ^ 9 + 1)
    (A : Finset ℕ) :
    A.card ≤ 256 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card) ^ 9 + 2 := by
  change A.card ≤ 256 * (offDiagSumProduct A).primeFactors.card ^ 9 + 2
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hs : SumSupported (A.erase 0) (offDiagSumProduct A).primeFactors :=
    (sumSupported_primeFactors_offDiagSumProduct A).mono (Finset.erase_subset 0 A)
  have hcard := positive_card_le_of_primitive_bound hbound hpos
    (primeFactors_offDiagSumProduct_prime A) hs
  have herase := Finset.pred_card_le_card_erase (s := A) (a := 0)
  omega

end Erdos126
