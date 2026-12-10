import Submission.Extremal

/-!
# Normalization by the common gcd

Dividing a nonempty finite set of positive natural numbers by its gcd preserves
cardinality and positivity, makes the gcd one, and cannot increase the number of
prime factors of its off-diagonal sum product. Consequently, a cardinality bound
for positive primitive sets gives a bound for arbitrary finite sets, with one
additional element to account for zero.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- Dividing every element by a common divisor cannot introduce new primes into
its off-diagonal sum product. -/
theorem primeSumCount_image_div_le {A : Finset ℕ} {d : ℕ}
    (hd : ∀ a ∈ A, d ∣ a) :
    primeSumCount (A.image (fun a ↦ a / d)) ≤ primeSumCount A := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpPrime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨⟨x, y⟩, hxy, hpxy⟩ :=
    (hpPrime.prime.dvd_finsetProd_iff (fun q : ℕ × ℕ ↦ q.1 + q.2)).mp hpdvd
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := by
    intro hab
    exact hne (congrArg (fun t : ℕ ↦ t / d) hab)
  have hdiv : a / d + b / d ∣ a + b := by
    refine ⟨d, ?_⟩
    rw [add_mul, Nat.div_mul_cancel (hd a ha), Nat.div_mul_cancel (hd b hb)]
  have hprod : a + b ∣ ∏ ⟨x, y⟩ ∈ A.offDiag, (x + y) :=
    Finset.dvd_prod_of_mem (a := (a, b)) (fun q : ℕ × ℕ ↦ q.1 + q.2)
      (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
  exact hpPrime.mem_primeFactors ((hpxy.trans hdiv).trans hprod)
    (primeSumProduct_ne_zero A)

/-- A nonempty positive finite set can be made primitive without changing its
cardinality or increasing its prime-sum count. -/
theorem exists_primitive_normalization {A : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ B : Finset ℕ, B.card = A.card ∧ (∀ b ∈ B, 0 < b) ∧
      B.gcd id = 1 ∧ primeSumCount B ≤ primeSumCount A := by
  obtain ⟨a, ha⟩ := hne
  have hg : 0 < A.gcd id := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨a, ha, ne_of_gt (hA a ha)⟩)
  have hdiv : ∀ a ∈ A, A.gcd id ∣ a := fun a ha ↦ Finset.gcd_dvd (f := id) ha
  refine ⟨A.image (fun a ↦ a / A.gcd id), ?_, ?_, ?_,
    primeSumCount_image_div_le hdiv⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    calc
      x = A.gcd id * (x / A.gcd id) := (Nat.mul_div_cancel' (hdiv x hx)).symm
      _ = A.gcd id * (y / A.gcd id) := congrArg (fun n ↦ A.gcd id * n) hxy
      _ = y := Nat.mul_div_cancel' (hdiv y hy)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.div_pos (Nat.le_of_dvd (hA a ha) (hdiv a ha)) hg
  · rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one ha (ne_of_gt (hA a ha))

/-- A bound for all positive primitive sets extends to arbitrary finite sets.
The primitive hypothesis has no cardinality or nonemptiness restriction; erasing
zero accounts for the change from the constant `1` to the constant `2`. -/
theorem card_bound_of_primitive_bound
    (h : ∀ B : Finset ℕ, (∀ b ∈ B, 0 < b) → B.gcd id = 1 →
      B.card ≤ 1 + 32 * (primeSumCount B) ^ 3 * (primeSumCount B + 1) ^ 2) :
    ∀ A : Finset ℕ,
      A.card ≤ 2 + 32 * (primeSumCount A) ^ 3 * (primeSumCount A + 1) ^ 2 := by
  intro A
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := A) (a := 0)
    omega
  by_cases hne : (A.erase 0).Nonempty
  · have hpos : ∀ a ∈ A.erase 0, 0 < a := by
      intro a ha
      have := (Finset.mem_erase.mp ha).1
      omega
    obtain ⟨B, hBcard, hBpos, hBgcd, hBcount⟩ :=
      exists_primitive_normalization hpos hne
    have hcount : primeSumCount B ≤ primeSumCount A :=
      hBcount.trans (primeSumCount_mono (Finset.erase_subset 0 A))
    have hpoly :
        32 * (primeSumCount B) ^ 3 * (primeSumCount B + 1) ^ 2 ≤
          32 * (primeSumCount A) ^ 3 * (primeSumCount A + 1) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hcount 3))
        (Nat.pow_le_pow_left (Nat.add_le_add_right hcount 1) 2)
    have hB := h B hBpos hBgcd
    omega
  · have hempty : (A.erase 0).card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

end Erdos126Aux
