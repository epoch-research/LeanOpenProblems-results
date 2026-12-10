import FormalConjecturesUtil

/-!
# Gcd normalization and a quotient-product bound for Erdős 126

Dividing a nonempty finite set of positive natural numbers by its gcd preserves
its cardinality and the prime support of its restricted pair sums.  Independently,
if `H ∈ B` is positive, `H / B.gcd id` divides the product of `H / Nat.gcd H a`
over `a ∈ B`.  The latter assertion imposes no prime-support condition and does
not require the other elements of `B` to be positive.
-/

namespace Erdos126Aux

/-- Normalize a positive restricted-sum clique by dividing all its elements by
their gcd.  The support set need not consist of primes. -/
theorem normalize_sum_clique {A S : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ B : Finset ℕ, B.card = A.card ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a + b).primeFactors ⊆ S := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hdiv : ∀ a ∈ A, A.gcd id ∣ a := fun _ ha ↦ Finset.gcd_dvd ha
  have hg : 0 < A.gcd id := Nat.pos_of_dvd_of_pos (hdiv a₀ ha₀) (hpos a₀ ha₀)
  refine ⟨A.image (fun a ↦ a / A.gcd id), ?_, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro a ha b hb hab
    calc
      a = (a / A.gcd id) * A.gcd id := (Nat.div_mul_cancel (hdiv a ha)).symm
      _ = (b / A.gcd id) * A.gcd id := congrArg (fun x ↦ x * A.gcd id) hab
      _ = b := Nat.div_mul_cancel (hdiv b hb)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) (hdiv a ha)) hg
  · rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one ha₀ (ne_of_gt (hpos a₀ ha₀))
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h ↦ hab (congrArg (fun z ↦ z / A.gcd id) h)
    have hd : x / A.gcd id + y / A.gcd id ∣ x + y := by
      rw [← Nat.add_div_of_dvd_left (hdiv y hy)]
      exact Nat.div_dvd_of_dvd (dvd_add (hdiv x hx) (hdiv y hy))
    exact (Nat.primeFactors_mono hd (ne_of_gt (Nat.add_pos_left (hpos x hx) y))).trans
      (hsupp x hx y hy hxy)

/-- Each gcd quotient is positive, even if the second argument is zero. -/
theorem gcd_quotient_pos {H a : ℕ} (hH : 0 < H) : 0 < H / Nat.gcd H a := by
  exact Nat.div_pos (Nat.le_of_dvd hH (Nat.gcd_dvd_left H a))
    (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left H a) hH)

/-- The product of the gcd quotients is positive, with no condition on `B`. -/
theorem gcd_quotient_prod_pos (B : Finset ℕ) {H : ℕ} (hH : 0 < H) :
    0 < ∏ a ∈ B, (H / Nat.gcd H a) := by
  exact Finset.prod_pos fun _ _ ↦ gcd_quotient_pos hH

/-- The common-gcd quotient divides the product of the pairwise gcd quotients.
This includes every prime factor of `H`; no support hypotheses are used. -/
theorem div_finset_gcd_dvd_prod {B : Finset ℕ} {H : ℕ}
    (hmem : H ∈ B) (hH : 0 < H) :
    H / B.gcd id ∣ ∏ a ∈ B, (H / Nat.gcd H a) := by
  have hG : B.gcd id ∣ H := Finset.gcd_dvd hmem
  apply (Nat.div_dvd_iff_dvd_mul hG (Nat.pos_of_dvd_of_pos hG hH)).2
  have hd : H ∣ B.gcd (fun a ↦ a * ∏ b ∈ B, (H / Nat.gcd H b)) := by
    apply Finset.dvd_gcd
    intro a ha
    have hqa : H ∣ a * (H / Nat.gcd H a) := by
      calc
        H = Nat.gcd H a * (H / Nat.gcd H a) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left H a)).symm
        _ ∣ a * (H / Nat.gcd H a) :=
          Nat.mul_dvd_mul_right (Nat.gcd_dvd_right H a) (H / Nat.gcd H a)
    exact hqa.trans (Nat.mul_dvd_mul_left a (Finset.dvd_prod_of_mem _ ha))
  change H ∣ B.gcd (fun a : ℕ ↦ a) * ∏ a ∈ B, (H / Nat.gcd H a)
  simpa only [Finset.gcd_mul_right, normalize_eq] using hd

/-- A numerical form of `div_finset_gcd_dvd_prod`. -/
theorem div_finset_gcd_le_prod {B : Finset ℕ} {H : ℕ}
    (hmem : H ∈ B) (hH : 0 < H) :
    H / B.gcd id ≤ ∏ a ∈ B, (H / Nat.gcd H a) := by
  exact Nat.le_of_dvd (gcd_quotient_prod_pos B hH)
    (div_finset_gcd_dvd_prod hmem hH)

/-- Raise the quotient-product bound to any natural power. -/
theorem div_finset_gcd_pow_le_prod {B : Finset ℕ} {H : ℕ}
    (hmem : H ∈ B) (hH : 0 < H) (k : ℕ) :
    (H / B.gcd id) ^ k ≤ ∏ a ∈ B, (H / Nat.gcd H a) ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (div_finset_gcd_le_prod hmem hH) k

/-- Uniform bounds on the powered pairwise quotients give a cardinality-sized
power bound on the common-gcd quotient. -/
theorem div_finset_gcd_pow_le_pow_card {B : Finset ℕ} {H k M : ℕ}
    (hmem : H ∈ B) (hH : 0 < H)
    (hbound : ∀ a ∈ B, (H / Nat.gcd H a) ^ k ≤ M) :
    (H / B.gcd id) ^ k ≤ M ^ B.card := by
  exact (div_finset_gcd_pow_le_prod hmem hH k).trans
    (Finset.prod_le_pow_card B (fun a ↦ (H / Nat.gcd H a) ^ k) M hbound)

end Erdos126Aux
