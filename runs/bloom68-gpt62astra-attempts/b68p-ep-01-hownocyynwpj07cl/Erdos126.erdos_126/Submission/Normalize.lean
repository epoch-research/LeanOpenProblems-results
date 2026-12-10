import Submission.Common

/-! Normalize a finite set without introducing new prime factors in its pair sums. -/

namespace Erdos126

/-- The prime factors of the product of the off-diagonal pair sums of `A`. -/
def pairPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors

private theorem supported_pairPrimes (A : Finset ℕ) : Supported A (pairPrimes A) := by
  have hprod : (∏ z ∈ A.offDiag, (z.1 + z.2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a, b⟩ hab
    have : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    dsimp
    omega
  intro a ha b hb hab
  have h : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) h) hprod

/-- Erase zero and divide the remaining elements by their common gcd. -/
theorem normalize_set (A : Finset ℕ) (hn : 3 ≤ A.card) :
    ∃ T : Finset ℕ, 2 ≤ T.card ∧ A.card ≤ T.card + 1 ∧ (∀ a ∈ T, 0 < a) ∧
      Supported T (pairPrimes A) ∧ (∀ p ∈ pairPrimes A, ∃ a ∈ T, ¬ p ∣ a) := by
  let B := A.erase 0
  let d := B.gcd id
  let T := B.image (· / d)
  have hB : A.card - 1 ≤ B.card := Finset.pred_card_le_card_erase
  have bpos {a : ℕ} (ha : a ∈ B) : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have recover {a : ℕ} (ha : a ∈ B) : d * (a / d) = a :=
    Nat.mul_div_cancel' (Finset.gcd_dvd (f := id) ha)
  have hcard : T.card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    exact (recover ha).symm.trans ((congrArg (d * ·) h).trans (recover hb))
  refine ⟨T, by omega, by omega, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    apply Nat.pos_of_mul_pos_left (a := d)
    rw [recover ha]
    exact bpos ha
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg (· / d) h)
    have hdiv : a / d + b / d ∣ a + b := calc
      a / d + b / d ∣ d * (a / d + b / d) := dvd_mul_left _ _
      _ = a + b := by rw [Nat.mul_add, recover ha, recover hb]
    exact (Nat.primeFactors_mono hdiv (add_pos (bpos ha) (bpos hb)).ne').trans
      (supported_pairPrimes A a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hg : B.gcd (· / d) = 1 := Finset.gcd_div_id_eq_one ha (bpos ha).ne'
    intro p hp
    by_contra! h
    apply (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    rw [← hg]
    exact Finset.dvd_gcd fun b hb => h (b / d) (Finset.mem_image_of_mem _ hb)

end Erdos126
