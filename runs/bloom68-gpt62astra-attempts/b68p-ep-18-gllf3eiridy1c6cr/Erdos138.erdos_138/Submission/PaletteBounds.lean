import Submission.Interfaces

/-! # Uniform estimates for the quadratic palette -/

namespace VDW.PaletteProof

open Finset
open scoped Classical

/-- One more power of `n` absorbs any fixed factor at most `n`. -/
private lemma absorb {n M a b : ℕ} (hn : 1 ≤ n) (hM : M ≤ n) (hab : a < b) :
    M * n^a ≤ n^b := calc
  M * n^a ≤ n * n^a := Nat.mul_le_mul_right _ hM
  _ = n^(a+1) := (pow_succ' n a).symm
  _ ≤ n^b := pow_le_pow_right₀ hn hab

lemma length_lt_prime_floor {n : ℕ} (hn : 64 ≤ n) : K n < 2^(n^32) := calc
  n^60 < (2^n)^60 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  _ = 2^(n*60) := (pow_mul ..).symm
  _ ≤ 2^(n^32) := by
    apply Nat.pow_le_pow_right (by decide)
    simpa only [pow_one, mul_comm 60] using
      absorb (n := n) (by omega) (show 60 ≤ n by omega) (by decide : 1 < 32)

lemma length_le_bound {n : ℕ} (hn : 64 ≤ n) : K n ≤ B n :=
  (length_lt_prime_floor hn).le.trans (Nat.pow_le_pow_right (by decide)
    (pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 32 ≤ 41)))

lemma coarse_budget {n : ℕ} (hn : 64 ≤ n) : Wd n ≤ Tests₁ n :=
  Nat.pow_le_pow_right (by decide) (pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 21 ≤ 22))

/-- Each of the four modular parameters has a representative below `2^(2*n^32)`. -/
lemma middle_budget {n : ℕ} (hn : 64 ≤ n) :
    Wd n * Wd n * (2^(2*n^32))^4 ≤ Tests₂ n := by
  have h := absorb (n := n) (by omega) (show 10 ≤ n by omega) (by decide : 32 < 33)
  have ht := pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 21 ≤ 32)
  unfold Wd Tests₂
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Four codes below `4B` suffice for the exact parameters, including signs. -/
lemma fine_budget {n : ℕ} (hn : 64 ≤ n) :
    Wd n * Wd n * (4 * B n)^4 ≤ Tests₃ n := by
  have h := absorb (n := n) (by omega) (show 14 ≤ n by omega) (by decide : 41 < 42)
  have ht := pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 21 ≤ 41)
  have hp : 0 < n^41 := pow_pos (by omega) _
  have h4 : 4 * B n = 2^(2 + n^41) := (pow_add 2 2 (n^41)).symm
  unfold Wd Tests₃
  rw [h4, ← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- The product of the distinct prime values on `s` divides `A`. Comparing
powers of two then bounds the number of labels, not just the number of primes. -/
private lemma bad_label_count {Z : Type} {A n : ℕ} (hn : 64 ≤ n)
    (hA : 0 < A) (hB : A ≤ B n) (s : Finset Z) (p : Z → ℕ) (hinj : Function.Injective p)
    (hp : ∀ a, (p a).Prime ∧ 2^(n^32) ≤ p a) (hd : ∀ a ∈ s, p a ∣ A) :
    s.card ≤ n^9 := by
  have hdvd : (∏ q ∈ s.image p, q) ∣ A := by
    apply prod_primes_dvd
    · intro q hq
      obtain ⟨a, -, rfl⟩ := mem_image.mp hq
      exact (hp a).1.prime
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      exact hd a ha
  have hpow : 2^(n^32 * s.card) ≤ 2^(n^41) := calc
    2^(n^32 * s.card) = ∏ _q ∈ s.image p, 2^(n^32) := by
      rw [prod_const, card_image_of_injective _ hinj, pow_mul]
    _ ≤ ∏ q ∈ s.image p, q := by
      apply prod_le_prod'
      intro q hq
      obtain ⟨a, -, rfl⟩ := mem_image.mp hq
      exact (hp a).2
    _ ≤ _ := (Nat.le_of_dvd hA hdvd).trans hB
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  rw [show n^41 = n^32 * n^9 by rw [← pow_add]] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos (by omega) _)

/-- Sum the sub-long fibers over the bad labels. A label absent from the word
just contributes a zero term. -/
lemma bad_mass {Z : Type} [Fintype Z] {A n : ℕ} (hn : 64 ≤ n)
    (hA : 0 < A) (hB : A ≤ B n) (w : Fin (K n) → Z) (p : Z → ℕ)
    (hinj : Function.Injective p) (hp : ∀ a, (p a).Prime ∧ 2^(n^32) ≤ p a) :
    64 * (univ.filter fun j ↦ p (w j) ∣ A ∧ (fiber w (w j)).card < L n).card ≤ K n := by
  let s := univ.filter fun a ↦ p a ∣ A ∧ (fiber w a).card < L n
  have hs := bad_label_count hn hA hB s p hinj hp (fun a ha ↦ (mem_filter.mp ha).2.1)
  have hcount : (univ.filter fun j ↦ p (w j) ∣ A ∧ (fiber w (w j)).card < L n).card =
      ∑ a ∈ s, (fiber w a).card := by
    calc
      _ = (univ.filter fun j ↦ w j ∈ s).card := by
        congr 1
        ext j
        simp only [s, mem_filter, mem_univ, true_and]
      _ = _ := (sum_card_fiberwise_eq_card_filter univ s w).symm
  rw [hcount]
  calc
    64 * ∑ a ∈ s, (fiber w a).card ≤ 64 * ∑ _a ∈ s, L n := by
      apply Nat.mul_le_mul_left
      exact sum_le_sum fun a ha ↦ (mem_filter.mp ha).2.2.le
    _ = 64 * (s.card * L n) := by simp
    _ ≤ 64 * (n^9 * L n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = 64 * n^54 := by rw [← pow_add]
    _ ≤ K n := absorb (by omega) hn (by decide : 54 < 60)

end VDW.PaletteProof
