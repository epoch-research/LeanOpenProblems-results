import Submission.PowerPool

/-!
# Prime pools with independent size and smoothness exponents

The finite counting argument works for primes up to `B^R` whose predecessors
are `B^S`-smooth. The prime pool is an explicit hypothesis throughout this file;
no distribution theorem for shifted primes is asserted.
-/

set_option autoImplicit false

namespace Erdos821SplitPowerPool

open Erdos821Finite Erdos821Smooth Erdos821Criterion Erdos821PowerPool

/-- Independent size and smoothness parameters in the binomial lower bound. -/
theorem choose_lower (R S B N : ℕ) (hRS : S + 2 ≤ R)
    (hN : B ^ (R - 1) ≤ N) :
    B ^ ((R - (S + 2)) * B ^ (S + 1)) ≤ N.choose (B ^ (S + 1)) := by
  rw [pow_mul]
  apply pow_le_choose_of_mul_le
  calc
    B ^ (R - (S + 2)) * B ^ (S + 1) =
        B ^ ((R - (S + 2)) + (S + 1)) := (pow_add _ _ _).symm
    _ = B ^ (R - 1) := by congr 1; omega
    _ ≤ N := hN

/-- With `k = B^(S+1)`, the valuation-vector count costs at most `B^k`. -/
theorem denominator_le (R S B : ℕ)
    (hB : max (R + 1) (S + 3) ≤ B) :
    (B ^ (S + 1) * Nat.log 2 (B ^ R) + 1) ^ Nat.primeCounting (B ^ S) ≤
      B ^ (B ^ (S + 1)) := by
  have hRB : R + 1 ≤ B := (le_max_left _ _).trans hB
  have hSB : S + 3 ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := by omega
  have hbase : B ^ (S + 1) * Nat.log 2 (B ^ R) + 1 ≤ B ^ (S + 3) := by
    calc
      B ^ (S + 1) * Nat.log 2 (B ^ R) + 1 ≤
          B ^ (S + 1) * (R * B) + B ^ (S + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (log_two_pow_le_mul B R))
          (Nat.one_le_pow _ _ hBpos)
      _ = (R + 1) * B ^ (S + 2) := by
        rw [show S + 2 = (S + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ B * B ^ (S + 2) := Nat.mul_le_mul_right _ hRB
      _ = B ^ (S + 3) := by
        rw [show S + 3 = (S + 2) + 1 by omega, pow_succ]
        ring
  calc
    (B ^ (S + 1) * Nat.log 2 (B ^ R) + 1) ^ Nat.primeCounting (B ^ S) ≤
        (B ^ (S + 3)) ^ Nat.primeCounting (B ^ S) := Nat.pow_le_pow_left hbase _
    _ = B ^ ((S + 3) * Nat.primeCounting (B ^ S)) := (pow_mul _ _ _).symm
    _ ≤ B ^ ((S + 3) * B ^ S) :=
      Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left _ (primeCounting_le _))
    _ ≤ B ^ (B * B ^ S) :=
      Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_right _ hSB)
    _ = B ^ (B ^ (S + 1)) := by rw [pow_succ]; ac_rfl

/-- A finite pool gives a target with simultaneous size and multiplicity bounds. -/
theorem exists_target_mem (P : Finset ℕ) (R S B : ℕ)
    (hRS : S + 3 ≤ R) (hB : max (R + 1) (S + 3) ≤ B)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ R)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B ^ S)
    (hcard : B ^ (R - 1) ≤ P.card) :
    ∃ n ∈ totientValues P (B ^ (S + 1)),
      2 ^ (B ^ (S + 1)) ≤ n ∧ n ≤ B ^ (R * B ^ (S + 1)) ∧
        B ^ ((R - (S + 3)) * B ^ (S + 1)) ≤ gLocal n := by
  have hSB : S + 3 ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := by omega
  have hk : B ^ (S + 1) ≤ P.card :=
    (Nat.pow_le_pow_right hBpos (show S + 1 ≤ R - 1 by omega)).trans hcard
  obtain ⟨n, hn, _, hupper, hcount⟩ :=
    exists_large_inverse_totient_of_prime_dvd_le P (B ^ (S + 1)) (B ^ R) (B ^ S)
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2) hk hsmooth
  refine ⟨n, hn, two_pow_le_of_mem_totientValues P _
    (fun p hp => (hP p hp).2.1) hn, ?_, ?_⟩
  · simpa only [← pow_mul] using hupper
  · have hlarge : B ^ ((R - (S + 2)) * B ^ (S + 1)) ≤
        B ^ (B ^ (S + 1)) * gLocal n :=
      (choose_lower R S B P.card (by omega) hcard).trans
        (hcount.trans (Nat.mul_le_mul_right _ (denominator_le R S B hB)))
    have he : (R - (S + 2)) * B ^ (S + 1) =
        B ^ (S + 1) + (R - (S + 3)) * B ^ (S + 1) := by
      have hh : R - (S + 2) = 1 + (R - (S + 3)) := by omega
      rw [hh]
      ring
    rw [he, pow_add] at hlarge
    exact Nat.le_of_mul_le_mul_left hlarge (pow_pos hBpos _)

/-- The same bounds without retaining the finite set membership of the target. -/
theorem exists_target (P : Finset ℕ) (R S B : ℕ)
    (hRS : S + 3 ≤ R) (hB : max (R + 1) (S + 3) ≤ B)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ R)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B ^ S)
    (hcard : B ^ (R - 1) ≤ P.card) :
    ∃ n : ℕ, 2 ^ (B ^ (S + 1)) ≤ n ∧ n ≤ B ^ (R * B ^ (S + 1)) ∧
      B ^ ((R - (S + 3)) * B ^ (S + 1)) ≤ gLocal n := by
  obtain ⟨n, _, hn⟩ := exists_target_mem P R S B hRS hB hP hsmooth hcard
  exact ⟨n, hn⟩

end Erdos821SplitPowerPool
