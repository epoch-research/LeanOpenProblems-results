import Submission.RadicalFiveEighths

/-! Independent usage checks and axiom audit for the descent modules. -/
namespace Erdos1003.Descent
open scoped Nat
open Finset Nat

/-- Reconstruct the collision `(15,16)` from its prescribed support data. -/
example : Nat.totient 15 = Nat.totient (15+1) ∧
    supportRadical 15 = 15 ∧ supportRadical (15+1) = 2 := by
  have hsq15 : Squarefree (15 : ℕ) := by
    rw [show (15 : ℕ) = 3*5 by norm_num,
      Nat.squarefree_mul (by norm_num : (3 : ℕ).Coprime 5)]
    exact ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 5).squarefree⟩
  have hpf8 : (8 : ℕ).primeFactors = {2} := by
    rw [show (8 : ℕ) = 2^3 by norm_num, Nat.primeFactors_pow 2 (by norm_num),
      Nat.prime_two.primeFactors]
  apply (collision_with_support_iff (n := 15) (A := 15) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) hsq15 Nat.prime_two.squarefree).mpr
  dsimp only
  norm_num [show Nat.totient 15 = 8 by decide, Nat.totient_two, hpf8,
    Nat.prime_two.primeFactors]

/-- The determinant alone does not imply cross-smoothness (supports 5 and 3). -/
example : (3 : ℕ)*Nat.totient 5 = 5*Nat.totient 3 +
      Nat.gcd (Nat.totient 5) (Nat.totient 3) ∧
    ¬ (Nat.totient 5 / Nat.gcd (Nat.totient 5) (Nat.totient 3)).primeFactors ⊆
      (3 : ℕ).primeFactors := by
  norm_num [show Nat.totient 5 = 4 by decide, show Nat.totient 3 = 2 by decide,
    Nat.prime_two.primeFactors, (by norm_num : Nat.Prime 3).primeFactors]

/-- The non-Fermat collision 104,105 is reconstructed from supports 26,105. -/
example : Nat.totient 104 = Nat.totient (104+1) ∧
    supportRadical 104 = 26 ∧ supportRadical (104+1) = 105 := by
  have hsq26 : Squarefree (26 : ℕ) := by
    rw [show (26 : ℕ) = 2*13 by norm_num,
      Nat.squarefree_mul (by norm_num : (2 : ℕ).Coprime 13)]
    exact ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  have hsq105 : Squarefree (105 : ℕ) := by
    rw [show (105 : ℕ) = 3*(5*7) by norm_num,
      Nat.squarefree_mul (by norm_num : (3 : ℕ).Coprime (5*7)),
      Nat.squarefree_mul (by norm_num : (5 : ℕ).Coprime 7)]
    exact ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2^2 by norm_num, Nat.primeFactors_pow 2 (by norm_num),
      Nat.prime_two.primeFactors]
  have hpf26 : (26 : ℕ).primeFactors = {2, 13} := by
    rw [show (26 : ℕ) = 2*13 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, (by norm_num : Nat.Prime 13).primeFactors]
    ext q
    simp
  apply (collision_with_support_iff (n := 104) (A := 26) (B := 105)
    (by norm_num) (by norm_num) (by norm_num) hsq26 hsq105).mpr
  dsimp only
  norm_num [show Nat.totient 26 = 12 by decide, Erdos1003.Partial.collision_104.2, hpf4, hpf26]

/-- The prime-divisor bound applies to the prime 13 in the collision 104,105. -/
example : 8*(13 : ℕ)^2 < 5*supportRadical (104*(104+1)) := by
  apply collision_prime_divisor_eight_squares_lt_five_radical (n := 104) (p := 13)
  · norm_num
  · norm_num
  · exact Erdos1003.Partial.collision_104.1.trans Erdos1003.Partial.collision_104.2.symm
  · norm_num
  · norm_num

/-- The half-bound alternative is conditional on a possible Lehmer candidate;
no such candidate is asserted to exist. -/
example {b : ℕ} (h : IndexTwoLehmer b) :
    Odd b ∧ Squarefree b ∧ ¬ 3 ∣ b ∧ 3 ∣ Nat.totient b :=
  ⟨indexTwoLehmer_odd h, indexTwoLehmer_squarefree h,
    indexTwoLehmer_not_three h, indexTwoLehmer_three_dvd_totient h⟩

#print axioms equal_totient_support_values
#print axioms supportRadical_squarefree
#print axioms reduced_unit_determinant_iff
#print axioms adjacent_support_iff
#print axioms adjacent_support_iff_cross_determinant
#print axioms collision_with_support_iff
#print axioms collision_iff_support_conditions
#print axioms collision_iff_exists_support_determinant
#print axioms collision_any_prime_eight_squares_lt_five_radical
#print axioms collision_prime_divisor_eight_squares_lt_five_radical
#print axioms collision_fifteen_five_eighths_exception
#print axioms collision_largest_half_or_lehmer
#print axioms collision_any_prime_half_or_lehmer
#print axioms collision_three_on_product_half_bound
#print axioms indexTwoLehmer_squarefree
#print axioms indexTwoLehmer_not_three
#print axioms indexTwoLehmer_three_dvd_totient
#print axioms collision_near_euclid_forty_ninth_bound
end Erdos1003.Descent
