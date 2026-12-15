import Submission.SpectralHeight
/-! Exact checked height of the sixth Fermat number. -/

namespace Erdos1003.Spectral

theorem height_F5_exact : height (Nat.fermatNumber 5) = 29 := by
  have h3 : height 3 = 1 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 3) (by norm_num)]
    norm_num
  have h5 : height 5 = 2 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 5) (by norm_num)]
    rw [show (5:ℕ)-1 = 2^2 by norm_num, height_pow (by norm_num), height_two]
  have h11 : height 11 = 3 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 11) (by norm_num)]
    rw [show (11:ℕ)-1 = 2*5 by norm_num,
      height_mul (by norm_num) (by norm_num), height_two, h5]
  have h727 : height 727 = 8 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 727) (by norm_num)]
    rw [show (727:ℕ)-1 = 2*3*(11^2) by norm_num,
      height_mul (by norm_num) (by norm_num),
      height_mul (by norm_num) (by norm_num),
      height_pow (by norm_num), height_two, h3, h11]
  have h17449 : height 17449 = 12 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 17449) (by norm_num)]
    rw [show (17449:ℕ)-1 = (2^3)*3*727 by norm_num,
      height_mul (by norm_num) (by norm_num),
      height_mul (by norm_num) (by norm_num),
      height_pow (by norm_num), height_two, h3, h727]
  have h641 : height 641 = 9 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 641) (by norm_num)]
    rw [show (641:ℕ)-1 = (2^7)*5 by norm_num,
      height_mul (by norm_num) (by norm_num), height_pow (by norm_num), height_two, h5]
  have h6700417 : height 6700417 = 20 := by
    rw [height_prime_pred (by norm_num : Nat.Prime 6700417) (by norm_num)]
    rw [show (6700417:ℕ)-1 = (2^7)*3*17449 by norm_num,
      height_mul (by norm_num) (by norm_num),
      height_mul (by norm_num) (by norm_num),
      height_pow (by norm_num), height_two, h3, h17449]
  rw [show Nat.fermatNumber 5 = 641*6700417 by norm_num [Nat.fermatNumber],
    height_mul (by norm_num) (by norm_num), h641, h6700417]

theorem ratioHeight_F5_exact :
    ratioHeight (Nat.fermatNumber 5 - 1) (Nat.fermatNumber 5) = -3 := by
  simp [ratioHeight, height_F5_exact]

/-- Any finite collection of formal Fermat factors containing F_5 has
combined rational height at most -3. -/
theorem finite_fermat_defect_at_least_three (S : Finset ℕ) (h5 : 5 ∈ S) :
    (∑ j ∈ S, ratioHeight (Nat.fermatNumber j - 1) (Nat.fermatNumber j)) ≤ -3 := by
  classical
  calc
    (∑ j ∈ S, ratioHeight (Nat.fermatNumber j - 1) (Nat.fermatNumber j)) ≤
        ∑ j ∈ S, (if j = 5 then (-3 : ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j = 5
      · subst j
        simp [ratioHeight_F5_exact]
      · simpa [h] using fermat_ratioHeight_nonpos j
    _ = -3 := by simp [h5]


end Erdos1003.Spectral
