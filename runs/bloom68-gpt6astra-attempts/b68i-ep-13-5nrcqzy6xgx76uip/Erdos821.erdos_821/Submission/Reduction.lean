import Submission.PowerPool

open Erdos821Finite Erdos821Criterion Erdos821PowerPool

namespace Erdos821Reduction

/-- The remaining prime-distribution input, formulated entirely with finite sets
and integer powers. It is an explicit hypothesis, not an assumed theorem. -/
def SmoothPrimeSupply : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧
    ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ r) ∧
      (∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B) ∧
      B ^ (r - 1) ≤ P.card

/-- Numerical conversion of the explicit natural-power bounds to the desired
strict real-power inequality. -/
theorem strict_rpow_of_power_bounds (ε : ℝ) (r B n : ℕ)
    (hr : 5 ≤ r) (hB : 2 ≤ B) (hε : ε ≤ 1) (hrε : 4 < (r : ℝ) * ε)
    (hn : n ≤ B ^ (r * B ^ 2))
    (hg : B ^ ((r - 4) * B ^ 2) ≤ gLocal n) :
    (n : ℝ) ^ (1 - ε) < (gLocal n : ℝ) := by
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hBsq : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
  have he : (((r * B ^ 2 : ℕ) : ℝ) * (1 - ε)) <
      (((r - 4) * B ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_sub (by omega : 4 ≤ r)]
    norm_num
    nlinarith [mul_pos (sub_pos.mpr hrε) hBsq]
  calc
    (n : ℝ) ^ (1 - ε) ≤ ((B : ℝ) ^ (r * B ^ 2)) ^ (1 - ε) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg n)
      · exact_mod_cast hn
      · linarith
    _ = (B : ℝ) ^ (((r * B ^ 2 : ℕ) : ℝ) * (1 - ε)) :=
      (Real.rpow_natCast_mul hB0 _ _).symm
    _ < (B : ℝ) ^ ((((r - 4) * B ^ 2 : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hB1 he
    _ = (B : ℝ) ^ ((r - 4) * B ^ 2) := Real.rpow_natCast _ _
    _ ≤ (gLocal n : ℝ) := by exact_mod_cast hg

/-- The exact smooth-prime supply above implies the entire Erdős 821 conclusion. -/
theorem conjecture_of_smooth_prime_supply (hsupply : SmoothPrimeSupply) :
    ∀ ε > (0 : ℝ), {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · exact infinite_of_one_le ε hε1
  have hεle : ε ≤ 1 := (lt_of_not_ge hε1).le
  obtain ⟨r, hr⟩ := exists_nat_gt (max 5 (4 / ε))
  have hr5 : 5 ≤ r := by
    have := lt_of_le_of_lt (le_max_left (5 : ℝ) (4 / ε)) hr
    exact_mod_cast this.le
  have hrε : 4 < (r : ℝ) * ε := by
    have hh := lt_of_le_of_lt (le_max_right (5 : ℝ) (4 / ε)) hr
    exact (div_lt_iff₀ hε).mp hh
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B, hB, P, hP, hsmooth, hcard⟩ :=
    hsupply r hr5 (max N (max 4 (r + 1)))
  have hBmax : max 4 (r + 1) ≤ B := (le_max_right _ _).trans hB
  obtain ⟨n, hnlow, hnup, hg⟩ :=
    exists_large_inverse_totient_of_power_pool P r B hr5 hBmax hP hsmooth hcard
  refine ⟨n, ?_, ?_⟩
  · exact strict_rpow_of_power_bounds ε r B n hr5 (by omega) hεle hrε hnup hg
  · have hNB : N ≤ B := (le_max_left _ _).trans hB
    have hBB : B ≤ B ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) B
    exact lt_of_le_of_lt (hNB.trans hBB) (lt_of_lt_of_le Nat.lt_two_pow_self hnlow)


end Erdos821Reduction
