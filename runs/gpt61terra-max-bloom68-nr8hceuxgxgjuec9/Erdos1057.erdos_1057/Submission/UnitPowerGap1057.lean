import Mathlib

/-!
# Power-gap inequality for unit-valued characters

This is an elementary, unconditional inequality.  It does not prove the
low-conductor character estimates, prime supply, residue mixing, or any
Carmichael counting asymptotic discussed in the accompanying research note.
-/

open scoped BigOperators

namespace UnitPowerGap1057

theorem norm_pow_sub_one_le_mul (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : z^(j+1) - 1 = z^j * (z-1) + (z^j-1) := by
      rw [pow_succ]
      ring
    calc
      ‖z^(j+1) - 1‖ = ‖z^j * (z-1) + (z^j-1)‖ := congrArg norm heq
      _ ≤ ‖z^j * (z-1)‖ + ‖z^j-1‖ := norm_add_le _ _
      _ = ‖z-1‖ + ‖z^j-1‖ := by simp [norm_pow, hz]
      _ ≤ ‖z-1‖ + (j:ℝ) * ‖z-1‖ := by simpa [add_comm] using add_le_add_left ih ‖z-1‖
      _ = ((j+1:ℕ):ℝ) * ‖z-1‖ := by push_cast; ring

theorem unit_character_power_gap (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    1 - (z^j).re ≤ (j : ℝ)^2 * (1 - z.re) := by
  have hp : ‖z^j‖ = 1 := by simp [norm_pow, hz]
  have H := norm_pow_sub_one_le_mul z hz j
  have Hsq := pow_le_pow_left₀ (norm_nonneg _) H 2
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one hp, mul_pow,
    Complex.norm_sub_one_sq_eq_of_norm_eq_one hz] at Hsq
  nlinarith

theorem unit_character_power_gap_sum {α : Type*} (s : Finset α)
    (f : α → ℂ) (hf : ∀ a ∈ s, ‖f a‖ = 1) (j : ℕ) :
    (∑ a ∈ s, (1 - ((f a)^j).re)) ≤
      (j : ℝ)^2 * ∑ a ∈ s, (1 - (f a).re) := by
  calc
    _ ≤ ∑ a ∈ s, ((j : ℝ)^2 * (1 - (f a).re)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact unit_character_power_gap (f a) (hf a ha) j
    _ = _ := by rw [Finset.mul_sum]

#print axioms unit_character_power_gap_sum
#print axioms norm_pow_sub_one_le_mul
#print axioms unit_character_power_gap
end UnitPowerGap1057
