import Submission.SplitPowerPool

/-!
# Fixed-exponent consequences of prime-pool estimates

All prime-distribution inputs are hypotheses. This file formalizes the passage
from unbounded finite pools to strict real-power multiplicity bounds; it does
not assert any new prime supply or settle the arbitrary-positive-exponent
conjecture.
-/

set_option autoImplicit false

namespace Erdos821FixedExponent

open Erdos821Finite Erdos821Criterion Erdos821SplitPowerPool

/-- Prime pools at unbounded scales, with separate size and smoothness exponents. -/
def PoolSupply (R S : ℕ) : Prop :=
  ∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧ ∃ P : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ R) ∧
    (∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B ^ S) ∧
    B ^ (R - 1) ≤ P.card

/-- Convert the natural-power certificate to a strict real-power inequality. -/
theorem strict_rpow_of_bounds (ε : ℝ) (R S B n : ℕ)
    (hRS : S + 3 ≤ R) (hB : 2 ≤ B) (hε : ε ≤ 1)
    (hgap : (S : ℝ) + 3 < (R : ℝ) * ε)
    (hn : n ≤ B ^ (R * B ^ (S + 1)))
    (hg : B ^ ((R - (S + 3)) * B ^ (S + 1)) ≤ gLocal n) :
    (n : ℝ) ^ (1 - ε) < (gLocal n : ℝ) := by
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hkpos : (0 : ℝ) < (B : ℝ) ^ (S + 1) := by positivity
  have he : (((R * B ^ (S + 1) : ℕ) : ℝ) * (1 - ε)) <
      (((R - (S + 3)) * B ^ (S + 1) : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_sub hRS]
    push_cast
    nlinarith [mul_pos (sub_pos.mpr hgap) hkpos]
  calc
    (n : ℝ) ^ (1 - ε) ≤ ((B : ℝ) ^ (R * B ^ (S + 1))) ^ (1 - ε) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg n)
      · exact_mod_cast hn
      · linarith
    _ = (B : ℝ) ^ (((R * B ^ (S + 1) : ℕ) : ℝ) * (1 - ε)) :=
      (Real.rpow_natCast_mul hB0 _ _).symm
    _ < (B : ℝ) ^ ((((R - (S + 3)) * B ^ (S + 1) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hB1 he
    _ = (B : ℝ) ^ ((R - (S + 3)) * B ^ (S + 1)) := Real.rpow_natCast _ _
    _ ≤ (gLocal n : ℝ) := by exact_mod_cast hg

/-- The exponent loss is `S+3`, not a hypothesis of arbitrary smoothness. -/
theorem infinite_of_pool_supply (R S : ℕ) (hRS : S + 3 ≤ R)
    (hsupply : PoolSupply R S) (ε : ℝ)
    (hgap : (S : ℝ) + 3 < (R : ℝ) * ε) :
    {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  by_cases hε1 : 1 ≤ ε
  · exact infinite_of_one_le ε hε1
  have hεle : ε ≤ 1 := (lt_of_not_ge hε1).le
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B, hB, P, hP, hsmooth, hcard⟩ :=
    hsupply (max N (max (R + 1) (S + 3)))
  have hBmax : max (R + 1) (S + 3) ≤ B := (le_max_right _ _).trans hB
  have hB2 : 2 ≤ B := by
    have := (le_max_right (R + 1) (S + 3)).trans hBmax
    omega
  obtain ⟨n, hnlow, hnup, hg⟩ :=
    exists_target P R S B hRS hBmax hP hsmooth hcard
  refine ⟨n, strict_rpow_of_bounds ε R S B n hRS hB2 hεle hgap hnup hg, ?_⟩
  have hNB : N ≤ B := (le_max_left _ _).trans hB
  have hBk : B ≤ B ^ (S + 1) := Nat.le_self_pow (by omega) B
  exact lt_of_le_of_lt (hNB.trans hBk) (Nat.lt_two_pow_self.trans_le hnlow)

/-- Scaling both exponents removes the fixed additive loss in the ratio. -/
def ScaledPoolSupply (r s : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PoolSupply (r * m) (s * m)

/-- A scaled supply with ratio `s/r` implies the conclusion for every
`ε > s/r`. It does not give the conclusion at all positive `ε`. -/
theorem infinite_of_scaled_supply (r s : ℕ) (hsr : s < r)
    (hsupply : ScaledPoolSupply r s) (ε : ℝ)
    (hgap : (s : ℝ) < (r : ℝ) * ε) :
    {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  have hd : 0 < (r : ℝ) * ε - s := sub_pos.mpr hgap
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (3 / ((r : ℝ) * ε - s)))
  have hm3 : 3 ≤ m := by
    have hh := (lt_of_le_of_lt (le_max_left (3 : ℝ) _) hm).le
    exact_mod_cast hh
  have hRS : s * m + 3 ≤ r * m := by
    have hh := Nat.mul_le_mul_right m (show s + 1 ≤ r by omega)
    nlinarith
  apply infinite_of_pool_supply (r * m) (s * m) hRS (hsupply m (by omega)) ε
  have hh : 3 < (m : ℝ) * ((r : ℝ) * ε - s) :=
    (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right (3 : ℝ) _) hm)
  push_cast
  nlinarith

/-- Exact threshold for the parameters used in the elementary sieve report.
The scaled prime supply is still an explicit, unproved input in this theorem. -/
theorem infinite_of_elementary_parameters
    (hsupply : ScaledPoolSupply 1000 897) (ε : ℝ) (hε : (897 : ℝ) / 1000 < ε) :
    {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply infinite_of_scaled_supply 1000 897 (by decide) hsupply ε
  norm_num
  linarith

end Erdos821FixedExponent
