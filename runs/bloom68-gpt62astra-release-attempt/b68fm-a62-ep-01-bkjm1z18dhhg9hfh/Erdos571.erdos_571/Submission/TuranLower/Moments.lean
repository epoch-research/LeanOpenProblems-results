import Submission.TuranLower.Indicator
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An elementary finite second-moment selection lemma. -/

namespace TuranLower
open Finset Fintype
open scoped BigOperators

/-- Enough mass near the mean survives exclusion of a set of probability
less than `1/2`. All expectations are finite averages. -/
theorem dense_sample {Ω J : Type*} [Fintype Ω] [Nonempty Ω] [Fintype J]
    (ev : J → Ω → Prop) (bad : Ω → Prop) (p : ℝ)
    (hmean : ∀ i, (𝔼 c, bit (ev i c)) = p)
    (hpair : ∀ i j, i ≠ j → (𝔼 c, bit (ev i c ∧ ev j c)) = p*p)
    (hbad : (𝔼 c, bit (bad c)) < 1/2) (hlarge : 8 < card J * p) :
    ∃ c, ¬ bad c ∧ card J * p / 2 ≤ ∑ i, bit (ev i c) := by
  classical
  let X i c := bit (ev i c)
  let μ : ℝ := card J * p
  let Z c := ∑ i, (X i c - p)
  have hp (i j) : (𝔼 c, X i c * X j c) = if i = j then p else p*p := by
    simp only [X, ← bit_and]
    by_cases h : i = j
    · subst j; simpa using hmean i
    · simpa [h] using hpair i j h
  have hcov (i j) : (𝔼 c, (X i c - p)*(X j c - p)) = if i = j then p-p*p else 0 := by
    simp only [sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect, hp,
      show ∀ i, (𝔼 c, X i c) = p from hmean, Fintype.expect_const]
    split_ifs <;> ring
  have hvar : (𝔼 c, (Z c)^2) = card J * (p-p*p) := by
    simp only [Z, pow_two, Fintype.sum_mul_sum, expect_sum_comm, hcov]
    simp [mul_sub]
  have hle : (𝔼 c, (Z c)^2) ≤ μ := by
    rw [hvar]; dsimp [μ]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p]) (Nat.cast_nonneg _)
  by_contra! h
  have hcost (c) : μ^2 / 4 ≤ (Z c)^2 + bit (bad c) * (μ^2 / 4) := by
    by_cases hc : bad c
    · simpa [bit, hc] using sq_nonneg (Z c)
    · have hl := h c hc
      have hz : Z c = (∑ i, X i c) - μ := by simp [Z, μ, sum_sub_distrib]
      rw [hz]; simp only [bit, if_neg hc, zero_mul, add_zero]
      change (∑ i, X i c) < μ/2 at hl
      have hm : 0 < μ := lt_trans (by norm_num) hlarge
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) hm.le, sq_nonneg (μ/2 - ∑ i, X i c)]
  have he := Finset.expect_le_expect (s := univ) (fun c _ ↦ hcost c)
  rw [Fintype.expect_const, expect_add_distrib, ← expect_mul] at he
  have hm : 8 < μ := hlarge
  have hb := mul_lt_mul_of_pos_right hbad (show 0 < μ^2/4 by positivity)
  nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < μ by linarith)]

end TuranLower
