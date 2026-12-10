/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.PolynomialSamplingBasic

/-!
# Finite-sum second moments

No measure spaces are used. Indicator functions take values in `ℚ` and sums are
over finite uniform sample spaces. `variance_sum` is the exact variance formula
for identically distributed pairwise independent indicators, multiplied by the
size of the sample space. `exists_large_outside` is the elementary counting form
of Chebyshev needed to intersect density with a prescribed large good set.
-/

noncomputable section

namespace Erdos571Proof.PolynomialSampling

open Finset

open Classical in
/-- A rational-valued event indicator. -/
def indicator (P : Prop) : ℚ := if P then 1 else 0

@[simp] theorem indicator_mul_self (P : Prop) : indicator P * indicator P = indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

@[simp] theorem indicator_mul (P Q : Prop) :
    indicator P * indicator Q = indicator (P ∧ Q) := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [indicator, hP, hQ]

open Classical in
/-- Summing indicators counts an event. -/
theorem sum_indicator {C : Type*} [Fintype C] (P : C → Prop) :
    ∑ c, indicator (P c) = ((Finset.univ.filter P).card : ℚ) := by
  classical
  exact Finset.sum_boole P Finset.univ

@[simp] theorem sum_indicator_mem {C : Type*} [Fintype C] (B : Finset C) :
    ∑ c, indicator (c ∈ B) = (B.card : ℚ) := by
  classical
  simpa using sum_indicator (fun c : C => c ∈ B)

/-- The first moment, multiplied by the size of the uniform sample space. -/
theorem mean_sum {C Z : Type*} [Fintype C] [Fintype Z]
    (P : C → Z → Prop) (p : ℚ)
    (hone : ∀ z, ∑ c, indicator (P c z) = Fintype.card C * p) :
    ∑ c, ∑ z, indicator (P c z) = Fintype.card C * (Fintype.card Z * p) := by
  rw [Finset.sum_comm]
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact second central moment for pairwise independent event indicators.
`p` is the common success probability and `card Z * p` the expected count. -/
theorem variance_sum {C Z : Type*} [Fintype C] [Fintype Z]
    (P : C → Z → Prop) (p : ℚ)
    (hone : ∀ z, ∑ c, indicator (P c z) = Fintype.card C * p)
    (htwo : ∀ x y, x ≠ y →
      ∑ c, indicator (P c x) * indicator (P c y) = Fintype.card C * p ^ 2) :
    ∑ c, ((∑ z, indicator (P c z)) - Fintype.card Z * p) ^ 2 =
      Fintype.card C * (Fintype.card Z * p) * (1 - p) := by
  classical
  have hprod (x y : Z) :
      ∑ c, indicator (P c x) * indicator (P c y) =
        if x = y then Fintype.card C * p else Fintype.card C * p ^ 2 := by
    by_cases hxy : x = y
    · subst y
      simpa only [ite_true, indicator_mul_self] using hone x
    · simpa only [if_neg hxy] using htwo x y hxy
  have hcov (x y : Z) :
      ∑ c, (indicator (P c x) - p) * (indicator (P c y) - p) =
        if x = y then Fintype.card C * p * (1 - p) else 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hone, hprod]
    split_ifs <;> ring
  have hcenter (c : C) :
      (∑ z, indicator (P c z)) - Fintype.card Z * p =
        ∑ z, (indicator (P c z) - p) := by
    simp [Finset.sum_sub_distrib]
  calc
    _ = ∑ c, ∑ x, ∑ y, (indicator (P c x) - p) * (indicator (P c y) - p) := by
      simp only [hcenter, pow_two, Finset.sum_mul_sum]
    _ = ∑ x, ∑ y, ∑ c, (indicator (P c x) - p) * (indicator (P c y) - p) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x : Z, ∑ y : Z, if x = y then Fintype.card C * p * (1 - p) else 0 := by
      simp only [hcov]
    _ = _ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- Counting Chebyshev with an exceptional set. If the mean is at least `16`,
the sum of squared deviations is at most `card C * μ`, and at most one quarter
of choices are exceptional, some nonexceptional choice has value at least `μ/2`.
No integrality or nonnegativity assumption on the random variable is needed. -/
theorem exists_large_outside {C : Type*} [Fintype C] [Nonempty C]
    (X : C → ℚ) (μ : ℚ) (B : Finset C) (hμ : 16 ≤ μ)
    (hvar : ∑ c, (X c - μ) ^ 2 ≤ Fintype.card C * μ)
    (hB : 4 * (B.card : ℚ) ≤ Fintype.card C) :
    ∃ c, c ∉ B ∧ μ ≤ 2 * X c := by
  classical
  by_contra h
  push Not at h
  have hμpos : 0 < μ := by linarith
  have hT : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hpoint (c : C) :
      μ ^ 2 ≤ 4 * (X c - μ) ^ 2 + μ ^ 2 * indicator (c ∈ B) := by
    by_cases hc : c ∈ B
    · simp only [indicator, if_pos hc]
      nlinarith [sq_nonneg (X c - μ)]
    · have hsmall := h c hc
      simp only [indicator, if_neg hc, mul_zero, add_zero]
      have hs := mul_self_le_mul_self hμpos.le (show μ ≤ 2 * (μ - X c) by linarith)
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_indicator_mem] at hsum
  have hB' := mul_le_mul_of_nonneg_left hB (sq_nonneg μ)
  have hlarge := mul_nonneg (mul_pos hT hμpos).le (sub_nonneg.mpr hμ)
  have hpos := mul_pos (mul_pos hT hμpos) hμpos
  nlinarith

end Erdos571Proof.PolynomialSampling
