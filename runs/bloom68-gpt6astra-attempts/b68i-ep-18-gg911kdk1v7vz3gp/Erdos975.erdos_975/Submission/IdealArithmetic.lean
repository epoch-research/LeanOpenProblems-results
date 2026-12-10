/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project

The raw norm count and the conversion of ideal-counting asymptotics to an
inclusive partial mean are adapted from LeanPool.Odlyzko.DedekindZeta
(Coefficients.lean and Convergence.lean), as checked in IdealMeanAudit.lean.
The arithmetic-function normalization and coprime-norm interfaces are local.
-/
import FormalConjecturesUtil

/-!
# Ideal-norm coefficients as an arithmetic function

The raw number of integral ideals of norm zero is one (the zero ideal).
`idealNormArithmetic` instead has value zero there, as required for an
`ArithmeticFunction`. Its positive inclusive partial mean converges to the
strictly positive residue of the Dedekind zeta function. A canonical
factorization at coprime norms proves that this arithmetic function is
multiplicative.
-/

open Filter
open scoped NumberField Topology

namespace Erdos975

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The raw count includes the zero ideal at `n = 0`. -/
def idealNormCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

@[simp] theorem idealNormCount_zero : idealNormCount K 0 = 1 := by
  simp [idealNormCount, Ideal.absNorm_eq_zero_iff]

@[simp] theorem idealNormCount_one : idealNormCount K 1 = 1 := by
  simp [idealNormCount, Ideal.absNorm_eq_one_iff]

/-- Ideal-norm coefficients, with the value at zero explicitly removed. -/
def idealNormArithmetic : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (idealNormCount K n : ℝ)
  map_zero' := by simp

@[simp] theorem idealNormArithmetic_zero : idealNormArithmetic K 0 = 0 := by
  simp [idealNormArithmetic]

/-- At positive indices this is the cast of the cardinality of the norm fibre. -/
theorem idealNormArithmetic_apply {n : ℕ} (hn : 0 < n) :
    idealNormArithmetic K n =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) := by
  simp [idealNormArithmetic, idealNormCount, hn.ne']

@[simp] theorem idealNormArithmetic_one : idealNormArithmetic K 1 = 1 := by
  simp [idealNormArithmetic]

theorem idealNormArithmetic_nonneg (n : ℕ) : 0 ≤ idealNormArithmetic K n := by
  dsimp [idealNormArithmetic]
  split_ifs <;> positivity

/-- The positive inclusive mean of the raw coefficients. The missing norm-zero
fibre is accounted for by `card_norm_le_eq_card_norm_le_add_one`. -/
theorem tendsto_sum_idealNormCount_div :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (idealNormCount K n : ℝ)) / (N : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  norm_cast
  simp only [idealNormCount]
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 N = Finset.Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc N.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun n _ ↦ Ideal.finite_setOfPred_absNorm_eq n)]
  simp [Set.coe_eq_subtype]

/-- The inclusive positive partial mean of `idealNormArithmetic`. -/
theorem tendsto_sum_idealNormArithmetic_div :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, idealNormArithmetic K n) / (N : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  apply (tendsto_sum_idealNormCount_div K).congr
  intro N
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact (idealNormArithmetic_apply K (Finset.mem_Icc.mp hn).1).symm

/-- In particular, the limit of these means is strictly positive. -/
theorem idealNormArithmetic_mean_pos : 0 < NumberField.dedekindZeta_residue K :=
  NumberField.dedekindZeta_residue_pos K

/- ## Coprime-norm factorization

For coprime `m,n`, an ideal of norm `m*n` splits canonically as
`(I + (m)) * (I + (n))`. This uses only ideal arithmetic and divisibility of
absolute norms, not a choice of prime-ideal factorization.
-/

private theorem mul_sup_span_norm_eq {m n : ℕ} (h : m.Coprime n)
    {A B : Ideal (𝓞 K)} (hA : Ideal.absNorm A = m) (hB : Ideal.absNorm B = n) :
    A * B ⊔ Ideal.span {(m : 𝓞 K)} = A := by
  have hm : Ideal.span {(m : 𝓞 K)} ≤ A := by
    simpa only [hA] using Ideal.span_singleton_absNorm_le A
  have hn : Ideal.span {(n : 𝓞 K)} ≤ B := by
    simpa only [hB] using Ideal.span_singleton_absNorm_le B
  have hc : B ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ :=
    top_unique (((Ideal.sup_eq_top_iff_isCoprime _ _).2 h.symm.cast).ge.trans
      (sup_le_sup_right hn _))
  rw [Ideal.mul_sup_eq_of_coprime_right hc, sup_eq_left.mpr hm]

private theorem sup_span_mul_sup_span {m n : ℕ} (h : m.Coprime n)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = m * n) :
    (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) = I := by
  have hc : Ideal.span {(n : 𝓞 K)} ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ :=
    (Ideal.sup_eq_top_iff_isCoprime _ _).2 h.symm.cast
  have hle : Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} ≤ I := by
    rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hI]
    exact Ideal.span_singleton_absNorm_le I
  calc
    _ = I * I ⊔ (I * Ideal.span {(n : 𝓞 K)} ⊔ I * Ideal.span {(m : 𝓞 K)}) ⊔
        Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} := by
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup,
        mul_comm (Ideal.span {(m : 𝓞 K)}) I]
      simp only [sup_assoc]
    _ = I ⊔ Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} := by
      rw [← Ideal.mul_sup, hc, Ideal.mul_top,
        sup_eq_right.mpr (show I * I ≤ I from Ideal.mul_le_left)]
    _ = I := sup_eq_left.mpr hle

private theorem absNorm_sup_span_of_coprime {m n : ℕ} (h : m.Coprime n)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = m * n) :
    Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 K)}) = m := by
  let A := I ⊔ Ideal.span {(m : 𝓞 K)}
  let B := I ⊔ Ideal.span {(n : 𝓞 K)}
  have hA : Ideal.absNorm A ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hB : Ideal.absNorm B ∣ n ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hAB : Ideal.absNorm A * Ideal.absNorm B = m * n := by
    rw [← map_mul, sup_span_mul_sup_span K h hI, hI]
  apply Nat.dvd_antisymm
  · apply (Nat.Coprime.of_dvd_left hA (h.pow_left _)).dvd_of_dvd_mul_right
    rw [← hAB]
    exact dvd_mul_right _ _
  · apply (Nat.Coprime.of_dvd_right hB (h.pow_right _)).dvd_of_dvd_mul_right
    rw [hAB]
    exact dvd_mul_right _ _

/-- Multiplication gives a bijection from the product of two coprime norm
fibres onto the norm-product fibre. The forward direction here extracts the
two factors canonically by adding the principal ideals `(m)` and `(n)`.
This also includes the cases `m = 0` or `n = 0`. -/
def idealNormCoprimeEquiv {m n : ℕ} (h : m.Coprime n) :
    {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
      {A : Ideal (𝓞 K) // Ideal.absNorm A = m} ×
        {B : Ideal (𝓞 K) // Ideal.absNorm B = n} where
  toFun I :=
    (⟨I.1 ⊔ Ideal.span {(m : 𝓞 K)}, absNorm_sup_span_of_coprime K h I.2⟩,
      ⟨I.1 ⊔ Ideal.span {(n : 𝓞 K)},
        absNorm_sup_span_of_coprime K h.symm (by simpa only [mul_comm] using I.2)⟩)
  invFun AB := ⟨AB.1.1 * AB.2.1, by rw [map_mul, AB.1.2, AB.2.2]⟩
  left_inv I := Subtype.ext (sup_span_mul_sup_span K h I.2)
  right_inv AB := by
    apply Prod.ext
    · exact Subtype.ext (mul_sup_span_norm_eq K h AB.1.2 AB.2.2)
    · apply Subtype.ext
      change AB.1.1 * AB.2.1 ⊔ Ideal.span {(n : 𝓞 K)} = AB.2.1
      rw [mul_comm]
      exact mul_sup_span_norm_eq K h.symm AB.2.2 AB.1.2

/-- The raw counts are multiplicative on coprime indices, including zero. -/
theorem idealNormCount_mul {m n : ℕ} (h : m.Coprime n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n :=
  (Nat.card_congr (idealNormCoprimeEquiv K h)).trans (Nat.card_prod _ _)

/-- Ideal-norm coefficients form a multiplicative arithmetic function. -/
theorem idealNormArithmetic_isMultiplicative : (idealNormArithmetic K).IsMultiplicative := by
  refine ⟨idealNormArithmetic_one K, ?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [idealNormArithmetic, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
    if_neg (mul_ne_zero hm hn), idealNormCount_mul K h, Nat.cast_mul]

end

end Erdos975
