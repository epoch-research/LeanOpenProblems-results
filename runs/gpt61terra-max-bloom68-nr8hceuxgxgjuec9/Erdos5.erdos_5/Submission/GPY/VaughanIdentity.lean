import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib

/-!
# Vaughan's identity for the von Mangoldt function

This is the exact algebraic decomposition used in the large-sieve proof of
Bombieri–Vinogradov, in the form stated in Akbary–Hambrook,
`/corpus/src/1309.2730/1309.2730.tex`, §5.  The Type-I and Type-II
coefficient functions are expressed as finite Dirichlet convolutions.
There are no distribution estimates or hypotheses about zeros here.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GPY.VaughanIdentity

/-- Truncate an arithmetic function at a natural parameter. -/
noncomputable def cutoff (V : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then f n else 0, by simp⟩

@[simp] theorem cutoff_apply (V : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    cutoff V f n = if n ≤ V then f n else 0 := rfl

/-- Subtraction of arithmetic functions is pointwise. -/
theorem sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := by
  simp [sub_eq_add_neg]


/-- Truncating a factor above the argument cannot change a convolution. -/
theorem cutoff_mul_cutoff_left (V : ℕ) (f g : ArithmeticFunction ℝ) :
    cutoff V (cutoff V f * g) = cutoff V (f * g) := by
  ext n
  by_cases hn : n ≤ V
  · rw [cutoff_apply, cutoff_apply, if_pos hn, if_pos hn,
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro de hde
    have hpair := Nat.mem_divisorsAntidiagonal.mp hde
    have hd : de.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hpair.2) (by
      rw [← hpair.1]
      exact dvd_mul_right _ _)
    simp [cutoff_apply, hd.trans hn]
  · simp [cutoff_apply, hn]

/-- The convolution identity is unchanged by truncating the convolution
unit at level at least one. -/
theorem cutoff_one (V : ℕ) (hV : 1 ≤ V) :
    cutoff V (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hn : n = 1
  · simp [cutoff_apply, hn, hV, ArithmeticFunction.one_apply]
  · simp [cutoff_apply, ArithmeticFunction.one_apply, hn]

/-- The usual partial Möbius sum as an arithmetic function. -/
noncomputable def mobiusDivisorSum (V : ℕ) : ArithmeticFunction ℝ :=
  cutoff V (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

/-- Below `V`, the partial Möbius sum is exactly the Dirichlet unit. -/
theorem cutoff_mobiusDivisorSum (V : ℕ) (hV : 1 ≤ V) :
    cutoff V (mobiusDivisorSum V) = 1 := by
  rw [mobiusDivisorSum, cutoff_mul_cutoff_left,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, cutoff_one V hV]

/-- Explicit divisor-sum formula for the partial Möbius coefficient. -/
theorem mobiusDivisorSum_apply (V n : ℕ) :
    mobiusDivisorSum V n = ∑ d ∈ n.divisors, if d ≤ V then (μ d : ℝ) else 0 := by
  rw [mobiusDivisorSum, ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro d hd
  simp [cutoff_apply]

/-- The residual Möbius coefficient is supported on `n > V`. -/
theorem mobiusDivisorSum_sub_one_apply (V n : ℕ) (hV : 1 ≤ V) :
    (mobiusDivisorSum V - 1) n =
      if V < n then mobiusDivisorSum V n else 0 := by
  rw [sub_apply]
  by_cases hn : n ≤ V
  · have hc := congrArg (fun f : ArithmeticFunction ℝ => f n) (cutoff_mobiusDivisorSum V hV)
    simp only [cutoff_apply, if_pos hn] at hc
    simp [hc, not_lt_of_ge hn]
  · have hn' : V < n := Nat.lt_of_not_ge hn
    have hn1 : n ≠ 1 := by omega
    simp [hn', ArithmeticFunction.one_apply_ne hn1]

/-- The first Vaughan term: the short von Mangoldt range. -/
noncomputable def term1 (U : ℕ) : ArithmeticFunction ℝ := cutoff U Λ

/-- The second Vaughan term: short Möbius coefficient convolved with log. -/
noncomputable def term2 (V : ℕ) : ArithmeticFunction ℝ :=
  cutoff V (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log

/-- The third Vaughan term: short von Mangoldt and short Möbius, with a
free convolution variable. -/
noncomputable def term3 (U V : ℕ) : ArithmeticFunction ℝ :=
  -(term1 U * mobiusDivisorSum V)

/-- The Type-II Vaughan term: both factors are in their long ranges. -/
noncomputable def term4 (U V : ℕ) : ArithmeticFunction ℝ :=
  -((Λ - term1 U) * (mobiusDivisorSum V - 1))

/-- Vaughan's identity as an equality of arithmetic functions.  Its algebraic
identity holds for all `U,V`; the long-range support of term 4 uses `V ≥ 1`. -/
theorem vaughan_identity (U V : ℕ) :
    Λ = term1 U + term2 V + term3 U V + term4 U V := by
  have hlog : term2 V = Λ * mobiusDivisorSum V := by
    rw [term2, ← ArithmeticFunction.vonMangoldt_mul_zeta, mobiusDivisorSum]
    ring
  rw [hlog, term3, term4]
  ring

/-- Term 2 is exactly the short Möbius/log divisor sum. -/
theorem term2_apply (V n : ℕ) :
    term2 V n =
      ∑ d ∈ n.divisors, if d ≤ V then (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) else 0 := by
  rw [term2, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d e => cutoff V (μ : ArithmeticFunction ℝ) d *
      ArithmeticFunction.log e)]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d ≤ V <;> simp [cutoff_apply, h, ArithmeticFunction.log_apply]

/-- The long von Mangoldt factor is supported strictly beyond `U`. -/
theorem vonMangoldt_sub_term1_apply (U n : ℕ) :
    (Λ - term1 U) n = if U < n then Λ n else 0 := by
  rw [sub_apply]
  by_cases hn : n ≤ U
  · simp [term1, cutoff_apply, hn, not_lt_of_ge hn]
  · have h : U < n := Nat.lt_of_not_ge hn
    simp [term1, cutoff_apply, hn, h]

/-- Explicit Type-II bilinear divisor sum with both factors in the long
ranges, including the exact inner Möbius-divisor coefficient. -/
theorem term4_apply (U V n : ℕ) (hV : 1 ≤ V) :
    term4 U V n = - ∑ m ∈ n.divisors,
      if U < m ∧ V < n / m then
        Λ m * (∑ d ∈ (n / m).divisors, if d ≤ V then (μ d : ℝ) else 0)
      else 0 := by
  rw [term4, ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun m k => (Λ - term1 U) m *
      (mobiusDivisorSum V - 1) k)]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [vonMangoldt_sub_term1_apply, mobiusDivisorSum_sub_one_apply V (n / m) hV,
    mobiusDivisorSum_apply]
  by_cases h1 : U < m <;> by_cases h2 : V < n / m <;> simp [h1, h2]

/-- The short coefficient in the third, Type-I term. -/
noncomputable def shortCoefficient (U V : ℕ) : ArithmeticFunction ℝ :=
  term1 U * cutoff V (μ : ArithmeticFunction ℝ)

/-- The third term is a free divisor sum of the short coefficient. -/
theorem term3_eq_shortCoefficient_mul_zeta (U V : ℕ) :
    term3 U V = -(shortCoefficient U V * (ζ : ArithmeticFunction ℝ)) := by
  rw [term3, mobiusDivisorSum, shortCoefficient]
  congr 1
  ring

theorem term3_apply (U V n : ℕ) :
    term3 U V n = -∑ t ∈ n.divisors, shortCoefficient U V t := by
  rw [term3_eq_shortCoefficient_mul_zeta, ArithmeticFunction.neg_apply,
    ArithmeticFunction.coe_mul_zeta_apply]

/-- The Type-I convolution coefficient is supported in `t ≤ U*V`. -/
theorem shortCoefficient_eq_zero_of_mul_lt (U V t : ℕ) (ht : U * V < t) :
    shortCoefficient U V t = 0 := by
  rw [shortCoefficient, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro md hmd
  have heq := (Nat.mem_divisorsAntidiagonal.mp hmd).1
  by_cases hm : md.1 ≤ U
  · have hd : ¬md.2 ≤ V := by
      intro hd
      have hle : md.1 * md.2 ≤ U * V := Nat.mul_le_mul hm hd
      omega
    simp [term1, cutoff_apply, hm, hd]
  · simp [term1, cutoff_apply, hm]

/-- Hence the Type-I divisor sum really only involves `t ≤ U*V`. -/
theorem term3_apply_short (U V n : ℕ) :
    term3 U V n = -∑ t ∈ n.divisors.filter (fun t => t ≤ U * V),
      shortCoefficient U V t := by
  rw [term3_apply]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hnot
  have hlt : U * V < t := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨ht, Nat.le_of_not_gt h⟩)
  exact shortCoefficient_eq_zero_of_mul_lt U V t hlt

/-- The Type-II term is zero below the product of the two long-range
thresholds. -/
theorem term4_eq_zero_below_product (U V n : ℕ) (hV : 1 ≤ V)
    (hn : n < (U + 1) * (V + 1)) : term4 U V n = 0 := by
  rw [term4_apply U V n hV]
  have hs : (∑ m ∈ n.divisors,
      if U < m ∧ V < n / m then
        Λ m * (∑ d ∈ (n / m).divisors, if d ≤ V then (μ d : ℝ) else 0)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    by_cases h : U < m ∧ V < n / m
    · have hmd : m ∣ n := (Nat.mem_divisors.mp hm).1
      have hmul : (U + 1) * (V + 1) ≤ m * (n / m) :=
        Nat.mul_le_mul (by omega) (by omega)
      have heq : m * (n / m) = n := Nat.mul_div_cancel' hmd
      omega
    · simp [h]
  simp [hs]


#print axioms cutoff_mul_cutoff_left
#print axioms cutoff_mobiusDivisorSum
#print axioms mobiusDivisorSum_apply
#print axioms mobiusDivisorSum_sub_one_apply
#print axioms vaughan_identity
#print axioms term2_apply
#print axioms term4_apply
#print axioms term3_apply_short
#print axioms shortCoefficient_eq_zero_of_mul_lt
#print axioms term4_eq_zero_below_product

end GPY.VaughanIdentity
