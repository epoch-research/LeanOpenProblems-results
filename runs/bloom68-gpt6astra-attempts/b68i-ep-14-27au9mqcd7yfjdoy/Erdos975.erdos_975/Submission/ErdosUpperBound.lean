import Submission.FiniteDivisorSieve
import Submission.GeneralRootMean

/-!
# The all-degree Erdős divisor upper bound

For every positive-degree irreducible integer polynomial `f`,

`∑ n ∈ Icc 1 N, τ(|f(n)|) ≤ C * N * log N` for every `N ≥ 2`.

The constant depends only on `f`. No sign assumption on its values, root-mean
hypothesis, squarefree hypothesis, or exclusion of fixed prime divisors is
required. Zero values contribute zero, following Mathlib's convention.

This is the order upper bound, not the existence or evaluation of the
normalized divisor-sum limit in Erdős problem 975. This file does not import
`Submission.Spec`.
-/

open Finset
open scoped ArithmeticFunction.sigma

namespace Erdos975.DivisorSieve

open DivisorReduction PolynomialCongruences RootArithmetic

/-- A polynomial's absolute values on `[0,N]` are bounded by one fixed natural
power of `N`, uniformly for `N ≥ 2`. Coefficients of either sign are allowed. -/
theorem exists_natAbs_eval_power_bound (f : Polynomial ℤ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, n ≤ N →
      (f.eval (n : ℤ)).natAbs ≤ N ^ K := by
  let A := ∑ j ∈ range (f.natDegree + 1), (f.coeff j).natAbs
  refine ⟨f.natDegree + (A + 1), by omega, fun N hN n hn => ?_⟩
  have hsum : (f.eval (n : ℤ)).natAbs ≤ A * N ^ f.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ range (f.natDegree + 1), (f.coeff j).natAbs * N ^ f.natDegree := by
        apply sum_le_sum
        intro j hj
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left hn j).trans
          (Nat.pow_le_pow_right (by omega) (by simpa using mem_range.mp hj))
      _ = A * N ^ f.natDegree := (sum_mul _ _ _).symm
  have hA : A ≤ N ^ (A + 1) := by
    calc
      A ≤ 2 ^ (A + 1) := (Nat.le_succ A).trans (Nat.lt_two_pow_self (n := A + 1)).le
      _ ≤ N ^ (A + 1) := Nat.pow_le_pow_left hN _
  calc
    _ ≤ A * N ^ f.natDegree := hsum
    _ ≤ N ^ (A + 1) * N ^ f.natDegree := Nat.mul_le_mul_right _ hA
    _ = N ^ (f.natDegree + (A + 1)) := by rw [← pow_add, Nat.add_comm]

/-- The short-modulus congruence upper bound applies to absolute polynomial
values, including negative values and zeros. -/
theorem natAbs_congruence_count_le (f : Polynomial ℤ) (N q : ℕ)
    (hq : 1 ≤ q) (hqN : q ≤ N) :
    (((Icc 1 N).filter fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs).card : ℝ) ≤
      2 * N * ((rootCount f q : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqNr : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hrho : (0 : ℝ) ≤ rootCount f q := Nat.cast_nonneg _
  have hc := (abs_le.mp (count_Icc_one_sub_le f q N hq)).2
  simp only [Int.natCast_dvd] at hc
  have hbase : (rootCount f q : ℝ) ≤ (N : ℝ) * rootCount f q / q := by
    apply (le_div_iff₀ hq0).mpr
    nlinarith
  calc
    _ ≤ 2 * ((N : ℝ) * rootCount f q / q) := by linarith
    _ = _ := by ring

/-- The established general root-mean theorem supplies a uniform logarithmic
harmonic-root upper bound. No root-mean assumption remains in this statement. -/
theorem harmonic_root_weight_le_log (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℕ, 2 ≤ N →
      harmonicWeight (rootCountingFunction f) N ≤ H * Real.log N := by
  obtain ⟨κ, _, _, hlim⟩ :=
    PolynomialRootMean.exists_pos_rootMean_and_harmonic_of_irreducible f hf hdeg
  obtain ⟨H, hH⟩ := hlim.bddAbove_range
  refine ⟨max H 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun N hN => ?_⟩
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hb := (hH (Set.mem_range_self N)).trans (le_max_left H 1)
  exact (div_le_iff₀ hlog).mp hb

/-- **The all-degree polynomial divisor upper bound**, with absolute values.
This includes nonmonic polynomials, singular primes, fixed prime divisors, and
all signs of the values. Zeros are harmless because `Nat.divisors 0 = ∅`. -/
theorem polynomial_natAbs_divisor_upper_bound (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Icc 1 N, ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)) ≤
        U * N * Real.log N := by
  classical
  obtain ⟨K, hK, hgrowth⟩ := exists_natAbs_eval_power_bound f
  obtain ⟨C, _, hC⟩ := DivisorMajorant.rootCount_prime_pow_uniform f hf hdeg
  obtain ⟨U, hU, hsieve⟩ := finite_family_divisor_upper_bound K C hK
  obtain ⟨H, hH, hHbound⟩ := harmonic_root_weight_le_log f hf hdeg
  refine ⟨U * 2 * H, by positivity, fun N hN => ?_⟩
  let m : ℕ → ℕ := fun n : ℕ => (f.eval (n : ℤ)).natAbs
  let s := (Icc 1 N).filter fun n : ℕ => 0 < m n
  have hm (n : ℕ) (hn : n ∈ s) : 0 < m n := (mem_filter.mp hn).2
  have hmK (n : ℕ) (hn : n ∈ s) : m n ≤ N ^ K :=
    hgrowth N hN n (mem_Icc.mp (mem_filter.mp hn).1).2
  have hcounts (q : ℕ) (hq : q ∈ Icc 1 N) :
      ((s.filter fun n : ℕ => q ∣ m n).card : ℝ) ≤
        2 * N * ((rootCountingFunction f q : ℝ) / q) := by
    have hsub : (s.filter fun n : ℕ => q ∣ m n) ⊆
        (Icc 1 N).filter fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs :=
      filter_subset_filter _ (filter_subset _ _)
    exact (show ((s.filter fun n : ℕ => q ∣ m n).card : ℝ) ≤
        (((Icc 1 N).filter fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs).card : ℝ) by
      exact_mod_cast card_le_card hsub).trans
        (natAbs_congruence_count_le f N q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
  have hz : (∑ n ∈ Icc 1 N, ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)) =
      ∑ n ∈ s, ((m n).divisors.card : ℝ) := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro n hn hns
    have hm0 : m n = 0 := by
      have : ¬ 0 < m n := fun h => hns (mem_filter.mpr ⟨hn, h⟩)
      omega
    simp only [m, hm0, Nat.divisors_zero, card_empty, Nat.cast_zero]
  have hfinite := hsieve (rootCountingFunction f) (rootCountingFunction_isMultiplicative f)
    (fun p hp e _ => hC p hp e) s m N 2 hN (by norm_num) hm hmK hcounts
  calc
    _ = ∑ n ∈ s, ((m n).divisors.card : ℝ) := hz
    _ ≤ U * 2 * N * harmonicWeight (rootCountingFunction f) N := hfinite
    _ ≤ U * 2 * N * (H * Real.log N) :=
      mul_le_mul_of_nonneg_left (hHbound N hN) (by positivity)
    _ = (U * 2 * H) * N * Real.log N := by ring

/-- The main bound in the existing `tauSum` notation (`τ = σ₀`). -/
theorem erdos_upper_bound (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 2 ≤ N →
      tauSum (fun n : ℕ => (f.eval (n : ℤ)).natAbs) N ≤ U * N * Real.log N := by
  simpa only [tauSum, ArithmeticFunction.sigma_zero_apply] using
    polynomial_natAbs_divisor_upper_bound f hf hdeg

/-- Taking the natural part instead of the absolute value can only discard
negative-value contributions. No eventual-positivity assumption is necessary
for this upper bound. -/
theorem erdos_upper_bound_toNat (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 2 ≤ N →
      tauSum (fun n : ℕ => (f.eval (n : ℤ)).toNat) N ≤ U * N * Real.log N := by
  obtain ⟨U, hU, hbound⟩ := erdos_upper_bound f hf hdeg
  refine ⟨U, hU, fun N hN => le_trans ?_ (hbound N hN)⟩
  unfold tauSum
  apply sum_le_sum
  intro n hn
  simp only [ArithmeticFunction.sigma_zero_apply]
  have hpoint (z : ℤ) : z.toNat.divisors.card ≤ z.natAbs.divisors.card := by
    cases z <;> simp
  exact_mod_cast hpoint (f.eval (n : ℤ))

/-- Real-endpoint form, valid for every `x ≥ 2`, not just eventually. -/
theorem erdos_upper_bound_real (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ U : ℝ, 0 < U ∧ ∀ x : ℝ, 2 ≤ x →
      tauSum (fun n : ℕ => (f.eval (n : ℤ)).natAbs) ⌊x⌋₊ ≤ U * x * Real.log x := by
  obtain ⟨U, hU, hbound⟩ := erdos_upper_bound f hf hdeg
  refine ⟨U, hU, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hN : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr hx
  have hN1 : (1 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hN
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) hfloor
  exact (hbound ⌊x⌋₊ hN).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hfloor hU.le) hlog
    (Real.log_pos hN1).le (mul_nonneg hU.le hx0))

end Erdos975.DivisorSieve
