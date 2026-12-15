import Submission.PairDensity
import Submission.HarmonicAvoid
import Submission.TotientAverage

/-!
# The two-dimensional Selberg denominator

The complete density sum is bounded below by `φ(k)/k` times a squared
harmonic sum, uniformly in `k`.  The last result transfers this to the
Selberg bounding denominator.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.omega ArithmeticFunction.zeta
open Finset Nat ArithmeticFunction
open Erdos821.SieveDenominator Erdos821.PairDensity Erdos821.HarmonicAvoid
open Erdos821.TotientAverage
namespace Erdos821.PairDenomSpecial

/-- Reciprocal of `n` if `n` is coprime to `k`, zero otherwise. -/
def coprimeReciprocal (k : ℕ) : ArithmeticFunction ℝ :=
  (coprimeIndicator k).pmul reciprocalNatAF

theorem coprimeReciprocal_apply (k n : ℕ) :
    coprimeReciprocal k n = if n.Coprime k then (n : ℝ)⁻¹ else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coprimeReciprocal]
  rw [coprimeReciprocal, ArithmeticFunction.pmul_apply, reciprocalNatAF_apply]
  change (if n ≠ 0 ∧ n.Coprime k then (1 : ℝ) else 0) * (1 / n) = _
  by_cases hc : n.Coprime k
  · rw [if_pos ⟨hn, hc⟩, if_pos hc]
    simp [one_div]
  · rw [if_neg (fun h => hc h.2), if_neg hc]
    simp

theorem coprimeReciprocal_nonneg (k n : ℕ) : 0 ≤ coprimeReciprocal k n := by
  rw [coprimeReciprocal_apply]
  split_ifs <;> positivity

theorem good_reciprocal_identity (k n : ℕ) :
    (coprimeReciprocal k * reciprocalNatAF) n = goodDivisorCount k n / n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => coprimeReciprocal k a * reciprocalNatAF b),
    goodDivisorCount_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hd
  have heq : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [coprimeReciprocal_apply, reciprocalNatAF_apply, ← heq]
  by_cases h : d.Coprime k
  · rw [if_pos h, if_pos h]
    simp [one_div, mul_inv_rev, mul_comm]
  · rw [if_neg h, if_neg h]
    simp

/-- The reciprocal sum of coprime integers times an unrestricted harmonic sum
is bounded by the total pair density to the squared cutoff. -/
theorem harmonic_product_le_pairNu_sum (k M : ℕ) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.Coprime k), (n : ℝ)⁻¹) *
      (harmonic M : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (M ^ 2), pairNu k n := by
  let U : ℝ := harmonic M
  have hU0 : 0 ≤ U := by
    dsimp [U]
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_nonneg fun n _ => by positivity
  have hI : ∀ N : ℕ, Finset.Ioc 0 N = Finset.Icc 1 N := by
    intro N; ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hsumRecip : ∀ N : ℕ,
      (∑ m ∈ Finset.Ioc 0 N, reciprocalNatAF m) = (harmonic N : ℝ) := by
    intro N
    rw [hI, harmonic_eq_sum_Icc]
    push_cast
    simp [reciprocalNatAF_apply, one_div]
  have hsumCop : (∑ n ∈ Finset.Ioc 0 M, coprimeReciprocal k n) =
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.Coprime k), (n : ℝ)⁻¹ := by
    rw [hI, Finset.sum_filter]
    simp only [coprimeReciprocal_apply]
  have hsub : Finset.Ioc 0 M ⊆ Finset.Ioc 0 (M ^ 2) := by
    apply Finset.Ioc_subset_Ioc_right
    cases M with
    | zero => simp
    | succ m => nlinarith
  have houter_nonneg : ∀ d, 0 ≤ coprimeReciprocal k d *
      (∑ m ∈ Finset.Ioc 0 (M ^ 2 / d), reciprocalNatAF m) := by
    intro d
    apply mul_nonneg (coprimeReciprocal_nonneg _ _)
    apply Finset.sum_nonneg
    intro m hm
    rw [reciprocalNatAF_apply]
    positivity
  calc
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.Coprime k), (n : ℝ)⁻¹) *
        (harmonic M : ℝ) =
        ∑ d ∈ Finset.Ioc 0 M, coprimeReciprocal k d * U := by
      rw [← hsumCop, Finset.sum_mul]
    _ ≤ ∑ d ∈ Finset.Ioc 0 M, coprimeReciprocal k d *
        (∑ m ∈ Finset.Ioc 0 (M ^ 2 / d), reciprocalNatAF m) := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (coprimeReciprocal_nonneg _ _)
      have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
      have hdM : d ≤ M := (Finset.mem_Ioc.mp hd).2
      have hbound : M ≤ M ^ 2 / d := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        nlinarith
      change (harmonic M : ℝ) ≤ _
      rw [← hsumRecip M]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hbound)
      intro m hm _
      rw [reciprocalNatAF_apply]
      positivity
    _ ≤ ∑ d ∈ Finset.Ioc 0 (M ^ 2), coprimeReciprocal k d *
        (∑ m ∈ Finset.Ioc 0 (M ^ 2 / d), reciprocalNatAF m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => houter_nonneg d)
    _ = ∑ n ∈ Finset.Ioc 0 (M ^ 2),
        (coprimeReciprocal k * reciprocalNatAF) n := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ ≤ ∑ n ∈ Finset.Ioc 0 (M ^ 2), pairNu k n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [good_reciprocal_identity]
      exact goodDivisorCount_div_le_pairNu _ _
    _ = ∑ n ∈ Finset.Icc 1 (M ^ 2), pairNu k n := by rw [hI]

/-- A uniform, explicit two-dimensional density lower bound at all integer
square cutoffs. -/
theorem pairNu_sum_ge_totient_harmonic_sq (k M : ℕ) (hk : k ≠ 0) :
    ((k.totient : ℝ) / k) * (harmonic M : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 (M ^ 2), pairNu k n := by
  have h := coprime_harmonic_lower k M hk
  have hH : 0 ≤ (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_nonneg fun n _ => by positivity
  have hh := mul_le_mul_of_nonneg_right h hH
  have h2 := harmonic_product_le_pairNu_sum k M
  nlinarith

/-- At the Selberg level, the genuine pair-sieve denominator is bounded below
by the totient factor times the square of a harmonic sum. -/
theorem selberg_denominator_pair_lower (s : SelbergSieve) (k M : ℕ)
    (hk : k ≠ 0) (hnu : s.nu = pairNu k)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes)
    (hcut : M ^ 2 ≤ ⌊Real.sqrt s.level⌋₊) :
    ((k.totient : ℝ) / k) * (harmonic M : ℝ) ^ 2 ≤ s.selbergBoundingSum := by
  calc
    ((k.totient : ℝ) / k) * (harmonic M : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 (M ^ 2), pairNu k n :=
      pairNu_sum_ge_totient_harmonic_sq k M hk
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt s.level⌋₊, pairNu k n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hcut)
      exact fun n _ _ => pairNu_nonneg k n
    _ ≤ s.selbergBoundingSum := by
      rw [← hnu]
      apply selbergBoundingSum_ge_sum_div s hP
      · rw [hnu]; exact pairNu_complete k
      · rw [hnu]; exact pairNu_nonneg k
      · intro p hp hpP
        exact s.nu_lt_one_of_prime p hp hpP

#print axioms harmonic_product_le_pairNu_sum
#print axioms selberg_denominator_pair_lower
end Erdos821.PairDenomSpecial
