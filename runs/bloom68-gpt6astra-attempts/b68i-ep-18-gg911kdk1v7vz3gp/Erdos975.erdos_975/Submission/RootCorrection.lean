import Submission.RootCorrectionEstimates
import Submission.RootPowerBounds
import Submission.ConvolutionMean

/-!
# Comparing polynomial root counts with ideal-norm counts

The canonical correction `rootCorrection K f` has local series
`polynomialRootLocalSeries f p * (idealLocalPolynomial K p).toPowerSeries`.
It is multiplicative and gives the unconditional identity
`polynomialRootArithmetic f = idealNormArithmetic K * rootCorrection K f`.

For an irreducible nonconstant integer polynomial, agreement of the prime
coefficients outside an explicit finite set implies that the correction is
absolutely summable with weight `1/n`, and that its weighted sum is strictly
positive. The good-prime comparison is a hypothesis, not an assumed theorem.
The more general version with explicit local bounds is exported from
`RootCorrectionEstimates` as `rootCorrection_summable_and_pos_of_bounds`.

Finally the ideal-counting mean transfers through this convolution, giving a
positive mean for polynomial root counts with an explicit constant.
-/

open Filter
open scoped Topology

namespace Erdos975

noncomputable section

variable (K : Type*) [Field K] [NumberField K] (f : Polynomial ℤ)

/-- Absolute convergence and positivity for a nonconstant irreducible polynomial.
Only the first prime coefficients must agree outside `bad`; no comparison at
higher prime powers or at exceptional primes is assumed. -/
theorem rootCorrection_summable_and_pos
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    Summable (fun n : ℕ ↦ |rootCorrection K f n| / (n : ℝ)) ∧
      0 < ∑' n : ℕ, rootCorrection K f n / (n : ℝ) := by
  obtain ⟨D, hD, hbound, hlocal⟩ := exists_residueCount_prime_power_bounds f hf hdeg
  apply rootCorrection_summable_and_pos_of_bounds K f
    (bad ∪ D.natAbs.primeFactors) (f.natDegree : ℝ)
  · intro p hp
    refine ⟨((p ^ (2 * padicValInt p D + 1) : ℕ) : ℝ), ?_⟩
    intro k
    rw [polynomialRootArithmetic_apply]
    exact_mod_cast hlocal p hp k
  · intro p hp hpb k hk
    have hpD : ¬ (p : ℤ) ∣ D := by
      intro hd
      apply hpb
      apply Finset.mem_union_right
      exact Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hD⟩
    rw [polynomialRootArithmetic_apply]
    exact_mod_cast hbound p hp hpD k hk
  · intro p hp hpb
    exact hgood p hp (fun h ↦ hpb (Finset.mem_union_left _ h))

/-- An assembly-ready generic comparison theorem with explicit root bounds.
The witness is the canonical formal Euler correction defined in this module. -/
theorem exists_polynomialRootArithmetic_correction_of_bounds (bad : Finset ℕ) (d : ℝ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ C : ℝ,
      ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ bad →
      ∀ k : ℕ, 1 ≤ k → polynomialRootArithmetic f (p ^ k) ≤ d)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    ∃ b : ArithmeticFunction ℝ, b.IsMultiplicative ∧
      polynomialRootArithmetic f = idealNormArithmetic K * b ∧
      Summable (fun n : ℕ ↦ |b n| / (n : ℝ)) ∧
      0 < ∑' n : ℕ, b n / (n : ℝ) :=
  ⟨rootCorrection K f, rootCorrection_isMultiplicative K f,
    polynomialRootArithmetic_eq_idealNormArithmetic_mul_rootCorrection K f,
    rootCorrection_summable_and_pos_of_bounds K f bad d hlocal hbound hgood⟩

/-- An assembly-ready comparison theorem for irreducible nonconstant polynomials. -/
theorem exists_polynomialRootArithmetic_correction
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    ∃ b : ArithmeticFunction ℝ, b.IsMultiplicative ∧
      polynomialRootArithmetic f = idealNormArithmetic K * b ∧
      Summable (fun n : ℕ ↦ |b n| / (n : ℝ)) ∧
      0 < ∑' n : ℕ, b n / (n : ℝ) :=
  ⟨rootCorrection K f, rootCorrection_isMultiplicative K f,
    polynomialRootArithmetic_eq_idealNormArithmetic_mul_rootCorrection K f,
    rootCorrection_summable_and_pos K f hf hdeg bad hgood⟩

/-- Transfer the ideal-norm mean whenever the canonical correction is absolutely
summable. No irreducibility or good-prime hypotheses are needed in this version. -/
theorem tendsto_sum_Ioc_polynomialRootArithmetic_div_of_summable
    (hb : Summable (fun n : ℕ ↦ |rootCorrection K f n| / (n : ℝ))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, polynomialRootArithmetic f n) / (N : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K *
        ∑' n : ℕ, rootCorrection K f n / (n : ℝ))) := by
  have ha : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, idealNormArithmetic K n) / (N : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    have hI (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N :=
      Finset.Icc_succ_left_eq_Ioc _ _
    simpa only [hI] using tendsto_sum_idealNormArithmetic_div K
  simpa only [← polynomialRootArithmetic_eq_idealNormArithmetic_mul_rootCorrection K f] using
    tendsto_sum_Ioc_convolution_div (idealNormArithmetic K) (rootCorrection K f)
      (NumberField.dedekindZeta_residue K) ha hb

/-- The explicit root-counting mean, assuming good-prime coefficient comparison. -/
theorem tendsto_sum_Ioc_polynomialRootArithmetic_div
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, polynomialRootArithmetic f n) / (N : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K *
        ∑' n : ℕ, rootCorrection K f n / (n : ℝ))) :=
  tendsto_sum_Ioc_polynomialRootArithmetic_div_of_summable K f
    (rootCorrection_summable_and_pos K f hf hdeg bad hgood).1

/-- Strict positivity of the explicit root-counting mean constant. -/
theorem polynomialRootArithmetic_mean_constant_pos
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    0 < NumberField.dedekindZeta_residue K *
      ∑' n : ℕ, rootCorrection K f n / (n : ℝ) :=
  mul_pos (idealNormArithmetic_mean_pos K)
    (rootCorrection_summable_and_pos K f hf hdeg bad hgood).2

/-- A positive mean exists under the explicit finite-exceptional-prime comparison. -/
theorem exists_pos_tendsto_sum_Ioc_polynomialRootArithmetic_div
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, polynomialRootArithmetic f n) / (N : ℝ))
        atTop (𝓝 κ) :=
  ⟨_, polynomialRootArithmetic_mean_constant_pos K f hf hdeg bad hgood,
    tendsto_sum_Ioc_polynomialRootArithmetic_div K f hf hdeg bad hgood⟩

end

end Erdos975
