import Submission.OverlapEstimate
import Submission.QuadraticMiddle
import Submission.Reduction
import Submission.PolynomialRootMean

/-!
# The divisor asymptotic for all irreducible quadratics

The ordinary polynomial root mean, the negligible overlap, and the quadratic
balanced-divisor estimate together prove the full quadratic subcase. No
higher-degree balanced-divisor estimate is assumed or asserted here.
-/

open Filter Polynomial
open scoped Topology

namespace Erdos975.QuadraticCase

open DivisorReduction PolynomialCongruences

/-- For an eventually positive quadratic, an ordinary root mean gives the divisor limit. -/
theorem degree_two_limit_of_rootMean (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ)) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => PolynomialCongruences.rootSum f N / (N : ℝ))
      atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => LinearCase.polynomialSum f x / (x * Real.log x))
      atTop (𝓝 (2 * κ)) := by
  have hs := RootMean.smallSum_tendsto_of_rootMean f κ hpos hmean
  have ho := OverlapEstimate.overlapSum_tendsto_zero_of_rootMean f κ (by omega) hpos hmean
  have hm := QuadraticMiddle.middleSum_tendsto_zero_of_rootMean f κ (by omega) hmean
  have ht : Tendsto (fun N : ℕ =>
      tauSum (fun n => (f.eval (n : ℤ)).toNat) N / ((N : ℝ) * Real.log N))
        atTop (𝓝 (2 * κ)) := by
    apply (limit_iff_middle _ κ (2 * κ) hs ho).mpr
    simpa only [sub_self] using hm
  exact Reduction.divisorSum_limit_of_tauSum _ _ ht

/-- Every irreducible, eventually positive quadratic satisfies the conjectured limit. -/
theorem degree_two_exists_positive_limit (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ => LinearCase.polynomialSum f x / (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨κ, hκ, hmean⟩ := PolynomialRootMean.exists_pos_rootMean_of_irreducible
    f hf (by omega)
  have hpos' : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
    filter_upwards [hpos.natCast_atTop] with n hn
    omega
  exact ⟨2 * κ, mul_pos (by norm_num) hκ,
    degree_two_limit_of_rootMean f hd hpos' κ hmean⟩

/-- In the basic quadratic example the constant is explicit. -/
theorem X_sq_add_one_limit :
    Tendsto (fun x : ℝ => LinearCase.polynomialSum (X ^ 2 + 1 : ℤ[X]) x /
      (x * Real.log x)) atTop (𝓝 (3 / Real.pi)) := by
  have h := degree_two_limit_of_rootMean (X ^ 2 + 1 : ℤ[X])
    PolynomialRootMean.gaussianPolynomial_natDegree
    (Filter.Eventually.of_forall (fun n => by simp))
    (3 / (2 * Real.pi)) PolynomialRootMean.rootMean_X_sq_add_one
  convert h using 1
  field_simp

/-- The same explicit constant holds after any integer translation of the input. -/
theorem translated_X_sq_add_one_limit (a : ℤ) :
    Tendsto (fun x : ℝ => LinearCase.polynomialSum ((X + C a) ^ 2 + 1 : ℤ[X]) x /
      (x * Real.log x)) atTop (𝓝 (3 / Real.pi)) := by
  have hd : ((X + C a) ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    have he : ((X + C a) ^ 2 + 1 : ℤ[X]) = (X ^ 2 + 1).comp (X + C a) := by simp
    rw [he, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact PolynomialRootMean.gaussianPolynomial_natDegree
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ((X + C a) ^ 2 + 1 : ℤ[X]).eval (n : ℤ) := by
    apply Filter.Eventually.of_forall
    intro n
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_one]
    nlinarith [sq_nonneg ((n : ℤ) + a)]
  have h := degree_two_limit_of_rootMean _ hd hpos _
    (PolynomialRootMean.rootMean_translated_X_sq_add_one a)
  convert h using 1
  field_simp

end Erdos975.QuadraticCase
