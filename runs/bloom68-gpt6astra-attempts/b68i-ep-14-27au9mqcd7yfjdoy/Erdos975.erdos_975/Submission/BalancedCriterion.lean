import Submission.QuadraticCase

/-!
# The exact remaining balanced-divisor criterion

All ordinary root-count, small-divisor and overlap hypotheses are discharged here.
For every admissible polynomial of degree at least two, the original positive-limit
assertion is equivalent to existence of a finite normalized balanced-divisor limit.
For the universal conjecture, only degrees at least three remain after the proved
linear and quadratic cases. No convergence assertion for those remaining balanced
sums is made in this module.
-/

open Filter Polynomial Finset
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975.BalancedCriterion

open DivisorReduction

/-- The exact inclusive real-endpoint sum at an integer endpoint. -/
theorem divisorSum_nat (v : ℕ → ℕ) (N : ℕ) :
    LinearCase.divisorSum v (N : ℝ) = tauSum v N + (σ 0 (v 0) : ℝ) := by
  unfold LinearCase.divisorSum LinearCase.prefixSum tauSum
  simp only [Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  rw [← Finset.Ioc_insert_left (Nat.zero_le N), Finset.sum_insert (by simp)]
  have hi : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hi, add_comm]

/-- A limit at real endpoints also holds for the positive-index natural sum. -/
theorem tauSum_limit_of_divisorSum (v : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun x : ℝ => LinearCase.divisorSum v x / (x * Real.log x))
      atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => tauSum v N / ((N : ℝ) * Real.log N)) atTop (𝓝 c) := by
  have ht := h.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hden : Tendsto (fun N : ℕ => (N : ℝ) * Real.log N) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ RootMean.tendsto_log_nat_atTop
  have hz : Tendsto (fun N : ℕ => (σ 0 (v 0) : ℝ) / ((N : ℝ) * Real.log N))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have hr := ht.sub hz
  simp only [sub_zero] at hr
  convert hr using 1
  ext N
  rw [Function.comp_apply, divisorSum_nat, add_div]
  ring

/-- Root and overlap estimates reduce the exact conjecture for one polynomial
solely to convergence of its fixed-sequence balanced-divisor sum. -/
theorem exists_positive_limit_iff_fixedMiddle
    (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (hf : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ => LinearCase.polynomialSum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      fixedMiddleSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log N)) atTop (𝓝 L) := by
  obtain ⟨κ, hκ, hmean⟩ := PolynomialRootMean.exists_pos_rootMean_of_irreducible
    f hf (by omega)
  obtain ⟨K, _, hroot⟩ := RootMean.rootSum_eventually_le_linear_of_rootMean f κ hmean
  have hpos' : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
    filter_upwards [hpos.natCast_atTop] with n hn
    omega
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hpos'
  have hroot' : ∀ᶠ N : ℕ in atTop,
      rootSum (fun n => (f.eval (n : ℤ)).toNat) N ≤ (K + n₀) * N := by
    filter_upwards [hroot] with N hN
    have ht := Reduction.rootSum_toNat_le f n₀ N hn₀
    nlinarith
  have hsmall := RootMean.smallSum_tendsto_of_rootMean f κ hpos' hmean
  have hoverlap := OverlapEstimate.overlapSum_tendsto_zero f hf hd hpos'
  have hi := exists_positive_limit_iff_fixed
    (fun n => (f.eval (n : ℤ)).toNat) (K + n₀) κ hκ hroot' hsmall hoverlap
  constructor
  · rintro ⟨c, hc, hlim⟩
    exact hi.mp ⟨c, hc, tauSum_limit_of_divisorSum _ c hlim⟩
  · intro h
    obtain ⟨c, hc, hlim⟩ := hi.mpr h
    exact ⟨c, hc, Reduction.divisorSum_limit_of_tauSum _ c hlim⟩

/-- After the unconditional linear and quadratic cases, the universal question
is precisely the finite balanced-divisor limit in degrees three and above. -/
theorem universal_limit_iff_higher_degree_balanced :
    (∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f →
      (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto
        (fun x : ℝ => LinearCase.polynomialSum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    (∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f →
      (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
      ∃ L : ℝ, Tendsto (fun N : ℕ =>
        fixedMiddleSum (fun n => (f.eval (n : ℤ)).toNat) N /
          ((N : ℝ) * Real.log N)) atTop (𝓝 L)) := by
  constructor
  · intro h f hd hf hp
    exact (exists_positive_limit_iff_fixedMiddle f (by omega) hf hp).mp
      (h f (by omega) hf hp)
  · intro h f hd hf hp
    by_cases h1 : f.natDegree = 1
    · exact LinearCase.degree_one_exists_positive_limit f h1 hf hp
    by_cases h2 : f.natDegree = 2
    · exact QuadraticCase.degree_two_exists_positive_limit f h2 hf hp
    exact (exists_positive_limit_iff_fixedMiddle f (by omega) hf hp).mpr
      (h f (by omega) hf hp)

end Erdos975.BalancedCriterion
