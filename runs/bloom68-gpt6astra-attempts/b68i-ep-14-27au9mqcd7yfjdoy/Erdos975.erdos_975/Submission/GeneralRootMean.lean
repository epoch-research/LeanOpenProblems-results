import Submission.IdealLocalEuler
import Submission.SingularRootBounds
import Submission.RootMean

/-!
# The ordinary positive root mean for every irreducible integer polynomial

For every positive-degree irreducible `f ∈ ℤ[X]`, its integer-divisibility root
count has a strictly positive ordinary mean. The field is supplied by
`PolynomialRootField`; the ideal coefficients have their ordinary mean by
`IdealRootMean`. The actual correction `ρ_f * idealInverse K` is absolutely
summable after division by the index and has strictly positive sum.

The proof includes all singular primes. It proves the known root-mean input,
not the balanced-divisor asymptotic or the full Erdős 975 conjecture.
-/

noncomputable section

open Filter Finset ArithmeticFunction Ideal NumberField
open scoped Topology

namespace Erdos975.PolynomialRootMean

open PolynomialCongruences RootArithmetic EulerCorrection

/-- At every prime, including singular primes, the real root coefficients are
bounded uniformly in the exponent (with the zeroth coefficient included). -/
theorem realRootCounts_prime_pow_bounded (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |realRootCounts f (p ^ k)| ≤ C := by
  obtain ⟨C, hC⟩ := SingularRootBounds.rootCount_prime_pow_uniform_of_irreducible f hdeg hf hp
  refine ⟨(C : ℝ) + 1, by positivity, fun k => ?_⟩
  simp only [realRootCounts_apply, Nat.abs_cast]
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, rootCount_one, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) C]
  · exact (show (rootCount f (p ^ k) : ℝ) ≤ C by exact_mod_cast hC k (Nat.pos_of_ne_zero hk)).trans
      (by linarith)

/-- Outside the finite discriminant set, one bound works for every prime and exponent. -/
theorem realRootCounts_prime_pow_le_degree (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ (f.leadingCoeff * f.discr).natAbs.primeFactors) (k : ℕ) :
    |realRootCounts f (p ^ k)| ≤ (f.natDegree : ℝ) := by
  simp only [realRootCounts_apply, Nat.abs_cast]
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, rootCount_one, Nat.cast_one]
    exact_mod_cast hdeg
  · exact_mod_cast rootCount_prime_pow_le_natDegree_outside_finite_set f hf hp hgood
      (Nat.pos_of_ne_zero hk)

/-- Absolute convergence of the local root series at any prime. -/
theorem summable_abs_realRootCounts_local (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => |realRootCounts f (p ^ k)| / (p : ℝ) ^ k) := by
  obtain ⟨C, hC0, hC⟩ := realRootCounts_prime_pow_bounded f hf hdeg hp
  exact summable_abs_div_prime_pow_of_bounded _ hp hC

/-- Every local root series is positive: its constant term is one and all other
terms are nonnegative. -/
theorem localSeries_realRootCounts_pos (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) :
    0 < localSeries (realRootCounts f) p := by
  have hs : Summable (fun k : ℕ => realRootCounts f (p ^ k) / (p : ℝ) ^ k) := by
    simpa only [realRootCounts_apply, Nat.abs_cast] using
      summable_abs_realRootCounts_local f hf hdeg hp
  apply hs.tsum_pos (fun k => by simp only [realRootCounts_apply]; positivity) 0
  simp only [pow_zero, realRootCounts_apply, rootCount_one, Nat.cast_one, div_one, zero_lt_one]

variable (K : Type*) [Field K] [NumberField K]

/-- All local correction factors are positive, including the finitely many
exceptional ones. -/
theorem localSeries_rootIdealCorrection_pos (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) :
    0 < localSeries (rootIdealCorrection K f) p := by
  rw [rootIdealCorrection, localSeries_mul _ _ hp
    (summable_abs_realRootCounts_local f hf hdeg hp) (summable_abs_idealInverse_local K hp)]
  exact mul_pos (localSeries_realRootCounts_pos f hf hdeg hp) (localSeries_idealInverse_pos K hp)

/-- The canonical correction is absolutely summable at one whenever the prime
root counts agree with the ideal counts outside a finite set. -/
theorem summable_abs_rootIdealCorrection_div (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hmatch : ∀ p : ℕ, p.Prime → p ∉ bad →
      rootCount f p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p}) :
    Summable (fun n : ℕ => |rootIdealCorrection K f n| / (n : ℝ)) := by
  let D := Module.finrank ℚ K
  let B : ℝ := (2 : ℝ) ^ D
  have hB0 : 0 ≤ B := by positivity
  have hbound {p : ℕ} (hp : p.Prime) {A : ℝ} (hA0 : 0 ≤ A)
      (hA : ∀ k : ℕ, |realRootCounts f (p ^ k)| ≤ A) (k : ℕ) :
      |rootIdealCorrection K f (p ^ k)| ≤ (D + 1 : ℕ) * (A * B) :=
    convolution_prime_pow_bound (realRootCounts f) (idealInverse K) hp D hA0 hB0 hA
      (abs_idealInverse_prime_pow_le K hp)
      (fun j hj => idealInverse_prime_pow_eq_zero K hp hj) k
  apply summable_abs_div_of_primePower_bounds (rootIdealCorrection K f)
    (rootIdealCorrection_isMultiplicative K f)
    (bad ∪ (f.leadingCoeff * f.discr).natAbs.primeFactors)
  · intro p hp
    obtain ⟨A, hA0, hA⟩ := realRootCounts_prime_pow_bounded f hf hdeg hp
    exact ⟨(D + 1 : ℕ) * (A * B), hbound hp hA0 hA⟩
  · intro p hp hpbad
    rw [rootIdealCorrection_prime K f hp, hmatch p hp
      (fun h => hpbad (mem_union_left _ h)), sub_self]
  · refine ⟨(D + 1 : ℕ) * ((f.natDegree : ℝ) * B), by positivity, ?_⟩
    intro p hp hpbad k hk
    apply hbound hp (Nat.cast_nonneg _)
    exact realRootCounts_prime_pow_le_degree f hf hdeg hp (fun h => hpbad (mem_union_right _ h))

/-- Positivity of the absolutely convergent correction, rather than just
nonvanishing of the individual local factors. -/
theorem rootIdealCorrection_sum_pos (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hmatch : ∀ p : ℕ, p.Prime → p ∉ bad →
      rootCount f p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p}) :
    0 < ∑' n : ℕ, rootIdealCorrection K f n / (n : ℝ) :=
  correction_sum_pos _ (rootIdealCorrection_isMultiplicative K f)
    (summable_abs_rootIdealCorrection_div K f hf hdeg bad hmatch)
    (fun _p hp => localSeries_rootIdealCorrection_pos K f hf hdeg hp)

/-- An explicit value for the ordinary root mean using any field satisfying
the good-prime bridge. -/
theorem rootMean_eq_residue_mul_correction (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (bad : Finset ℕ)
    (hmatch : ∀ p : ℕ, p.Prime → p ∉ bad →
      rootCount f p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p}) :
    Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop
      (𝓝 (NumberField.dedekindZeta_residue K *
        ∑' n : ℕ, rootIdealCorrection K f n / (n : ℝ))) := by
  apply rootMean_of_idealConvolution f K (rootIdealCorrection K f)
  · intro n hn
    rw [rootIdealCorrection_mul_ideal]
    rfl
  · exact summable_abs_rootIdealCorrection_div K f hf hdeg bad hmatch

/-- **General positive ordinary root mean.** Every positive-degree irreducible
integer polynomial has a strictly positive mean root count. This includes
nonmonic polynomials and all singular primes. -/
theorem exists_pos_rootMean_of_irreducible (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ) := by
  obtain ⟨K, hK, hNF, bad, hmatch⟩ :=
    RootIdealBridge.exists_numberField_rootCount_eq_norm f hf hdeg
  apply exists_pos_rootMean_of_idealConvolution f K (rootIdealCorrection K f)
  · intro n hn
    rw [rootIdealCorrection_mul_ideal]
    rfl
  · exact summable_abs_rootIdealCorrection_div K f hf hdeg bad hmatch
  · exact rootIdealCorrection_sum_pos K f hf hdeg bad hmatch

/-- The same positive constant is the logarithmic root mean, by ordinary Abel
summation. This is a corollary, not a Tauberian converse. -/
theorem exists_pos_rootMean_and_harmonic_of_irreducible (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ) ∧
      Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log (N : ℝ)) atTop (𝓝 κ) := by
  obtain ⟨κ, hκ, hmean⟩ := exists_pos_rootMean_of_irreducible f hf hdeg
  exact ⟨κ, hκ, hmean, RootMean.harmonicRootSum_tendsto_of_rootMean f κ hmean⟩

end Erdos975.PolynomialRootMean
