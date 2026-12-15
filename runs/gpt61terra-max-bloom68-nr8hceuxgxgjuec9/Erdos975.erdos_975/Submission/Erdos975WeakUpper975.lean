import Submission.Erdos975WeightedSieve975
import Submission.Spec

/-!
# Unconditional logarithmic-power upper bound for Erdős 975

For every nonconstant irreducible `f : ℤ[X]`, and in fact every nonconstant
separable `f`, all fixed positive moments of the divisor count of the
natural-floor polynomial value are `O_f,r(x log^K x)` for some natural `K`.
No eventual-positivity hypothesis is needed: negative or zero values make the
specification's divisor count zero.  The proof does **not** give the sharp
`O_f(x log x)` bound, and gives no limiting constant.

This file imports `Submission.Spec` only for the definition `Erdos975Sum`;
`#print axioms` below verifies that neither admitted declaration is used.
-/

open Polynomial Finset Filter
open scoped ArithmeticFunction.sigma Topology
namespace Erdos975WeakUpper975

open Erdos975Landreau975 Erdos975WeightedSieve975

/-- The full real-cutoff moment, including the input zero. -/
noncomputable def fullMoment (f : ℤ[X]) (r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, (tau (value f n) : ℝ) ^ r

lemma fullMoment_split (f : ℤ[X]) (r : ℕ) (x : ℝ) :
    fullMoment f r x = (tau (value f 0) : ℝ) ^ r + divisorMoment f r ⌊x⌋₊ := by
  unfold fullMoment divisorMoment
  have h := Finset.add_sum_Ioc_eq_sum_Icc
    (f := fun n : ℕ ↦ (tau (value f n) : ℝ) ^ r) (show 0 ≤ ⌊x⌋₊ by omega)
  have hset : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by
    ext n
    simp
  rw [hset] at h
  exact h.symm

/-- Real-cutoff divisor-moment bound, valid from `x = 2` onward. -/
theorem fullMoment_bound_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ x : ℝ, 2 ≤ x →
      fullMoment f r x ≤ A * x * (1 + Real.log x) ^ K := by
  obtain ⟨A, hA, K, hbound⟩ := divisorMoment_bound_separable f hfdeg hsep r hr
  let H : ℝ := (tau (value f 0) : ℝ) ^ r
  refine ⟨H + A, by dsimp [H]; positivity, K, ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogle : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNle
  have hpow : (1 + Real.log (N : ℝ)) ^ K ≤ (1 + Real.log x) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith) K
  have hprod : (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K ≤
      x * (1 + Real.log x) ^ K := by
    gcongr
  have hone : (1 : ℝ) ≤ x * (1 + Real.log x) ^ K :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  rw [fullMoment_split]
  change H + divisorMoment f r N ≤ (H + A) * x * (1 + Real.log x) ^ K
  have hb := hbound N hN
  nlinarith [mul_nonneg hH (sub_nonneg.mpr hone), mul_nonneg hA.le (sub_nonneg.mpr hprod)]

/-- Every fixed positive divisor moment is `O(x log^K x)` at real cutoffs. -/
theorem fullMoment_log_power_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      fullMoment f r x ≤ A * x * (Real.log x) ^ K := by
  obtain ⟨A, hA, K, hbound⟩ := fullMoment_bound_separable f hfdeg hsep r hr
  refine ⟨A * 2 ^ K, by positivity, K, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx2 : (2 : ℝ) ≤ x := htwo.trans hx
  have hlog : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).2 hx
  have hbase : 1 + Real.log x ≤ 2 * Real.log x := by linarith
  have hpow : (1 + Real.log x) ^ K ≤ (2 * Real.log x) ^ K :=
    pow_le_pow_left₀ (by linarith) hbase K
  calc
    fullMoment f r x ≤ A * x * (1 + Real.log x) ^ K := hbound x hx2
    _ ≤ A * x * (2 * Real.log x) ^ K := by gcongr
    _ = (A * 2 ^ K) * x * (Real.log x) ^ K := by rw [mul_pow]; ring

/-- Real-cutoff positive-moment estimate for all nonconstant irreducible
integer polynomials, even without the eventual-positivity hypothesis. -/
theorem fullMoment_log_power_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      fullMoment f r x ≤ A * x * (Real.log x) ^ K := by
  apply fullMoment_log_power_separable f hfdeg _ r hr
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The first moment is exactly the sum appearing in `Submission.Spec`. -/
theorem fullMoment_one_eq_spec (f : ℤ[X]) (x : ℝ) :
    fullMoment f 1 x = Erdos975.Erdos975Sum f x := by
  simp [fullMoment, Erdos975.Erdos975Sum, value, tau, Nat.floor_int,
    ArithmeticFunction.sigma_zero_apply]

/-- **Unconditional weaker upper bound** for the exact specification sum:
there are constants `A > 0`, `K : ℕ` such that `sum ≤ A*x*(log x)^K`
eventually.  The exponent `K` is not claimed to be `1`. -/
theorem erdos975_upper_log_power (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^ K := by
  obtain ⟨A, hA, K, hK⟩ := fullMoment_log_power_irreducible f hfdeg hirr 1 (by omega)
  exact ⟨A, hA, K, by simpa only [fullMoment_one_eq_spec] using hK⟩

/-- The same conclusion under exactly the assumptions of the specification. -/
theorem erdos975_upper_log_power_of_spec_hypotheses (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (_hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^ K :=
  erdos975_upper_log_power f hfdeg hirr

#print axioms fullMoment_bound_separable
#print axioms fullMoment_log_power_separable
#print axioms fullMoment_log_power_irreducible
#print axioms fullMoment_one_eq_spec
#print axioms erdos975_upper_log_power
#print axioms erdos975_upper_log_power_of_spec_hypotheses

end Erdos975WeakUpper975
