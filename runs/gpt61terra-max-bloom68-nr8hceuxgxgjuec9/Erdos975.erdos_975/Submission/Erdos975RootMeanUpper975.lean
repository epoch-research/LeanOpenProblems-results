import Submission.Erdos975RootMeanSieve975
import Submission.Erdos975WeakUpper975

/-!
# Root-mean-based upper bound for the exact specification sum

This is the direct synthesis of Landreau's inequality, all-degree positive
root mean, and the good/bad-prime power bounds.  It proves the fallback
`O_f(x log^K x)` upper bound for every irreducible polynomial in the exact
specification, and all fixed positive divisor moments.  The exponent is
explicit in terms of a uniform prime-power root bound; it is not one in
general.  In particular, this module does not establish a limiting constant.
-/

open Polynomial Filter Finset
open scoped Topology
namespace Erdos975RootMeanUpper975

open Erdos975Landreau975 Erdos975PolynomialCutoff975 Erdos975WeightedSieve975
open Erdos975RootMeanSieve975 Erdos975WeakUpper975

/-- Transfer an eventual natural-cutoff moment estimate to the exact
real-cutoff moment, absorb the input zero, and replace `1+log x` by `log x`. -/
theorem real_moment_of_eventual_natural (f : ℤ[X]) (r : ℕ) (A : ℝ) (hA : 0 < A)
    (K : ℕ) (hnat : ∀ᶠ N : ℕ in atTop,
      divisorMoment f r N ≤ A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K) :
    ∃ A' > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      fullMoment f r x ≤ A' * x * (Real.log x) ^ K := by
  let H : ℝ := (tau (value f 0) : ℝ) ^ r
  refine ⟨(H + A) * 2 ^ K, by dsimp [H]; positivity, ?_⟩
  have hnatx : ∀ᶠ x : ℝ in atTop,
      divisorMoment f r ⌊x⌋₊ ≤ A * (⌊x⌋₊ : ℝ) * (1 + Real.log (⌊x⌋₊ : ℝ)) ^ K :=
    (tendsto_nat_floor_atTop (α := ℝ)).eventually hnat
  filter_upwards [hnatx, eventually_ge_atTop (Real.exp 1)] with x hxnat hx
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx2 : (2 : ℝ) ≤ x := htwo.trans hx
  let N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx2)
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).2 hx
  have hlogle : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNle
  have hpow : (1 + Real.log (N : ℝ)) ^ K ≤ (1 + Real.log x) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith) K
  have hprod : (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K ≤
      x * (1 + Real.log x) ^ K := by gcongr
  have hone : (1 : ℝ) ≤ x * (1 + Real.log x) ^ K :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hfirst : fullMoment f r x ≤ (H + A) * x * (1 + Real.log x) ^ K := by
    rw [fullMoment_split]
    change H + divisorMoment f r N ≤ (H + A) * x * (1 + Real.log x) ^ K
    change divisorMoment f r N ≤ A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K at hxnat
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hone), mul_nonneg hA.le (sub_nonneg.mpr hprod)]
  have hpow' : (1 + Real.log x) ^ K ≤ (2 * Real.log x) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith) K
  calc
    fullMoment f r x ≤ (H + A) * x * (1 + Real.log x) ^ K := hfirst
    _ ≤ (H + A) * x * (2 * Real.log x) ^ K := by gcongr
    _ = ((H + A) * 2 ^ K) * x * (Real.log x) ^ K := by rw [mul_pow]; ring

/-- Explicit exponent in terms of a uniform prime-power root bound: every
fixed positive moment is eventually `O(x log^(C*2^(2D*r)+1) x)`, where
`D = coefficientPower f` and `C` is a positive integer depending on `f`. -/
theorem fullMoment_bound_from_root_mean (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      fullMoment f r x ≤ A * x * (Real.log x) ^
        (C * 2 ^ (2 * coefficientPower f * r) + 1) := by
  let E := 2 * coefficientPower f * r
  obtain ⟨B, hB, C, hC, hw⟩ := weightedRoots_rootMean_bound f hfdeg hirr E
  have hconst : 0 < (2 ^ E : ℝ) * (2 * B) := by positivity
  have hnat : ∀ᶠ N : ℕ in atTop,
      divisorMoment f r N ≤ ((2 ^ E : ℝ) * (2 * B)) * (N : ℝ) *
        (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1) := by
    filter_upwards [hw, eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hl := divisorMoment_le_weightedRoots f r N hr hN2
    change divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N at hl
    calc
      divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N := hl
      _ ≤ (2 ^ E : ℝ) * (2 * B * (N : ℝ) *
          (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1)) := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, hbound⟩ := real_moment_of_eventual_natural f r
    ((2 ^ E : ℝ) * (2 * B)) hconst (C * 2 ^ E + 1) hnat
  exact ⟨A, hA, C, hC, by simpa only [E] using hbound⟩

/-- **Unconditional all-degree upper bound for the specification sum**, with
an explicit logarithmic exponent determined by `f` (not necessarily `1`). -/
theorem erdos975_upper_from_root_mean (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ A > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^
        (C * 2 ^ (2 * coefficientPower f) + 1) := by
  obtain ⟨A, hA, C, hC, hbound⟩ := fullMoment_bound_from_root_mean f hfdeg hirr 1 (by omega)
  exact ⟨A, hA, C, hC, by simpa only [fullMoment_one_eq_spec, mul_one] using hbound⟩

#print axioms real_moment_of_eventual_natural
#print axioms fullMoment_bound_from_root_mean
#print axioms erdos975_upper_from_root_mean

end Erdos975RootMeanUpper975
