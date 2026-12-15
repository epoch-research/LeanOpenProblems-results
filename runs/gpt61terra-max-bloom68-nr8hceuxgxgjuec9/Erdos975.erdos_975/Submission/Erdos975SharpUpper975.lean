import Submission.Erdos975RegularInput975
import Submission.Erdos975ManyPrimeSaving975
import Submission.Erdos975RealPowerDiscard975
import Submission.Erdos975SignedPowerDiscard975
import Submission.Spec

/-!
# The classical sharp upper bound for Erdős 975

The regular input contribution is `O_f(N log N)`.  The two exceptional
contributions are each eventually at most `N`; their possible overlap is
harmless because the divisor weights are nonnegative.  We combine these
estimates and then pass to the exact real-cutoff sum in `Submission.Spec`,
including the term at zero.  No sign condition on the polynomial is needed.

This is an upper bound, not a proof of the conjectured normalized convergence.
The imported specification is used only for the sum definition.
-/

open Polynomial Finset Filter
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975SharpUpper975

open Erdos975RegularInput975 Erdos975ManyPrimeSaving975
  Erdos975RealPowerDiscard975 Erdos975PowerDiscard975
  Erdos975ExceptionalSets975 Erdos975FiniteSieveBridge975

/-- The real-cutoff prime-power estimate at an integer cutoff is exactly the
estimate for the exceptional set used in the regular-input decomposition. -/
theorem source_power_spec_weight_eventually_le_N (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        (N : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (real_spec_exceptional_weight_le_self f hfdeg hirr)
  filter_upwards [h] with N hN
  simpa only [realExceptionalInputs_natCast] using hN

/-- Before absorbing the errors, the positive-input sum is bounded by a
regular `N log N` term plus the two exceptional `N` terms. -/
theorem positive_input_sigma_le_main_add_linear (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) := by
  obtain ⟨B, hB, hregular⟩ :=
    input_sum_sigma_le_exception_sums_eventually f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [hregular, source_power_spec_weight_eventually_le_N f hfdeg hirr,
    many_prime_spec_weight_eventually_le_N f hfdeg hirr] with N hregularN hpowerN hmanyN
  linarith

/-- The sharp upper bound for positive natural inputs. -/
theorem positive_input_sigma_sharp_upper (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := positive_input_sigma_le_main_add_linear f hfdeg hirr
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)
  refine ⟨B + 2, by linarith, ?_⟩
  filter_upwards [hbound, hlog] with N hboundN hlogN
  have hNlog : (N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hlogN)]
  calc
    _ ≤ B * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) := hboundN
    _ ≤ (B + 2) * (N : ℝ) * Real.log (N : ℝ) := by nlinarith

/-- The specification sum consists exactly of the input zero and the
positive inputs up to the natural floor, even for negative real cutoffs. -/
theorem spec_sum_eq_zero_add_positive (f : ℤ[X]) (x : ℝ) :
    Erdos975.Erdos975Sum f x = (σ 0 ⌊f.eval (0 : ℤ)⌋₊ : ℝ) +
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
  unfold Erdos975.Erdos975Sum
  have h := Finset.add_sum_Ioc_eq_sum_Icc
    (f := fun n : ℕ ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) (show 0 ≤ ⌊x⌋₊ by omega)
  have hset : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by
    ext n
    simp
  rw [hset] at h
  exact h.symm

/-- **Sharp classical upper bound for the exact specification sum.**
For every nonconstant irreducible integer polynomial, the sum is eventually
at most a constant multiple of `x log x`.  The polynomial values need not be
positive: nonpositive values contribute zero under the specified truncation.
This theorem does not assert the existence of a normalized limit. -/
theorem erdos975_sharp_upper (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A * x * Real.log x := by
  obtain ⟨B, hB, hbound⟩ := positive_input_sigma_sharp_upper f hfdeg hirr
  let H : ℝ := (σ 0 ⌊f.eval (0 : ℤ)⌋₊ : ℝ)
  refine ⟨H + B, by dsimp [H]; positivity, ?_⟩
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hfloor.eventually hbound,
    hfloor.eventually (eventually_ge_atTop (2 : ℕ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hboundX hN hlogx hx
  let N := ⌊x⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogle : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNle
  have hprod : (N : ℝ) * Real.log (N : ℝ) ≤ x * Real.log x := by
    gcongr
  have hone : (1 : ℝ) ≤ x * Real.log x :=
    one_le_mul_of_one_le_of_one_le (by linarith) hlogx
  have hH : 0 ≤ H := by dsimp [H]; positivity
  rw [spec_sum_eq_zero_add_positive]
  change H + (∑ n ∈ Ioc 0 N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
    (H + B) * x * Real.log x
  calc
    _ ≤ H + B * (N : ℝ) * Real.log (N : ℝ) := add_le_add_right hboundX H
    _ ≤ (H + B) * x * Real.log x := by
      nlinarith [mul_nonneg hH (sub_nonneg.mpr hone),
        mul_nonneg hB.le (sub_nonneg.mpr hprod)]

/-- A signed integer's absolute-value divisor count is the sum of the two
truncated counts.  Consequently the full absolute-value sum is exactly the
sum of the specification sums for `f` and `-f`. -/
theorem abs_sum_eq_spec_add_neg (f : ℤ[X]) (x : ℝ) :
    (∑ n ≤ ⌊x⌋₊, (σ 0 (f.eval (n : ℤ)).natAbs : ℝ)) =
      Erdos975.Erdos975Sum f x + Erdos975.Erdos975Sum (-f) x := by
  unfold Erdos975.Erdos975Sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simpa only [Erdos975Landreau975.tau, Nat.floor_int, Polynomial.eval_neg,
    ArithmeticFunction.sigma_zero_apply, Nat.cast_add] using
    congrArg (fun t : ℕ ↦ (t : ℝ))
      (Erdos975SignedPowerDiscard975.tau_natAbs_eq_two_truncations (f.eval (n : ℤ)))

/-- The conventional absolute-value divisor sum has the same sharp upper
bound, with no sign assumption and including polynomial zeros and input zero. -/
theorem abs_divisor_sum_sharp_upper (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (∑ n ≤ ⌊x⌋₊, (σ 0 (f.eval (n : ℤ)).natAbs : ℝ)) ≤
        A * x * Real.log x := by
  have hnegdeg : (-f).natDegree ≠ 0 := by
    simpa only [Polynomial.natDegree_neg] using hfdeg
  have hnegirr : Irreducible (-f) :=
    Associated.irreducible ⟨-1, mul_neg_one f⟩ hirr
  obtain ⟨A, hA, hbound⟩ := erdos975_sharp_upper f hfdeg hirr
  obtain ⟨B, hB, hnegBound⟩ := erdos975_sharp_upper (-f) hnegdeg hnegirr
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hbound, hnegBound] with x hfX hnegX
  rw [abs_sum_eq_spec_add_neg]
  calc
    _ ≤ A * x * Real.log x + B * x * Real.log x := add_le_add hfX hnegX
    _ = (A + B) * x * Real.log x := by ring

#print axioms source_power_spec_weight_eventually_le_N
#print axioms positive_input_sigma_le_main_add_linear
#print axioms positive_input_sigma_sharp_upper
#print axioms spec_sum_eq_zero_add_positive
#print axioms erdos975_sharp_upper
#print axioms abs_sum_eq_spec_add_neg
#print axioms abs_divisor_sum_sharp_upper

end Erdos975SharpUpper975
