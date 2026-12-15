import Submission.Erdos975PowerDiscard975

/-!
# Signed polynomial values in the large-power discard

The specification uses the natural floor of an integer polynomial value.
This companion result treats the traditional divisor count of the absolute
value instead.  It works for signed and zero values, without requiring
polynomial values to be eventually positive, by applying the second-moment
discard to both `f` and `-f`.
-/

open Polynomial Filter Finset
open scoped Topology
namespace Erdos975SignedPowerDiscard975

open Erdos975Landreau975 Erdos975WeightedSieve975 Erdos975PowerDiscard975
open Erdos975PowerExceptional975

/-- The two natural truncations of an integer have disjoint support, so their
divisor counts add up exactly to the divisor count of the absolute value. -/
theorem tau_natAbs_eq_two_truncations (z : ℤ) :
    tau z.natAbs = tau z.toNat + tau (-z).toNat := by
  by_cases hz : 0 ≤ z
  · have hzero : (-z).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have heq : z.natAbs = z.toNat := by
      simpa only [hzero, add_zero] using (Int.toNat_add_toNat_neg_eq_natAbs z).symm
    simp [heq, hzero, tau]
  · have hzero : z.toNat = 0 := Int.toNat_of_nonpos (by omega)
    have heq : z.natAbs = (-z).toNat := by
      simpa only [hzero, zero_add] using (Int.toNat_add_toNat_neg_eq_natAbs z).symm
    simp [heq, hzero, tau]

/-- Negating a polynomial does not change the integer-divisibility exceptional
set, even at its zeros. -/
theorem sourceExceptionalInputs_neg (f : ℤ[X]) (N : ℕ) :
    sourceExceptionalInputs (-f) N = sourceExceptionalInputs f N := by
  classical
  ext n
  simp only [sourceExceptionalInputs, largePowerInputs, mem_filter, Polynomial.eval_neg, dvd_neg]

/-- Negating a separable integer polynomial preserves rational separability. -/
theorem rational_separable_neg (f : ℤ[X])
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ((-f).map (Int.castRingHom ℚ)).Separable := by
  rw [Polynomial.map_neg]
  have h := Polynomial.Separable.unit_mul (isUnit_neg_one : IsUnit (-1 : ℚ[X])) hsep
  simpa using h

/-- The exceptional divisor mass of the integer absolute values has an
arbitrary real logarithmic saving for every nonconstant separable polynomial. -/
theorem source_abs_weight_eventually_le_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  have hnegdeg : (-f).natDegree ≠ 0 := by simpa only [Polynomial.natDegree_neg] using hfdeg
  have hf := source_weighted_eventually_le_real_separable f hfdeg hsep (a + 1)
  have hneg := source_weighted_eventually_le_real_separable (-f) hnegdeg
    (rational_separable_neg f hsep) (a + 1)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hf, hneg, hlog.eventually (eventually_ge_atTop (2 : ℝ))] with N hfN hnegN hlogN
  rw [sourceExceptionalInputs_neg] at hnegN
  let L : ℝ := Real.log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hR : 0 < L ^ a := Real.rpow_pos_of_pos hL a
  have hsum :
      (∑ n ∈ sourceExceptionalInputs f N, (tau (f.eval (n : ℤ)).natAbs : ℝ)) =
        (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) +
        (∑ n ∈ sourceExceptionalInputs f N, (tau (value (-f) n) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [value, Polynomial.eval_neg, Nat.cast_add] using
      congrArg (fun t : ℕ ↦ (t : ℝ)) (tau_natAbs_eq_two_truncations (f.eval (n : ℤ)))
  change _ ≤ (N : ℝ) / L ^ (a + 1) at hfN hnegN
  change _ ≤ (N : ℝ) / L ^ a
  rw [hsum]
  have hstep : (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) +
      (∑ n ∈ sourceExceptionalInputs f N, (tau (value (-f) n) : ℝ)) ≤
      2 * ((N : ℝ) / L ^ (a + 1)) := by linarith
  have hfinal : 2 * ((N : ℝ) / L ^ (a + 1)) ≤ (N : ℝ) / L ^ a := by
    rw [Real.rpow_add_one hL.ne']
    have hhalf : (2 : ℝ) / L ≤ 1 := (div_le_one₀ hL).mpr hlogN
    calc
      2 * ((N : ℝ) / (L ^ a * L)) = (2 / L) * ((N : ℝ) / L ^ a) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ 1 * ((N : ℝ) / L ^ a) := by gcongr
      _ = (N : ℝ) / L ^ a := one_mul _
  exact hstep.trans hfinal

/-- Signed-value version in the irreducible case from the specification. -/
theorem source_abs_weight_eventually_le_real_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  apply source_abs_weight_eventually_le_real_separable f hfdeg _ a
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

#print axioms tau_natAbs_eq_two_truncations
#print axioms sourceExceptionalInputs_neg
#print axioms rational_separable_neg
#print axioms source_abs_weight_eventually_le_real_separable
#print axioms source_abs_weight_eventually_le_real_irreducible

end Erdos975SignedPowerDiscard975
