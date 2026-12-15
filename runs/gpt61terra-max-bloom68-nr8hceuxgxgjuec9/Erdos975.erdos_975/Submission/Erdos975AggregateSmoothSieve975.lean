import Submission.Erdos975AggregateRootSieve975
import Submission.Erdos975FiniteSieveBridge975

/-!
# Summing the existing smooth-band families

This is an optional specialization of the decomposition-independent aggregate
sieve to `bandedSmoothFamily`.  No regularity, sparsity or covering assumption
is needed for the banded families themselves: their definitions already
include the coprime prime-band witnesses.  In particular, all finite choices
of ranks and band indices (including the source's `log log N` ranges) have
one uniform logarithmic bound.
-/

open Polynomial Finset Filter ArithmeticFunction
open scoped Topology

namespace Erdos975AggregateSmoothSieve975

open Erdos975RankBandSeries975 Erdos975AggregateRootSieve975
open Erdos975SourceAudit Erdos975RootMeanSieve975 Erdos975DivisorMoments975
open Erdos975SmoothPrimeBand975 Erdos975FiniteSieveBridge975
open Erdos975FiniteDivisor975 Erdos975Landreau975 Erdos975PolynomialCutoff975
open Erdos975WeightedSieve975

/-- Aggregate all the actual banded smooth families at a fixed cutoff,
with an explicit constant multiplying the harmonic root mass. -/
theorem banded_smooth_aggregate_le_harmonic (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (D : ℝ) (hD : 0 ≤ D) (N : ℕ) (hN : 2 ≤ N)
    (R : Finset ℕ) (T : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) :
    (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
      ∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) ≤
      rankBandConstant (4 * (C : ℝ) * Real.exp 1) D 100 / 2 *
        harmonicMass (rootNat f) N := by
  refine aggregate_root_bands_le_harmonic f C hC hroot D hD 100 (by norm_num) N R T
    (fun r t ↦ bandedSmoothFamily N r t) (bandBase N) hr ht ?_ ?_
  · intro r hrR t htT
    exact bandBase_gt_one N r t hN (by have := hr r hrR; omega)
  · intro r hrR t htT m hm
    obtain ⟨P, hP, _, u, hu, hcop, heq⟩ := (mem_bandedSmoothFamily.mp hm).2
    exact ⟨P, hP, u, hu, hcop, heq⟩

/-- All finite rank and band ranges are simultaneously `O_f(log N)` for a
fixed rank-loss constant `D`. -/
theorem banded_smooth_aggregate_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ),
      (∀ r ∈ R, 2 ≤ r) → (∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) →
      (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
        ∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) ≤
        B * Real.log (N : ℝ) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨C, hC, hroot⟩ :=
    Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  obtain ⟨B₀, hB₀, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  let K := rankBandConstant (4 * (C : ℝ) * Real.exp 1) D 100 / 2
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (rankBandConstant_pos _ _ _) (by norm_num)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)
  refine ⟨2 * K * B₀, mul_pos (mul_pos (by norm_num) hK) hB₀, ?_⟩
  filter_upwards [hmean, hlog, eventually_ge_atTop (2 : ℕ)] with N hNmean hNlog hN
  intro R T hr ht
  calc
    _ ≤ K * harmonicMass (rootNat f) N :=
      banded_smooth_aggregate_le_harmonic f C hC hroot D hD N hN R T hr ht
    _ ≤ K * (B₀ * (1 + Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hNmean hK.le
    _ ≤ K * (B₀ * (2 * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hB₀.le) hK.le
    _ = (2 * K * B₀) * Real.log (N : ℝ) := by ring

/-- The associated aggregate of polynomial congruence counts is at most
`2N` times the aggregate root-weighted mass. -/
theorem banded_smooth_rootCounts_le_mass (f : ℤ[X]) (D : ℝ) (hD : 0 ≤ D)
    (N : ℕ) (R : Finset ℕ) (T : ℕ → Finset ℕ) :
    (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
      ∑ m ∈ bandedSmoothFamily N r t, rootCount f m N) ≤
        2 * (N : ℝ) *
          (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
            ∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) := by
  refine aggregate_rootCounts_le_twice_cutoff_mul_root_mass f D hD N R T
    (fun r t ↦ bandedSmoothFamily N r t) ?_
  intro r hr t ht m hm
  have hmfamily := (mem_bandedSmoothFamily.mp hm).1
  exact (Finset.mem_filter.mp hmfamily).1

/-- The root-count form of the summation stage: uniformly over all finite
ranges, the entire banded contribution is `O_f(N log N)`. -/
theorem banded_smooth_rootCounts_eventually (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ),
      (∀ r ∈ R, 2 ≤ r) → (∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) →
      (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
        ∑ m ∈ bandedSmoothFamily N r t, rootCount f m N) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B₀, hB₀, hbound⟩ := banded_smooth_aggregate_eventually_log f hfdeg hirr D hD
  refine ⟨2 * B₀, mul_pos (by norm_num) hB₀, ?_⟩
  filter_upwards [hbound] with N hN
  intro R T hr ht
  calc
    _ ≤ 2 * (N : ℝ) *
        (∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) :=
      banded_smooth_rootCounts_le_mass f D hD N R T
    _ ≤ 2 * (N : ℝ) * (B₀ * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hN R T hr ht) (by positivity)
    _ = (2 * B₀) * (N : ℝ) * Real.log (N : ℝ) := by ring

/-- The literal rank-loss and `⌊8(log log N)^2⌋` cutoffs from the existing
finite divisor bridge, with a single constant depending only on `f`. -/
theorem source_banded_smooth_aggregate_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
        ((divisorConstant (coefficientPower f) : ℕ) : ℝ) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            ∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) ≤
        B * Real.log (N : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := banded_smooth_aggregate_eventually_log f hfdeg hirr
    (divisorConstant (coefficientPower f) : ℝ) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound] with N hN
  apply hN (Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊)
    (fun _ ↦ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊)
  · intro r hr
    exact (Finset.mem_Icc.mp hr).1
  · intro r hr t ht
    exact (Finset.mem_Icc.mp ht).1

/-- The precise banded congruence-count sum appearing after the finite
Erdős alternative is `O_f(N log N)`. -/
theorem source_banded_smooth_rootCounts_eventually (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
        ((divisorConstant (coefficientPower f) : ℕ) : ℝ) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            ∑ m ∈ bandedSmoothFamily N r t, rootCount f m N) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := banded_smooth_rootCounts_eventually f hfdeg hirr
    (divisorConstant (coefficientPower f) : ℝ) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound] with N hN
  apply hN (Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊)
    (fun _ ↦ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊)
  · intro r hr
    exact (Finset.mem_Icc.mp hr).1
  · intro r hr t ht
    exact (Finset.mem_Icc.mp ht).1

#print axioms banded_smooth_aggregate_le_harmonic
#print axioms banded_smooth_aggregate_eventually_log
#print axioms banded_smooth_rootCounts_le_mass
#print axioms banded_smooth_rootCounts_eventually
#print axioms source_banded_smooth_aggregate_eventually_log
#print axioms source_banded_smooth_rootCounts_eventually

end Erdos975AggregateSmoothSieve975
