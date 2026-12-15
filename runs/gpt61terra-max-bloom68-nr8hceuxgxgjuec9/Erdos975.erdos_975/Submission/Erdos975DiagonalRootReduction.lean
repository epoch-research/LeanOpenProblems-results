import Submission.Erdos975QuadraticTransferLimit
import Submission.Erdos975RootResidues

/-!
# The moving-diagonal small-divisor asymptotic

We count positive integers `q ≤ n` dividing the *integer* value `f(n)`,
including at negative or zero values.  Thus this is exactly the diagonal
small-divisor count, even on an exceptional initial segment.  After
interchanging the sums, periodicity counts roots in the interval `[q,N]`.
The error is at most two ordinary sums of root counts.  An ordinary root
mean therefore yields the same `N log N`-normalized diagonal mean, with no
degree, sign, or irreducibility assumptions.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975DiagonalRootReduction

open Erdos975SourceAudit Erdos975Periodic Erdos975QuadraticTransferRoots
open Erdos975QuadraticTransferCounting Erdos975QuadraticTransferLimit

/-- The number of positive divisors of the integer `f(n)` that are at most
`n`.  At a zero value this still counts every positive `q ≤ n`. -/
noncomputable def diagonalSmall (f : ℤ[X]) (n : ℕ) : ℕ := by
  classical
  exact ((Ioc 0 n).filter (fun q : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card

/-- `A_N`, the diagonal small-divisor sum over `1 ≤ n ≤ N`. -/
noncomputable def diagonalSmallSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (diagonalSmall f n : ℝ)

/-- Root count for positive indices in the interval `q ≤ n ≤ N`. -/
noncomputable def rootIntervalCount (f : ℤ[X]) (q N : ℕ) : ℝ :=
  ∑ n ∈ Ioc (q - 1) N, if rootPredicate f q n then 1 else 0

/-- The diagonal divisibility predicate is exactly the periodic root test. -/
theorem diagonalSmall_as_root_sum (f : ℤ[X]) (n : ℕ) :
    (diagonalSmall f n : ℝ) =
      ∑ q ∈ Ioc 0 n, if rootPredicate f q n then 1 else 0 := by
  classical
  have hs : (Ioc 0 n).filter (fun q : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)) =
      (Ioc 0 n).filter (fun q ↦ rootPredicate f q n) := by
    ext q
    simp only [mem_filter]
    exact and_congr_right (fun _ ↦ (Erdos975RootResidues.isRoot_natCast_iff_dvd f q n).symm)
  rw [diagonalSmall, hs, ← Finset.sum_filter]
  simp

/-- Exact interchange of input and modulus sums. -/
theorem diagonalSmallSum_eq_rootIntervals (f : ℤ[X]) (N : ℕ) :
    diagonalSmallSum f N = ∑ q ∈ Ioc 0 N, rootIntervalCount f q N := by
  unfold diagonalSmallSum
  simp_rw [diagonalSmall_as_root_sum]
  calc
    (∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 n,
        if rootPredicate f q n then (1 : ℝ) else 0) =
      ∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 N,
        if q ≤ n then if rootPredicate f q n then (1 : ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      conv_rhs => rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun q ↦ q ≤ n) = Ioc 0 n := by
        ext q
        simp only [mem_filter, mem_Ioc]
        have hnN := (mem_Ioc.mp hn).2
        omega
      rw [hs]
    _ = ∑ q ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        if q ≤ n then if rootPredicate f q n then (1 : ℝ) else 0 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ q ∈ Ioc 0 N, rootIntervalCount f q N := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun n ↦ q ≤ n) = Ioc (q - 1) N := by
        ext n
        simp only [mem_filter, mem_Ioc]
        have hq0 := (mem_Ioc.mp hq).1
        omega
      rw [hs]
      rfl

/-- Removing the initial positive interval gives the exact interval count. -/
theorem rootIntervalCount_eq_sub (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    rootIntervalCount f q N = rootCount f q N - rootCount f q (q - 1) := by
  have h := Finset.sum_Ioc_consecutive
    (fun n : ℕ ↦ if rootPredicate f q n then (1 : ℝ) else 0)
    (show 0 ≤ q - 1 by omega) (show q - 1 ≤ N by omega)
  dsimp only [rootIntervalCount, rootCount, Erdos975Periodic.count]
  linarith

/-- The periodic estimate has at most two root-period errors on the left and
one on the right. -/
theorem rootIntervalCount_bounds (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    polynomialRootCoeff f q * ((N : ℝ) / q - 2) ≤ rootIntervalCount f q N ∧
      rootIntervalCount f q N ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
  have hb := rootCount_bounds f q N hq
  have hearly0 : 0 ≤ rootCount f q (q - 1) := by
    unfold rootCount Erdos975Periodic.count
    positivity
  have hearly : rootCount f q (q - 1) ≤ polynomialRootCoeff f q := by
    calc
      _ ≤ rootCount f q q := by
        exact Erdos975Periodic.count_mono (rootPredicate f q) (by omega)
      _ = polynomialRootCoeff f q := by
        simpa using rootCount_full_periods f q 1 hq
  rw [rootIntervalCount_eq_sub f q N hq hqN]
  constructor <;> nlinarith

/-- Uniform, finite error bounds for the diagonal sum.  The only error is a
constant multiple of `∑_{q≤N} ρ_f(q)`. -/
theorem diagonalSmallSum_bounds (f : ℤ[X]) (N : ℕ) :
    (N : ℝ) * rhoHarmonic f N - 2 * rhoSum f N ≤ diagonalSmallSum f N ∧
      diagonalSmallSum f N ≤ (N : ℝ) * rhoHarmonic f N + rhoSum f N := by
  rw [diagonalSmallSum_eq_rootIntervals]
  have hlo : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q - 2)) ≤
      ∑ q ∈ Ioc 0 N, rootIntervalCount f q N := by
    apply Finset.sum_le_sum
    intro q hq
    exact (rootIntervalCount_bounds f q N (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2).1
  have hhi : (∑ q ∈ Ioc 0 N, rootIntervalCount f q N) ≤
      ∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    exact (rootIntervalCount_bounds f q N (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2).2
  have hlo' : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q - 2)) =
      (N : ℝ) * rhoHarmonic f N - 2 * rhoSum f N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hhi' : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q + 1)) =
      (N : ℝ) * rhoHarmonic f N + rhoSum f N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  exact ⟨hlo, hhi⟩

/-- The two-sided periodic estimate as a single absolute error bound. -/
theorem diagonalSmallSum_abs_error_le (f : ℤ[X]) (N : ℕ) :
    |diagonalSmallSum f N - (N : ℝ) * rhoHarmonic f N| ≤ 2 * rhoSum f N := by
  have hρ : 0 ≤ rhoSum f N := by
    unfold rhoSum
    apply Finset.sum_nonneg
    intro q _
    exact rho_nonneg f q
  have h := diagonalSmallSum_bounds f N
  apply abs_le.mpr
  constructor <;> linarith [h.1, h.2]

/-- With an ordinary root mean the periodic counting error is `O(N)`, with
an explicit eventual linear bound. -/
theorem diagonalSmallSum_error_eventually_linear (f : ℤ[X]) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      |diagonalSmallSum f N - (N : ℝ) * rhoHarmonic f N| ≤ K * (N : ℝ) := by
  have hρ := rhoSum_mean f C hmean
  have hC : C < |C| + 1 := by linarith [le_abs_self C]
  have hbound := hρ.eventually_le_const hC
  refine ⟨2 * (|C| + 1), by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hsum := (div_le_iff₀ hNr).mp hN
  calc
    _ ≤ 2 * rhoSum f N := diagonalSmallSum_abs_error_le f N
    _ ≤ (2 * (|C| + 1)) * (N : ℝ) := by linarith


/-- **Conditional diagonal small-divisor mean.** No sign or irreducibility
condition is needed in addition to the ordinary root mean. -/
theorem diagonalSmallSum_tendsto_of_root_mean (f : ℤ[X]) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 C) := by
  have hA := rhoSum_mean f C hmean
  have hH := rhoHarmonic_mean f C hmean
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := hA.div_atTop hlog
  have hl : Tendsto (fun N : ℕ ↦ rhoHarmonic f N / Real.log (N : ℝ) -
      2 * ((rhoSum f N / (N : ℝ)) / Real.log (N : ℝ))) atTop (𝓝 C) := by
    simpa using hH.sub (he.const_mul 2)
  have hu : Tendsto (fun N : ℕ ↦ rhoHarmonic f N / Real.log (N : ℝ) +
      (rhoSum f N / (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 C) := by
    simpa using hH.add he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (diagonalSmallSum_bounds f N).1
      (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic f N - 2 * rhoSum f N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic f N / Real.log (N : ℝ) -
          2 * ((rhoSum f N / (N : ℝ)) / Real.log (N : ℝ)) := by
      field_simp
    rwa [heq] at hdiv
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (diagonalSmallSum_bounds f N).2
      (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic f N + rhoSum f N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic f N / Real.log (N : ℝ) +
          (rhoSum f N / (N : ℝ)) / Real.log (N : ℝ) := by
      field_simp
    rwa [heq] at hdiv

#print axioms diagonalSmall_as_root_sum
#print axioms diagonalSmallSum_eq_rootIntervals
#print axioms rootIntervalCount_bounds
#print axioms diagonalSmallSum_bounds
#print axioms diagonalSmallSum_abs_error_le
#print axioms diagonalSmallSum_error_eventually_linear
#print axioms diagonalSmallSum_tendsto_of_root_mean

end Erdos975DiagonalRootReduction
