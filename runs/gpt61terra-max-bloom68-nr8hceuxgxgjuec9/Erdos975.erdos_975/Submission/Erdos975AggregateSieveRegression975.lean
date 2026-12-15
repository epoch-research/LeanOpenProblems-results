import Submission.Erdos975AggregateSmoothSieve975

/-! Regression checks for the floor boundary, signed parameters, overlapping
covers, a genuine zero-prime band factorization, and the source theorem at X. -/

open Polynomial Finset Filter
open scoped Topology
open Erdos975RankBandSeries975 Erdos975AggregateRootSieve975
open Erdos975AggregateSmoothSieve975 Erdos975SourceAudit
open Erdos975RootMeanSieve975 Erdos975DivisorMoments975 Erdos975PrimeIntervals975
open Erdos975SmoothPrimeBand975 Erdos975FiniteDivisor975 Erdos975PolynomialCutoff975
open Erdos975FiniteSieveBridge975 Erdos975WeightedSieve975

example (A D : ℝ) : rankBandTerm A D 100 2 1 = D ^ 2 := by
  exact rankBandTerm_of_floor_zero A D 100 2 1 (by norm_num)

example (A D : ℝ) : rankBandTerm A D 100 2 49 = D ^ 2 := by
  exact rankBandTerm_of_floor_zero A D 100 2 49 (by norm_num)

example (A D : ℝ) : rankBandTerm A D 100 2 50 = D ^ 2 * A := by
  simp [rankBandTerm]

example (A D : ℝ) : rankBandTerm A D 100 2 100 = D ^ 2 * (A / 2) ^ 2 := by
  simp [rankBandTerm]

example : Summable (fun p : ℕ × ℕ ↦ rankBandTerm (-3) (-2) 7 (p.1 + 2) (p.2 + 1)) :=
  rankBandTerm_summable _ _ _ (by norm_num)

example : (∑ _x ∈ ({1, 2} : Finset ℕ), (1 : ℝ)) ≤
    ∑ _t ∈ ({1, 2} : Finset ℕ), ∑ _x ∈ ({1, 2} : Finset ℕ), (1 : ℝ) := by
  apply finite_weighted_cover_le (w := fun _ ↦ (1 : ℝ))
  · intro; norm_num
  · intro x hx
    exact ⟨1, by simp, hx⟩

example (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ)) (N : ℕ) (hN : 1 ≤ N) :
    polynomialRootCoeff f 1 ≤
      rankBandConstant (4 * (C : ℝ) * Real.exp 1) 1 100 / 2 *
        harmonicMass (rootNat f) N := by
  let R : Finset ℕ := {2}
  let T : ℕ → Finset ℕ := fun _ ↦ {1}
  let S : ℕ → Finset ℕ := fun _ ↦ {1}
  let y : ℕ → ℕ → ℝ := fun _ _ ↦ 2
  have hr : ∀ r ∈ R, 2 ≤ r := by simp [R]
  have ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t := by simp [T]
  have hy : ∀ r ∈ R, ∀ t ∈ T r, 1 < y r t := by simp [y]
  have hex : ∀ r ∈ R, ∀ m ∈ S r, ∃ t ∈ T r,
      ∃ P ∈ (primeInterval (y r t) ((y r t) ^ 2)).powersetCard ((r * t) / 100),
        ∃ u ∈ Ioc 0 N, (∏ p ∈ P, p).Coprime u ∧ m = (∏ p ∈ P, p) * u := by
    intro r hrR m hm
    have hr2 : r = 2 := by simpa [R] using hrR
    have hm1 : m = 1 := by simpa [S] using hm
    subst r; subst m
    refine ⟨1, by simp [T], ∅, ?_, 1, ?_, ?_, ?_⟩
    · simp
    · simp [Finset.mem_Ioc, hN]
    · simp
    · simp
  have h := aggregate_root_exists_le_harmonic f C hC hroot 1 (by norm_num) 100 (by norm_num)
    N R T S y hr ht hy hex
  simpa [R, S] using h

example : ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
      ((divisorConstant (coefficientPower (X : ℤ[X])) : ℕ) : ℝ) ^ r *
        ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
          ∑ m ∈ bandedSmoothFamily N r t, rootCount (X : ℤ[X]) m N) ≤
      B * (N : ℝ) * Real.log (N : ℝ) :=
  source_banded_smooth_rootCounts_eventually (X : ℤ[X])
    (by simp) Polynomial.irreducible_X
