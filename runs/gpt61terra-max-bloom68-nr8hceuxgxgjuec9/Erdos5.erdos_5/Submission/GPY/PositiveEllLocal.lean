import Submission.GPY.LogLocalGallagher

/-!
# Positive-ell logarithmic local inputs

The critical GPY parameter choice always has `ell > 0`.  This file weakens
the already logarithmic-window local hypotheses further by requiring their
estimates only for positive `ell`.  All named local estimates remain
unproved propositions; no axioms are introduced.
-/

open Filter Real Finset
open scoped Topology BigOperators
namespace GPY.PositiveEllLocal
open GPY.Bridge GPY.MomentComponents GPY.MassRemainder GPY.PrimeAggregation
open GPY.ScaleBounds GPY.TupleShiftSets GPY.LocalScaling GPY.LocalUniformInput
open GPY.SingularConvergence GPY.GallagherLower GPY.GallagherAddShift
open GPY.LocalIdealMeans GPY.UniformAveraging GPY.LocalReduction GPY.Parameters
open GPY.LocalGallagher GPY.LogLocalInput GPY.LogWindowBounds

/-- Unproved positive-ell local mass evaluation, uniform only for logarithmic windows. -/
def PositiveEllLogMassEvaluation : Prop :=
  ∀ (k ell : ℕ), 0 < k → 0 < ell → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        |pointMass R k ell S - pointMassConstant k ell * singularSeries S| ≤ ε

/-- Unproved positive-ell inside/outside local prime evaluations, uniform only for
logarithmic windows. -/
def PositiveEllLogPrimeEvaluations : Prop :=
  ∀ (k ell : ℕ), 0 < k → 0 < ell → ∀ (A : ℝ), 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * Real.log (R : ℝ) →
      ∀ S ∈ tupleWindow H k,
        (∀ h ∈ S,
          |pointInside R k ell h S - pointInsideConstant k ell * singularSeries S| ≤ ε) ∧
        (∀ h ∈ Finset.Icc 1 H \ S,
          |pointOutside R k ell h S -
            pointMassConstant k ell * singularSeries (insert h S)| ≤ ε)


/-- **Unproved analytic proposition:** the three explicit aggregate local
lcm/root sums have the GPY main-term constants.  This is a statement purely
about finite divisor sums and their asymptotics, not an assertion of the
small-gap conclusion. -/
def PositiveEllLocalMainEstimates : Prop :=
  ∀ (eta : ℝ), 0 < eta → ∀ (k ell : ℕ), 0 < k → 0 < ell →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
      Tendsto (fun X : ℕ =>
        localMass X (window eta X) (level δ X) k ell /
          baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1) ∧
      Tendsto (fun X : ℕ =>
        localInside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            Real.log (level δ X : ℝ))) atTop (𝓝 (GPY.Parameters.coefficient k ell)) ∧
      Tendsto (fun X : ℕ =>
        localOutside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            (window eta X : ℝ))) atTop (𝓝 1)


/-- The uniform pointwise mass evaluation plus Gallagher gives the mass
point-mean limit. -/
theorem tendsto_pointMassMean_of_positive_log (hmass : PositiveEllLogMassEvaluation)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4) (k ell : ℕ) (hk : 0 < k) (hell : 0 < ell) :
    Tendsto (fun X : ℕ => pointMassMean (window eta X) (level δ X) k ell)
      atTop (𝓝 (massConstant k ell)) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ) := fun X => tupleWindow (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ k
  let f : ℕ → Finset ℕ → ℝ := fun X S => pointMass (R X) k ell S
  let g : ℕ → Finset ℕ → ℝ := fun _ S => pointMassConstant k ell * singularSeries S
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta k
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (1 : ℝ) * D X := by
    filter_upwards [] with X
    have h := card_window_subsets_le (H X) k
    have h' : ((P X).card : ℝ) ≤ (H X : ℝ) ^ k := by exact_mod_cast h
    simpa [D] using h'
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ S ∈ P X, |f X S - g X S| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδ
    have hR := (tendsto_level_atTop δ hδ).eventually (hmass k ell hk hell A hA ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    exact hRX (H X) hHX
  have herr := tendsto_normalized_uniform_difference P D f g 1 (by norm_num) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ S ∈ P X, g X S) / D X)
      atTop (𝓝 (massConstant k ell)) := tendsto_mass_ideal_mean eta heta k ell
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, pointMassMean, H, R] using h

/-- The uniform pointwise prime evaluations plus Gallagher give the inside
point-mean limit. -/
theorem tendsto_pointInsideMean_of_positive_log (hprime : PositiveEllLogPrimeEvaluations)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4) (k ell : ℕ) (hk : 0 < k) (hell : 0 < ell) :
    Tendsto (fun X : ℕ => pointInsideMean (window eta X) (level δ X) k ell)
      atTop (𝓝 (massConstant k ell * coefficient k ell)) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ × ℕ) := fun X => insidePairs (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ k
  let f : ℕ → (Finset ℕ × ℕ) → ℝ := fun X sh => pointInside (R X) k ell sh.2 sh.1
  let g : ℕ → (Finset ℕ × ℕ) → ℝ := fun _ sh => pointInsideConstant k ell * singularSeries sh.1
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta k
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (k : ℝ) * D X := by
    filter_upwards [] with X
    exact card_insidePairs_le (H X) k
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ sh ∈ P X, |f X sh - g X sh| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδ
    have hR := (tendsto_level_atTop δ hδ).eventually (hprime k ell hk hell A hA ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    intro sh hsh
    have hpair := Finset.mem_filter.mp hsh
    have hprod := Finset.mem_product.mp hpair.1
    exact (hRX (H X) hHX sh.1 hprod.1).1 sh.2 hpair.2
  have herr := tendsto_normalized_uniform_difference P D f g (k : ℝ)
    (Nat.cast_nonneg k) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ sh ∈ P X, g X sh) / D X)
      atTop (𝓝 (massConstant k ell * coefficient k ell)) := tendsto_inside_ideal_mean eta heta k ell
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, pointInsideMean, H, R] using h

/-- The uniform pointwise prime evaluations plus Gallagher give the outside
point-mean limit, including the essential extra window factor. -/
theorem tendsto_pointOutsideMean_of_positive_log (hprime : PositiveEllLogPrimeEvaluations)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4) (k ell : ℕ) (hk : 0 < k) (hell : 0 < ell) :
    Tendsto (fun X : ℕ => pointOutsideMean (window eta X) (level δ X) k ell)
      atTop (𝓝 (massConstant k ell)) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ × ℕ) := fun X => outsidePairs (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ (k + 1)
  let f : ℕ → (Finset ℕ × ℕ) → ℝ := fun X sh => pointOutside (R X) k ell sh.2 sh.1
  let g : ℕ → (Finset ℕ × ℕ) → ℝ := fun _ sh =>
    pointMassConstant k ell * singularSeries (insert sh.2 sh.1)
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta (k + 1)
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (1 : ℝ) * D X := by
    filter_upwards [] with X
    simpa [D] using card_outsidePairs_le (H X) k
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ sh ∈ P X, |f X sh - g X sh| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδ
    have hR := (tendsto_level_atTop δ hδ).eventually (hprime k ell hk hell A hA ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    intro sh hsh
    have hpair := Finset.mem_filter.mp hsh
    have hprod := Finset.mem_product.mp hpair.1
    have hh : sh.2 ∈ Finset.Icc 1 (H X) \ sh.1 := Finset.mem_sdiff.mpr ⟨hprod.2, hpair.2⟩
    exact (hRX (H X) hHX sh.1 hprod.1).2 sh.2 hh
  have herr := tendsto_normalized_uniform_difference P D f g 1 (by norm_num) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ sh ∈ P X, g X sh) / D X)
      atTop (𝓝 (massConstant k ell)) := tendsto_outside_ideal_mean eta heta k ell
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, pointOutsideMean, H, R] using h

/-- The two pointwise local divisor-sum inputs, combined with the now-proved
Gallagher theorem, imply the exact three aggregate local limits used by GPY. -/
theorem positiveLocalMainEstimates_of_log (hmass : PositiveEllLogMassEvaluation)
    (hprime : PositiveEllLogPrimeEvaluations) : PositiveEllLocalMainEstimates := by
  intro eta heta k ell hk hell δ hδ hδq
  have hM := tendsto_pointMassMean_of_positive_log hmass eta δ heta hδq k ell hk hell
  have hI := tendsto_pointInsideMean_of_positive_log hprime eta δ heta hδq k ell hk hell
  have hO := tendsto_pointOutsideMean_of_positive_log hprime eta δ heta hδq k ell hk hell
  have hC : massConstant k ell ≠ 0 := ne_of_gt (massConstant_pos k ell)
  have hM' : Tendsto (fun X : ℕ => pointMassMean (window eta X) (level δ X) k ell /
      massConstant k ell) atTop (𝓝 1) := by
    simpa [hC] using hM.div_const (massConstant k ell)
  have hI' : Tendsto (fun X : ℕ => pointInsideMean (window eta X) (level δ X) k ell /
      massConstant k ell) atTop (𝓝 (coefficient k ell)) := by
    simpa [hC, mul_div_cancel_left₀] using hI.div_const (massConstant k ell)
  have hO' : Tendsto (fun X : ℕ => pointOutsideMean (window eta X) (level δ X) k ell /
      massConstant k ell) atTop (𝓝 1) := by
    simpa [hC] using hO.div_const (massConstant k ell)
  have hevent : ∀ᶠ X : ℕ in atTop, 0 < X ∧ 0 < window eta X ∧ 2 ≤ level δ X := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_window_atTop eta heta).eventually_ge_atTop 1,
      (tendsto_level_atTop δ hδq).eventually_ge_atTop 2] with X hX hH hR
    exact ⟨by omega, by omega, hR⟩
  constructor
  · apply hM'.congr'
    filter_upwards [hevent] with X ⟨hX, hH, hR⟩
    exact (localMass_div_baseScale_eq X (window eta X) (level δ X) k ell hX hH hR).symm
  constructor
  · apply hI'.congr'
    filter_upwards [hevent] with X ⟨hX, hH, hR⟩
    exact (localInside_div_baseScale_eq X (window eta X) (level δ X) k ell hX hH hR).symm
  · apply hO'.congr'
    filter_upwards [hevent] with X ⟨hX, hH, hR⟩
    exact (localOutside_div_baseScale_eq X (window eta X) (level δ X) k ell hX hH hR).symm



/-- The original logarithmic-window inputs imply the positive-ell versions. -/
theorem positive_mass_of_log (h : LogWindowMassEvaluation) : PositiveEllLogMassEvaluation := by
  intro k ell hk hell
  exact h k ell hk

theorem positive_prime_of_log (h : LogWindowPrimeEvaluations) : PositiveEllLogPrimeEvaluations := by
  intro k ell hk hell
  exact h k ell hk

#print axioms tendsto_pointMassMean_of_positive_log
#print axioms tendsto_pointInsideMean_of_positive_log
#print axioms tendsto_pointOutsideMean_of_positive_log
#print axioms positiveLocalMainEstimates_of_log
#print axioms positive_mass_of_log
#print axioms positive_prime_of_log
end GPY.PositiveEllLocal
